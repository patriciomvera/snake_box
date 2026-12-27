import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 972862188887408666) (lf 90117)) (node (lf 1008894837821505680) (lf 8486529189186280128556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194343) (lf 7969786148149640167432) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155211) (lf 1080969473014235200) (lf 101166210678822) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 9372026952319524274228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 8855464095949909688410) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 810733699665920028) (lf 7453367415764194721854) (lf 1204243)) (node (lf 106114751766673) (lf 1144039658134208566) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 909815093511405600) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 7010456383720266088468) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 9372026939125384740892) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 119859653066816) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 630578721601978376) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7453223278585886048278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 11543863340) (lf 7453340377673756033056) (lf 1204359)) (node (lf 1351717) (lf 864790089333997620) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 123159530176596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 1026932874555457612) (lf 7969786166841337839658) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 1026926274868150326) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069697327248) (lf 9371981942711529554020) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1720444884563640382) (lf 6272640659568023879692) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3557007381) (lf 1080949679992520732) (lf 909835983359918150) (lf 3557007381)) (node (lf 12550824099) (lf 1008908577555415098) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195727) (lf 134701315325990) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 6272631656766815633428) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305586188) (lf 1008900880973873196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9371810785588751483038) (lf 8855473088855513284672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071983720075411622) (lf 7010438362724686807048) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 7453340372176197894166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 1035926879670681652) (lf 6494019616045590200356) (lf 4630618117)) (node (lf 15369281669) (lf 7822338320538517733428) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 9150611997831264501844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 1071931485487693832) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 15435874311) (lf 909820590197129258) (lf 1187979)) (node (lf 3288719399) (lf 1080976068271767606) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 1103490769484300296) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3416479) (lf 882806691430170636) (lf 3416479) (lf 3416479))) (node (node (lf 954862087519248516) (lf 1008892084880998428) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098979476296204436) (lf 8412724206189379584058) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 193520556818464) (lf 134703463465030) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 909828289731313684) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 9150449846254446313516) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1008922871206674504) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004680) (lf 6493974564656153624584) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408241) (lf 6272613645666841002010) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 139646432886795) (lf 972878685588357156) (lf 188423)) (node (lf 12416589991) (lf 131953475846196) (lf 12416589991) (lf 12416589991)) (node (lf 15906480325) (lf 131956428636256) (lf 15906480325) (lf 15906480325)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 1144039658134208523) (lf 909831590682116158) (lf 1140957193)) (node (lf 12819226791) (lf 16643981366) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1103473178103300116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323024916) (lf 123155772080156) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1414164371814629418) (lf 1116998268757803072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 134705073422430) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 6272586621870053474326) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 1117012562409111624) (lf 42336097181763) (lf 42336097181763)) (node (lf 1941733) (lf 6494001586253917896712) (lf 1941733) (lf 1941733)) (node (lf 3539321) (lf 7453250302382673575962) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 864776899690758172) (lf 7453232291282698944544) (lf 155659)) (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 131955086458956) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203907735783) (lf 891813890416492552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 1105992) (lf 855775195645329446) (lf 1155085)) (node (lf 11745468587) (lf 981886979388424246) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 9150666044325327929434) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988130267224) (lf 7010483400919983849484) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 8412526031313100505116) (lf 891817186803892286) (lf 10134659219)) (node (lf 16174686353) (lf 1144046255204073526) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 1103475378200330276) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 7969687075554907602964) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539944263818) (lf 8043591158634331406380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251527134608588390430) (lf 136352327729216) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 65428391780423) (lf 6493920521460625080328) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 6494019608349008805910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 7453367399271520305184) (lf 1597579)) (node (lf 10773348927598900822020) (lf 8486367063997741006900) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 136353669906516) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317723713584) (lf 7453376393276635529224) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552966797) (lf 14228217940) (lf 891813892698193962) (lf 112711552966797)) (node (lf 97318390292621) (lf 112155286896694) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (node (lf 140204310257855) (lf 828755799320117260) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339626131) (lf 9371783744745506291740) (lf 999917871512141912) (lf 99516339626131)) (node (lf 1387172460461703204) (lf 1116994970222919738) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140202833862815) (lf 1103490771766001706) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))) (node (node (lf 88521223348365) (lf 1144008871808253996) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 9372062987713613070400) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 7969669054559328321544) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 7453367393773962166294) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 9371981933915436531796) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 16107266160) (lf 999900284157935664) (lf 1695889)) (node (lf 4228243499) (lf 981901273039798326) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 134699302060040) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 999900281742016524) (lf 3383707) (lf 3383707))) (node (node (lf 10134634630) (lf 1144000075715379228) (lf 10134634630) (lf 10134634630)) (node (lf 11437512784544503578646) (lf 9150620990736868098106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321377) (lf 16443179112) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 1071957876316946452) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 11543314476) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1117009263874179144) (lf 5033746499) (lf 5033746499)) (node (lf 15906660555) (lf 7305631303900850290696) (lf 15906660555) (lf 15906660555)) (node (lf 3539313) (lf 7231844337501482516506) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1237127) (lf 12483387450) (lf 855774096133701668) (lf 1237127)) (node (lf 11879620745) (lf 9150566944242804670516) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 131956697071716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 6493929530858903093260) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 1144040758518464614) (lf 891820490707484740) (lf 3288473609)) (node (lf 62126769446957) (lf 1035947767908483126) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 1103489670777962516) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 828744804740546580) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 8265060184905422045248) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 5534653800828964536328) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8191048005539336503318) (lf 3162439) (lf 3162439))) (node (node (lf 35736342732817) (lf 8855392013067104190508) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042054213) (lf 1117015860944044104) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177933) (lf 7453232278088559411208) (lf 16175177933) (lf 16175177933)) (node (lf 3391869) (lf 972878684917268506) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 855785095008075808) (lf 548899)) (node (lf 11476967587) (lf 98960878780468) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 9150593979034708475980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718439) (lf 101164197412872) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 125353654517832) (lf 7969903258232626429990) (lf 42334217805837)) (node (lf 12550758563) (lf 1080966172666970166) (lf 12550758563) (lf 12550758563)) (node (lf 16175079631) (lf 8855473106447699329120) (lf 16175079631) (lf 16175079631)) (node (lf 136905573990584) (lf 7969714092754625363980) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403111059) (lf 9371756723147742019612) (lf 972881980096708670) (lf 10403111059)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 909817292534661156) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 6493974571253223391252) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 9150395803058917769260) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 9150566950839874437184) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526567) (lf 7969660047360073564168) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 855785094336987158) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 98960878764039) (lf 891800694129475616) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 12080185396) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 8855419056655101018196) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177905) (lf 8781541966586139164680) (lf 16175177905) (lf 16175177905))) (node (node (lf 7527046286980976582794) (lf 1080980468130512980) (lf 101166479114282) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 123151745351734) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 140204243140798) (lf 7969759128750899150860) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 117108525670533) (lf 8043645193033766928412) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740197) (lf 9371864826031473524794) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008928926708908190) (lf 134701583761450) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 7010528441314304147476) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 9150422824656682041388) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691389105) (lf 1008918473160097864) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454243913) (lf 6272586614173472079880) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178857) (lf 891795196571336726) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 116557561364534) (lf 828759099465662500) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 8486457135990288580660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 17046790270) (lf 7969849220534656024624) (lf 1302663)) (node (lf 7449600047) (lf 1080980466318344246) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070629994644) (lf 1103475376589717516) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178765) (lf 7969849200743446724620) (lf 3178765) (lf 3178765))) (node (node (lf 5972877333) (lf 116558702215196) (lf 5972877333) (lf 5972877333)) (node (lf 136902151184565) (lf 918839882200711232) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 7453376399873705295892) (lf 3211583) (lf 3211583))) (node (node (lf 14966595743) (lf 1035922479140896812) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 15435874376) (lf 15235326147) (lf 15235326147)) (node (lf 16040681643) (lf 6272631650169745866760) (lf 16040681643) (lf 16040681643)) (node (lf 3506547) (lf 6493992588950267789338) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1140924421) (lf 1035930178205564986) (lf 828759099599880230) (lf 1140924421)) (node (lf 101166882275492) (lf 8486529193584326639668) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 5903651734897633214476) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 6641602571436743295004) (lf 108864000032838) (lf 11879456909)) (node (lf 11879702701) (lf 1026943867054456886) (lf 11879702701) (lf 11879702701)) (node (lf 16644776148) (lf 1103489670912180246) (lf 16644776148) (lf 16644776148)) (node (lf 3522841) (lf 7969669061156398088212) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155454618) (lf 116561118134336) (lf 104466155454618) (lf 104466155454618)) (node (lf 13134604255219359170596) (lf 6272523563778688778248) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293511) (lf 7231844335302459260950) (lf 3293511) (lf 3293511))) (node (node (lf 106113677910173) (lf 125355869110316) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 1117018059967332424) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 828755799051681800) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 8191210137324945391642) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 972878685319921696) (lf 1204357)) (node (lf 15235080355) (lf 981883680853508148) (lf 15235080355) (lf 15235080355)) (node (lf 113263053914246) (lf 8855473095452583051340) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114718383) (lf 7453340364479616499720) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017453136398098442) (lf 13691347020) (lf 828759099868315690) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 954868679756480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 9372026976508780085344) (lf 16175079569) (lf 16175079569)) (node (lf 2089087) (lf 7010501415318493364236) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 918820090991263772) (lf 909834883848290372) (lf 14161240211)) (node (lf 3959873587) (lf 918836583665827898) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 1103489671985922086) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 7305631310497920057364) (lf 3326247) (lf 3326247))) (node (node (lf 10477894764999764770828) (lf 918828887084285996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551866527) (lf 9150593972437638709312) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 5903633718300100444168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 972878684648833046) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 981883684142137396) (lf 8781559994178788212768) (lf 2483101701)) (node (lf 11611185285) (lf 1035926877187407924) (lf 11611185285) (lf 11611185285)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 8781559980984648679432) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 15033524320) (lf 882798992432857130) (lf 647179)) (node (lf 1062944631225090188) (lf 139646433034294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1103472077786349576) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 9371810766343270563868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296319140) (lf 9150539925943575281722) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144036915530023070) (lf 1103492971191943216) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391797) (lf 7453277320681902964756) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 105564659515436) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 1117004865827602504) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500738633) (lf 7305604282303086018568) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 8781559988681230073878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 123154631229494) (lf 792723701350400036) (lf 13221666949)) (node (lf 1035923583015338118) (lf 119858847760436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524098150412) (lf 136354072559706) (lf 182524098150412) (lf 182524098150412)) (node (lf 1108019663920054450) (lf 7453151215494289850380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 1144034161448697946) (lf 7969903263730184568880) (lf 1695903)) (node (lf 16040468655) (lf 15033172022) (lf 16040468655) (lf 16040468655)) (node (lf 6510288981) (lf 909804098395127820) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 7969885229540465754124) (lf 3162383) (lf 3162383))) (node (node (lf 2214764553) (lf 8855392004271011168284) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 1008911876090298432) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 134703462809670) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 909808495569223700) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 7822338316140471222316) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 1008926169741606984) (lf 14161633475) (lf 14161633475)) (node (lf 130857723052202) (lf 7305649318299359805448) (lf 130857723052202) (lf 130857723052202)) (node (lf 3424633) (lf 828753601236353050) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 12885426187) (lf 891813892429758502) (lf 106507)) (node (lf 101166882259080) (lf 8855473082258443518004) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695947) (lf 8412724223781565628506) (lf 1695947) (lf 1695947)) (node (lf 17114800375) (lf 6493947545257412608012) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187977) (lf 8855211860285916020764) (lf 118759604682840) (lf 1187977)) (node (lf 132504104607919) (lf 1144037459110920246) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 1103489671180615706) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 6125012668180596998164) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 8855473069064303984668) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8486457142587358347328) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 7305541231908302716936) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260747) (lf 8191075027137100775446) (lf 3260747) (lf 3260747))) (node (node (lf 123705863938193) (lf 8855419034664868462636) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 1144040757645852744) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574799) (lf 8191120055436793167880) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408255) (lf 7969903251635556663322) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 810733704162213916) (lf 7453223284083444187168) (lf 155653)) (node (lf 1008911880453079196) (lf 8855464070661142249516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276964839556) (lf 8855392030659290234956) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114734831) (lf 792708308187611144) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1071957877524906022) (lf 1269899)) (node (lf 10994466657705893576714) (lf 864793387331960886) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 13872496543863466164312) (lf 7453178237092054122508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 7969876249829001691198) (lf 1543675923)) (node (lf 132504104607917) (lf 1080990361923141686) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066955) (lf 1103492970118201376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7231817312605183361044) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 810742495758942252) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 123158187999296) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 5534689829625983565832) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 7969732112650693017622) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 1026915279751708683) (lf 7969849211738563002400) (lf 1597575)) (node (lf 55528894341157) (lf 105565196386356) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 125358553464916) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 7453367386077380771848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049477) (lf 1080976070084001868) (lf 792726999885283370) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 1035933474257109046) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131956429406352) (lf 9150666049822886068324) (lf 131956429406352) (lf 131956429406352)) (node (lf 1720444884563509310) (lf 828753600296828940) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5704491029) (lf 1144000075715231772) (lf 972886378143219782) (lf 5704491029)) (node (lf 12550824083) (lf 1026922976333332538) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862875) (lf 1103512761730449446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 828752501322055700) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397525) (lf 1026915279751790636) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 9150620994035402981440) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108012517094375590) (lf 7231799291609604079624) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 7969849206241004863510) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 1080962874132037639) (lf 828755800930730020) (lf 2483200005)) (node (lf 99517413499013) (lf 8412634130898297126964) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 9371972926716181774420) (lf 13893214411) (lf 13893214411)) (node (lf 13651122103079349665842) (lf 5534689831825006821388) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187975) (lf 15435874315) (lf 8781559999676346351658) (lf 1187975)) (node (lf 4228259887) (lf 1117004865827602486) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 909801899371872264) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 891813890684928012) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 1026906483658915868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8855464078357723643962) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769312) (lf 111063023394890) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359031) (lf 972878684514615316) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 9371810775139363586092) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1026937269984591944) (lf 4765294659) (lf 4765294659)) (node (lf 16040960227) (lf 828750301493461000) (lf 16040960227) (lf 16040960227)) (node (lf 3441009) (lf 6493974574551758274586) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 139647305891894) (lf 101166076461092) (lf 319495)) (node (lf 11879637129) (lf 136351522422836) (lf 11879637129) (lf 11879637129)) (node (lf 13758931085) (lf 136354475212896) (lf 13758931085) (lf 13758931085)) (node (lf 2040053) (lf 5682272791614206427148) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 1144039659006836836) (lf 972881985465417790) (lf 2214731789)) (node (lf 16040452263) (lf 17046683702) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 1103475377126588436) (lf 6510288969) (lf 6510288969)) (node (lf 3326223) (lf 5903633724897170210836) (lf 3326223) (lf 3326223))) (node (node (lf 1261056276323008520) (lf 125354795368476) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1414164371814629402) (lf 1144019866924679232) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 130849736343656) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 828747003898052630) (lf 3506497) (lf 3506497))) (node (node (lf 35736342749213) (lf 8043735273822407524396) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505150531) (lf 1026943867054456904) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941709) (lf 828753600028393480) (lf 1941709) (lf 1941709)) (node (lf 3187075) (lf 828759098794573850) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 7453250305681208459296) (lf 286731)) (node (lf 2885984291) (lf 9150666019036560490540) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 136353133035596) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507192058031) (lf 909828288926007304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740957921293) (lf 1138760) (lf 8781505954281794551846) (lf 24740957921293)) (node (lf 12550774955) (lf 1008908577555300406) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 8486529217773582450784) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 7231844329804901122060) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 8486313007608072929308) (lf 8781541996272953114686) (lf 10403094675)) (node (lf 132504104607889) (lf 1144050653250650166) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489244874) (lf 1103478676735262756) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227941) (lf 6051252713483388846100) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 8412526040109193527340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251522628260181950494) (lf 139650862661696) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 828743704423596040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7453250300183650320406) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 1144008871808172043) (lf 882793494874718240) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 8855301945472603127860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 139652204838996) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723664432) (lf 7969885227341442498568) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 6346382602072256233604) (lf 981901276328181844) (lf 909828291207708714) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 116553870278710) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 9372026979807314968678) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 7010528436916257636364) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 864776895194464284) (lf 1071975465952804952) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 1144016568389795898) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202699612367) (lf 909820591069544490) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522861) (lf 7453232284685629177876) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 7084387488397454164012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 954875276826345544) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755045) (lf 8191029983444245594120) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 882787997316579350) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 1144013269854748683) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8043735278220454035508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 9150666041026793046100) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 16644104312) (lf 101166881767472) (lf 1302667)) (node (lf 7449468971) (lf 1008922871206674486) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 1103463281961631756) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 101164465848332) (lf 3178761) (lf 3178761))) (node (node (lf 10604437638) (lf 8855355975473992138780) (lf 10604437638) (lf 10604437638)) (node (lf 11437512780695877238806) (lf 9371981919621785370682) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272225) (lf 134706147819630) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 7453340371076686266388) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 981879282807144492) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 14630469704) (lf 13356277955) (lf 13356277955)) (node (lf 15906463915) (lf 7453205256490795139080) (lf 15906463915) (lf 15906463915)) (node (lf 3359091) (lf 7305631313796454940698) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 981886982677020730) (lf 7969903257133114802212) (lf 1368199)) (node (lf 12416491657) (lf 8412724202890844700724) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 828744804203675660) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1144046255204073483) (lf 909834889216999492) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1080983764853276726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 1103490770289606676) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293463) (lf 7010438369321756573716) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 9150566931048665137180) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911211163) (lf 8412634137495366893632) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139264549) (lf 5682227753418909384712) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211591) (lf 6493974572352735019030) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1144037459110920264) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 747672311913824264) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 999900282681540634) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681804935196) (lf 882806692772347936) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 918833285130797108) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 8486529206778466173004) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040911055) (lf 1071957875511640072) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 136348770959432) (lf 8191264187117543702566) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 1116994970222805046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079629) (lf 9150621011627589025888) (lf 16175079629) (lf 16175079629)) (node (lf 3113076) (lf 720652913172807692) (lf 3113076) (lf 3113076))) (node (node (lf 12013723795) (lf 837755296490635292) (lf 1071961172301643838) (lf 12013723795)) (node (lf 3959857203) (lf 8412580091001303466042) (lf 3959857203) (lf 3959857203)) (node (lf 999919527894007962) (lf 1103500666968145956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 828750302298767380) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 837764092583657516) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 9371927879724791709760) (lf 140200686117039) (lf 140200686117039)) (node (lf 127008828350631) (lf 8191020976244990836744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 882806692101259286) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 98960878764043) (lf 7969903254934091546656) (lf 1089541)) (node (lf 99517413499043) (lf 981883680853655604) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259970569) (lf 9150566961834990714964) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124990128) (lf 7969903241739952013320) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980775231620) (lf 1117009265149542484) (lf 7231979454286396899370) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 125351037042742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 140203706269886) (lf 765688909446594572) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117110136348821) (lf 8412580074508629049372) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740181) (lf 116560715481146) (lf 101716973740181) (lf 101716973740181)) (node (lf 1144037465621479582) (lf 134702523875376) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260721) (lf 7453250299084138692628) (lf 3260721) (lf 3260721))) (node (node (lf 87971467526284) (lf 9371783753541599313964) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389089) (lf 1026932871938015304) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500755017) (lf 6493947543058389352456) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309929) (lf 7969903249436533407766) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 442379) (lf 7010555471708161441828) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8855392017465150701620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 125358956118106) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1026940571136852058) (lf 855780693203468336) (lf 1433735)) (node (lf 11879702699) (lf 1117009263874179126) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1103478675124649996) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 855760901994168332) (lf 3195149) (lf 3195149))) (node (node (lf 2214780937) (lf 8043735265026314502172) (lf 2214780937) (lf 2214780937)) (node (lf 16711622837) (lf 954868679756546112) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 1103500669115629636) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 891794097059708948) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 1080958476085690412) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 16107044936) (lf 13624729795) (lf 13624729795)) (node (lf 15235375275) (lf 6493992579054663139336) (lf 15235375275) (lf 15235375275)) (node (lf 3252619) (lf 828752501724708890) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 1080966174479351866) (lf 7453277330577507614758) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 8855464075059188760628) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 139653412798566) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 6051225687487578062860) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187981) (lf 7822194192156302082076) (lf 1071965575314260038) (lf 1187981)) (node (lf 106114751783085) (lf 1035951066443415606) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644833497) (lf 1103492969447112726) (lf 16644833497) (lf 16644833497)) (node (lf 3195163) (lf 675621314945531924) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 8043735284817523802176) (lf 104466155389082) (lf 104466155389082)) (node (lf 13134604253569890156580) (lf 6493884492663606050824) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 7305631311597431685142) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 1144039658134208584) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 7010528434717234380808) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 882790196339834906) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 94561624227851) (lf 999900283084193824) (lf 1335429)) (node (lf 12013887651) (lf 1080962874132054068) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 9150621000632472748108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 7969849198544423469064) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86321394720901) (lf 981896878281670732) (lf 7010555475006696325162) (lf 86321394720901)) (node (lf 24741897609229) (lf 12885426230) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429406412) (lf 9372063005305799114848) (lf 131956429406412) (lf 131956429406412)) (node (lf 69826975096895) (lf 7453223273088327909388) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7748434236364146507923) (lf 954848888547098652) (lf 972885278631592004) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 954865381221662778) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451407) (lf 1103490771497566246) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 7453205263087864905748) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305635348) (lf 954857684640120876) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 8855464081656258527296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805189808295) (lf 6272568599774962565128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 999900282413105174) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 1008905281906409524) (lf 972865487422292000) (lf 4630585349)) (node (lf 15369347237) (lf 1080962874132201524) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 9371954912317672259668) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 972852293282758664) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 15301927012) (lf 7453376411968333201450) (lf 647199)) (node (lf 1062946280693858444) (lf 954875276826345526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 1103475376321282056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227907) (lf 7453277316283856453644) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248530) (lf 954848888547246108) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098979476296319124) (lf 9371900854828492554298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 1103500667773452336) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 855785094202769428) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 1144026463994478664) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642313) (lf 7453178234893030866952) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309935) (lf 972859989864153110) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 125351036895243) (lf 882806693040783396) (lf 13221798021)) (node (lf 11879637157) (lf 123157382692916) (lf 11879637157) (lf 11879637157)) (node (lf 13758980293) (lf 139652607492186) (lf 13758980293) (lf 13758980293)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 1026943869671735392) (lf 909823888732012592) (lf 1695919)) (node (lf 11745452199) (lf 15301640246) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 1103500665357533196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7969903243938975268876) (lf 3211535) (lf 3211535))) (node (node (lf 5972959253) (lf 9150539909450900865052) (lf 5972959253) (lf 5972959253)) (node (lf 34638576115739) (lf 1026926274868215872) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 1103512763877933126) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 8781559987581718446100) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 1026940568519524424) (lf 15235375299) (lf 15235375299)) (node (lf 129757540335786) (lf 7453223270889304653832) (lf 129757540335786) (lf 129757540335786)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 12886040640) (lf 909828290939273254) (lf 221195)) (node (lf 1400875) (lf 9150620987438333214772) (lf 1400875) (lf 1400875)) (node (lf 1695943) (lf 8486511200076538052698) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 9150359765465805717532) (lf 1071975470918910040) (lf 11879587985)) (node (lf 12953460909) (lf 1035953265466703926) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 1103492969715548186) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 6272586620770541846548) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 8855392024062220468288) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260004) (lf 7453115184498247565320) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293515) (lf 720658410730946582) (lf 3293515) (lf 3293515))) (node (node (lf 123708011454621) (lf 9150566939844758159404) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 1117024657037197384) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143398363182) (lf 765686710423339016) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3441023) (lf 8191264180520473935898) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 85771235541020) (lf 7969732118148251156512) (lf 286725)) (node (lf 1008911880453079184) (lf 9150611975841031946284) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 855785093397463048) (lf 16175194319) (lf 16175194319))) (node (node (lf 1400971) (lf 1144019867797536832) (lf 7305766428382346068006) (lf 1400971)) (node (lf 10994520702001000833034) (lf 102259413696566) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040714443) (lf 8855473103149164445786) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 693631315408535564) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 98966515908636) (lf 882809987549134910) (lf 1812111379)) (node (lf 12953460881) (lf 1144040757645852726) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 87968782811168) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 7305604288900155785236) (lf 3211553) (lf 3211553))) (node (node (lf 6862900449933387776138) (lf 7822230229749414133804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 125357211287616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 5682263782215928414216) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 828753600967917590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 1080958476085460999) (lf 855771897110446112) (lf 1204363)) (node (lf 10773132750418740527108) (lf 8043645206227906461748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 126458065109076) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317723713640) (lf 7969876220142187741192) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 112710479093893) (lf 1117004867103031372) (lf 8781442906086034505770) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 1080969471201902646) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131956429389968) (lf 9372026978707803340900) (lf 131956429389968) (lf 131956429389968)) (node (lf 140204310388959) (lf 7453232280287582666764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5704687637) (lf 7084387479601361141788) (lf 999907975907491910) (lf 5704687637)) (node (lf 837768498751226002) (lf 1035930175722291258) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025195679) (lf 1103478677137915946) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 7453223277486374420500) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397517) (lf 1080958476085542956) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196232862) (lf 9371981922920320254016) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365720617126) (lf 7305586267904576503816) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 8191210135125922136086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 1080962874132037643) (lf 7010528450110397169700) (lf 4630683653)) (node (lf 125906229436549) (lf 8855355988668131672116) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 8855473099850629562452) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 15436177510) (lf 909828291610361904) (lf 1302673)) (node (lf 7449485359) (lf 1144026463994478646) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 1103492968507588616) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 1080949679992668188) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437260579116744491030) (lf 9150611983537613340730) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321433) (lf 134703731900490) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 999900282278887444) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 918828887084433452) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1035944469373550664) (lf 5033730115) (lf 5033730115)) (node (lf 16040960203) (lf 7010483398720960593928) (lf 16040960203) (lf 16040960203)) (node (lf 3457393) (lf 828750302701420570) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 102263910105146) (lf 7453340379872779288612) (lf 581639)) (node (lf 12416508041) (lf 139650057355316) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 139653010145376) (lf 15906480269) (lf 15906480269)) (node (lf 2007269) (lf 6051207673089068548108) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 1080990363735162982) (lf 999903583229689918) (lf 3288473613)) (node (lf 16040583343) (lf 1008926169741606966) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 1103478675661520916) (lf 8120967257) (lf 8120967257)) (node (lf 3211543) (lf 6272568606372032331796) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 7822338327135587500096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859779) (lf 134706147213416) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 7010456384819777716246) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 8265096202707324796972) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 1035951066443415624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941677) (lf 7010510420318724866056) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 7453277323980437848090) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10470121500) (lf 7453277327278972731424) (lf 548875)) (node (lf 2886000675) (lf 9372026947921477763116) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 9150566957436944203852) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140203907735759) (lf 972878683709308936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217707533) (lf 119856096297032) (lf 7453367402570055188518) (lf 42334217707533)) (node (lf 11745452195) (lf 1026922976333217846) (lf 11745452195) (lf 11745452195)) (node (lf 15101190349) (lf 8855464099248444571744) (lf 15101190349) (lf 15101190349)) (node (lf 136905708437688) (lf 7305631306099873546252) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 7969903271426765963326) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 864793387868880954) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060489244826) (lf 1103489671851704356) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309861) (lf 6125039689778361270292) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539877081226) (lf 8486313016404165951532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 8412697187890150195264) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798886) (lf 7305577260705321746440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 7453277321781414592534) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 98959670804491) (lf 7453376406470775062560) (lf 1597587)) (node (lf 11611185315) (lf 918833285130944564) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 8412697198885266473044) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194349) (lf 8191246156226359771144) (lf 16175194349) (lf 16175194349))) (node (node (lf 7526974222789667537028) (lf 1008922874092453972) (lf 972878685991010346) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 589878) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 9372063008604333998182) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271902) (lf 7305676342096147333132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117110136283283) (lf 7822284264148849655836) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716796102272647188) (lf 7822338323837052616762) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202699612319) (lf 1103492970789290026) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 6494019607249497178132) (lf 3178801) (lf 3178801))) (node (node (lf 87971467575444) (lf 837764093523214380) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926223028256) (lf 13690830920) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273498697) (lf 675614717875765256) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 7453376400973216923670) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 105562444922934) (lf 765702103586127908) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 9372026969911710318676) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 16643981323) (lf 7231979457584931782704) (lf 1433739)) (node (lf 4228243495) (lf 1026937269984591926) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 720652914045222924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 7231979437793722482700) (lf 3227913) (lf 3227913))) (node (node (lf 2214780949) (lf 9150503880653881835548) (lf 2214780949) (lf 2214780949)) (node (lf 11437512784544503480342) (lf 9150666026733141884986) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709958062240) (lf 104461457227838) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522875) (lf 855765300040679444) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 1008900880974020652) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 15033172040) (lf 13624713411) (lf 13624713411)) (node (lf 16040878283) (lf 7969714090555602108424) (lf 16040878283) (lf 16040878283)) (node (lf 3391859) (lf 7453205266386399789082) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 1008908580441292858) (lf 6494019617145101828134) (lf 1630343)) (node (lf 12416589961) (lf 8486511179185817124916) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 139653278580836) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 7453160222693544607756) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1144046256076603504) (lf 972885284000301124) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1117012562409111606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15034163412) (lf 1103500665894404116) (lf 15034163412) (lf 15034163412)) (node (lf 3408153) (lf 7305586274501646270484) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 8412724189696705167388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 9150503900445091135552) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 5903588682303826657288) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 828750302432985110) (lf 3227975) (lf 3227975))) (node (node (lf 6510092321) (lf 9371900847131911159852) (lf 6510092321) (lf 6510092321)) (node (lf 117111747289283) (lf 1035953265466703944) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 8781397851398063046664) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 101165405372442) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 891813892027105312) (lf 1106053)) (node (lf 11476983971) (lf 954862082686631988) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 8855464088253328293964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 7231979435594699227144) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 954875280517398604) (lf 909818391173873702) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 105557948629046) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 9371981940512506298464) (lf 15101173905) (lf 15101173905)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 864776894657511452) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 3557187619) (lf 8486367067296275890234) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 134701181108260) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7010483405318030360596) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 864785690750533676) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 8412724209487914467392) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941383) (lf 666607518621007880) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 891813891356016662) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 8191264183819008819232) (lf 872488965)) (node (lf 125906229436579) (lf 1008905279020531764) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 8412724220483030745172) (lf 57730333745161) (lf 57730333745161)) (node (lf 974965) (lf 8191264170624869285896) (lf 974965) (lf 974965))) (node (node (lf 253969) (lf 1144030862913814612) (lf 7453340383171314171946) (lf 253969)) (node (lf 1062946280693907620) (lf 126450682888246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 981901281160872082) (lf 1103464381204840456) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1148553160883421374) (lf 8781415867995595816972) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136283269) (lf 8855301932278463594524) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8043735281518988918842) (lf 99517816152213) (lf 99517816152213)) (node (lf 9371954918371161129118) (lf 855780694075883568) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 828759098391920660) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 864785691287486508) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1035940071326974024) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642341) (lf 828747002958528520) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342697) (lf 8191264178321450680342) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221601413) (lf 1138742) (lf 7453277329477995986980) (lf 13221601413)) (node (lf 15503515811) (lf 9150539922645040398388) (lf 15503515811) (lf 15503515811)) (node (lf 182524098199620) (lf 126458467762266) (lf 182524098199620) (lf 182524098199620)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1080983766665396314) (lf 7453367408067613327408) (lf 1695879)) (node (lf 11879702695) (lf 1144030862041055286) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 134702523580428) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 7453367388276404027404) (lf 3244301) (lf 3244301))) (node (node (lf 5972959255) (lf 8412670146501176623132) (lf 5972959255) (lf 5972959255)) (node (lf 16711688377) (lf 12885491776) (lf 16711688377) (lf 16711688377)) (node (lf 6913024067) (lf 134703328591940) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7969903248337021779988) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 1116987273641525292) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 16643981384) (lf 14161600707) (lf 14161600707)) (node (lf 130857723248842) (lf 828752500516749320) (lf 130857723248842) (lf 130857723248842)) (node (lf 3375481) (lf 7453223280784909303834) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 1116994971498381370) (lf 855785095410728998) (lf 79174032212100)) (node (lf 101166211170440) (lf 9150611980239078457396) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 136355548954736) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 6125012663782550487052) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 8412490002516081475612) (lf 972888582535184458) (lf 10805715081)) (node (lf 12953460911) (lf 1080987063388209206) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 134700241584150) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 5903651739295679725588) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 8855464061865049227292) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 8265096213702441074752) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604255219358924836) (lf 828739306377019400) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162443) (lf 7453205264187376533526) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454623) (lf 131952938975276) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 1080990361923141704) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574823) (lf 7305676339897124077576) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359103) (lf 7969885237237047148570) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 94562832187403) (lf 101165808025632) (lf 1597573)) (node (lf 15235113123) (lf 1144013269854765108) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 9150666036628746534988) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773452463) (lf 8191210127429340741640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 1008918476045942860) (lf 7305703380186586021930) (lf 95118293082253)) (node (lf 26941055082509) (lf 981890277923356726) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159128408208) (lf 8855473108646722584676) (lf 123159128408208) (lf 123159128408208)) (node (lf 69826438225983) (lf 7969732107153134878732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 1008892084880850972) (lf 999906876395864132) (lf 1220629)) (node (lf 12148170915) (lf 12482838586) (lf 12148170915) (lf 12148170915)) (node (lf 12913153249393756454942) (lf 909818392046288934) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 7969714097152671875092) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635340) (lf 11543167020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287689390) (lf 9150611986836148224064) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1108016365720846534) (lf 6493929528659879837704) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440993) (lf 101165136936982) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 1026919677798285323) (lf 6272640672762163413028) (lf 1409392645)) (node (lf 12148056197) (lf 1116991671688036404) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 8781623031379431981064) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 15301640203) (lf 7969903260431649685546) (lf 647215)) (node (lf 1433647) (lf 13690830902) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 134702523547656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 7969786150348663422988) (lf 3252619) (lf 3252619))) (node (node (lf 954862087049461892) (lf 10469572636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 125356808634426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556818520) (lf 134701986414640) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473717) (lf 882806691967041556) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 14227767368) (lf 106115624206496) (lf 106115624206496)) (node (lf 13282196226605860044900) (lf 8191047997842755108872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342703) (lf 6051252716781923729434) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7231862348606289805445) (lf 131950724382774) (lf 891813892295540772) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 125356405981236) (lf 12416508069) (lf 12416508069)) (node (lf 15906480331) (lf 125359358771296) (lf 15906480331) (lf 15906480331)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 7600842271574581133446) (lf 1080987065200279648) (lf 8781560002974881234992) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 15435874358) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 134699570495500) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 909804097522712588) (lf 3244303) (lf 3244303))) (node (node (lf 5972860937) (lf 9371900838335818137628) (lf 5972860937) (lf 5972860937)) (node (lf 34638576050203) (lf 1035933474257174592) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 134703731245130) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 972858890352525332) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 1035947767908483144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857051963562) (lf 7969732104954111623176) (lf 130857051963562) (lf 130857051963562)) (node (lf 3473785) (lf 6494019610548032061466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 1026926277485690944) (lf 972878685722574886) (lf 352267)) (node (lf 32438747504683) (lf 9371981916323250487348) (lf 32438747504683) (lf 32438747504683)) (node (lf 1827023) (lf 8855446081551400173658) (lf 1827023) (lf 1827023)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319057) (lf 810733698457960476) (lf 130854232637544) (lf 1319057)) (node (lf 11879686289) (lf 1080989262411497526) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275530) (lf 134700510019610) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391773) (lf 6493947549655459119124) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 9371981903129110954012) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 9150539929242110165056) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 7969624018563054534664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 6272631657866327261206) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454609) (lf 8412724198492798189612) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 1144046255204073544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110621361578709332299202606) (lf 7305703361494888349704) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473791) (lf 909811794104107034) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 828753601639006240) (lf 548869)) (node (lf 1008911880453062800) (lf 8855473077860397006892) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 43435608825923) (lf 119860458373196) (lf 43435608825923) (lf 43435608825923)) (node (lf 16175194287) (lf 882806691161735176) (lf 16175194287) (lf 16175194287))) (node (node (lf 1663115) (lf 116557561364552) (lf 7453340380972290916390) (lf 1663115)) (node (lf 10994520702000933650442) (lf 12482723894) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 9150621008329054142554) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 6272613637970259607564) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 8043591149838238384156) (lf 7453376422963449479230) (lf 1812127763)) (node (lf 16174817457) (lf 1117024657037197366) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 134700912672800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7453178241490100633620) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 98967589650476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 131954281152576) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273252903) (lf 5903624711100845686792) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 7453232285785140805654) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 1080958476085461003) (lf 7305793446681575456800) (lf 1335435)) (node (lf 10773348923200854310916) (lf 8412580087702768582708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 131955623329876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662138928) (lf 882780300735184904) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552835717) (lf 14228185172) (lf 882806693443436586) (lf 112711552835717)) (node (lf 97318390292645) (lf 1116998268757737526) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 9372063007504822370404) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 6494019602851450667020) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 972888577166475338) (lf 46732801187861)) (node (lf 1482805) (lf 1080966172667084858) (lf 1482805) (lf 1482805)) (node (lf 140202833862863) (lf 1103489672254357546) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 6272640663966070390804) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 1116987273641377836) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 7453160220494521352200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7305793441184017317910) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9371864822732938641460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 9150621005030519259220) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 16107233392) (lf 972878686393663536) (lf 1433745)) (node (lf 3154468903) (lf 14227767350) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1103500665089097736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 972878683977744396) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 1116978477548503068) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578662) (lf 9371972912422530613306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179297) (lf 134704671424600) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 101165002719252) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 954857684640268332) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1080980466318344264) (lf 5570601027) (lf 5570601027)) (node (lf 16040960171) (lf 7231844327605877866504) (lf 16040960171) (lf 16040960171)) (node (lf 3482023) (lf 7010483408616565243930) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 12482723851) (lf 7969849213937586257956) (lf 1122439)) (node (lf 12416589989) (lf 8855419039062914973748) (lf 12416589989) (lf 12416589989)) (node (lf 130305886822541) (lf 126459138850916) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 6272568601973985820684) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 104465953521726) (lf 2214731785)) (node (lf 1450033) (lf 1026940568519524406) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 134702523645972) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 6493929535256949604372) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859747) (lf 5460866824533992112136) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7453178242589612261398) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 8412670155297269645356) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 1080987063388209224) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 7305658325498614562824) (lf 16175177957) (lf 16175177957)) (node (lf 3375485) (lf 909828290133966874) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 7969786161343779700768) (lf 286739)) (node (lf 11208532131) (lf 9372062976718496792620) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8855446073854818779212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 999900281473581064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217674757) (lf 125351037042699) (lf 882796793409601574) (lf 42334217674757)) (node (lf 12550791339) (lf 1035930175722176566) (lf 12550791339) (lf 12550791339)) (node (lf 16174932173) (lf 9150612004428334268512) (lf 16174932173) (lf 16174932173)) (node (lf 1121531563521802424) (lf 7453205258689818394636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 9150395794262824747036) (lf 909831585313407038) (lf 14161191059)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 1103490771363348516) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 6272613642368306118676) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8855247897879028072492) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 8855419045659984740416) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 7453151213295266594824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 7969786155846221561878) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 98965375074356) (lf 7969885240535582031904) (lf 1597603)) (node (lf 12148056227) (lf 954862082686779444) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745221) (lf 8486484175180238897236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194289) (lf 891787499989942280) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046280383705464964) (lf 1026937272601968724) (lf 999900283755282474) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 119852807815222) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 9372063014101892137072) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271870) (lf 7453250294686092181516) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387172460461588500) (lf 9150503897146556252218) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1144037465621479630) (lf 1103500667370799146) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211569) (lf 828755799856988180) (lf 3211569) (lf 3211569))) (node (node (lf 87971467575436) (lf 8412553061706957799468) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926222913568) (lf 981896874993221704) (lf 175926222913568) (lf 175926222913568)) (node (lf 66528037642343) (lf 5903651732698609958920) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424615) (lf 7969885235038023893014) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 112159514787894) (lf 8781415881189735350308) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 8412670159695316156468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8043708269824413548682) (lf 9372062998708729348180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 16644137080) (lf 7453340386469849055280) (lf 1695883)) (node (lf 7449468967) (lf 1035944469373550646) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 1103472078054785036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 1543675913) (lf 9371864809538799108124) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 9372062984415078187066) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 134702925938750) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 882786897804951572) (lf 3162431) (lf 3162431))) (node (node (lf 12819112095) (lf 1026915279751938092) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 15301640264) (lf 14161584323) (lf 14161584323)) (node (lf 16040878251) (lf 720650714149552136) (lf 16040878251) (lf 16040878251)) (node (lf 3424627) (lf 6272631660065350516762) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 1026922978950807610) (lf 7453250308979743342630) (lf 1122313)) (node (lf 828759099600830600) (lf 9150593965840568942644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7969669056758351577100) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1144050654123114616) (lf 972886383511928902) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1144034160575987766) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007636) (lf 134700107366420) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490073) (lf 7453160227091591118868) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 8855446047466539712540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 9371864829330008408128) (lf 104466155454634) (lf 104466155454634)) (node (lf 13134604255219359170628) (lf 6051162634893771505672) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260743) (lf 7010483406417541988374) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 119858310889516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1080989262411497544) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 6494019600652427411464) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 7453340374375221149722) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 1144000076588236828) (lf 909828290536620064) (lf 1138821)) (node (lf 12013854883) (lf 12080037940) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 9150611993433217990732) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718415) (lf 7305766411889671651336) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 972868785957175334) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 918839882200645686) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915729) (lf 9150666047623862812768) (lf 16174915729) (lf 16174915729)) (node (lf 1999084) (lf 828752500785184780) (lf 1999084) (lf 1999084))) (node (node (lf 12013756563) (lf 85766739247132) (lf 891820485338775620) (lf 12013756563)) (node (lf 3557187603) (lf 9150449853951027707962) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034767) (lf 134702523793446) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 7231844334202947633172) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 94562832269356) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 8855446067257749012544) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941351) (lf 5682272789415183171592) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 12080021515) (lf 909815092638990368) (lf 1409359877)) (node (lf 12148121765) (lf 1026919677798449204) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 909801898499457032) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 14630871130) (lf 855777394668585002) (lf 385035)) (node (lf 1062946280693907596) (lf 136347495497782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 1103469878763061256) (lf 48933972369429) (lf 48933972369429)) (node (lf 3187075) (lf 828759097855049740) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 9150449837458353291292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 8855392020763685584954) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621381278) (lf 1103490772168654896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 7010555462912068419604) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1080976068271767624) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454227529) (lf 7010456377123196321800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244399) (lf 909809595080851478) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 119856096297014) (lf 7969786163542802956324) (lf 11074183301)) (node (lf 15503581351) (lf 9371900851529957670964) (lf 15503581351) (lf 15503581351)) (node (lf 182524098199564) (lf 131956025983066) (lf 182524098199564) (lf 182524098199564)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 7453376415266868084784) (lf 1433759)) (node (lf 12819243183) (lf 14630469686) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 7969876222341210996748) (lf 3293453) (lf 3293453))) (node (node (lf 5972877321) (lf 8486457122796149047324) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261812) (lf 981890277923422272) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504023779) (lf 1103500669249847366) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 8191264177221939052564) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 1144008871808401452) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 17046683720) (lf 15235342531) (lf 15235342531)) (node (lf 130857723248810) (lf 7010501413119470108680) (lf 130857723248810) (lf 130857723248810)) (node (lf 3408249) (lf 6272640667264605274138) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 1144016569262653498) (lf 882806693175001126) (lf 1138699)) (node (lf 101166882275464) (lf 9371972909123995729972) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 139654083887216) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 8486276978811053899804) (lf 999910180299456586) (lf 11879456905)) (node (lf 16174686383) (lf 1117015860944044086) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 765696606900404250) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 6051225691885624573972) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8412670166292385923136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307497435301) (lf 7010393326728413020168) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 7969714098252183502870) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 136350985551916) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 1117019159478976584) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856897103) (lf 7453250292487068925960) (lf 62129856897103) (lf 62129856897103)) (node (lf 3383707) (lf 891797395594592282) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 918828887084204043) (lf 1071957877122252832) (lf 1138823)) (node (lf 8338730055520019054755) (lf 837768491569725492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663250566) (lf 119860995244116) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372026984762097385646) (lf 855758702970912776) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112710479126669) (lf 1026932871938015243) (lf 7453277332776530870314) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 1008911876090232886) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131955221430416) (lf 9150621013826612281444) (lf 131955221430416) (lf 131955221430416)) (node (lf 1720444884563640414) (lf 738667311682322444) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004465171) (lf 1026906483658768412) (lf 1071964470836527172) (lf 29139004465171)) (node (lf 12148170899) (lf 981886979388538938) (lf 12148170899) (lf 12148170899)) (node (lf 12913288357382577569822) (lf 1103492970520854566) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 720657311219318804) (lf 3244331) (lf 3244331))) (node (node (lf 1279038238836817932) (lf 981879282806997036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689374) (lf 9371972915721065496640) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1108016365720846502) (lf 828744803935240200) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 1071957876451164182) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 1026919680415924276) (lf 7453232293481722200100) (lf 2483134469)) (node (lf 15369412773) (lf 1144013269854912564) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500821782538) (lf 8855464092651374805076) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 811059) (lf 999873891047030792) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 8191264189316566958122) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1035940071326974006) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 1103489669972656136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3318163) (lf 792710507210866700) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 981870486714122268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 139650460008506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1585320401457315872) (lf 134703329247300) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 891813891221798932) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 8855301941074556616748) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 981901273039798344) (lf 106115221553312) (lf 106115221553312)) (node (lf 13282160193960349040712) (lf 693629116385280008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375473) (lf 6125039693076896153626) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 136348770959414) (lf 909828290805055524) (lf 73735)) (node (lf 11208532105) (lf 126455917625396) (lf 11208532105) (lf 11208532105)) (node (lf 13758980237) (lf 126458870415456) (lf 13758980237) (lf 13758980237)) (node (lf 958549) (lf 666609717644263436) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 891817192172601406) (lf 1187857)) (node (lf 16040452267) (lf 16107044918) (lf 16040452267) (lf 16040452267)) (node (lf 8120901717) (lf 1103472078591655956) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 972854492306014220) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 119857237147676) (lf 5972959241) (lf 5972959241)) (node (lf 32439015923739) (lf 1080969471201968192) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892579) (lf 134704670769240) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 5903651740395191353366) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627843104918) (lf 9371864818334892130348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1080983764853276744) (lf 1613893) (lf 1613893)) (node (lf 1974509) (lf 8191093033839028895752) (lf 1974509) (lf 1974509)) (node (lf 3506553) (lf 7010528444612839030810) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 1035933476740448320) (lf 999900283486847014) (lf 614411)) (node (lf 32438613270563) (lf 9150666023434607001652) (lf 32438613270563) (lf 32438613270563)) (node (lf 1958095) (lf 8486529214475047567450) (lf 1958095) (lf 1958095)) (node (lf 139654621749478) (lf 7231817308207136849932) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1450129) (lf 7084360458003596869660) (lf 7305793463174249873470) (lf 1450129)) (node (lf 16174686381) (lf 1117018059967332406) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275482) (lf 1103489671583268896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 828747003763834900) (lf 3473693) (lf 3473693))) (node (node (lf 120409073885339) (lf 9150666010240467468316) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820014244) (lf 8190984947447971807240) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391821) (lf 6493992586751244533782) (lf 3391821) (lf 3391821))) (node (node (lf 864779649745649808) (lf 9150593961442522431532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276495052932) (lf 1144050653250650184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 7453277314084833198088) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539327) (lf 8781559990880253329434) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p32459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a958c0ff01b94abe1e48440a40f481c05f52ad858e47aa955c0ff254d4aa63b587778fca1dda953c08505a6037236cc05f017e1b643f186cb00e600148f652a5876e07fa951c06b05aa0372950c1c100f6041c94fc34324114a7601a8096a53703a423686bca53303a423985870d791b8e37180bea52f1a741c55295817e1b643f186cb00e54a3606280cb25190d6e1ad87ca8d7b10b402f86bc93871b6405f49ab9356270c1c18994a5270c1c1de51eda3da09323e6c7eb0f9a190a948c7170f2e1bac0a1518580ae4612947c35d07094a3623180aca5170ea41775207a40e09423aac7b90ea947e600980bf23f21ae2944c7970e454a1e0849282a50b036c251528380d2076c0a352818212495a3b9c7590ee549fe3ab927d8f2e1be293dc6db017d47ee1ae80bf23f605b293cd26b075d0a061ae8280a4ef01f414051c58cb6471293ac37d07551d2e3f5874aa4e71ee43905271812649be39187970dad49b604080f1055a48d2935c7d90ebd49a634287e98d261f5c3f587e8a3b3196c25484df23b11b1e363878ca38b19b43424749a38a1d223ecc7db0fb11b8637080be8f0f1fac3c352678cc20534195519986260caa38dc71b23320baa932c20d246348c48f5526383f60ef2930c31306531984194525f83aa0e9289ad1350d2549762d59150a2bb0c641c183628fef03bc8f247f58fee1fd48ae525b8cb60c4c1b187490fee1f54342525988fe037290bd217077d1db6076876ca4af01a40ec8144a4ab0ecc07a81fea4a702fc8fc871ca4a31f8c38d524f83ba0372926c0bf240e47aa925c7d30e2549263e986cca48f14ec0f7520980c202fc9048142a48b1cb417752438fee1d22920c0fd247f152c102523d81b20e9291dc6610652473c34252118e3a484417651e7809645e2369c7e50da545568f382ec8f97190c34991550f9548e636486a2a3ab196c8ea47a3a27e1e8a8f8c64323e21e8a91bd18b0ae148d602980aaa46701f4031820d244648c6141922f8e2248b63f2871ca40f481c389522b83f60efa914c063244548161f3918c91ef039414e82ec8edb020402480aa8e1f23dc485822312e51afe024804b03611ade38787170d6e1afc365877124091b7636e80be8d7b02fc36c86dd0d6e1af4365876d240b481403952278fa61db2912c7170f2e1dc2911c20d049948860ec921f80d2052a90ec1a903fd486e1e48414a43303740128146a42f073c1d2521581260bac909c6d324231f94397520f810e483623c80dca4171f4c37352098dce481e3e986dc8e6b1afc39a5205800e103a8f2c08103524792901c7b90ded480617083a4a3e747cc38751ff8fc61c3a8fec7e50de51da63f18768a3f71bcc8fcc7e50db506260418188a3ef0e9416b83bea3eb04240a246e98dd21ee438a51f38fc61b2a8f8c7f70f9547be35f8716a3db1c5c05f86bf0dc147ae106824aa3d30bac8f3c0bf0e5a1f8c36c51e580a202aa8f1c4c9027947863fe87c58c4e1b1636287c4a28b1b24350418d810606321cfc66d22890e761cf80d70739086630486ae842f085c10c8658a3bf473429e51dd84920d1a8edc6790d1b198c1aa868ca3b312ec3c686870d8f1b1c3ef51d783ce14fa8eac6c922b9474e33785b30d0547460b3819aa2bb19b435146c18d821fa48ae47cf8f9e1d228e7c7d70e731fac39c46c38fb21b0c3af83aaa3831a4c2a091c10fd11b263fa86c90fcf1f9c34951cda36a1e6a8e5c6630d19472633a86a2a38f07b41d651c58d921d6c1d651c38eb61d0e3fb87428f131e2436187ed8fda1a4a8e0c7eb0f351cee39d83ad0d861d7a8dfc7f50fee1cda8dec32b23131a4c8c4873aa37707ac8dcc3ad236f1d748dac6c10fd21a4a8d9c65b0d0d46c63ed8788a35f19e435746ef8d8e1bba3c2c7850f231fdc3c847cf8fee1f52345c6630d151e4e32187930fb61f3a8d6c7db0e7546ae18582f901b946a63238696a34f0b7414951a58c9a191c274868a894b14f43ec87db0f39126e24d80c90949468e33a837f068d468600c802d07f5084e109821106e9467e1c88370a2db0f4c8b6519d821204da60cd19d183216a42da8c1a983330742d58c18a33b305c60a85af1825466e176870f23331f8c396519781920364100441980da10628cac76f23271ee4374519186360ce28c7c0cf01aa00c28c6c65d0aea462e34987a723131f6c3f6518780da120420c5185866e04da8c1c0fd00e9460624580dca2ff043c25a517d88fa45ee0e88530a2f303d48bbc06700e9081e08481388407081c06282028d23198c34851758cc619e434751738a9245c623e84a2a2df03ec186516d810e12042275165810e0f348b2453388f601b41e5841a8a5f14cc06c852ea2d707442a4847d0a6945a6033847b0835459e03380f900e9459622d8479089d458e23d8418a2c31a4c1d587e90fd61d7289ac7ed0d861cec3f486c10fae44d28afc67109ca1a1a8aec65b0d25456e3248696a2b313f48abc6930f2245563fb87e6a2a7085414951518cb61a142b8914f8fae1e963f587a4a29b0a7c8a5c6930e521f1c3f751498c92451e2f88696a28b1a148a1c6a122831f5489fc7f70fe944f608c8186a277318426b8c26a273196c3388686a26f12b42578030a26b1a1c31d8328a2670ba4315513186320dec1b0512f842a0b6c12c512d85d20a7a341c65b0d05) (ReplayFast.packedGroup 6 0xb0c03e820d133e3d9c736835d050e1c7c38e87d30fca1c2c389872f1f2e0a64072820d00c609ac7c0803f24460bb411385a91f6d267e1a1820d00fa018c161899f1d060a64918499f8686083403e806305860d744cf4757858641bc7ed8f871d4a01f40e0835d020e0a6414287230f2e1be40b68193032a40248f38f2a8e2f3f847c581c1068642ac08380632522018c13592c720911c162a4917c8bf340fc28dc26b20f50936024806701da01d20b7c16f049a421c8678fef216a38647d082c100f60834074815302ae053c810910d1e9603bc0d491e5052a0a0c38e87e50e5e0bac1d38686871301ec38b424d82de0934839906f1bd23f6c7c3807d06ba0704083838902e605b428d85f88def1a64297451b831e01f416180ef0dee1c1428d90928e0b1c743f287510db62a2237bc07d01020a1c142820b052a48d481f438986ba01f416183888bf3054c804451b82ae101c84843e1a412050c28d86eb0eae0e2a1c4c6f70f721c841428153029e0a5480487f71e5509360b7808100c60b341c492df06863d9c7c68da71f1601ec0e080e906ba0834143871f0e3a1c8c3e987e50f2e1b3438587130db61c1439787510df2093405f858108d60f8427b8a831f6a2be47ba83a925160e1c17586210bf21a6414a82971f723e0430f8053018e035c0558535031e491a57cc1c101de074457c83a703fe34ae03d818f035205b40828eee95f3074407482cd070e0bac34c82950a6a1fdc2a38eef15db05747d94a8381d202fc2398fad0a663ea401d807308663eda373c54b09450f8603d817302e204040018105031e3bbc0288137064e0cdc7c0829704490e261668063071236ec7f08f6700fa08340a991eb1f9a1c4c0a787d31e0e1c7c3fb829505050e26166806300f62a0c040909f1f1637dc0a980e9201603bc8558157029e42f479981a900a21fdc05685f1080e0f841c486878a96080a203c1d10a8e08021f0c68725e64b820b7c3e102de13dc20386e720e641bc6f48fdb1f0e3a94161807d06ba03a40e0803505320a1438e87230fca1e5c36d87510dae024c0c7819320122a248498aed074e2bbe2a4820295db0b0c1c3869922d52a26074805f058602fc28d8387074e055c101874f8a964242373c34325d63d9a203c3e10e9e0f840b7807b0382101c839906f1bd23e1c75282c306ba017c0838299050a102e373871e880f070403d8063059a101c6ff909f1f1a3aec1ae820d020e038401a82870e3e1c743e987e50d761c4c36d801304a602fc1e0840b0b0211ac86b842180da1082203c2cd00c601ec2038a8386ba08344cfc2870e3e1f4c38991ea8d37074429c4407859a070403d84f71f1637dc0a980e92016055c85e869b01d2055c85e8153201642fc203854b059a4a8423592f10ea703f4251440781d2055c85e81532016152c2034389859a070403d84f7074e0e2485f869b83a2151c34d85308a2f482c3a94389820e0b3403181c10a2e0e243a986e78fa61b9c0a14517859a146c9504407859a4a8428d851715f10f8684390cf1fde42d470c8fa11d9e018c160807b041a03a40df8107006a0a6414192330e3e1c7439185810fa61f943cb86bb0d9a1b6c36b801300e602fc04b83e1080e4404299910682df4bbc0b7874f9fb63f947418fe100c60b3403c829924c905be977927d00f6070497681c100f60b340b7909f1f1a0d7410681070e2f05cc379d273050d05be1668063038201ec0b783a70de603a4973922f1d5e054c01a900b02ae053c85e86870d361c5c34c83890ea61d3c3e987e30d9a1c4c396807304a20bbc2d890c08e2f151c0e885368d37018c23584870916481c85d858b21851a1e1b98d2b217e143c544834f06aa286457691990e821d9c3f0869b15de1ac433586868d371a6c34346f3838201ec6fb8da706ba4a3c083927f02e505be16681c100f6267c38b8a8325ce48bc08381532016055c0e890bd0a8e080c102818f019205bc29b86f30d321f943a88388950737dc1ae837315051c5e1d4922f020e1c5c6fb900b03a2055c85e854725cb03f41024717859a018c0e0807b06ba1c5a917c2cd00c601ec7c58e6d06ba47ac14c922f0509267e97092e5153a4bc457582e9133e1794979c5db0c9a1ac2978c6030d654bbe9778fdb06863d9a977c07b03824bac976d07320de3e1c75282c306ba041c14c8173050a49ce93986f6a5d7070403d8063059a0d0c7c68da71f1639b4074835d041a00d414c82870e3a1c8c3f287970db61cbc36b80bf05da0bac049809703ca11ac31084511eea4ba607e849ea4fb3f9c87092df24fa41ea3abc7970ead4b9e166806303824a3c97391eaa4fb0b3403181c100f642ac7cb835d020e1c5e8f5817324fa1c5a973c7130fa61d4a972c51325c7193c35852e18a1e2a74577837d06e62a2296fd07b25bb0d0c7cb477d8eb21df296dc07901ca0a7401f8092a5b31f4c3f2870b0e261cbc113824d25af16a417652d58106075c96452d3839a0512968c1cd01b9494e9298286a2cf013c8b352cf95d22bac2d48ae6a59b018c12646df8dbe02fa965c0ff08f60372964c0ff124b11f406e491392260dfc49252c78412092a962c2f501b94b0e17b80dca5830b5c1d252bf81e606ca95ec07d24114aee3b486ca8f931f243b38765075d4ae68fe876aa56f063c0ff52b5852a0baa959c0bf0eee)) (q (ReplayFast.packedGroup 6 0x1e490a47f180c647b23f7c063240d1fae338925a8fcb01fc94d47e385824a6235bc0650d6d1bce16486f2850301f414047db85864a2a3e9c07f255d1f1e16692a08f7b11bc90d47bb80da4b2a3dcc07925391ebe163923280e7017c03945738cba15ca0b6c07b02d9092e031824a812f01e404b428380fa0a0a0b9c07b02e510460328410881f0194207409380f2024a206c06508191056032841488270194209417180f605c2127c063049d094e031825284a3018c128414380c2050a21ec07f087910fe03f843e812b01e404a409980f20262196c66106590cae330832a865f198419744bd8cbe12f2260c65f098112fe32f84be8977197c25d428780fa0a1a220c07f08811a1632d86848d13196c34444b98cbe12e22bac65d0ae915be32e856e8ae319742b847a78fb61eba3a3c7db0e8d1e863ed87a68eff1fac3bf47258fd61c9237ec7eb0df9004e3e980128e171f4c38547758fc6270a3b3c7e30ee91d963b387648e9b1d9c3a647418ece1d02395c7670e551c0e3b387028de31d9c378479f8f421e7a3c6c7a10f191e0e3d087828e031e8438047818f8e1e023d4c7c70f511d663ac87bc8f6b1d643da47998eb21e623cbc7970f751ece3cb87b28e1b1e5c38647958f721e52383c7b90e0d1ae63f286b88e131f9438446938fe61a4a3e8c7f10d251aee3f786928c871f4432140138d76004a35cc6b9002545ce1ae81c105920e128b1c0632559454e02a928ca27b19848cc512f839e4952887c085234d441e0369162a19f03f48b9444f810e113a059c081016502be04080ae8af719942bd433d8cd20cf219fc669067d09660358258852702141494af9810a454a266c667099902b604080ac8157020405540b1810202c20a3c069028d15e633285788aff19942bf457d8cca15f2268c66709a1132e33384ca899f199c267433b8cd20cea1a0c66906810ce633483388d1f198c3474a83810644f20c3c083030d061604181848317020c0c5441d80da107220fc06d083d1ca633d868a8e4719a48c8471d87a6461a38dc04f22f11c5e035912e8df30124142c1a9230505be172925880eb05bc03a9087219e3fbc85a82c100f608340a5902101d60a14767829903260a0c39187970dae024c01a803f15063862142c14b20422be470c81590db63d2a0a4c71b050502fe2f6869680eb05bc03a80bf02923f94839909f1d7601ec0e082cd06ba083414387230f2e1be438b90bb0e510526161814b02923f6c7418fe11f9a01e414c820d221d052614281490e3a37da0a4c2c300d208348838148850b01ec161906f1bd24024752835d01d2064c01a8299050942fe0e6872f80d247d205fc16f017e3f94839909f00f607041ae82cd041a0a1c39187970df20514394d00d0e521b6c79c472980f604140c8816c828b01a40e68145003204048f540bf80ea05bc05f8df702961c7680581590db63cca389c56500611b6e08486cd80d2052220dc2a30e7a10263e38728817f01d40b791e500d2491c05f8dbb1f9a056491a8f06817f01a405f92350e5d02fe161807d041a0d74143871d0fca1b6c38f87d30e261b3435d81c100c6041437981911b9603a401b80bf2446004c039846b0b020f04204841b20591cbe161807d041a0d74143871d0fca1d4439786db0e3e1f4c38981c100c601a46c78f1b01d20ea405f922325160e1c23585810c4217dc34c8f5b0c3e031c06b90bf0289491e0348de920120564795923582120522918c4650d2d48be34b85ed069e091a8f5c0ef01021bcc0c780ad015617c434b86470bb547960a5816ea30703bc04080ad228e02aa85fc10100320d7403e82c301020a1c379871d031e1f94055872f256901d60b780751fca41cc84f807b03820d74166820d050e1c8c3cb86f915f23aec38b90bb201a038c0c990bf0536415413590c4a17701a4969471780f60404084816d032a3ce203ac16f05861c5c85d8fe100f6052c80580eb07522be47578193230601d4855518380660134824829d242901d60349183021205140628074a3073abc799803d20163f840c980eb00f6485414e826b209145f6031871f25b21c7285dc2c300fa08340a58af921763a0c7e68299221f0a0c38e87e50e5e424a85dc20d058642ec762901701ca0a640c990bea20f040408486f3220344040c981911cb1440674781951e3542ee10690bb05320a5c861c26b1d3542ee161807d06ba0a1c38e87e50e5e1c7c3e9870b21263a3c07290bf032a42ec0258f1aa17f01f41ae82870e461e5c36b86f30006024a849c2c3212542ee0c78e8f032a3c6c0848137064e0cdc801803f0449424e07583a905d52be602480ed00d201d2544c2830e3a1c8c3f287970e5e1b5c1758093074e4ada4cfc299052e3a6a0a5c069039a052a379c07d03820d74379816c8e2f41bc7ed871720120ea4075835d058641ec03e826b207e082c14b871b050d1c5e03481cd028a006438b4285a4e20a1238bc069230505be0b78717210e433c7f790b5058201ec106899f204203ac1268ecf0532064c14187230f2e1b5c049803f1505267e3ab8ecf133e2a0e832826b21c1267e160807b041a0a64141871d0fca1cbc38f87d30e16039401f923305da089c2d4910e8eaf01248bc47178e2e3f94839909f1f1a102e03d81c106ba041c03182cd041a0d0c20582868e2f0b0c12687570e2e) (ReplayFast.packedGroup 6 0x492c39a822725ae4b3204cd2a10066000c04c8d11225d02669508033041a03ac160814d02aa430c6bd8d8f1c660a640c98d1d00820a0c6ed8e2325120cdc26486d7027a0264016845107f5430e00180331a23430c0c9804101d60a6410682c105064a2436b80991a3a11543c086bb04d63442950c20d05823f6c6bd92a1244239b2950c2c1041a3f6c0a68e590096041c861d0c3041a06dc07582c10df20e9c0f28cc322ee0d6406380c5073544be6bd8da7007a4a046c74fdb81d6064c67dc2990e9d267e28d82c1050a01d467d8fe11d063f34106829901ca073c7ed8dbb01fa267a7edc26b225e3f540c78d1c99f7146c142807500863abc80581cf19f637dc7ed929b8766073c0ab924121793f6e90f8f8a99f70394160826b225e41240c78209053a00fc04986d50dae1c2c9258735044e4b3417685a92181146e7ed851b20dd0a1603a824d19f637fc1428d2d20194a66194873921bb1d741d54d2d82b2054c79c92811f190a1669c8ed5050a3e340a78f3899f7093403a8cfb1a5a37dc86e8f3325023e2c1428153201549f62888538a1bb43740ac900aa1bb3b540a78f8a9dab073c90f4cfb849a01d467d80131b760564783928102a63d9a009ccfb01d63b5403a801321ba4a040a98fb7250201440799299052a49f40575299841a0afc14187af24221c7c2c085870b6249247d680730a6600ec7d45291a4861f9a939c3cb0831499619b84c9027a00ac12392518aee1a5a91ac02f07f9466e3318696a1bb05640a992211ddd33ee1268075008633ec6dd8fcd039e0a14783921f029e3d9a86bc2c10b0a188c8cd92cc9dab146c7ed4e398b0a161c86e92af21ad3406172861e8bef00ac12342b1825208bc018401381e601d428d80431daa48d4662805101d606dc1068063057e01f400986e125123402009d2811b4e041c02880131bb63314158401388d6083403182bf00fa0a5c3d782832422160438f86210bee38e4172861f0d5638d42398e290a66388c21080470782004a680cd01050548d602891769dbb1514298841907aa144276ac0f31da915562aa839a9dab4b2c6c7814d2442369a1e3d189065105262ed85590ace091a021c51b041a01f403a8379078e03a402192c701fa05226a1c20d24a233661438a8986b20e6a0a4c043078e146c03a8149039e08344cf8ec5039e0ecc94082051cda055c2a58eda8293146c10683c700ea073c4cf804302923b124cfc0e9057e01f414c8035151105260e783b3036207fa021c0f3008601d428d83c719b23c6c0a480d900a2340c074899f2542083414a80a92422188424f4149a5023dd40288d03010203a44cf818f0292340614a92a08293041c0df820d00c60afc03e87af050605249088721245a0e9c901927b02da4a641ac80d30735267e0288d0301d2083415f80ab133e0a54801828300724a4266cc14f24423dd2661c16d24e60a1a4cfd20724c9010e1e380e90a36083403e8075039e03bc4cf929b01de073c074820d06f23d04082814f02ba3e5c6a18d4521ea010c82f923f039e014c077807d074e052434b8295015e17b49458146933f03bc0e783b3040a07fc0d487cda43e1f340a7815d0a963eca3e6ceef02ae152c7aa47578d2e17e6334866306ad0f1e28d820d00fa01d41bc83c70bf23404747829901ca48d22fcc5f901ca35ec8b38ed51d8a083415f826b133e3a6c14180470e3e1c2c113856d1db917e6106807d06f217e46bd8cc3256d17e61bc80f50eae17e4026c04d22ed1d5e07a820d057e0de4135912f133e063c14192890dae45dc019804b0126396466c8e9b020a010a1e3c3c7049a372a1e3c0750eae33141428d8f1c1603bc0e783b3040a152c7198151078d155617286ac878f487c6d342b18d2e48c415880ae8087083403182bf00fa0a5c37c80430f5e0a0c8be871f0e16492c0098227044a092c2aa83110cee0eb43ae87a50f9a0f1c2b752d3a25e479c0d852cb809245da963cd011d1e4ade14c9234a56b15448a852af85ca4ab624480dc8bf308342fc807d0df2052414c8e9aa5434a34057529d8bca0ad294dc7f703520a540a483a703fd484615f921105054a6623585f701ba0b9481c5291a2fa40da947c6ab0a6d4a362f18696a51700ac089833b048d49fe8d48578a4fb33cc91845f9875a350c8db451b8a36402403a85f91bd20564795928102a63e1a938c0f308c602ba937c3cb07fd4996028925b81e602aa92ad1b50e8917e628d900901d60afc1268ea50532064c68e85f8a48f0a6415f807d0fe600140a452158bca0ada68ec03f04161d3e049926f05051be603e82970416052228dc0750df23a940e783791a3a40fc3a78f2b0a3648546f4474fa0f60de47528d1d207e073c1d9928104d63e1c6f480fd040a055c3a74d1d81ca0a640f08d1d00fa082c91ad1b9029148ce3b283aca44b0f441e78658a447119c057521b8bc602ba37cc6f91bd201d468f921b050a3caa90dc1cf242b053c90f8f86a11b1d0c39b46f99a3e1be4795908d20f5481e1588696a12b1c2c38f508d857e09ac81f9095052e082c02182830e3e1c2c113856d22ce42328fac195230547b6072803f053a1fca8f2c0fd0939469e22a91998f061f428c8c24b230f1c548c98142850b01441424751850e48b43a85183820a1bca4e1c251244a103a1f0c1c907c1052615f81488fe7))) (q (q (ReplayFast.packedGroup 6 0x42fc7cb428381f60b1c79580d7036a07340e882831f42055c886854b0406063c0d48de885070b1c106806306ba494c143871f2496102c7da8fb708ee11cc7dc8fad245218bc2c0830d0a660a541338fa91f0200ec1414f2b81f60b1c10681ff040a063c0d4854b1e563d6e083815720c91d46163820d076a1d427abc0fb076a073c0ff818f05ae4992795d0bf1c6739b44cf82671f011d461db875121c134ae3fb81a900a20abc1568f391a3f199c34b47cd81f61f3475281cd1a3e0b5c1da81ff040a0e8c79581b09a3f1f3475281cd1c6603ec163820d00c643841ae81c124a60a1c235872124060e147ad8d2b25490e16106838525491f3607d83b71a3e073c3e6820495db3d5c0a78aec9eaf3bbc0ab8f549a3f0edc07d82c7041a018c7ab81ff20d6063c04082671a3d3d5e10681b5039a07447ab8105029e05747d08fb30de6152c0c782029eaf0b1c106806300fa3d2c7778f8d1ead0f8608383e0a0d73d6c07d81ff040a1eec0c7854b0a9241ac7a8cf4b1eae3d440e0847324a53d6e07d80d705b207fc102818f0a9615247ad906b820a0574832c6f322193d6e7a58f5b1eae070423b92529e573a9416b808125e611ac29392a105ae3362752ce331f2d0e1610682c706ba0a1c390875503820e9c1c292dd1e8207340a38105003247aa719c14f1e8137a61338de89a5702040ff80dd00d234aa662c107029e1bcc7a54cc380ea0b1c10680131c663a946dd8dcb036e382c6dd82c719863cac07f8cc5260d3cae9708d7a9987014402b8d7b1e56376a0dbcdcb036e363c97d814d19864bf2752c075002644bc07b90d91d4934b681b902d206a161c0e18d2c9d4b09a4163826d1d4a03dc9654f879db6267c8354f2b8326267a752d1011d4938ce03a82c7041a004c07d8e3323ce36ec79590651f0d41ce16b830ca0cb0b1c106806300fa06d40e781cd03a238646d38e351f1b0d74792c10706860f861f083889c6703ec163820d1f1a36ec6c78f25031e4bf41da81cf040a152c2a48e331c6a05440e18cc29e4b382c07d83b71e4a080c6d3854b201b05447194f8da25e03ec7c692cb03613e3607d826d1f1a07fc0e79009a5964c027c6c3b521d64c027c3c1ff031e06a46bd899f1bb6099c7054f2b876a38643a8c35d0ea241ca752cec5133e417a74dc26d1b75347e68f8de99d9e267c8324d1f8de63a6c082899f1cb101d603a8de91a3e40240ac81531e561b6c7c343d787ae0f5432c4d1f80ea37a468f8013201a038475290911f1a3caa848c0fb029e057483d8f8721224c3e1db930d839a48fa806d00d20f5421e2308696a01b004c03a8de9261a3cac07d83b7261e3a94989818f201a421c0e7928126220812806c2c9133e4032989c3b701f6080c79293118a963e1c0ab9090a61f347c7c6530d829e052c7c351fb80fa0b248fd525380fa0b241ae92529f1b3e343fb51f3a3e64b32985d0bf1cd94c2614a85810f5d454e0288d03260d1d5e1db8756a0530204219842d205240b48a987baa303063c8c04145841a0512983d21b0d2d0a0e2b68282a4370abc90d53059d8a038c80b530384da331434b5301a1c2083495252ff84da4bf670c91831b1d4bee6c781911b954be630686aca5ef09b485552f5839e0e6a979c06903b20372977c54904094bae0a58f66a54b4bac7624f25839a4a9274dce9b23ea3c92976c5e30bb54bae8fa8f40a5cf185c3564fff88ee18bc7ff4cc39b4e382c94092d91b1e0d640828cc2a5c3064c4cf82671bb54b660ec82d725af0ec41cd52d38bbe4b4630185d8a58f06dc0df8f74a56f0ed416b81cf073642ec957c11306e93366163820d00fa018c370928919b14a860e190f6a4cb06fc08391819512330a8bed12f1b7545ce1db8fe6a25f09b47f350eb85f61db286dc06925a143660259176a1ab07040db9020a18b035c0ff50c38c5e0c3284ac6310d2d41ce1d383b722e642fc96f505583ba0e6a81fc5e90d2d4036133903e9ffb073c0ff407580ea41ea7f2c38f01b93f6e16b81dd25911d3e0ee874e8507082c1419095044d3e3615786969e7304e40a0810d06713aee30f8e398abe176a69cc60501b901d6136801380ea004c8624d2d88e61fc20b7c1d900d205ba68ec1471a2300b420c401380ea004c85540998916026267dc48708411d3e17291808a37121c20f42858ab2176a021c55f0b4501062ef85da802701d47f3851b041a0b04009829900ea010c0c98fdb0e9e0104705916721d5004e03a8fe700ea004c76240d38796121c20c40998d56340203ac075050a0264839909f01a6403467d8d2d1bfd33ee75d9073058e3f94806819301c6267c1359054933f0a6c68e40d3a13e08341638ebb1a72073c1d992d31bfe038401a899f1e724a047c6815721b21a1c0c7874f052a0a6c82a805724ca435486d82c7086601cc36591ff1a8648a406680d3018e38e24cfc1cf029e487c7c6474f806a03843a74099850a01d428d82c1133e02647f08e83041a33ec78392811ece34440a98dba9a2303ac7f0820d05823a0c14c828304d63f5401f917d1ff933ee0758197007a33ea04cc0991a2205640a98f3325023e2a860c31306c13446160820d1a2200d47ed4d1182b2396494081531cd91cd623d9272813303ac04c8eaf1bee064c1358735007e412239ac2c104d643048248209053a024c36a86d70e16) (ReplayFast.packedGroup 6 0x17527a5c1fb07753cce223850a9e5705fc2864f258aba00c2783c78d0fbe46ca76ec66d23653b6e18383be9dab1e6c3ce87871d9f1f6425d863923653b1631b856e9d4b0cac31d91b29d37466422b4e8f8956142a741c64f0a151ee6307860d0f7139b630780dc9c6749ac1d64de983f207cc06e4dcb82660cfa150c2e90541363e11f83389a870de41d64d2d8c8e175237dd2430df5347614585d69a071c0c3494cf38cc21f9c189924306c933663f48682998b19ac661c7e923652bb617d83b8933f1aa41b847f78fb246ca3e6c47d0f73126406e4757895214023aac2dd06d6497a37fc7810dfd1d460318771244e47bc36e800b25991cbe03f84710ee91c8602a80ac8e3f1c840df871e8e431c847b281c71fe11c860e281c103923da238fc1c303823e9237bc3c9085a1bce20783e1a57601ca1c4c1d101fa24921c2c0610f7a46540a14285807603a421980728507157c2ea41b7809202b20c4c5f108d105be08581cb034606120a2c5e1050902ae0c281890232142a038c29704164842009c01300e241bc97b8df70156402c0ac81531e661b6c7c540e381b6127a055d0ab0156038c85f8f8a81c74bdc6fb8fe1037e041c0a280e3253642d2071c2cd01c5051610482672091038e1a1919081574bdc6fb8f33029e05747c590bd01f64c3a03ac055244501c600980750506037c07180e700e203840a28e8f202e0b1c10691531f9a0f8478d80ab2042495c95792d8815704141ae86f3050e063c090871f24da1c2c8018225052a02ac00c86cc828b05147f3814502de34ac762416f828a3a9476281cd02de43840db8385247d05be04081cd00d20b5c1da816f25e63f6c102849107460c3435682af070f191434b41b79e82057487a4145876e051474181b71e0e053c0ae8f67261a3fe20a2c3b7041a05140db930b020e055c76d854b040a080c0e7818f0de63b3a0dbc7f7055e1d5a0a2c20d036e0734102854b028a39640ae8eda828b0b1c76a81451e96057488641b795da152c1028203039e063c6628eef23063e82071c01322fa0e1c1418075002606dc0718e0b0506037c86c40e381be09b46e580e31af6014490d9302836f0b1c10681b704da037c8bb804926090e1e1c4838723ce382a1c4c3871fce0e1c14180df00ea004c1c486f7256e402470543898a960e241da81cf04090e26705917900924c021c3c0131d360e1c85f8013050601d41c381cd24420e221c3c283016a037c03a82c7041a004c1db838723ce369c083872105ae073c8c081fe8e43041c3a84387876e1cbc390854b040a080c0e783868e4309b480687208ea30b1c1068e1906ba0d0c143871f2416050a397c26d1b4d1c861368d8e8713037c10683888def43d47a081511f2d0e261db81ff070f063c97f428399860a0c1c38fcd02b23c1c0a986db1ecd0e1e1418cc300ea004c3a8838707124a04163820d00fa4b1c37b80d90e5e054c6798f971f6a0ec47db87550fe21614390475599e611dc390c7211f711cbe37b80d9258e0b1c106807d1a0640d480b83b1206e1c8481c84770b0a1fc2390c2d701fe18bc1869147093d1bde96382d701fe0b1c37b81531f2e3ed41d88d4319b21b44235847708e63ee47d6862f0f760c3424f8081052a11443dc8e6c8def4b1c16b80ff058e083403e9035202e0ec466c8d2d08d611dc3dd9039005218bc210930906190e26943847d03ba0b5c963838902be054c7d98f970762336437b86ab1f7211d476e8fac871307747ba899f02ae40cc2a2847d03ba14dc355903908ea3b748164387802601d466182830ea20e1c1c486db03bd0e2639790d501fe0b1c10680630f9a0d74929828708d64a2436b838902a63ed423b84731f723eb416c862f0f76020424f8e6d08a200d40c9809487130d74163820d00c601f47ba8f2520690e1e14190d5002601d46618751070e076c3e687210711010e021861e8e43054c0ed820d058e0d74143871f249611f47db92290b02161c20f8fac8e27159c38943878e5e11f486a82c7041a1f341ae82870e42480c3aa838902be054c7d985450dee1a641c381e502e213dc29846f78a8a0e2e23e853687130834163835d050e1c843aa8f75020e055c1a1838920660e2c27b85450ded267e16b9017076233622c7c58f0b2a19623e6d02102a63e823a8c3e124420f84163820d00c61d441ae82870e3e49243e680d703b6267c0828159006e47d437990371d1e063c8148072933f0834163875106ba0a1c38f924b21aa018c929846b1ea248a42c0841e8f9b43543a8925308d60d7407f83e100d2267c0ac815d23ea40cc74787cd010240d406e847705b240e24cfd0d50ea2494c235835d07c23c6c0af8f550f9a34747a847cd8a8a4a0c298810109ee0e223a8cf4b02b240821f0c3e11eea056477743e1829e054c78d4283998601d4163801305060f8478391730ea203ec06c81cf039a07447f78f671ff6055c3e68ff91ffe1b9a3a8c7511fcd1f36163806300fa07141a1924c8ea303ec0ff818f0352099c741899f1fa90f860a792ea8507004c07d8cc300ea0b1c10687cd0ea20a0c0e782050a960f847ab8de887c303ec0e781ff0352063c9408e3302ae099c7c34283802601d466187cd0ea20a0c79581b5039a074487082c7041a018c03e835d25be43dc1f08f969e5703ec10681ff040a063c2a58f5b1bd3)) (q (ReplayFast.packedGroup 6 0xde495b9257104214ec06780cd0196021c0408085004e020c46885310d62193433e85db04b2178c73a809111313bde2ed85dd0bbe187a75ac65b09ae438442a48e59d5e021c04288e50abe17742f9861111da0e0c3504eaf8702033406583070bbe0ee491183a49d5b18043194e89a36648443eb438187023a244104eab87fe11a2753c32b1d431d043f091b29d130bec7444e958c4e17cc357486390c63c041ae8ef89d13020404292149cfb1ea439e4e798d0a16d445f4e71810202141818efa9cc70c44090832a99c70c44195484f8102020c0d84381870221a2417c08101064b721c0c355119e495c040808501060d3c4278fc7076e0ecc671872f070239c2397c65b105e4aec93b4381869e3f1c1db83b319c60334043808100ee02140138e630e5e0e0473c829d1cce0d0c7504e799f120d0c836438184b209941c0472f8102021484d829d1d550e062c081c107020e0c3978eaf1cce3a9c7598d7100c21f940748ead0b323ad43118e788e5f160414e803f1f1237bc851909f00c2038437b909d0b3242943978e790d9616ec0394e7988e217f473bc7970dc1398e1a78fc7076e0ecc67183a7019a021c0408085004e398c822903d1efa3a54824904103820e0412c826500c2039482685811ba21f948238599209e188c39792449ce7196c3494e63810e021414a8017004e39da671c295010e020400b8085004e338c1ae8eb91cee3a62671c295010e005c04280271ce5213e1a7829524ae021c00b8085004e398c1db83b3101a213c6718e739cf239cc73bc145048d338e0128017026e02040b3835d1072394c14c8f36909f0ecc1db8025002e04dc14a8081010a009c73b882f0242338c7268f2d01220a74427922f1e4139de0128017026e020404280831ce2059c97088391c9a0a7473b4839906a4adc09088389cef4aa47988f21068609747934e719cee3d847ee8fdf06860a747eb825d1f9d398e4068025002e0d3c09b92570102020c4318e891cfa3bdc731814d1ce13a261a78025002e04dc43180cd019602041ae81671d120e941d88fbd1e1620e27dece8720a53c2e0b38025002e04dc14a80870102021401381450242091c46982231e16064c7244efd887210ec8fc4ef785320a6c0cb8fc304ce3ef273ec0810106391414c829b1dfa099c77b4e759cc639d41a18e7c9df302040418ef91e014b8604080851d4e06547964eb985360a5c75c52dfa3124982829c0cf0196021c04280830a22143c32985370bba1aac1de4e798102020c14d82971cf13a6674c829920a53a1e04380830a46143a431c08510c63a1c0c981951e1d3a1e4318081010a39340c88e86a5bb07ec0d752d98cb6135c767c7d10fda1e3476752d18fd2457a81ed0451efa0d0c81e52cb89b24b1e25484baa5770204041811d03614ade04380831f7d4aa695492af07663baa41ad2b70246048441a52b79006049440552af9dc2390c0c98ee2a5533b941ae8ee0a54b12ec950c32b1fa31d043c74fc78102020c0d74e73810202140418e731f9e0a647e84fbf8956144277ccef906863b847af81971cc53be604080831f7e3be40cb8e7499ef1aec362862486cb0214041836519ee4a427e0c081010a3f1a77dc5eb056d1f163e286ba910b1aec3d4856e90c7020404280831cee3f040cb8efa909b2214431837d109922161bd838311094a6e46c838310ad4a1e01a86f788da1bda314c6bb0d8a18a2911c087010a4b427e3c2fb056d3c0604080831e023a269118f15032a3a22780cf011f8d455e8ab84fea47f1d0491f4fc58102020c7e28e7b032e3bfa941c6690d2d49de18991bca4cb214426b8858a4bf14541c191d4a4af00940658146a4a712a47db524d8f1212e266cc65b19b148fe3f086849e033c040cb8e7ca44706440c98e5290d71464435521b80aa02ba908c6612369086e10d821d0cb147d623683c9082a4aa422051eb88e20f242c58414a3330b340e486dca32b19cc3505191839e03728c1c0fb03a203728c0c4c90a9613b28bec489083d0a9e16982a722e7084414951539d9600f47a3512f8b7216d45fa510d8b5e43de2d985ab17dd1fd63fa87d4a1eb419406e808306e943ae32d90e18fd244e286ac2e922c142f636287dca16b38cc89c50ab9cb6055c72150918bba178c227434d87c2104a1a2c3450c760d3221ec4f9087941be02b813ca0d7166412c416d837e041c0b65065810a0b7406e5039a2da40de2f185d68207040c0838e44a06b045c0c6503380b600c2816c20b053649da814c4750b06103a176d21305d904460e98111028d3f362408fcca04307541b582dd07351bfe1b5910e833f024422c86ff033d0abe157901781e202ba806d1ad0ebd1a8e1c1913922821a8a805c0a9036540267ed83bea00715442b84fff85f60efa7fdc35306753fe61aa86909fe308dc19c41418216061209dc141003204ea7f7c2dd07453f9e25584ca9fc3177c34b4fd581e612827e6c3d308413ee632f8fb78f1212ea7dac78909810cb6196863f0ae5100e33086ba87f30fe400e84029f671aec362862a9f5b03cc0574fa98d1619342bd4fa586223e863a083289f2f12ac2664f8d8d821f5c76e4f8b86360dd27c3c7870f4a15bc31e84b89f0312ac2674f6980f201f41504f67860e18ca7b2c23f06813d6e188837f06913d5e14583749eab16d43424f518ab2) (q (ReplayFast.packedGroup 6 0x19a4333813c9d433a8489e5299804600541ff85ed07f54a5e33280bea4cb38442128e06a4bf10cc89152458c760caa917c5570af5488e6ac86968b4b1ce419745a18b4a19342d05219885643c28fccf9302a6404a8f9c433084e43c27e5c00d08293a3684a82769d033a047e581951d193a060cb81911d01461e03680691ee6053c78c50e58cda1a7a866c4470ba9432601180150bd2179c1fe503d8cfa40f2859c66d198542be3f48688a14b1f5c6d7c739065135b66b68d871ace064c6c24d6da14a35b40ca8daea14b065c0c88d6a8de7088c2ba400580220014379509f8aa215ba84ec303077d401618892989f07144c8014ddd9f0637740a99004a13738340aa8d9ea0db05346cf4f139e26054c0ac8ee89e273c4c0a78f6ca0bf461c12950538cc6413e8248696a037054c80d504981aa030c25185e90939117622e8696a08f0eac822c7650ffd41068d6879ca07b01b403586090b493fae1c883bc9fc73f4489e4fdf8aae168a2e9c5d10ba6167235bc6b725993f761048fd7859e4b327e9c48908413f3e2af85dc9f8b036406482049f87184c7dec55f0b393e86282818c9ec713e40b94f6183920b4494b4f55837e041c0a14f3780c2071c3704f3187b61962793c2c704a5069e0d381409e0307140a14e779cee17ea77ec1af0366042c0c64ef98ce22b7a766c16506c53b267648121024a2552764c9090246293a754c069243139ee3eb87a50add39e633c868a9c731824472c67d0d59236633786828f1f16d48e244bd895a0ff2196c3e9065a12f431e86410ae639f4195432d8f161e3c3d48741065922e631c863b254922de1f385b90add22d60e79064916719b434148ab87d23e1a452c1af035a0144057489b888e11a222cc0910d761e0422c4869863e04b419f48638be202a415b485986fe0eb240ac087010a38e2400c3b905ce189a3e1c66125bd15063d087c28a273e843d64365811a020404282fb046e0aca13fc237068105ae8f98072811f14542a0408d90d22154046808f105e20341c0882f02d6059c13f827d0d1d09fe012801709d204e42a58fc482d70e0444d882f04fa1a3c274816a84fb033c0668087010a193433d86791ded05ae0128017027222dc92b80cd0196021c0418e870a1e0e942a38862811f0234417885506ca0e044148815011e178c68f8eaa811f021c0408085010622940488145011e22ac46b408f91be229406680cb010200a400b92b71d0e22cc20083a511de0fac1c18ecc811b0d94289838110b222a445292b711ae20a44008087010201dc00b8085004e020c0a288df116a20540d881331092091c1118fd31d2e417c821816902d6023c046827d04fe3bf245ac8a50102020c04888ab82ce39ea454c5e31a3d21661b2851310aa0c64459865f10b222a404380850bc6176c2a7855f0f9619dc47342198cfa0862454c0870106129c254851111ad21661b285131052215406780c10942229445980cd0196021c0408029002e02140a28f2d0bbe237c20083a511de17641f583830c5e42cc7668299219920e614e8ea88a270e04289883910b222e445484d90cbe02040418ef90e5d216606780cb0102021404192b7035e20842988ec91fd642bc1ae829921ca0ed48644839901a144c1c08839019e032c04188b70a622162289c3810a260e0445591ca915b154432e87ca915719e4451c8b71172146446848a1810e020c287489d8cf2472a44dc0cd004e096444ac67b239521660b38fea90730e04289d1cb019e032c04380830c9e19e429b85128e5f473429f436590aa208439792570702216444a83190cb60204041883902ce1a4c1b28e7b1ec61d3414c829b06c63f8c7e9834304b63f6241cc839256e22da44ac6710cb6021c04291b50fae1a1444a81451021225632d87e7227e19c42da85ab11c920ee2da926890732084397838110b2203432d8087010a20e40a288db0d261d04780883b0cd22254946889c912b22b40438085028a236c0408029002e11440488e7890732084397838110b220340438081010620e47558895012239ec0b388ab1d0e143c92f88b490732084397838110b22034338865b010e02140a28eab1136177c8da87d71072228c7aa88a09073196c3498703002e021c1c080cd019602040128083012239ec0b388d91d0e14441d28657077607840d08139067620e246cc0910cb61f443c18087010a051446983eb08b1226e18c86710cb6021c0408085010617642ed85f30ca6153c288889b1e4e024473d86030fce059c94d88d9227e1a82755c087010a05140408029002e178c7554f2d8bbe488a793c3190ce2196c0668087010202140138083028a176c2a7855f04b2004c44d80910fda1f2c73d87a109f622ac46a88d30b6a3c2e1f5856e913722543e584a9113539e620083eb1d81216641788591cf23c2a321c6431e431e3425c4f0b905e22b426f90eb10b13ad62f386969cf319c4417808701020214041866703620474099883b227a1d043f081451cf23f8446e472f9d6a215c3974f018446498242bc65b25a1214632d8cc28e5f14ec32d88050e5e499442887d10f1a1e7c040808310ae3be60f081ae90af14fc28a80870102020c0d8850f023a4b2c42b472f8102020c0d881330e5d3ad642a8eb51152196c349874d06324adc77c8f0106c53be695b8ef91e03059c45b4ef98706) (ReplayFast.packedGroup 6 0x429618890a4a27b44f4195831115194dfe8bb82728b4b16948d9537d810e44dc26584cd079a04ac018537b8b6a16e451d537983ce24ca9bbc0d907454dd627984cca6e7042c09b4a758cb6197453a416f82de153285ac37b21691d8e3b183aea6e300ac0c65279a4f246ca9b7c2ff05754db633a837f0d414dae016801d02794da631b8682a6cf03f40d753658cc249da99fd33f0ff54d561879354a6c70de48a25361a37e1a829afc73b19c54ca61c89328a6bb1f5c342535b8b6a42ba9acc7d70d1149168da87ed0fae46b49228684a6af1544463535582ca0dc29a9c5572691068668181a0a6a31e3425f534f8aa216a444247898f1212fa996c2fb26591a7e33985f50d3d4d3612c8274a69713b434853498cf616722d2c5a50fad1e168bf86588eaf12a43ab878509714d1e7c387d6a4d70ebc9358684a68b0c0415d534385f60aea9a0c12725b14cfe3ec91c4a67b46b4195533b8cb6197c52a51958bea465299cc1cb01b94cde8da87d723894cd62f9863291671f5c4595333a3120cba998c4d509ae2fc2997c7d70d054cb611d82baa657199434b53298ba21aca993c6790d614c960f58ba6a647135426b8bd4a643190419553058cda19c450e528b83d638927c1c5a91f051a8e33a86a2a3f7196c68142b1847a0ac20e0c1c123f53ae6084928a8fe703943f948bb8b5622ea05fc0eb017d3a6675c8e98a333018c8cc4385838e0e12923c0e5248d1e9e2f287a6812f00fc04b529b80c64a6a88ad30522293d8e0e18f62a63f071c0a1512f8b5644ba140c2c905011f6e07587da8fa711b43e947bd80ca1ef21cfc65b073d39ee0eb8e7a914f075c453531d8b52400a835c2e320d54c6e1bf91c89ecb0d3c7b2515f8cb6457a8a5c31b06dd3d462f08f509f43075c7d04af985b62be2151d14b05454c6635686b30c9e0dac28653178b16001298ac17f0a1d4c4e0bf850d0cae0dd27b4c48b05be0372201c40308123da274dc65106dd1cae3958836903f05fc864472b903e1caa44fd1cb0b3e1674243927304ba15f240fc66100fe01e474d472b8bc21cac2f1889e8e571cac2f2881e8e5701f403c822305461cac3308692903f178c40f530d8cf61a3297ec3910d5d4bee32a85a2a5ef15642f0857aa12342442eb52f386360dc2208c3c308214b2e07980b08d6f0a5c8494005800a1ada793c20d1e4d4a661f58458a44716dc2d885bb193d48762ab859c9837311c1f58c1aa39b16a42db85b517ed44365f8910d17d93e8608c8fa0836f03b40db50c989561432824c1d702813f5e2b180309f5f0dd41d24fab839a03bc90e4e7b8906141c29a4da38bc6159422285d49197083c12c47a785160ad22c6c5f50d421fec3a387a7068e18fc2c648bb8cde154445d48c786221f2a45dce7b0d0903562c58fd6817f065c9864015802a3ebc05f842d084e01a497e8faa817f01a403380151f5e32d434b92f71b45008e36a870b044d005600a814f004602fc00a8faf029a488c27980670cc6412406a84251b8d030e25484b8804702fc00a91cd029e22ec061802301aa4b2c86488ca9177008c94c86968187008c27480c3117603542db92f3118d035603390491b9d030e06a80c307e2127244bc8970fbd47360a68014a2831a7c8a091b2a30f1c44966504f8bc20ff2712d1cd0a85229e28381868d8f12a436340bf802a053c05f48978f3e150a05fc01502a202fa3b1c79f0ec502fe0338cc7002a04748278e2509a2229c1f283e9112e02fc45d504f80ce331c97d4faf9f5e413c0119049230d4c3614e8092a09f461c827806d261a412488a531185d20eba824d0490d2d4c3603680231ab24b462198d50a30f0054968811d230e413a968d04f02b20052827c06d00ce00540348da5209e05346e4529b80fa083435c504f80da019c660904f00ce01b494d854b1c554a6e033806d00d205446d252658c9e1332911c0672446152c6e3522380ce10942a58dce9f4f499470440159f4e005434b85df01aa030c911401580ce008400a86690cce04f465952238bc6127a6d1c06900ce368c2128dac9f4f4b447d38433253601b491152d19f4e10cc94d92d100da01a47d8904902a640c204bc29d012d41262a590489f4f4bf494d8fa7209201b46a886969f4f01b497e929b25a201a47d3854b02a6409a94dd2d12536152c216842725fa4c340a9902aa53710b421392fd25363d3a987c1531f554a6e94d904ea61b01a47d5530b9b0610b477953098412092a97fc1531e314bf697b92caa1d34bf4704843121d14bf621584231c0d1b1e36384b8a5a34b4497f8fafa5a201b403492fd1f5e10d47d852fda5a201b40ab92fca39f1a148e7832aa5a301b403392d11c56331c71d842525f63892968d2d125ee4b2c968525f885210bc71048cb918e16ec4655115a4be445421a9116a4bf10c492f5307a60a355c2188d50a60b109c216842b22354c0e10687f0a6030b1c81652ff884e10ac97f80231aa54bfe215842d084e1a5c97b911aa5fb355c891843325f64452914c2c724514bee34b92f781aa030c23090c9093d1fd63fa91c4a5e7432434b52eb9c5e108c71352e18bd61a5a96fce2b1c4a109471d52d180da019c9688e21085e38ba96ec39b1c2d4b4603384230852389a965c0230d2d4aa6338923f19c54a9630886ae8047008c00a86670cca0ffa94dc021002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b261bf86c9232953b61cc817706e153ae1f48bb8a9cb0faca7254e9872e183c35754e78a4e1acaa72c3e9175d1ee63dc86aca9c712a44f054e1895230a2a10c39728420dbaa6fc495091a0372a53c311294e5032a6ec65d0e5d529e26994a70999144e2898570a9b7194ca29c4ad28253f5e2b08fd68ac7158ca2954d982fe0dc2a6bc3ed099d4f1e32e93c6a167197485954d58a2a1cba20dc3110835534e3388ad6a9a308bc11e8030941b4fdc50654cf87460b9417085a0a99b0d3c19d54cb8ce22b6a870c65b21c22b6a41dc65d10751b0e2da86c2a993135c32e9135236a4f242b693588ecf182471c8fdb0c651b463b386d0a98f18dc2b854c584f60a7aa61c65d19855306a5689f6a97f07b48dc54bd9fa212fa5d8d41901b91b7e1f583e91761147636f87950a394ef609293bca9771eb43d287650f820eaca388626a973197486a54b7a64e526c29854b5814a06caa59c311024a0caaa46c223291948e628a92388bef015c2fb548980565222a58c37921a952be0929332875f0ba41d7549d85d25272a56d1b50eba4c42a55c51918ad52a698d91bf2741106e111841aa94f04748de54a58cba46d2a51c24d04e5528606280d90945350e8da872f0eba350a3e4c7c90c553fee18d81331ff5502e17490d5236a0de43e0940b235d527e806832aa93b07b48db549ba35e122c9935499890614c2956c06d2559525e01784b4a92b1984a49d1b50eba39e426994929cfb39f42b94fbf82fe3efaa49c1ed0e5e350e28a8d43264d5246092942aa91f05fca1c548d86223e0aa45c353113952260d681af290f014409e5485824a4a82a41c4e31779520626e8bcca287450c8d9547f89c62f223b0c6c50ec151f606c849c913f155c44f547b8be614549d74897912e457aa3cc1150d9951ce1749472a8ef19f4357547586a22272a39c62922c251c62f98379235d51be11f857ca8db196c99b47c585d21f12314c2e90c5151ae0f6872ea8d3006c015813ca8cf04f4a27546586aa3b6aa31c51506f24c9aa30d44f28bf01540d8545d89da39e2a2dc3e52499516632891ca9fdf0dd47f78370a8af0ba431343c784420f1aa2ac2d306dd514e12a85a29173137c45c54518a2a1ac22f3c5e70afd0ebe0f683ae818719c40614f078a2a38e2061cf070185129625291b2a89f06b40d880ef015d513600d802f07f5512e02782728d870ba4361441b88360ca2a24c6710cde2b3aa23c4d909ba2fa261dc4e51875163633a858c95ef2bdc26a8ab6a88b0c443388346a887510c5ba4a6f949a28f453784d514a9293652684d909c228ba526ca3509b62932a21c4e116a52b2e56584db1561510606080cf09454ecea14836ea6474ecc991943f89ca30a29d9cc212766318a9f7c4190b41222633693ee802b0054444543d890612149d7543b8ce2285aa1cd42506e250de0e781aca15f196c857543586e20dcc0429428a867020c0428372a863030406582051f8d50be2738bcca85b19848dc542b862246f2a14c321064600c29c3d3872835509e1c883baa84b06b40d880ef0409508e17483aaa8430b7c357541f8ce22b62a0ec53109161abaa0dc3910d6150660fb83bca82f134c26844c38c9e130c3455047a08e1a82a0ac5e72655504e2d1859f2823122420c540fa6da0dfc823450182ca1402a06c6711d11502e2f98626a653155c2be51b7a36e0eba74dd3291d3545461748223200936be8a887d70c7e36ba289c63b0a2550260d18186a80f17b42bc54058a3248e23f0c7e12271500e2dc8cd8a803088c7d253ffa742401439b82e7227e4cd49b64d038cc2340a9fec51918a54fee18791bd8cc246f29fcc12103ca4d7a9fbc22326314fd62d58cd8a67b196c99e53f389a621429f8c5e91a3d4fbe3378c72a4d707ac93553ed8caa0dba8a7d14f0d054fae25584cb1f2e4fa61e6805907f94f9e2ae82310af54cf674487ed0c764cf29f2c71d0b414f8e255805b00ae133a9f0c37f22c14f7e8d693a08d871b0c34253dd87460dba9edc223275b0dfc8024f218cde4eb23d5cf210f554f662548c58a7af17a48cd47938cee1e4a3abc3eb0ead4f5632f91b4a7a71e5c3b853d1827a06ca25dc12509754f163a093c4a79f0fac92653cd80b60ffa9e5c66f1d114f26254924ca78f088c89a53c58c760ca245cc12511714f0e26b8af0a7831914323859ca77f194432a859ca6330c4433083c6a6274eec98987b926313a6e1c88e9aa77b137419652a1a54213023d9c7b30ee14e3e9c787aaa727197c9c951a7886e469a9ddc18107324b8c28653b989a639e292ec5510cde4972792c57f0af60fd479253b7860e0ee29dac1ed1c494ece26d8bcca49b197c92653b1844642968529138a5870c2496153af8cf21ab29d6c5ab24d14eae111899ca70b19bc9c253a980a602ca9d3c4d71d114e962f9936ca747088c9d0c31106513cc61ec8f30a73f0594286539d87d6469a9cdd1cb04c218ca7d2cfa50d254e66327850c85470244151538d86224e329cbc37f23714e5617382b491b316ac46c535f86fe4d7a9c9c7d123120cac3c693918c8212fa9c7c78d098122ce7c388b2a71b088419441b784f206dc15d538b8966060c28653899a06066a9c3c651233d4e162d58684a6434c8425f48b98cc222e46615233a4661ffa74dce9b0d614e0e28c837f23a94e061b781d5030d) (ReplayFast.packedGroup 6 0x3b9e0eb81849dc3076c90f4d899dce55c46c44d859dc2054c6c25187858e461a37cce4f1c921be472655f9805a0ff2205ce531c863914725840b1c9957de017802d064a4892afac14d1ca157ce2f2919aabe350940e681acabdf012c09e55ed81ea0812af5d21f0d9a0314af4c01922ed579e6458c3d09ae327aaf2c5851fba1c643da85be8fe31d44207800d801a00443f855b98bc256e294dc06100c60d2a8c3d29b230d578e2f582b4abc3111c2884daf8a461432290c52108f2142a289cdaf0c6e144a6d7cdaf0d09577e17188caabbb016c12355db8bbe3d9aa2cc353047e516419c54c78b6a1974a6355d98906113aaebc1331f2d279627284df13c95756a9189f6aba7178c8cd48018bea400c3d187a506f21f0440045418c4a15042b755d1a94a1f5aae7c55f0b3d573689b84caab9711e430285d4a49f125c92755c9889a142aae3c373077a072cac647a3a32a1e8c98e55c586060ef2ae1c05b1d793f5622f8fd49a8739e42698d42a11b19d484655c18b16161487855bf86e2192c946520d8396020c07e920ca52b017c94a55bd81f2019c0ee8924881b11b41e4840c843b0a4c10e85d4ab7703e42a295429dcf05640a98ee6ab7315642eb4fa584423e92adbc6030c6556d630185d6ab6741f41a190e2a8a30de4a2855b181d201caad7c55f017d3de60a781591ef156b6328864f02fe267c795501b89de36427cdcf9b2036383aad5c4370ba956a60938ce2ab4b0c44ad255a786260d8aad2c4e51d4d568e09391bca17b42f434255a1829e05346e7559f9bc6162c704559d86320dec1a34d1d8bd60c0c31940bf8bca347201ec03d017d55462ef9550ab3702a40c4409781ca025a44dc5e3113529d63308a74918f1984463489f8cf6227a7dac65f1f690bce18082f301b956660918fb68ac3158420c55978cf21ab41729326ab2b08ec91755938cce13c46a355918a8a1a2aac7c67d0c3a1aba1fdc05907f5563607e9258a9770ba4a5d86f2ab1708842ba558983fa560a719ce330d09561e1898ea782423a9a736c60d1cd956161dc918385b2460aac1c39507260372a4fc3930d5e0b6493151d3a93e474aac0cf431c1a053c7cc5345813a4d12abfc5d715f2169aabec081010e11a2abdc083010e144296fd11525bd55e632786510235482e37a920b1ea903b607680ae8ab7156c1f78578aaef07ec76d557581c24a1aab9c54b036555c60ac814d1b3955be273888aaadb032c29b556b8b2e1962ab4c1fb0365559e28a854caa3303e413b4af7aa322bdaa9ec3f72a79559625584af0319558e0e5818caac306cc0d7810b20dd2ea602c813c96172c2c5d4555f839e06aaaaec03102f650d29b8c1b3035e04a49b8536186fa4d84930506d9e26370c8368d8aaab70fbc25684ceaaa318042eb5371810600c284ccaf927c9410e041808506e920e684c8839208542869b88292a0af42b486382991d8d412e0c681ae9d7b021caa84eb183ba0dc274ece9d21423af414d90569d3b3a7414b829d1d613a7674e82992095264e1bf837d132546de32d91b6a67f05f499f555985a60a4aa3ec0c528f9555e8308ec7053a431aaaac31b0675554e0ea818caaa30f3401850a988f2113a778c0db052536466d48f1d1b22054c7784f7786060aea6d4cdcd1b5205647bb4dcd829a053c6e643d987b2113a853d0a71be2109c854551995961384a3f473b8e760ca2a77c6570caa546299dc0c529dd3d6e330933a82eb05d40d681cd02352d3e33a8f5a96172d3c1bd8b0aa3a70df41d646c7a3a61b1aa70d4e118b142369d0908d1eb5553e0bc850ca8ff2aac55884d7156d2a4e549947eaa9b0df458e542f89ca50baaa5c1150cb155262ed86070525551e0948030aa8b0c7418f8030aa7b0fbca9e52718cb6222466149ff80aa49c226ac9d513fe13544f55447aa46511aaa1c47d0939550626f84e51781450e3369142a28319b48a0553f85c60962a9ec1332a7954cea999424a8ff2c5c1c18aa6a88f511ca3f8c38aa7b21a419f831d006154a60998340a88754a45c44c3ba26e00c409584cc97d72fac5c9cb931875474e5b18b6f07ca2dfa543c37d06fe2a1a57bcaf715a5326e6278b6116fa13545cc4c4fa886136c26b8b5897d72ffc62784d519352e4e26d84d717d51b1e5d48ba516c62dfc5c986c723a554ee1be8b32aa73438c86383a92031520e26c9482aa6f19fc32c4b0f961e0e0c54c4a9386fe0df45495535821a043c32c553383a206b2545c31306222a2aa98c37d232954be04e81ae9dfb37a406e809d1df94cfe259850ca1cb4cfc872552d8cca54aa7f2c38d1fc954ae2f28696856f027418082b6aa53137c5b853378cba4cdaa93cc2909ba2f52a92c02529f5548e4f084db139154862d585b514f153fe32e87e929fd547e0f981a31fdd547606380c50745546e06382d705c2544a9bfc30d26fd54661ee9428aa2f124424c90f4aa2b29fc2db8a3caa2709dc0268270995316b465455118366014c7d681b2aa1f12a462b550d869e3b6aa85c5152635531e3f68cd90f42531aa84d4d10671541e1bf83aa8fef19743f687f72a0b19b463b550389522e02a80c65d26b553fe8d986890ce216d456f54eb87d653aaa7ec65d231153ee00b813d109d53e617493da865b049419654f786a20eeaa7ac37f29e748cc9b654f1a92228c2a77c0c90a71)) (q (ReplayFast.packedGroup 6 0x13a429847338b0e38c2045d65f01151c7e7408732888321d42208d6f052e35ca220c2990536374a1e4c3811ae1022e0b8808a85930e4417d808c85030334065808d0735082e32892fa832b0a5c72741899c9215b472a41718182005c8bb408b8116231444585ad117d05b606780cd010e021477b408b8116208406594cf261a233a045c82103120194043808100ee0214041820b24ae23bc441871f02da365c6b48d9b1b56369c27c84730792110416484f906ba1dec3bc877d2512480c3718f6302e2022c007828082db225447785810102009404280830f2a35fc6de8df906ba0b243de876b245a47f4816816d1bbe063c0ca91851b251ef60438e35079211b420a4795838a19ec2c080870052005c042808308e61e546dd8df706ba0b243de84150786388c1ff92b711be228a3dec087010a37dc0408d7b08e6019403b876b244e48b436e902d01ca376c1338dfe8f2b160404080830f7a1dac8fe879510be35ac1ae81071ec51e563de876f0f2a464c23981c5010a020c6d8810709f23d5446483830a3d217e2c087bd244e11cc0e28065019e033403b80830592217c36e80e51b6609842d0862f008523be2c08087010638646db888310be3872441c67b2b22033cab6485f89f247d2105cd79104223bc2c0818910be0e04441837f06ae021c70c83c908da02146f980811aee0c9c20a876b0ee21c248f792291bca09741308dd71d3200fc10582249af32084477885f1af235c44414d7986fe38126b8d43315da02321c0c08501060dcc1c048d7810a020c7c548c9810a020c6d88df911331ef495c8f6290eb35c46e8829d1bdd208633e855f2c4906260c48821119221d433e8fbd0d56226243ac8c910ea55ec06780cb0a7121d606680cb010a020c32786571f7a21d43558fae90eb020c6dc80851bea385c1bb88749193020c6dc808711ad22660418db9010a37d400f8029002e385ca1a887586ba21d2410c67b239619ec9868353104216040418db9010a37d406680cb002e009c6f385a3041a48a432a8711245a22646ec8247052a0dd414092dc913302146fa820d010636e40408d79019a032c14d930105020d6496e4821810a37d4040826104ba37f41598dd9052e20820c4c0cb018200a40128017118a233cb32818911320d541a981471b4a23246e4820509260ff2464c025002e05340aa8d8d23c638aa44cc8bf0b5223220c4c0811af2021c7148017004e38842298899117e15b46ec83530312091a46bc50f1c5a235ab32c27d23953c962f68f24acc700bc01683249dcf1444773850aacc30aa416b837503aa0372b2fc085010e0512b2ec28b0f4e0ae407880ac856b08dc15a518ba3164c72a90c0f5009950fe22185d494e7198c33384f094e3548453885af14e548fe338923f274118fe31f832897630bcc5d8495192a20494a1f563f88be03cc23c849ea87f198c33484df14c525464a886630cce50fa4a8c66718422544b1f86630cd2056c6a48d0703f60d5ab2ac1fb0a9947c68f8856e92a3199c334965509be25440908a48acb710c46aa472181e6118c39056598aa22212b2ac6630cd25952b2bc6950c65595653186630cce30a409389669c6719c471956538cc6199c991565198824cc4647564d89b65932b27cbe326622f0ab26c4e11869592e332866724dd592633286630cce310462585b71791256e33286630cce591a487c95b024a243ab23cc41189616a4623460f8c1e18cab21c6650cce590cb22c5af0b6a30f2b21c6650cce590661f85ab188958fe33186670cd258fc5318125185158fe26f86650cce308c2dc8bbcac7b1924067957b0a6158ee2f2855f0bad585e2ef86032c2e18caac2d0811f3a0d0c873549b8722526c9939585235d58e61aa8aecab0b5614a1356378abe58d630885d6a72b0dec89883ab04f64e52b19c65d24d158c61bd9160ac5b18442af962cac5f0b9c138562d8cfa167ab15c65d231558a61c883b8a0931444824850aa65f088c2894f879f0e4cbab13c5f319ed5896308859ca46b006c91a562380a202cab10c23b0bde15ea44fc89f275d460e2459182ac3f18449d7561d888e4c52459c3e50b7222ca758c1d71d61586e1ba8333064604f2b0cc5b512e5585e9d78fdb235d03b602480ecab2b014c7d640c389ae030aaa8c0590995229e2f795948aa71794145837306de195408b88a70bb50f8e2af9550800f0a7400880070e221b4c3848097044e154c1f18884ac2b17b42bf561388be01447d653178216043c28650bd8c020a0a5d2c08505be563258ac2cd04a1270e2c382cd13852a8e5d28b1507062a8a84dd10f2aaa3d44123504588ea4c5a7e4c0e100e53e3e23d841e9e13560c3584f0587ce15ba745d04510b139fe07e854c91bf13a43454849909206540c88e8a909339fc0cb8fc88e671ccc72b48299cb63c240c98f1c8e673c640c98f048e1b188c505462ba17a18aa383c8df1052088c4244023807e0a7401180968daf1c3436b41ef83de1c1c3994e01a136057c0a98f989b3b36740af81531f1d36766ce81551c0158460158136ac1f00a41fe421b84360a4ab06c1d506d602aa716ce2d09f238a2779c1531de5582e10d910eac130ff40168136ac0f03fc24f5605879211b4207560390a258063388aacabff031406c849eabfb0614afdc0192bf1413e01680190bc6413aab8c31906c5) (q (ReplayFast.packedGroup 6 0x122407a8067010a22d416f8e5301ba436c16681d10396390c72e834302064c7c37591ef261230d2129c067174900260e280610686002436e92092496003c12940098012002c82f4d5b857a0b5416b8e4b1ca608341a182530dd23d52691c1470226552a68dc1dd0d56174493e4d03a5ae394261acad51c91306e03380f701b90b1e16082c71c9e4aac7264b9f87ae441a5c5d22520652dfe07a85472b7645c49eb84f2951b161c72f41c3838e070c5468e42961711cc5858e5c96ef393c3d9c26d1ca116fe2c18e550312109481487b30b7d2d1e38e8e56967f01f49814b3b8116397a585c46d1cb2021cade46d98b0a000436c4ad584d639420b5d21f1c850006000800b02d518760368e5f01160e2430e81d1090e152429b4aa3828e390a549c25d1ca12a3e0da921e951b044472249b38b160f0c23a84149357424c0f7c3a9037607ba4c9c30901f209e24abc4e72a81244626f84e51869242e2f582ff056923ce5ca84d716ed23c65518b4b06f62c12477cb01173e0dec5a348ed91da2a841c18b1291db0dfc1be8a8c91d32a8c1bf837d151d238e4d5899313520dec4d948dd919609e246ad0191b86055c7b648d395262c2a468c15702ba057c77148cf919e0a6c14b8e68919f399414c8f7e91932324479812511e123260908123130923168fc8e06917f306c64f48b18a4e4be2457cd651ab2162c69048a380b6100236cc2cf0db1220e44185850b0e356a441cd230b06346a440c0552c9521fe0c092f290fb19ec30095ce90e30dd40ea836e90df0f6422796630cb1217e4ab8125121521763318fe090ab04940918910908f0f9c22c4841884e40aa41fc1170309205e07c90d890272b5459d837b16fd203e59f8ae306f62e2a3b1c1ed0ec614fa406c6730cea2ad2405ce791e5a180cb0b93af0a8a414a404c127272246f2401c25904e517be099884e8083021c04280408117597c405880911ae203c04588bf0b6a17bc409865b06ca21548da81e50eba0eb41bd885c8bdf20242f788029013202c404808b108e16d441f47cfa2721f3c898480b8bde597c40688d70116196c043808525a6177c1f185d9101617cc336950d228a022c40b85ab10de0df443e481790e20df443f480dacbe20240458085107e16ac1f188409017022c47485ab11c52026045880b10124cf4090880c9023048499e480baade022a404cfc70bdf217c40b808b0bde211c2da965f107d17be06580c10bde07fc95d885f2cbe021404191bd061e0c4c1ba880e900b0ba48db45efacbe005c01288170bde07ec09b885f100a021c041880b11aa204c09088091dfe3d040b384f9101e3d14a19839122d5202e2f781fb100a078404585b51022234c0908d03237a4744187904310dd17be0f0808b0cb617bc40585b51102236a405c81710be032c06082051016220c04588dd09ca503442e45ef81960304102880b010217ba441c08b0102211c2da883f0bdf17bc996480b90be022c06580c1040a196c04380851106410ca1983910caa0de4b2f85dd101617cc446c66d2289220e06580c1011a0812440c4e51c4921ee042904328660e4432a83e302d9217e40b885f019603040ff802529f621d63338fe090bf505440b80c1002e009c7388247060e3abca1983b322ee09e240bc66910be3ad440280cb01820d940ff884f0266047404588170b72221c1b280cb018207fc427811d0116196c26f8ece90e718e4428485f900a0d9406580c103fe213c08e81330116597c40b85b511aa22c477c91d8902f196c4698817115d2156045887d0b6a2202414cef910a1205e26f9252901f022c43785b510e5202e04588ed0b6a238a402c0cb018220140ff8083010e0804288865720863a1c06680cb074a0f22404c3b30701201640281fb1d0e228428a81e111a2215443d88079d164c6a402c0cb004a4adc060820506ca53ea00fd2b7003e02040148025002e009c09c93710279200e00f80810052005c01393708f7b0fac7da408b8116033c01484188f2b17ac17f86328efb179440a477b8cbe43521b2c8d706c9022e04588cf06a659923bcc35311291dae04380851f9d0e8e04080851df50dde80881531f210d260a78f3a8117022c467837706920e8c0658025028e030400b8083026e07fc037876b029e05647af476b9b0a3bd21a4c34907473f1c1bb83a304fa1a2a39fc31323a50e8e065924086930ddc06580c103fe0d221bbc0cd01960214041868d0792194433c8fae8693033c06680cb01820d2441a8ea9256e0ddc3b58087029e05647bc8f751ee613e43ca437780de05746d44349802e009409b80cd01960d2473c87bd06ee205c4048147100a0e8c1bf877886ef032c0408025010620a40ab8147255d0d2600b8025026e021c040808306921c7c88087bd10f60334040802703ca391c07080350dee16042c382591e190d2600b8025026e200c3de88090efa201c26980cb004a02140418147100a1dec188832b0e6e1cfc3a1878d06920de41bf8377102e195c993957b0ed6203c963880a869301bc043834910be039c0a983451dde3bb498582c708da001242fc08701023c6472395751e350d2633b83470692161c97f47bd819600941aa81471e251df61ac80cd019600940a3839b0ef91e56216888c8efb1dec1ae87788ef7021478781531dc91de678a81531dd51dae06780cb256e) (ReplayFast.packedGroup 6 0x1b8672782d10edd1af612582d10236392c1298e430f8e094c7218021004a00cc3b8424b85a20044730811b1c96094c72181bf0db2395c08a81010066036c17282df1ca639341a1835d04961dbc0b9847309ee397430c85388023046c72582531c8606fc36c8e57022a162c23a80110dc2393c16886bd06861cb472946e180221b6472b811b1c96162c1298e4305a6356c72640118db2395c08d8e4b0b16094c721810100420094019801101be0b441c280dd1c9e0d0c23e84791ca6394472e8e5907622a2444c40118db2395c23a811b1c96162c1298e43037e01ec03081150dc21b8c8f7877301aa004420a46bd8db2395c23a82531c8606fc08a807b0236392c2c587ee870b1b6472b82531c86040401080250066037c06e847d08f239741c28e58823700ac08d86bd05a2393c3bac2d504b11af608d877504a6390c0df807b0db2395c08a87971cc239441328e5f1ace160c35e4797823600aca9f47758db2395c01584752a7e3982163c0f9058d046e08d8e5e8edf094c721807b037e040408a92088237059436c82531c860084012803302360b8c3b7877188d610423b7c2530db2059408d82e30b2216041298e43037e01ec36c8e57022a394413286bd1acd046eabc93bf0b3a194c08d472d85ae0b747278e4d05a22cfa0b5c16b1c951c6e72990651c991bd61298e43004200940198fdb01fe394c95183431c951ba608a87171c9a01f494a46d988f63442000c0010fdd1a763748f268bcf00cc3dd45938816392a125c6f5249608341a1824a8b230084012803301be4962129c033243d076e2c9859b0cb104560158ccb057a076c1298e6104b216447218113022a08a22decd6702a603f47234591804a0af4010803304a6398401581db04b2184c208c0dd081f03f407c82ef9c8e0b1e0a98d6684a7076c162841084a33d8c72c42298b2255aa0edc02103b6392a113c6ab1a3612cc29c41db859e3984019847f058d074e356864d0ba906262c5840e82070b6492c40d1a3de3c9a023c01d22ed00ce0198e4f01a21ecc6b3403381b2031402395ff03a6392c1608e5f01a2359c8b39177009a0624b0a801d006639241048103259a1c443848227052e39342f184690ba239849f786231939040e2c0858703b5011e0688d67001e391c07581d31c960b0472f8063036a03143108ad51c92011c104916722ee06242f3801d111e040c398872d24961dd496682510b02076e8b48e568207391c07581d31c960b043ed82ef1ca607940ea81ab1285011e31080d11ace459c72f818903a6392c724820905ce09c40688d67001e391c07582c11cbe031472a8047084a395c8bb801d22d2160496687110e32492c38487b50e6208a42de82ef064e1a041d3835681a3397c0ed80e71c8e03a472780d9018a03440818e610a96093e31784a283b7076c0e98e4b036a093c72b8587085a1fc416682531ca5093e0e98e4b03b606d438e8e5900fe034473082531ca6093c72185bfa82200b4366424f859a0d0c3f7858122f9076e0ed8e5d08e6395c237871a83b7076c0e8824e84a302f40e98e4b0b0e11cc1288e5d03b6077472183431ca507662e88e5883a706d40e98e47001e072c0e881cf1ace391472e8e5301a201ec7308e5104c2097472f8e4f1c9203a4161869c83a716fc0da815301a2039c7218e611ca207640e981db04ba09847298e451cba397c7248e4f058601ec34ec0390786395c216847325290f0e2cc8f8e85a303ac0748e47001e359a081ce5b2156057c0e68e4681a311c472f80d11c960b3c2c282d11c86054c72381cb03a2073c0818e5d1ca60d0c128871523264c7a168c2cf036a073472380e70d3a1b62068c05f00de06d416880d104a6390c72981d3039a3914723807b01ce1dd4728872d078511c623a84711cae1c6e38e8e588d3b10b42198e570e6a3952168c2d1039e17f672381530b7f05ac6b342d182d6359c168807b1c8a072c0a98e4685a3359c72982d1036a054c7288e4704c209740e88e4f1cbe392472e80e90c4600e423b869d1e6e4a543cb842d086617f472b8e550b0214ca208ce4f0817098472843c384c2393c1d4862305dd094e0e7825281a3036406280d11ace0b2c1688e4d1ca622d4129c1d9049f391c0a98e42832b39541e185be801f003c0b5c2651ca1003e72f80f51c9635ac38d800f1cae2e948bc804d1c9a00740198e49031208340ca400f82d6396c5bf8e5d0e3639546b58e4b1cbe022c0338587084a0f0c239840f0ee247bc9148e4d05be003c72181cd2b19003e7258e5f0b0e05ac72d871b1caa10941e18b7f1cba11cc207877123de48a4726876f232635ac00783431ca6073c129400f849e003c98f416b9ad6392c72f808b01ea019c8b38e55085e11fc6b78e57078605ac72688b505be394c1c490db1cba390c2398343138505ae7258e5f1ade395c2c38d6b22ce3954217808b01ea019c20580d705ca394c0b5834322c61c643b98410881709ec23f958d21b6073c0e5840a9adf392c6b58ba51c9a083472f916701ea01348bb8e490312007401981959fa6160491487110e123944113826d032935ae8b38e5f1c96398472a8d6f1ae6396c2178ad51ad535ce7308d6f1cbe392c2c295211c9206247ee87190f6a152c2de8d718d0213ca6b7ce5f0c462dda6b5ce49031257926b4c4331acb10841e58e54974b)))) (q (q (ReplayFast.packedGroup 6 0x40348e4b05820b440048033022a1fba038ce5308f600cc0e481bb1cba391c28d90cf0a92086429b406b80062d1a002c00f1ace094c85582531c8611ac0018e5700da003c6b3803308e239840028e5d08de39649078fcd02a6182c3738e46800b11c473082531c86000c72b800f05de18748be4003801200cc00280bb028e000a002c00f1ace000416880691c960b0454680051cbd000e00080691c960b040078d6705a200cc721806b0b0201c47308e5f08fe10b400284731cba0bbc2a48003251e394a001c343162a1c548ff91930d963c0400195b080e300040348e4b05820b44038406b800201a472582c105a201ac730807188ea089a035ce43000201a472582c1001e359c72f847f0b0e230c3f287e31cb2397417785490ba2393491491ff0d960a1472a845b093901a603482db1c9a0b8c730800105a2397c3118a9300e23922034c06b0066483c72c807300d2395a039c06b006611ec039406980d600cc0348e5d08fa01ce59d80dc80d301ac72f8001001e359c019808b01ba11fc7308583058a070c3f240018002393a033c45b093d000672f85930002022c01985850b0e398472b82d9255900060078d67000201a4035806d01a2392c72b842d1ca2099c7248209007201cc365876923fe4b3405e84128003019c730808b001e359c01981190236392c2d082cf02064a9c06e8e4d01ce0b5c03e92291ca6492c0a182531c8607141a184710001050e0078d670866395406984712332397208dc08b001e359c00480332546050c72b825b1c92046c0a380d082870b5404585e6823304642c9411b801e359c216803908d60d3208cc0671cc2003c6b38033059e040c9538e4d01ce48a48ff86cb0232395c23a80048233003c6b38d69001e359c039803b1ac9040e167808b001e359c01980db08d6040c00287bb1cad001621680048207003c0734067811600cc006400f96ee2b5472f81191cc2022c03380f90066040c23d80dd1c9205ac72f8623057a0b440078e470b0a082496690d724960a5c3988e4d0fb60b7472941199cbe022c03380f90066040c23d80dd05a20b9c0078e4705be0b9472983a915aa1be208ac3431545040e07c8e5f0116003c72380670066395c08181151cc211fc06e82e305be0b947258e4d1ca648a492587310d6e30d208ace571cbe188c56a91670329040e07c8e5f0116019c01985870b06392c73082e324b104061ea84ce81cf359c12980d181ce391c1688e4f006639441db9241215502d62f282ba804306347224011838a2a3c721400d81fe040a004cccb04a6390c36c8e570022391408b8119001211d4239846d1cc2397472c85070b9a1964352916b1cf6391c2a281551cb500261298e4300420094019811b1cba00240068e6109161042006c6d91cae071c725858b0236397400481bf04a6390c08a8021004a00340dc83891c8d00260e38e4b0db2395c1298e43022a076405a824b1cc2162c0048e5305ba393491487190ee647ac4d98e5922ca395205ac0db038e392c08d8e5d0db2395c1298e43020202d41688e4f0dea0b6416981431cc23934375858b01a1092e0e38e4b04a6390c08a810105ca0b7c7298e4d038a0d0c95e41d9838e392c08d8e5d002239141298e43022a04042838e5900fe07641258e6105ca394c0e2929e84970044722811b1cba141c72c84f7038e392c36c8e570b1647d20ecc0db023639741298e43020202d41688e4f0dea050c372877703b1071e1298e43038e17f20ecc0111c8a1b6472b84f70a0e1f4c72c41c7801e359c0e3825301b6031c08d8e5d0022391401990ab080e151c0be8530838f046c72e82531c8600840128033071211f472382c701b906fe01080250066037c492411b8236392c1298e43038e1b6472b81150816393c72882d104ca09740df8d671c9200e403986cf0dd24a543b985811f9506fe1328e5f085a359a08dc11b0496391a08dc1bf1c9e1b6472b81d91cc2162c20a82531c8600cc128811b070a0d0c6818e52882b094c721810105a60b5c7268e5306861a7498f425183b239840df8e4f002239141298e4302020d640bd825105ae394c1a18f610a2e4c7a128c1bf1c9e03ec36c8e5703b239842c582531c8600cc08d83850686394c72883b103fd07660df8e4f04a6390c0e380111c8a0454080803305b216440ec920904960d0c7238e53076a03ec1cd817b03fd076603e807f03b23932125c1bf1c9e094c72181532bea09b46b342278b1600320dfc2d10237094c72181c70db2395c08a8a8d001b1d4400684148023046c0088e610042009401982d92562004423f8e6082370044730847f1c9e0b441298e43037e045403d80610dc21b8c3cc811b1c9616f41a18e53049600447308165005a006401080250066089c72e82510d7a094c72180111cc206fc66586990a3e13e472c872d8b8a1a5a128c2531c8600cc0b280111cc2393c12585bd0236392c1a18e53044e397416881bf022a01ec03086e10dc61e6493d91fd0202094434c851f09f20762128c033074a17441ac8250844f0094010802d00321aac1d29429044e0dd2370c2531c86046c72585bd0686394c727824b002239840b286d91cae00b400c8021004a00cc239846d1cba396435585d10d7b0e94a148fae8b7b393c12586d91cae094c7218021004a00cc35e8e530dc211ac58585bd01b9) (ReplayFast.packedGroup 6 0x204159485590aa25740908a569b6f0c44ad149139272244a6c6c01121f108b61168239006124e66c68939070624526d9ce7f03fe15326d8c9770b6e25fa6d5c1e12acd369e1d6875d0ebe1ce43ec8ea49b4b16ec8574d9f9fc64b1a487c90f0246048452a4d9ba52245726cbc37b2ae1364e9bd95149b1b0df41bd8922938704844e186412379361678f95a11ef5289e535890903d6289a6bfcc97264a25fa545ca8b065524ae49581ed128123be38b825905c656e2476c8ed11dd35f608b818a9af719c43368ae290bf157c42f49b381fa26ca164c2c9079135e60e892ee9aef177cae547678ece0862209c6470825018e07f8062804303fc010495bac86256a6b9c3032bc535be065963c9ad700d47e44d6988f23f526b3c5df2b6935962f58f76815b06a405640ef834603ba6adc5e124fd34e62ef90bc8c87197c3214d1b8bbe5522688c66122691d9e81e87669a0703a437b4ccd80323ae2665c1511b991f6e3ed952689b31364a404ca98a5a4eea080c3cb02011e6623d8798993b237413b4c358cb6198453441c98a0e0722176c057006241bc12383ef2b99019e23c80668127039417680928827193432a8412984b0fac26b8f86974b196c3f68cd90f4218dc45b479d89c214f43cd879d0f4a1f649b488b6915716e44554b7faba21a0a5bbd3470d112d8e32e8fb2868f1d1c1a34b478bea33da59fc30503ee0efa59dc66f27e92c5629592f8915722ac9ac4b0b8cf648bc12e8fde95ab13944284aa383da136429f4a9389d21332547d0091e952a360b39156951317c468f49c38cbe56624d9c47f00d924b62748ff8924b52943ae48d5ab3a1ebc89848b385c609da0f7c0eb03dd1c4626d88b28e13148c9d746d39cfe127a35cc76f0e2e0dba1bbc2231f05093e1bb8e04823f407c7cf81531c25018e23f824e800f0824031829d007e01e438880070da61c2435c92db044a0c5c08f91bc919f14b4287850b03aa193c35a489981ba14ac30b850f0a1602ac327865328361ad481085dc911f223c06e852d1e11223e29592e690bf184414185dd0bca2be23f8c65d0cbe2f0a3f7c01d220d1f9626f8c2a8fc7176c2ea82df0c3d06562fa81948fb7139c3e9c4df17791f1ea41948118411ece264860e8f33152c8f2460b8c16233c73340fb81f608123cbc2492c5d1dde148821e8ee7016426491a102791dc68038f8502a6378a3b7c2e104b11da61bd94be841b08348c346fb82ce07941bd91d10df655c23acc3390ca21a3a3a8c4e90d211c6e090942a8d3b1a743584719a3860d1a38ac6710df3196c93446f587221a74a0d457f8bc215fa047c5f3011e1ad231fc6610d761a4c3d487410c7d1bae11187a50e7218fe31f85708dd31984a5746e7a3560ef2372c5970452085c19241ef83de1f6a371c5b70b6a2ffa370c305077d1b760a981551af91b66090812512591b2e98685d30b411af633e85270c361ab235bc5ab0cde48ea34ec3bb0772460c357461d830a062c0eb850a8c1f01649b583fe8c1702244678f7d053a3e222fec089053220e220cc3d70831179e00d802b0271174e17090548b7b031c8624593805600bca268f2507fd164609781291fad155619b906e8a83217c091812114a1149633e86b08a3f15543584517964207b4586447386f60e0c5b143e1884e0f8221ec46f087911c60d780510359103602b805303610f861f0840c88d717ac68f443f8216061a077c10b0396061a056c0ef00a202b220ac31f0d99104e1eb841c882319a48e583310cb1103e5438a9a876f177c2f2830c8023004491183b70b7216cc64e43b7a4460edc651440b8a4a553a203c5e321990f1e3229146876f15a49118ca88207040c2dc914e873f00bc14982df1b450e1622392d2869b16d41cf43438bca0a2c15c4227825e089a17bc5eb04724dba177c6030d5d0b6e2ef90bd07c645b42e942d185ee183a163d3a1237e4db215ec6012b5d0a1e3038d38850b0fcc267425383ca46e2128c6391f6d092e87390b106ba3fb2113c243000507760ee8123024a24320eec9590242294a0ecc4df184901a60348ebf1d3e0a5c75941c983ae52620e3d581038e3ba40ae8d9e838f055c0a88d8a83870c0c1dc41a1999a06820dfc5eb0be2127a0cac5a90aa215020b5ce0111a905a61888ea6828717ccadc411b86220f1c97b411984424bda08ac6510c9e04cc267833f07be562a081c5b90ae9039e32894cc81a3077429b40bd8bca0a2c2ed40bb8062159c148807280ff04d49f1800280e7111c976407183964284aaa810b281101b6172919080d704ec836406980d2428c14d905880d30a7414c904c80670754aaf402185b2430a008d10d225e47345fd400f8c3e12142ed4009888600162f182828003094c721840f0001000e18d833e800300140018e5700da00040348e4b0582003c6b382d100be00cc23d80091cbe022c06e82df1c9a01f400886dd167e49242c082850a663952008c0090006395c036847b0066397c04580dd05ca004472940098006395c05d806b1cb239840018e5708f600cc036807300e2419472680691c96083400280010582002491487110e3248b43bb8759050e17ec1ac8621093e114421f84f702d20082039c06b1cb201fc0018e5708f60014036800100d2392c16082d1006602f459f80730e3502f60018e57017716047c74073800a)) (q (ReplayFast.packedGroup 6 0xf6e6cb8aaa86bf0fac1af8b26861f10e45ed42cb9cf62f720c4c7f1031210dc8b682cb0cc619e4a1e844f07b61964187858909f62ebc5d58bb3176a12a42a886970b8a4ebc28a8aa90f2613f22ffc7c528f645622c4d61f0c221b2c8d744fb802a50f422783db0cf2198c04387f109f657cc4e386970b8a46bc9d783790a2a17fc5a9958310de0d442c4830517820efc0f091c08bff43545e344fb8fe213ec5ed8bdf17ba53949a744fb964a10e63f8843885972eb40c4916d104206240089059086e1fc49ce8bce831306241ae82cb2be6004c5d78bb7175627145da84a909f62d4473c84d317662eac3f886bb1f6e1ea408e931d0442088c1aa8341145913ee5d985a90fe246d435d87c10f52515c98e85f30442088c2ee8cfb1459004e1ae95f320a60d743f885ff164a2c6c5e389c728e62d4c00a8bc5110e19e43f386bb24861ea498e822104460d545178339061e0c7434e8aab06f21dbc33b8363002613ec4564cfb86a6195419c4b2587d64ee49e445ff8fe210e45e14589802a39941828df8887312a43e8878d291639e451b84d309750d7e73d8b24859706241ae801108760d741fc82cb20a50d762af86110bb90b2e3f88011179e416434c84a907d642e48228ff3223210e458e835d06be441435585dd223e153c2b282cb23e233ec88b85890bfe581221dcbb920aa2ed20c4d03d0312198c8d7835b8b8e1a5a0c4cbad207a0d6c166905303120b3633e92a483130fe40088bcf20b22be434c83eb220a4464822908f087210ec166904d0b8e447c28d91170b1606242ffd3d30bfd0d6e2f28dcd00221fc48218baf17722c645d58bb3176a12a433785510d2e33f41ad8d4ea0a72f6c5df8bdf17ba539473d50438bca373400883f9208617946e6905320b32f245e290558cde1be2829c5e507d641366aa8696a08700443f88bef0d2e1914b1386aea07b0b7481e86950bca086c33e86790d5200448215045a23a446427c8ff2a0871f6c2789129224e400427c8bcaa07b466c1fc86970c8e175435586110022357467e8d611aaa13e45ed94e5177d40ce00a95e11e66111c2ef836b0bb2125c3a7502d85164fb405e5029802a05fc7df844d286901ce039836b2bc101ce2f1844700e617642af80989fab3cccb0e865320113cae00a817f1faa3cac0978e96a03f2f8c55891511399402622380732c1a143a7f1cbc929d62fc27eec0151c9657240184fd580060c6c0bf961d081a3d5ca2745cd8a46194c326850b0b9a3f220c1c5c70d6502ee00a83fd2bc2060c05d4fd3a78e27327e8c7130cb13f3e33c84e91c911c4e00a87129c9300542918e871c923f227e5c6112b5d3f2629186ac9f8f0054a844fbd87d62d4a726c015045e53442b28e4c9f6b112c44c4faf839217527ccd457294a1f023b0d3110ec2515a7c5c61110421c741414f898aca57620a1c27b02853e1e2ef95b69d37506c3278e9b0a153dfe30195da9efb148c2a64f798cf2553c28f4f778c2223927bad56303653db60e581a303fd3da61f684ca9ec7005409795469ec303fc95148018b5220027afc5e307f924a62da932e859f0b3c4944f558bc64a0a78dcf1b06753d160928ea09e831454b2a4ef79dee0cfa77dc1331df53cde0998f1b1b953c9e2f285d69e4b054c0a68cb29c5b0c6c7164f1b8cae133278ac133099d182e6e08f6b02ae403a220c4411d3a055c3054f1391be13a49324f0f8cca3c362f086969e0308dc0014eff89a63ee277dcdcb1def195c2674ef58cc21fb2777c0af03553bb611f92f69dd7444c845858722153ba62a888c69dcb02a42f882ba9dc708840014ecfab663e6275fc31b29b13ae60998eb5899e195c19d4eb38bd64a0a754c5af0df13a962a885a90add3a660fb952e9d2f195c7258e8b85220dd2740c05928bd39ee32e934e950712ac54146f5872250cc37a4e69860e0042733cbe90b6e325a732d5830d3939862ea85db05be086a72fd471075539767709221264d157638e8f50841f1574107857a9cb72d342db8b289cb3020c99c4e2b8cce4c8c6af44d59c56135272bc2971d2d395635683a48a07140c24183d89ca70dbc0c643a18196235c1d044ff8cb621443f386390f2213fca694e518cba197c6204e4fa26e133a726c6591c9712cc25880308a731abc29c4e498d6226cc2a64e47817a121405f4e45818a031c291839b0d65390e64c8caf1c6b2a049a08c4c928b2d7c4a281eb17cd0d261a48e049c630a2c90a4c13810a3da241fc1d506d220fa49ccbb518020fa4609492981c24112489c913127224a2716c39106dd38ae26d84d7139938a611187c29c47177c3194e21a1fa57048404e1daaaa0e722e4c6530b92144270ccac709be2b82703c4ab096604e2656ccad195e16a46534e01873a50a47f74dff8d5e460c3584dfd81fe128a6fcc3b92b120efa6fbc28b2b7137d632b84ad095e53446e54df387d64e3c7854defa4664652631d42f17aa138c6314de5819203640ff4ddf8b5a15447824ddb86f61c6638c83ac9b3f1a2c2698d9e9bb33f449634dd782ce1d261bd87491b2d23de0928d9e812f025c90988f69ba7196c9224dd18cb63c82595d54d165537363088282974b16e45d24dc3802e583a6ded1b50a7f1e6c3ae81ed238e514429f4d9b82ce366a6ddd35f19c6078439b854d227e542a6dcc1cf0a3d360e0aa8d8292bb) (q (ReplayFast.packedGroup 6 0x4e283885d002512a68da87d722722ab2009c01310be12a44a38a3d0fb6270a254c8b91461004e009850710be549424988990f9a2f3c4438a3d17c2049425487f11fc61e2244cc0150a464c4a443c4df11722cec51c47cd802a19f471c94e90a521f3242fc8d90a0f2ef4283948b29e22ab23dcc25312851e4638980be8ae34e8c55b4507979e2f545e987db2a0113662918f32870b2fec5b090d513a9087618d86690cfa1af420c8820802713644058bbd002613642838571002a180c7968447070a08744678289092e22622b8cb1d0a0e13642f483a32506124c2b8885f264627249e38a308ae32fc43c88570843b17a43018447070a101c10e864d05ba0bba283c50717791ade278854c8a0f141c44383f909b2004c3f885df1e5a273c3dc932309d62f3c49d92cb0d6e2ee47f189d5128e024476b46b78d6e16ac3b38bd09277180c68e47b9802a3cb429192f10932560a283c01309b2221c00a86030bbe3cb47f086450c8e2c5417786ad0baa560c28381f7035a3a64b0981ae8c63005474387b90d2e18c424c84912b06498a443c93b179e4c8c443924d0c7221445ea49cf802a036c06480d91f69271630192f10d5a193c326850d2042359a49dc4d9115a004a47bce831f911ee600a8e870a461924322840b0f7123663348fe0915b180c2918fc90b9a4bc43278d67204236ba26cc4d523b61364a2e84d48d97111c28744d997a6135400984d90fe219e429186b106f2198c8a386cb16a9136626c91db09a902ae055850e8f570054006922a89b3004c3f887ab0a2a148c8da879b09b22f043e3853c89b3004c3d585230a2a1fc426c8891a36a1e6c29e8bcc8f572f3c26a8b1d00261fc43d5889116a6524c5e0489189aa4ee40098b1d09aa2f3c3f88bad0fce490c993837907d649342538641273e0d8a3d5c69d09a62ef499383790fce490c3d5924d110f0fac5d647ab894e19047668dae8eb33be4a6146b78fda33643d086b68d3b148c34e46b78c6e19c47858aa88d3b392436984ff8c9e148226acbd3179e2f541b0c5b506c10b2e1f58c250c6e18e43d5856e8027004c40582ca861f194432a831d05de443c6b3401380260b2c2f484d516362f0c5e484ff138e0c3c9418a2e861f221c18982230d6e0c3a27fc0130596135458d83a312761f6c5df816717923acc51793cb09fe3c1c5e24501886e34e226ac5010eb2004c16585e9250613545ed8be11466272c5ec822309ae344226ac013059617a49418b1d0a021d643f8869d14de13547148791a6622f8a34ec69d0bd24a0c3c8885f947a38a44ea47918fda1f443ec879f11b21e44a648fd28f2317a49418a3510be28e234ec5e925062fc42b8ca3711224f2c3b38bec8a031d6458e82cb00262f3c43783a30a022f845198bd9268224fa280d3230fe214021d1c015228e0bfc1d188630c8e191430182ef1aee0a2492786ac8a0312a49e487e71f6e0f7c3c8811d0a0215c418995a30d391406054959b036210dc280486f8bd24a0a42fcf070a791e4e2af957e8eb3004c24982ca8d3b251c68890af0ada49322b8c4a9147a24049ea8a8d0fae145446c8e39147110e62f1963485970b2c8ed8438887740d40d644398596198c009843916362f1c5e18b53291628bc8a389c705d2088c3a68aaa88730b2c33c80130fe210e473c889d09a610eca45869d17be15c451d469d8fe2522c331869d0eb22d5c5198aaf228e0deca5989cb0e720ba486e47598cc639e42698679228e1d642b88a208eb34f242b687c3130643541bd8a108d3b19e45ed8a370ae304946cf443b963e12a43e8878d06a612ec50f44398596004c3f884391eaa1a742b88bdb17be2d5c519843b13951d361bd90048877088c3e286bb0be6178c21d45718ae22fbc4e985ff147515c6254874d0ae226d451085ff844618fa2b8d40b1306524425486bb0f52198c50885710bfe088c21b9003156a178c6e6474d96b6273c51b85ff0f8a1f9c21b85f3248646bc1bc90c104f6178c2ec46cba1aa272234ec663228d10e658f8b27161a10e450f81250d261d046718a84887312a421c940b135910e611b843885972ef400982cb0022178c7c54589964616d459342cb97aa1fc400982cb163a3d542c48bdf1476137c47b45898fb64d6a2b8d147132d10ee20487a9225a15c413d854f0bad0f6e77c86f886c31c5455642cb97e20b2c857435f96be16d45b0418985ba08741ec960a80270624405801286b74b4c7c48d6683132eb40098f7f03122f2a187c767178906260c48b1d00261fc41878bc90d261d347908bc51c7234e410c83e30a2a10dc1bc827b22b219041b0430f83120fac00987f1234e074e00a85df0c063e1c79681d30baa3f6c32682ee83132c7400987f103122d6a165c4df17e106267c382e72c622aca009cbad087619e40c480130d1a2d4a009c18900260c3c0b287f10fce490c1ed4189802610ec0c482ca861f004c21d818906be2c620c4c6790cc6587c2af8fa103ae40d432c4013975a10ec0c483d90c92004caf9835b0b110b2e21d830f05960c3c21d8b2517bd0b2e1f58b2505950c3e187843a8b1346bc88784fd8056525a1afcb2306be2c6a21dc43b09f72084b16916d10bd10ee008843b002213ec82c43d98c9e0f6428192e689f700443f88bcf07d613ecb2c8bf489f739ec5e8443986a60d043ac811d1dfd) (ReplayFast.packedGroup 6 0x127c07f80110ae2092c233843b1d421622125c98304960884034476383f657fc459474daad227fc267435f8cce1a5c0fd835f025604c43b1874d0a5222ce0c688919f5a06ba3b1c5231f921714747474d83f61ac47d69553035d15c65918bf1146e580475040e78266039c1afc82f293e15c4293852306bd15c635695ff0c2e3aca1afc5291df908762938529072628ca030cb5517a6087428b80610cba51cc4e4406186be004c030821d1ff615c22bad3eb1f7d15c65f19495146d0d7e448821c843f19e446f421d97a6004c0308517043e2d6c5b0835f136a4cbc510831b1b96088492e8b5d043a2d642728570843f018428b821f18c62f3c32e950117d252744ea45718d121f5c3d2831b0266372c110857507be12f627984d0843f004c333928d0026087c2698bcf0cba12f451885710b6a4cbc4e444bd82663cdc26884cd00b612f210fc21f179e19843a6857193aa1fb48d685708e9b19849ad45638266555210fcbcf0ac6364c10f456380262f3c32e831b043a372c110950123162fda28bc01305ab199ca954107a6b62f52030cb5517a62f3c459865d020e018428b82d51cf2134c32e87690ac614544e482e904461d343b18ab08ac719743b4932706f252fc80f42d585aa19e400984ab0ac63de216ac6790026199c8a3876926ca047451a82d48ac7145400984ab0cce451c2b189ac946b54cc7d08667099e54ccafb83fd03ae00640c64a1fa76a2ac24d6c667099a132c09895f707f91da651a87691421145e32e8b210a2e350a459c061112319e446f80128dcb3674807410780c2004c33381330d2e041c5e7865d05aa1454a998fa10dc921968ef8b588dcb04cc266856389a6224216ac679264e045428f4107826613a45498f3709a212b402d8f5e80c30184a18806105aa041c53a85630dca318c1af851510ca51ac73348658b6a2f9c0f694d517cd1b965f18b5b14ea07b45f18bf109ca53522c4ca85135a4ec450f456380c2318c8578bd488eb4fac74744678496144c5948bfb17ee0c4c7c1443b9d9a28f216ac10706ae018463184f31b1a0b5430886ac85ab19f463184f31b19070613a827101ef03dc8bb4107802601840998d9f26e9034e08895f080eb1624594406188ce0184166801080c3004c03a80d31116119c75e85230a5204ac0c681470262149c0c7835721ce3e747f6806116aa041c21d80c72b1e45dc28d8e1121e2158c87e84750dca1c5c16a90b1219603a40e046e5ab0a4204ae08ab48ac70b64459443b913240741d490cb1836054c708424b947a497451c421fa15e28f2069cebd0026034c32785450999034e03a846706ae087c357861901a5087e04180850116092c43240d388ce1abc03a80131d7a0d5c770821f0a52149c44c80dd087600440698653095e12b40d994130136095401840d381ba199c26795f701a6158caee8ed70dca006424a83fc9daf09c460d827488773d1c7ce814d2039087e29485230a4e347c76b884f0876193c35782e305be199c68f843b0ca6195c2569565035a06c42a392070146087c58f4efd8cce1a5c427843b113255940d64ed7909e28ca766c22313a93af603a84670a4a00441ab90e716aa2c741bd8aac88cf004c333869717da01d42334eb391324afc06e446786ae119a5f6c1d5039e57fc23281ae88cf546c1cd411583aa50da03acbcf0026199c09985ef0d2e01d408a85230a52367c21dc4cd099e151c0d981ad08ce0154afc818c822b004c29286b10d660044328866b0be604546e587a90f4a1f743e082370d0a2d845fd945713a901d60098bed0a4614a433386970bde04cc1cd80c70876367c26684cf0a8e01d40d9443b8bde04cc6cf8237099a0cfc2a3843a97db004c33386970bde04cc6cf84cf0bca199c34b85e3209e48d48878eb30d5a19443268dcb17da1772759c6a72bfe147a61dc35518753a6e2f3833e9d2f11f43594e8387225074a0d487f81fe5062038c391069e01c4b14942710fe0c141004e7ba86639b61828bda9ccb16d45e94e59acaa38b42938e4f818e127a725c1fd01b938b6b2a85290fe138a60388e018a463a6a038c39125e638b418d834f2c52509c7f882f500e11cbe39794632375004e0098bbc8a0f03c40584013802651742834015802a3a5a6ffc0151c9d304e00a8c129bf3005472c4df5802a39926f4c0151c951bd600a86f49b3f00546fa4d77802a37fa116c015045933ee00a8e0098770054a4d49b3802a26ca547c015151d223e00a888e85db00541764c25802a4b0a2c9c0150b252fd600a8fd68b2300542c846e7802a1b9a143c015050d2fbe00a920e971700545c54bed802a570a006c015001901b600a806c97bf0054b304bb1802a2ec25edc01525892f6600a8f0897870054ae64bc1802a4eca179c01505e52efe00a9582976f0054ac44bb3802a56325d7c01524192eb600a8e6c96bf0054ae34b57802a557259dc01529dd2c9e00a8ebc964b00547f24b1f802a30ea58dc0152a892c6600a953c962b0054a6f4aab802a545a519c0151df928be00a94d093a70054a1449cf802a4df245ac0151169270e00a92a69277005483248cf802a43d244cc0151bd10e2600a838885630054158474f802a1d3a443c0151fb5217e00a92d48fe3005496447cd802a46aa06ec01501b900c600a80308f13005489b450780264c8c3f884a917a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5ca5182ba9b7b19c456e4d438122350a6cfc4a7294d364e1f28938978f2f142d78bc6846b08d43c4483f8a4620fc3584d7787de0c744fe46a386fe1a8a6a1c123000133de23381790a46147a632c13b0001318e4ff95688fdf1fbc8bb4c3b81fa37e260dc3e518292ff606382572a252fae3378a5e97d357b45f3c0ed03652f8eadc81450c2e113a5f0d5350271014e029805703652f6e2ab8fdf0796504a5e6c2fb24552f2e120823100612efe8378ba90af92ec6174914c87630de41d893352285070e68e89b303852d6e24b848f01b92cee32d91b89657137c611487390e64f3a594c2ff0f4d2c8e00c80ae964316cc6504b0d9f0257f48644ab389564122547c7890cb12a3633384ab0cb127f609a89fc8ac3126406e44878b42167c2438560950b55442664a7580b6512a51ec4df149128de2728c64946b042c0c54a1f89ca31824fec12d0061272e930900d24e926b62458bb0930743544fe481f8a32207c4e546e183fa1b82371c10b027119b633686e306f2498c173862a8a87079c2a142278636089c7ab817b0f2121962f98221058d1f4e18c8bd48f7318047b3474d8ce2196ca02431986322ab43a687d3163a196c43287b917950c6618c893c8fa71f4cb014945a7ee275a351d1b903c2260a18cc4d510ea0c6499183190d4625148598bce928b19c40098bf317d6530a351c31900262ae4559947f21650c6626a887506322ab43a68b1d0fb61a8c28a84f12ca9250e2f78d9e86332ab458e84d5002611cc4a1874d16aa2f3c87584d30ed211ac51883191392088c4a24769826617bc3b4494392862ab24c1d2390a99251684681550e75250e3ed90ea9167137c7a248658fce0e0c89f924323921454ab8816521911ee632d8d9a8b1316247328bce8ed3367c266476385f6498a2c4d46d00262ae42c487148e9b004c5eb472f83f620bc54796548dc73d043fa458980262fcc3718bfc8aa7184c30a80dc88e7154c54a855308e62c32240c6131f861204141455396560decaa68ab88a7b3e8c70d81532045149608892f2834302440d04363abf637fa0b7c6030bbe05bc17743618c06177c17792f10ca219347d78370843328e4030d3f713a1004e009887500c106265e7818900c22f545aa865d03ca46d48dc87d706f24e1410c8bd083132ab40c4801300c22f3c33392e114620d6e9fb89c8831324f400981330bde367c26684d32c062f520b7c18906b501860b780610a7a0d8432e86930e82398c51843618e3628da03ac3550de901861b0816f00ea0184559865d122e2ac450881e702421a4c381819b02ca0d8c54293fb233d0d8e090927686c3004c10f84d482df01d4a3a84d4811f0f7c08e941680e338a4038407596aa01d473c808f02de14f453a87ed0fa228c48d6870103ca04848dc832b03360de49aa416f97a601840478bcf02de24f2121cca90a4636ca0b7c65d06c246d43ae81e5075a4c441bc89d525e63c040b2811d2711023e5aa80751cf2023a095c7890999023e0308075048605bc32e812b02de01d40308243127a2f4c2da865d0df246d4335879b179a07ac8dd8379011e33da0b7c07500c2090c5f88be309ca05ba121cbd30026041c0308bcf127a19743f687e70fb2490c1218b2917c2059c6cb8ab6848719743f392430b6a4e1437c86390c76534c58e8bd102ce2a341b1851506f214920b7c94317e2090c5f1410789563e5c6d7852302dd01d65aa801300ea2f3c08384e900c2197426985890e5e1d340f2865d236a46e43ae837926224c9c2a989cc8b13004c08384e900c21d8c5e7410789a616245e784d30cba041a121c65b251501d6121889d00e91cbe4a2872f17cd1d360f5874c8ec7134c4a0892b0e9b1974a6e9463237116264148bfa8a7b018449e424380c2134c009807509d22f3c32e87d10f3e0d4c121851510ca287c2c4853d164116263b4837b0b11090e5aa93270cf20de412187690b130c4c3f391b9237a490c49581912b4d090e6de8b2082572d845f48947025646ea119c4cf1dee12bc2568243046600c2254c2f105fa037203ac4d300c2162403a874d17aa1974254474d97e22d6c559865b06f61ee22c4c5890cba1d345b089470256094a3a6d60116fd16268578bf08aeb459c139412b96522d841bd8ab681cf4bd43594061825639e40098667251a004c03080e7025616247f59427072250cc33386970aea39643a6813104da0abc0d781771d06193c328867d09960dbc63180110e2e14cc76f91230b8e38ec84b82cf22551d3626881b300aa0aba2c4c6670b124a342ba4589872207ec0fb81f10b12068c9c3919f06e6194460986ae8b1313343278e82825701840738391286630ec0098667251a018407383912866004c33386970e9a1d8c2c48feb036606bc0958131099213140bb8713116619441b784f30b8e539c73d48b3872250cca0d86af0cb218442e2851b16751d8e1c894330cce1a5c2c48feb01e20abc452921b026205dc2678bdb0c9e185c357474d81ce01843a682fb1fd51d36030858983f613ca073c06123b6039a1dac3b51aed15c638985dc81cf004c45480e68a2f0a045df4467aaa6063429486b088773dd40d8435f88ca55a2073c0e70935092e27995d681cf018400986670d2e145c073835f0c9e19ac33e874d023a04ac09887630a461a746d781791d1e134c0d384790b96) (ReplayFast.packedGroup 6 0x166e1178efb21363bec13b822f047a396408f8bfd06ca3d8c16783c3089211143e343c38abe19a41ee81db0b360f0c18d821b0bb93bee117823d023e0c1477d8087059e3e7e2248445093d3bee18282f504b649b4117823d1cb22f8408f86691cd60d947b182cf0aca0f748618bc92ab20c6c03895369cd7178c2344e59846e3bea5f0c11f0ea2574c24d4bc98e3a43020e1c1c321392d7e8e586910ca2132419d42cf9636422a08fc669069e047c16783390682194432a804b17c10b3e08f834f04d254841df411f8cd23f8408f834f059e09e23e3c49b0dc2127a167c11f1cb20d3c11e82371eaa02cc24d86e1093e11fc08f834f077208fc11e822f046e37f43e38bc916be3f5c3b782cf1bc63824709858b17a10b3e7b28fa702ae3e5473582cf1f3d3e9e76390ef059e43ea7b2d07d02ae3e1272cc4f109da152c81d4dfd87f20ffc1e685e31b4600b42b285db05be37f25afc71d083a45f4209802d0bba04e45af83b88f8f1f1c08f834f077e152c5e48f8f21d238323e3cbc91f1e13b43e392de9793047c1a78bc904f137f614981392aa92f2611b8f65261a39443ed84f1069e37f47aa86e107f2127c23d8e0d16322fc44a38bc913aa4a645dc4dfd823e0d3c6fe411f869e0bec17a811f1cb23f6c19c8723068215fc32a95591e7200746f6934d261a13c43ed92df0fa537b638e94110bb9047e183834f047e047c27887db1b1a0d9412d82f5060a0c1c7aa90c2823f0d3c348934b0a96047a6f3cde70b0a161c8794de7a0f2160c84147338e66379c2c18dec823f0d3c8e58651067608f409c94f706ca0c14183930d113a3d5401690cf164a107411f83f904b63f5c23f8fa717a2047cae087709f4f3e9c8f991f8a19f415424f50cd89e21f6c6c650c587f22c9c9764571893e11fc5f780cf0ae1430e24f95ff0f7611fc2d050c1a2fa177278acf151c7542f600785d68a4b488429250b985be0a4a855c5d70bb2021c389503b86a20efa7ddd03b1c76054c7dd50a38d4e19fa738c05907fd2eb60fe8bac838739c40e147338b0a1cca78acf5d029e3c52850c02d003a04e284dc277212f1dbc1dc5093a22a4baa23ec47d0a99423e90c8e10a0bf417c63a4ff3809a45dc09a83409f8f13241f68ff2850b0a147e3505987e2126a630d05918c1422e4fe833aa0cb146c8be93aea0bf16dc6354ee1a4423b843584e0d9c1a43b26fec3bf232e37f43a983bea0b352ac63b505581b648f2103c3390676015c1034e0d9c1a109c87750538192107a7edcfdb068141360918df38b5215446f9504989e63e5a5bac013147d09461288cd896d32da41f58b74a08b222437c504385c61aba81ecdbd0df12b369e18acca04735ec3424f419e82134251dc4db14753ef61f38fbc822b2d5c08a8030a03f041410650178cfa20fc32c500daa062dc27fdc52311c90dd61ba8871087d3fce142833a9e571c8c8a58221298924560f28914926b079449a4cfb8d9a41b208ac17b022a33ea78acfbb243e1b6caf581cd1eba38ec0ac903a9ddf487c08886db018a0734777491d92863c5211ac23f046905d6366921f022605d248ac91d122924d649a81ed12dd24ce49981e526f22e52142c65705092c663408588844f235c11343198d020c6228bc3910a2d22864508f2a8597135c165479d8b721e722c9c0270b2508d658c8234907f194441f42358bde08d26bcc0fd1af12fce0098bf29ca3196c7284fed895a535a5afc211213518d6a198b5e84a318d41284bdf81022f7a1f0c03b07c105a633881688bfb0b9c2fe45938036164a4d5c0eb13553f962f2965c9fbf07646384bc1a8662f02499c93303da25b248ec1ed1239247e090891e9ecb0d3c2ab823f28de3d947edc0591e713f5e36d86cd063e0cea58cc5ef16313f4e43893dc9f7f442470f8427220920fe32b883f1b5d3ede3279452951f19f45474fb58cae12bc2568a2f06793ebe3408fa38e2a38625fac3e907ce2cb2547cbf5151d3e2e117823d066e04aa7c4c14f1f750e8606683a09eff08f402c83409dff19f477f852309e20c6c46b807f151a4e2c5fa4f7993fa28bc1a04285863a27f41428b1a9eeb0e641cb88ce9b7336e43584f63869e195c2578f5f895a3f1a7a2d0af0df21394a0f4f4187be196c3f686f90f4218dc338856f15b53cde6bd86f89df70bec13c4cab83f655a408581ae91eb4c4447a4245994a16ac655423582663bec267824504693c861a7872e9e17014c784c2ad202d3c1e5fa8a8c95ab3be456a8af49dfb3bf42d796189e03137c6134eff8cfa3922565cacb09ae2b1a648cc8d0b56324277ec9790b5625d260ad3f713e9280e57e85ab1605116660a897508b2280a76fc47d08fe3952637d0f718dd3b362728c5c9d7b0d5c13b4ad195a216d45664ea1910e1ab20efc39d0406077a74dd2f3229605dc14780dc9cf719c4478c66f15f50bde05182f68303060428848e991d223c255fc357193918e642886390ce219bca248e7b157d3a0e6de88509cf74f3c57d4dbd8cde36f2733cc550a32317a582cb010b562c12579caf30b562bc2567caf309ae2b3a465c30704f209dc46582e107713996733823d045e3992733c339068204bc58d4e659ec62c6c19d46e7818e031406481f7074a1b9a72cc31d1d3538a618886711b3f196c3498741065215ac6cf87ca921717ac485823705fe)) (q (ReplayFast.packedGroup 6 0x15be3348fe1004a1c8c11e88d7045e1e24081955513fa3da418d807106ca05ac6f292e88207040c278441581ae0a165b18c9c820719a47f08102838f16245b08ab706fe2ffa081c025003e1514aaa812d11ae1c8c117823d063601c40818fdd1091040e334928d2bfd00960818071019603040ff925702d6040c0678017004a01c406580c103fe303409c84c9010e020446c8e6b093d040e081833b050a10540e34103820615bc11f8fdb0afd15be08190a1050a39c434887d3020642841428411a20e0e921f6d1031c3610cc8884285850a152c00f428587da0d0419d86570ca21954208828487db19a494683ec88e7204ca9d8b0e87db1b6c03883ed073a11ca1f6c28528b21de436d807102060e7412788ed11d2323cb1585510ade377c1f48bf515760dec5b2428589e2040e0c08102821b2b0c4a6410382063c6c081801f00e219a409683ed09960a142b88ab3021a379434d8fe10da5043600f8103025a0fb42658135050a15c491a8ab30cd23f842a6933b021915c66bb8d8e87db195c7af43a18022387c884842b22210a161f682848207007c038866909a613a41d0834106763ad4110823f063e0f7c3e986cd1fc20e7408188d30691040e6bd81031b4a31a21d0c01f0a9619a47f084c9074214d611f857e874304b41d08a2f066a01c400f84e90fa61b6c26484c5026a047426986690e2630e432c866b0cfe14d41ee8445073a093c48988e311da1974a018847158514d632c83d30b2a076c2ee82a704ed0e8619c8135063a04b458d810d01fe09e2086d5ff093e036c1498570803f01c4101810d0182235c1d08821181a007c92b80cf0196080c29a824f1f362134436886b10ed303692b906c95674fac5594ac3965e2b0c60686fb16d924ae0638258821b04340c0c5e525050436086823d12562c6c19d8181040e13b403882031927205c0b5447388e6093a58dc31b16360e7c649492b83024d2c4954c8f91d216b447649958cba48da495c10d047a02cc11f822f030237f4038820309ea4c8c24d8c8f132a2c6c018833b0216346c76390191fd2064c4954d1ba64613d468d947d1fdd346e666841d102e3832666c3e31a72180484c4995840600b409c8e1d0676194432b95550cd241b4410826904be031ca9c8ecf0436415c4ca4c8f999a1b32297cecf2a722a520c0c87503010e2e2ef8d1b0ba90606086822f047a0b3c3c480710a5e0c6c0168789191e11340c0838b1fb9323e01694a1109114be11f80710a5e318607c88208a5f00b436682030a5e41b261cc02d187114be01686cd0aca080c3348335192e1964630867b0a5e3e6c64788ce98c313cc0b54b6381ae03141864849830e3fba1b2c11125020dc20efc5b716c5043608683411e72012c03882030db613b40b5410d86720d040868d770afd043619c8341021a1c8c18e89fd192e062c09a86550ca2195c03886691092177c7308449088a45b41b286db0a5e077c6128c61018e181c7f985d715f209ba630c2590381212619c83410e460c7409a8849018e0a4c649849a90933fcc19c83410e460c744fe8c9700e2080c36d852f02d63e6c2798c610ef221244674d6d883e3bc45e44ca1a7b23ee264bc44d1565325632e86bb0f52400c6384c938caa304458d4245848a16bc2da8ca0991f21246304c878bea451261cc44d1dcd306e2b290ab231e187a608c44525d92f865f08c9697fb15942ee4be1987230446478df319252ee61f58c4a96bf321c9638c46919f384480e81531f391c7e38f8ca69093212446785a927fa31b2467ce6718e5212642485a918b921267338c94904301348bb804b06811e8e58c8bfb17ee2ffc3d18bf086930d247c847c7983630fa3d5c3e707d227623c9ca050b6e282a38fc97719062d146cd8afe8e133d747c48e3a8daf13e471b459b9b0a056477943a5a5be445492f909286a31c7c6b68427109200041a881931e050d4678b84271e310d3ea9184dd13d50ac601683fe845740ac9878e2680e308acae9807104560d441a783a528b20ac21d2d22b03f60d047859568856301c409781290456166c1a784e907f20d447a5922b05ae20bc0fd86d7066a3c240d781d50e26472c44e88950c9e1d541d28bc90dc20ac4467844907b91b5e1a88f4b245620bc0fd87230672466c15781af03aa40d496087ab0e110d3e038822b06a2166c2768b5f1d7108ae2cd80710cd20d3c27981fb105e48ac27881331d7206cc7bf86971f8e0aba01fc03f053a4b6c36b822a8dbb39bc36e8e908b373d540388f2108b3236424d4071869e01c21e1d5a11b590d963008792854757fc21f411f8cae12b44fe833e80e3047c0388ff3060a03d41df4071823e21d408f8e5907863dfc038886906721c8c13c8365063a2c6caac82f5060a0fb42cd407186ca047c1e1822f0f8e01c413b823f04423dfc1ef8e5917c219a47b182cf0aca0f2c1f6909b17fa20847cf831b2aaa08a426485dd04f6116458c89d517e22ee44a3865d054511667d3905f0cb616ec2dc84589f4f423c87c4f9fa42e0ee23e3cf7f010e0f341674071860a0bd412d822f07863dfc5f0811f0cd20d94167802d07da430c3e3831b00e23bee33f8b8a8f8f047c1e182f5060a0d941178f7f059e0fb401682a70b3757fc2b843c39cb2047c2cd8339068209e413a83650cae0c7409a82f5060a0b3c12c8f9f0785) (q (ReplayFast.packedGroup 6 0x1454577885f0d8e1a3a38fc01f066e235c038951d019a41cc2e7825504e509f66d8879311a60e7413e8ca30e3e2e741748d3486cb157c2ca8589003e0d4c038866906ca0e743e988d30fca130419b8333220e1c7401784ad0d2e163c0ed85e50bba556413943658abe15bc2ca801f00e219a446b831b087e13447c583650b3709543bb443f8d2e15142f180cd2bfe0dc41b78a830b96133c285843e8b2b19a4423807110420e7400f83530b1216542cd4821803e208403883530b12166c3348419108f4a341fc482180e2007c1a985890b3642841a6841189e210422c4c01f06a635ec2c480250df1203e7a6880782b240922b8c57104ba0cfa3f2c55f099e193c256941304ba3bda2cac28507db13c43ed83ec8833007c1a98669063613c43ed8525074a11ec38e84190b2a00149748d908b2f165c3bcc77904e5165e2af825515f2165c59385dc8ef300842d043cb87961c742c7800507f91b761f3822a8d93071c5fd8bf116c252e44ea46c78dba377414e86e48d1f23ec4d389c1141e079440345cf823e3da44fe459b9ca2071c4a3825316c115c6266864f29b50f0e2cd83c31b2910ee3418055087515be7aa849a8acf13cc3b444c189823efa026c499009913062608e15085a43fa260c433084a385a258c813108e16cc6c94473991e11cc47683e9094323a446988ed213e2224273914e882b264c8bb439f972a260c64640af8ace02ba1b2c13517850d368508e7086133ed42674285922611cc09184c084fb19742dc8e5b0b6e32bc5838d9b1911093e4bb8ca3140a2e740f282e90f9105b607c8c9c8203197c36440af8e26173c04290aa803f19a47f0801e805312c421d401f80520c6caaa801f06ca01c4184951f0cd202bc9468817049e0336a8e8605093d02be00f80292aaa04a4391823d11ae1c4c7328101063601c411f8ff10ac619a41bc836f051e02bc8cd928d102e172c1fc91cb193a193c186905307b902be014801f0e4608fc2b18101219900a6038839d0612007c057833b025200a43668383019a3994060827d104215c434740cd803e02bc19d813300520ce411f919b0bc60fe41178ff1020215946b6884d00e2007c057833b061200a419c919b0bc604047f88817047a04a43488415031a1de2014c01f015e0cec0998339047e08847f88071073a04040148e65010a020406080cd01163aac1868285069a067a014c1290cfe04cc19c823f1ca201c408e823d044219a401492251e6239341cf834d0fa21f9c35d878d227e1ea443b816d1fbe4c7463a416d98ea4c745af40af803e040432a816d1cca00742b786c7063a0c7c7ee81010caa05b400f8e65003a08dc58d8335061202bc2a481b2815f3c2405780ed09411de62a588908ed71754388c47f0fc515be00f81010caa05b4732801d03830c740e0434d8c7215bc7ef8f010fca17d41a646c7866a08dc341c31f08762c6ca2784b1815e03140c641c184ea07044958820870b071c1c2410180e20c243bc801f0202158c18d95552a3e1b6c2788c92833f067c4fb4101803e040419d81330ef201c42584101863a0c243bc801f00e204047328083010217bc42781af066a1a0c06680c10ed61df4835830d04e11a0e04580cf019a03040438081010a0e749df8ebb0efa0edc03488e32baa152c88841018ef201c434186c7020212c2363c6830612007c1a0820b04be4efc1718029063e1b34309889920d91a0e3bc801f00e204cc258c7db09e212c21a6cf0116560d343f2456f8ade234a258c39d0706438a184c8d90611103e0bf84b1089a1442184c01f081e235c73283091b46126a302c0db26ed0c2600f840f0ac64d2c184452f9a020b949bb43098cd24a3433480710d06181430083092a3a1272184c40f0e4608bc18d86b9003e158c99184f500e255541b2823f11ae3afc1b88ecf1d36068c18495390a5e1b1c54c8aa7152e1c445504683a51a126a207c01f00e22adc207880f0bbe159458785d51fe21a0c4854b0f803a00b40178da30bbe0e2c85584490526031c24e440f901e368c20745378b0a160c84244a1818e3272207c01d005a00a4017880f003e01c42b284a10baa2ff42f28293018e035c06d80af081e14dc7ee4ac38e2a2b32250c01f089211340168d690942031407e904a956f50c4732439f8bc655f4acd8e650aca0e7c608480f9eaa203a543c0c70192187a2e7c7130b9e170c0668c1a871715941c5480f893619a454343838706203a543c62d0d2d103e102904a868f19d435083470ff50e0e2078383150e2c42559d64f2c9a59424a6cbf917fe16ac5f948478b6616e461e47a3838e1e8a3c5d18d19451dd600891128d070f4c9df44c191da234c23987750b720fa4260878b0f1a1ea43ef8ec50d05204e4098847188121de5a28ca3173a329ca988c9e90db5904625477591a6136c239427584f21dd413a486b8c9a0e2a426c44d09620f72423c3e507d2305a409c3e707d2301234dd2b718723de22b8c54b049d15bea218e1906fe1f92122c24519590a1647688d324ba23a20f3c1e703ca2e620cfd0b721a60a64769401f98c2007a081c4e713ee302c0cf8966804b16e42dd8c68803f040c34886691fc2009418d80712aaa1c8c11e801f020613a409c810b1fde3fc406b87790509040e012831b2aaa0d94391823d00e2040c2b7813902163fbc1b881cf02d5) (ReplayFast.packedGroup 6 0x44ec3ac4351826644ec08e8b9b15fa323461f86711daa2a8c8ec851511423202012c19b004a0c36099811d12220c348758af0861b4b64611427d8cb609f41cf419b800a066c1868723047a0c6c1bc83712aaa042c1b7829111ae19a41c286e283370c6c186837906e20444038820306de0a44002835106ca066c001826b05d60f0c50188571921066e18d837906e2059408e893523f6066c4b2436586360c341bc837106de0a4413d802506c90e860f2819a86cb0d4408880710406196c002893306ca000c110826b05d62ec450085af07850d9608e816523f639cc0cd876511e90d460388b8700e204441a88203000a16d41b2800304d60f0a1b2c35106ca0c6c46b8669021604d41c2ca8f070736f401e4365989e54021a8cb9510ae2a82186c071061a196c1a88365126a46e21b2c65b0b6a46e438a891486a3196c49991b8861b01c4186434d92662e5455084e5112d0c361868aa5153e2a842729500861b196c8da87d722be19c41cf883b172d0bae12e962c856b07b40f28970850b05541d6427d83da2cea119c0911379089e3898a8c844b21a409a811f1fa1079e0f38936800b23640024209941208244bd40059dda0012105d3d50eb908260f2876083f32814a2b8b9c83e716bc637403d807a21420e3cba316da0fac9a7411583ca23ea072c12313d5038e071815f02aa3682071cdc502ae3dba06ac40b01b9033632784ce816b157c81b8af90b3d00fe32e8c6a807b287c76680258b6a3d12007c55f0b35001e59585b51e0100162b78007031e007c1a98005002201c4193800f049a09b41358265016a205c06681b30362000c19f81f303f20e7481a9177009e247444d847320d2441486990891da60a7410487ab007d003e2b78007003e0d4c00280710cd2003c066884f004a03541178237047a0cc401e81150cfe489206ac0cd0006060401e40af8786011608881ac807b0e741ef8011094214cc1d089ff2ae50096003891d001e01c400f8353000a03347c784f10749003e003801f06a600140388337026604bc094800f004a39c41fc83d1088a178c3888da2801f2c643e988930416089c3d3828b0e26179416c800e804b19a4a9580070266007c1a98005002201c4012839d08e6387c882843109e24442012c129025e04cc00f8333066e01c446b871303b609cc38b86b906de586c017852f0c0a05fc8484007803e0d4c002801100e20c9c01280cd015e0934136826b04ca000c1ce803d07be013c29984a122ee44248348d4d1da6434c8448a870412001c06a8774807b0e741c190691a9a3d3476990d321124414022829d01ca082416082250e161b54398803d23720baa057c071003e0d4c0028025019a02bc1ef80110ade038c29981c7073a12841d08e1f0a96203a0e3c01f066208bc00283530cd2235c7aa95fb1df5038e1ef80cd0022000c1ce84a11c3e3d3429983a10a96201a066c7a31dc61f4a057c0af0102009400f8353000a01c406682370bca000c19f839d0caa08cc14284c11f9a11ec3f140cd815e009400f8353000a15bc03892cb24b658fc2f1848d003a08f43f184210006194c1ce84cf050a1302057c005003e0d4c03880e3004a007c1a980050ade01c433480af06363e3c1d2843f09e102be1ce8f8f074a13042a582851226133c7c08351095e062a012c817003e0ccc19b8353000a01c401282610e2e02bc028925b0bca0ad2057c717002219a490a806901c6071c1a6805910d2132429980af246a033435c88e3074102be2f1845b015e176a0e3c717251a071c066836f11c613020e3c7170207104c5e44025803e0cdc13980710cd20092071cb19038e2fec5b08bff17ee251c0f28dee804b4a3434b80ff01c60eda002c56f003e0014126826b04ca009440b81b3067e07e4328865522ee0074a094025803e0014132826b04da0d4c038824d016a205c001824d22ce157c0128fb7099d00963e9839d09e20a143ed911121a23b448338025053a1e4a002c181003e040c186856f128609f442780050cd20d9411e825d06620f2c2d086150c2622644ff81b286cb0d94081830d0ed215bc13e884f000a0cfc4348651063a10ec1c285451fb90e162af884f003a0154a0981b304ae2be444c8ded1f850d96038801f02060c342b7894304fa213c00286690636000c117823d04ba04541e585a11fda185430988992a210c360028f5507f109f600f8103026619a40978333066e001473883cf24de0fe40388da304521de2002c1810009076e07f907328aa0c32002c103123a007c1a980710416001420c839d09e21f6c1f688d3004a3c52002c071003e0d4c081891d041619a419b833309e210441d283d5082e0f4c2c781db000a581c139420b9ca22c641c2419f884e3ec2081c6692a560d943908589003e0d4c03886690d92040c1ce88d30e6a09f432b831f04164efc34b826115f21714773819e84fb0d942b78595003e040c23a873500e20d4c2c488d3073a1b2439086690ae2151419f822f047a099c12e85a10d2e4a3482785c71b863f740cfc27d033d11d62af80710cd20cdc1998135025a131c1e585970cb1040e1b2801f00e219a418d87350206000c12e85a10d2e178c2e380cd06dd040e00f85950636149446b807106a6162436483650e420f7c08e8337025a132438f837106de059414782910b9e57fc424810308ea)))) (q (q (ReplayFast.packedGroup 6 0xdd438982910b9627f43c481f902cf0edc20782a3133d02ee08e8a350942059c29a85a901762e8a29ac977173a2bfc64186fb1689059e0b385078b2a02ee32e84af03ca259a059c0b31dda02ea0c5cc75028f31ac2d48c70817701c41a9800f016202ec63a807106a6003c01f81470b522e8c2cb8a08828f2e742cb8a048177080c05d8535183a282c4bf8d7f01223a4a05dc2030cba24cc68240b39dda0014038866901663e0495b84ab0a460ebc747807f089a02ea059ceed06a600441a9800f18ea3bb405880b311ae000c2928f8b04d6062a059c669000a1a5c2d3865d001e0d4c0388147067e19446be85c681634ea4283876d016202cc13980c70b7b006c12c418b8a960f0a0a3c25d04d608f4117800506a6003c038814703163b841e184198e0a36e20c5c64f099e413c1fe86cd164e062c5fe83c30be61a9c0f08418828f02148b98dff01ae16f482781470785171e2e38167938224dc5b68b91162e059c0488e848b8f04548da84af06f21f041d48e948b4f01c41a9800f049d168615a91b906f20dc40b28e25271225c22cdc5290735165e15a94ac8b2b25dc0f28c8312ee2d146eb8afe8b1316242c7cfc522f636e22c4c6cd2646406a239c4f10d39079e0f389c0840b059499184ef1b2207840d28205018e0a4c74e84731711089667b8dae8413277450489eb1be628120c3c18718e907e6001831b11ae19a41124187823a130472891b50f8204541bc83710216061c75886b30be608240fc87c52cb227741f589ea822b435408a91b88a6b2e248da87c1226627da1f7c3ef0a6914be149910f01ae036c30c852e8ae3213c34141c7973a071c5be456f856a12ba297c5390d6912864bf8b4d09422e9a209c5c7082513065ce944317462db46f98b7c895f1a4c8dc8765262226c41bd89a683cf24dc5b681e70341128658386fb191111d62eb85d90aca113a239c9b10e92269a20cc419138226c44d388fb1bae27ea20cc419183a1d845b6441988321d8463a4419926e2a9c58b8b9101221062225c52d2a9d112622486170ba911167f28051068510fe6c48f111b82053c7b5400f83023bb4007441982ce39d2207c6d301b236ca1eec6031e5a0e2e17786ad110e3e1a007c8d9001d0e161b7822f000a19a40b7838507b90b462ef82d122e50a362ef86031e5a04d409687130baa42ac3918071192e271422589fd0a5a0a3461280dd01f209ba0cdcf2d03350e16326838b070a359a1eec16f215221aa1a8c8d7081e3992113d2b7044d094e31b8994804b17d4a2b400f801e1a04334800504a6235c18d8723044200942b18e65061a0d44002866904a60c6c46b800f004a399418685631eaa18e2012c005069a00921a8cb2b1fbe001c6de92b4804b094c18d8005001e1c8c117802511ae08f41b2955506ea1a043348351025a27f43c48697151e1c4c2e58d8d076f13247c783dc86a30014129800f0e4608bc01288d7047a0d94aaa8f55063619a485083510c71094e0028025001e19a41298697082e0edc099891d0bde0cec827843a882f148c743933f1cca00bc00e8fdc87db001403885231efa392473f85bd1bca193c6fc8dae875f0e7c1f6425380e20014129824b8cfa18442af83ae804b092c002867d00e218442af8681004a0ebe2cf86110cfa3ddc2e986ae849701c4340802504960eba1ebcafd0b5e2bea1d7cdbd10a224446278acb227627941d7838389be2cca16ec66f0ce22b3a125c681004a00141eb8681004a092c16e800484971a0412583828827582c35743838d0200941c184ab18724adc002867d0abe2a3418e89fd26e9003e46c800e87a7177c301816f0c9a359c2ea83859f0e556401790a886df0014796807103372714296852b0335003e002800f069b139c00942539b7a0d3459e86f91dfa2e1432d825306f62b6a1a6cdbd0df2090e2da8c6e820f090c08342dd89f60e0a08fcdbd2c65003e1e98681001e159c0388681001e00947aa83d3000a047c1c1867d0abe2a341999048823f13ec08f8933069a39cc3b28385216a23c4428411f8cb60dbc661400f87a60b74741831b11ae0014334867d0abe0bac007811f0cb10b761e980051eaa01c433482dd026624742f792352bf6518467b86511b9608f401485231fb90b7616e83ed8a4617342558c390a1a405c1f695ff02810fb67c08b0d246a0ff406b8b6304b229d216ece830cfa18442af8f7728ee14a41cd85d305ba169c81c835c87af02d41c143d3800a1a041db85df1e5a1d9c1e983d7264618e20b7c60302de1ab21ebc86f076d0f4e00283b71e5a177c3b3868109261f6c31c43cf8d0216e43e943b7876e0f2e59590e0876f53fc78086810b6a3e8a1d7c37b0d850e7e29185cd09b24024971438596262d0c5a083af135d0dbe33786712a022c0a05ac67d0c2202d21b2c52327163f720c1c18306dd0d4633e827d8abe1e12012c6691fc200920cdcc251f0d00960cd802504f90c362b2867d0c220f5c2ce427d8ac64c8caaa8723044220a499194c7061900960cd8567000a009400182eb04d608f411080710636066c46b827d227618e4a1c80d302f628bc3898c111b4613bc81086171b2203f474d427d86a209f492e81d9298d09f6488827d06f20dc41b78111051e13bc6c88fc518750d4662794c721d62a8200ad5ad02fe005432c4025833601c401283510266) (ReplayFast.packedGroup 6 0x166a014c005003e01c4125401f9eaa00a400f80cb007e02c418d80291fe21c8caaa800f047e04742b1807106a2236405d80fb1ca2575463a82e90d761024a588f2a816300a400f86691fc23bb405980b1001e01c4083811d29160602083ceed016200a400783410442522c6358c0b18520fac0c540b38052007c01f8029082e19a434b85e5020e04a4097811d0bc23f84058807101660ce4328831d08ce068408681af1af236e2086c0ed055e09ba059c00f0442522c72886bb01661ea445f8c6b0666400a059ce51016631aa083c33b068208f42b840b1807e00a4038952902663ae42f78235000a08dc19d95fb0876060c44e8567007f00a400f8459005202c4391823d045e235c1b2810d00522274058831b005255541ba827b0e463fc408e823f0442003c0388669020e3f8472880d3002200fc05986bb0f162814204912c820f041c086c029003d041e33480b1063600a4391823d11ae08bc3c49555025a1c4c32c82cf06ea01c47f0849b0d2e172c0b340b1805202c400f40d390263f8a065c029113902ce3e886bb0f1a1ea42b9863d0aa212fc62340b1816200a40658335063a0c7c05980d281cb2f8c1e68144819700a413f80b3019622740c340cb80520d02059c0b1063e0c7432b80290d3600a444e80b301620cd409a8029038102ce00780b1063a1944014827f061e14bc0598341044231ac63a8147192902ce1f78be2816300a444e80cb00e202c477680b3033604740148ff1001e01c405d8c7501ca08f470386e3040e36bc101932309de0ad4104816b05d209a480740e5801e00a408e80e526460672072c5e70a464c5c069c139009609d2059d48b01620dbc038800f00523fc419e93a9019602cc7768e51047a08bc05880e509a613bc0698e871bd21f443f38daf0e02490c0b289671b2e0e840918ad281cb003c03883ed04064c8c07240cb816200a47f8800f00e219a42558c39256e3bb4065811d2c4604b409a8a2f044e1c4c33c81071ace1c5c1464107875e080c0f389f712ce041c60540cb9dda02c4014833d1f0212ac61c823d07f902c60b780b11dda00a408e800f00e222747288c6b185204343e893d907d64d42058c16f026a04b40148ff10cd202c48ba8679098a13a432c871301960a04a5b40b19dda05bc0148ff10cd2071c11080b100e2003c08e80110026093c902810c838f00a419c416f80520cf411f82211fe2003c334889d07a6061c63a814702dd061e9d4823f00e2003c1c280b318ea259c0f282a282df00a40c340b182de0b440584187801e31ac0c5899507be1544473830881a72d245978b39168a249c8268b4c807f39440e38ba6805319a47f0800f06a600fc014813301a6061c002419d98d6302c3de8c288303394499180bb276a2f8208ac4f11ef903ee6508c2881a70674014c181007e01c401481f901a60c6ca4740d3807e01c40fc80d306a6003c07d8221047e09ac08a88d906c503ee01f802900e207e4069800506a6003c19f8657063a112c08a942517d213bc9918d9101f608120fcc029007e001403881f90006060c19f41f9807e00a40028523267e213c117823d1fb9060e291933f0cae19441124029807e00141a980710052060c11e826b06623bbc0fc94ed0ace4c8c27792e51b2107e601f8183047a3bbc0078353047e09ac1108029000a19a40fc83d306c713bc9918c6b03161c24199cc19028e2ee20fcc00f06a600fc0028669123a0f7c1e9818b98d6062c8c6418380e20d4c002803f0052000c19f8651063e04542c4858f17cd04561a98566805300141a98029000608fc135811509e2004c1fc8f8f0749045601f884f0052000c11e944f02f628bc135823f045e149418d80050cd21a5c1a9891d0ed20f345c583d110ea004408a81830a8e0f0a08ac36b21461772014c03f109e00141a981f9045e08fc11e826b289e00a40168363080204520fcc03f000a01c419f8651063e119c20c81ac830f13c40c341a184b21dbc821403f830200fa0c3c01100260fe43ed8813223504562088012820f0ad40d040e58166302c4b382b51d223c7404880e4816319346b3403f91b201c41a9800f007e041c08e83330942394405d80b1022a4c8c2d04115822a0d4c01f847300090456038800f06a600fc083811d094202ec0588c75066600140c383b7022902ee2608ba6816301c400783530162041c25080bb007e394408e81f918ea0fb4269820905d2103c7d944a1820e067619b92f6820f0d4c007803f016201c47768e510166041c99181f909de080c001852504d63642083ceed007e02c40388353001e00140598c75020e235c0018525045e08f4135826706ca04540f28d8905d223ea08ace51022a46d43f6869306f21d743d0870325e64c440b289dd141223ec4fd8a0513d657543ab819d08a63a92083c00f06a631d4058803f1dda041a207c2a3076f07944bd85a912ed0a8e72884ae820f01c400783530166141c002835308e502ce4e0893716da350c5be403f81660cdc08e80b100e20d4c00792f7020e00fc0f38c75056a53020fcc56f18e9079e10181e6820f02cc19b92f7026a04b436d8333016201c41a9800f000a19a40fc92b70b9a148c08383af1fba132414887770022004c1308265049e01a44ee854b0db907e6334800501661a5c19b92f7026a04b419980b106a6003c03880bb11ae)) (q (ReplayFast.packedGroup 6 0x4bdc02a8189007a196c62e896315b607ac9cb8c6d237646dc1bd82e7167a1e9c7c389f1100a31a201ec189032202440f492f700aa532c01e865b18da2b6c0c18c6905f216bc633803f059a52c44f842f9a5ee01541014183862222b42ef860303063a24a1595a309a604742668c2283d34bdc02a8a5c81234bdc02a818901222b6a0c8c05525ee258a0c1c6530305062601e92f700aa2e12047d0af05ea023c6e9411f80262eea01fcfcb007d0246338885109a6196c351405580aa000c048811f031216d46078ac1148a252c33895a4831304cc08fc0550122000c08f937b032207a4714803d25ee16d49bd8189062219c4340830b27ee0be46db81eb1c8621b44f4962d1f9609246ed8b3685f34e9c4ac41898ce216d44b78db7031230da0f4c5b515a9064601e85b5170d047e04882f880ab02440f480550b6a302202ac1e9023e000c186830f265e1c5401e899900aa0c24a368190861f07a41868dd30e2a24640938aba861b07a4001871514250c2601e830883d30be497b81e38b722c620b3c65b272e0dfc8b081e303d2059c8ea82c508ee39da185c5b50cb63e343f691ad23620c2c5bd8ad127f22562185c3eb2642202425b8921118e15ac9d0430980aa00fa17cd2f705ea0f9c58c42f58cb658cc31b8884859f50ecb19411f80064bdc340811f0b6a280c5388efd1df236dc43681898622367a048c03d0bbe4bdc048808b0b5616e40c482cf176a1d9c5dd42cf8b7216ac0018bb507c60bac18c8b51155228b414582e727b6276a0c4c5b900064bdc32d82cf03120f8c69c82eb06322dd413d828b086e0b9c17c4189859e16e401e92f70d02062412742cf8b72000c01e92f70cb60b3c1f18d3905d60c6413d828b086e0b9c17a82f98fda1f448d6878308aa15b49d0914d132d0bd650893e114410b3e2dc85ab25ee0f3c59481e70b7216ac0308ab483cf000c51c40918bbe000c1678b29012251b481e88150ece079c52340919652177c001946d023e2054965876701221c5450e4191948e2b145b7894f166219c4188837b1c661fac0c891ce859f0b3c17f811f05d7177c75642cf999a40f2097c4e1174900f697b803d025e000c766865b236a21443cd863b0ce20b3c48f91bc85bb39ec66c42d19d9a0b2673d8850807b04bca1782c9025e4bdc85785b5040a3be401e42c9a5ee0b246368f8d025e4bdc1648ecc859f24242a1896d102229aa164c12f05920b3c2da82d1051a287a168c5ab0cb61fb48d6812f25ee1394001896115e6398c53642cfa8da0b240978a3681231c544d4809112450b2685785b50b563e3415a82c9161205a44c042c9a5ee177c3dc8b0502d225f215ac003150229f4146c5df0f71094632d8e2482730f9c5e2412f800604e497b812f04a20a342dd8b18851b4bdc6344251a6f616d44b2871b15bd04be97b820304a204e4097828d25ee374c08e950109a63d02097c00305aa04ba151c00314c104be77c8a6126ba1ce4375812e84ff5744344425180064bdc13f82511f5e5402128cec91ba6293c26f8250851b000c140d43b0df109fe09c83da8123088c0488e9e84fb0c1417a82c901b909bea918b2b265e28f209cc3070272177c7c38f670c0249c40b2c4d30922177c7b386070116126406e81f502ca1d3c2a64165860e12442ef8f670c0e059209cc13904de180468e426f84de04e43048f3682cb0f240b283bc84df0c1c1378f3682730c1c09c8d731aca1c5ca514139a08a09f409c860d0932145a09cc307079204e41de427da08a0c1c137c4990922145c35985490779094e2668a852c12132a127c681129a16e4590410d8cfa0432125c55f087108fe2b28448847b15946084237895a3da211ac0830ac108be4178e2c80e740cc0398fd4844f198c71540f181e22f7a0e3d4a5038d08960798fad02de0064aa94217a56e5492104cac3215d081e9cc86ac840b074c7c3860306060be41858bef072a1abc97886510c8a217c296919f07a5080ea6586f881ab20bc29080d480ab0a2c7f28055088a006400e8f81040619549c08f56840702f4723844e83f3094c37c41e7a65e277a0e3c7d703831a149979304833b3754213905c83370b941de418b8f9a2c941dc41878c4a11542f995aa83070f642ea4181964605aa0b7c1fb114905ae0fd8cab2095059e32d888c82cb07d47254147abfe06120a2c127297a56a209cc1f5175904d651d8a5282671c5455e40559fca01541a1412f931e23e473189a4825b02749b3410d8abe10e4086412989fa085a086c55f0cb23ddc281835c820f1844adc40fb88fe3a5a065c44301b902ee206944e8167186430b80dc805300a4857407f8726563a014c2dd0df1007e33e85e50c2237347bb86af09060e54298401584f61f3a007cae10cee31c2002c3950309000e002948b003e0014014831b11ae19a4001800f0b2204bc00a86690052007c002867d0636000c46b800f0b2219640948133096a00a418d801f0cd20c32007ceed001e007c002867d000602cc03f80bb264600a418d86690abe184432c8407094e30a463593cf181502ee00f8eff005101fe014831b11ae007c03f812d1e0d02ce014831b000602cc00f8669000a19f4850827c816719a400f802911ae0c6c0028003026a04b4547829106e9000e00f80050052555417580028163443c357403f8c2258ec7bb94770512) (q (ReplayFast.packedGroup 6 0xac213ecfc50ea5011e20f841d0192011a137cec31aea109c760419d833a416a128c47f275d091623f861e847b0afc8f6423783ba21542fa8540844b135c128421d8a363f3420e83d50a15086611186e8840b08dc58f83f3026213420ecca7f0b5229ea0ebc71d0e6a11a20e3c5b70de504e62b4893907d604e202bc057048d06361f483e716c904d6042895c8127001c0c680a9052a04d4310808d031e1a042b4800305fe0bdc71883a3073a125c18c85b906ae45dc70890cb1d96439c16180350125063609a8497000e15a4001818d011616e42d5831903ae157c69c81c708be05dc0d781cf2b7d075e10c8ab4831b04d4249942f04fd05961ff8e71296905262dc932e826b02343408569163216e400183571a924a32053c24704220522046c00300e7001c04681fb00e604d42dc86810ad2063410295770bbe059417583b12525023603981350b5616d40458007011a0634102846b1a3a029c2f98601050e22240f895c506f20e3c0ec9143056a31244598b4a811b04d42d585b9031a177c1468d1f011901ce0398493031b04d42dc856916310246130859e80e704d42dc808b0ad2024403981350b724fc42d5828d011b255c4e88ab5276228e2039c1350b6a287c09a80730b6a1fda039c1350bc6001c045838700e602340f881f7076602cc357408d8bc60e1c8d48d1f0b6a022c2b4818d0d5e184463740738bc60e1c68f808d0dea0ed40f881f703ae178c8d480730771075e2f191a9070e023c6fa408da84e02342f183bb235206320dcd1f7077504d609a88a9037104d600381b90ad204d4112821d0be23f041c391470c9608f48d491490152402c0d7810b048a075c1de4245aaa6101c3558f32847b0e44a769421283626b435742258ad209bc13f41e98a56186c472418d87220e540c6809f011e145a0c6c18d0365075e1c386b10d5e075c16c87f0826b15a400381b9026a07a410ed52503ee07c42f880a905f64d0c431828901ba110cacd8bb31b464f320f4c007037204d405485f103d107e66d19037052200c20e3c5530197178c81b85d5051e032a09ac1350d0209fc0e39446831b06bc0858ba9113606320f5c4f51abd04d600381b9026a07e41e381e70a8a07aa0fcc00703f6178c946915b0c8a13640f585270a5209f493185171fd6027c0b541eb905e12542468bd8826b001c0dc8135015217c40fd81e9aac24d0a09ac1e9000e15a413f84d31632136c09a932f13d219b44f6413589a604d43368a5683d3124c0dcc1f904fe001c26981b909ca507cb1941b98372079e17d81fb105e59549318f7d1fd608720dcc1fb2caa3df4293852904fa498c7f5822502d506260f48b56830305fc81481311d023e02078c16f03020632053c5eb0dce0a2c15b408f8bc602cca1f4073a0aa01b445a9036800f000c0034061a212162c84440078502015432e800700e6029c0308fa5014101860538073011e018400385b501e258b412489f527461cdc3a1816783ce5112078c5ab0b6a0b3a053c08f00c24dea039c08f050201842b480070b6a285c50181911f962692003c08f0ad2018400385b5050216ac04580550d025414053807303d60c440b3828b01e208f411093a10e6e1d0c94d81b9048a08b4191818883730a54188837f275a423416394a90e7606e42f982c508ee03acad788c322a9059e2da8a0d0b5616d417c93f7104a209c0b342f9a7ee23e20f5c073014e023c2da80610b5607aa039c08f0ad2018400385b50502022c02a8a171406064403989a4832316d4111819083d72114486884302ce2a02053c08f00c20a042d585b50116001c02a8a2b154a2e849fb89bf00e70a2c07880a70311018604785b90ad2004c140805500c2180469c82bd0926001c02a855f080e023c2d585b90b6a4f94124807305f219c41818309128a0c441bf91a30e321d140f5873927462732184c949127e4e0c4a04303920228fc418883302cd0be632e8ab9122e2abc55881eb0a324702039ca21152a4fdc4da4061800e023c14082f90b5616e4045805514722fe455a837f00c22f743a6849317c90186039806085f316ac2dc8b5c814f08f40534281811e16e42b48318814f0c8c11640a18bc60a2c1a180a7014208f404089d3178221c47ba80b308861762078c28b0f4e0d0c11e8081014e274c5e0860501e107e6a5287d7204507a61488bc0800f000c02a81e90b72001c2b4808b01232c641818d1d091e125c3038319164a0a2c31a400783d2001c2b485b90025001e0f485b500aa001c04893f118ee001c0f485b500aa02449f88a1f1f1902460f485ab0b7216d43408569050202440fc82eb851a2532167d3f7140d0a063408f8d14de511c9fb8af683f338d464c400780aa178c68f81e90b5616d402a80070122124c5408b091b6e3132003c1f903d215a4a5287d7000e3b720fcc49300a907a6001808f811e0a0402a85f10d2e374c4a890ae83cf0de4166408f83ce023c16741e785024cbc46492a91172266a0f1c5f32b5d01ce22380bd205a194c03940558ad201520c4c28b2b5e18547e94055800600f411080550a2616e492e81890442078c2894189807a062401e822126322ad202ac0550b7200f4110925d26f600f40c481e68323196c3f691ad27422b7a0c4c2eb1a72180412d93e4830748d4aee409192fa0a344c04055807a08840fc403d8006) (ReplayFast.packedGroup 6 0x36bc324952a8677498c07d82f2867302cc3c843358cc21f42199c45100790cc6255850d1f024f8c9b943298cf6237a193c14b24420ef2161c42d00610abe6f38e2084034c8c7a141d983fa07d403f86bd01b905d636d947902e907460018a1a839b243c63241bf8246048450a4095835e11c40798094836b395407880d58c9e03520d4c24d026105762d685b71605009e03f802682a3155c2bc92731615009e2ab85e1020e45cc2bd4017804e021400b8087048e17942ed402f805e0074123410f94e20762070d59f1c2503361bf90468177148c7e482e50d6102b62a49542812b11940df8fac80bf13dc8b240378652401c02f8de306660ca480383270a9600dc1008d17294240fca3e4037831e0ca4803854b00be345c05681a31fb2460483b8e8d006e3a8c02f8de3006a03841939171094641fc23c8094815b0ca4803805f066a378a02fc329200e459c02f88170a9602b425e84f4815b152c27680cd2395017e83e8329200e0c9c40b91771e5200640a8833080a304ec09b810f099500de01b84651a2e1a5a01bc05f0652401c02881a91e520c9c68b824d1bc6057401b907d0f3241e424e849b08f211fc84a907b2106420483885831a05017e194900700a206a479481a51a2e152c918869720fa02ec0ae8de300920abc13840518652401c193824d1bc6017c100854b20fa3d940ae80511e51017e1268de300be1c8483b8329200e06d40e581d1039e07347ec907f20ea3e1403d814f1e5234ac056907108a2117c07482c320f60f1423792b30879014602881a91f5601c48ce43359e52053c0a58f84821304241814333a0fa3d940ae90bf1e510cc685d8f8486530ca46f183311f0a053440b8f2886630ca46f183272bd21b32195c0030275025604a907a865301bc0f081591e521b6c3b8432781f203fc13b431f99de1a5a18ec67706fe17d4823431b8c8e101a187c2e927590c3601695fb1f02113a185c67b09e10c2649d8c130a7108b69a1936b045902561e28453087a1b4404a430389922ea216dc5b70b5a29e20ecc1d905b50be600d961085d7000c53142db80062972152c681011a0d5a14fc0111e8d0a0e0fd92630dfe06ba114c2210f2d08161fa857e822f196c34993c50df101ce39c878700e500c601881168303046491f403180623c3c5e740bf8bc2466a039c32b0c8212ea018c03117a215a40098bd7101a01cc58e80bf040a2f4c0c0822326c2272c2f982e71c4506060188bd10ad2004c5eb880d00e62c7405f820517a606044e4420586fa198464341818ad2004c5eb8073163a02fc2f58795155a17cc163936d04421fe43ff874b0eca4e5205fc0730ad22d543e98073163a0c4c018856900262f5c406866117a202fc5e985f51f06088c1aa89c926c62bb205fc0bf0446060205fc073163a0c4c93087370e8602fa0c0c9c906aa070a05fc0310ad2004c5eb880d06aa0c1ca3293b711962ab407a837923ba544a039c56900262f5c0398b55017e177c556837f0302272411193fe83032ca44328794817f15a40098bd700e62d540188bd117a616a42fa8f9913920bac0188bd10ad2004c5eb85f50f4e088416d40738ad2004c5eb803117a201cc5ea835510ba2f4c40082210446272417587a680e70c9c0394031817e00c208bc003146100c6018818109a902fe0188bcf017e004c5eb865d0be64c345aa91b50ff24db45564031840a2f5445389c903022f4c5568569017e17cc2c08003261a28c45aa81170b82515c3e08739274208840184117914e27240c08bd3040a2f549868b55000628c455686610b020a0c8c480318aae15ec2f68003040a2f5433d868b26521dcc5ed8255114e28c45568665017e222ca598e63177a24f41fb955b09865184018811704510a0e3da86cf0f6247fc1748003146208849d093ad0e7a2f5c204889d225a0a94135825d04ce48a46b58de0840b2ab432d800325ee3e9451841818c0202fe1028bd3282a06042af800314622f3c55687d3017e0d6a102c18117aa000c518820513920a0c4948bce8507000c5188aad06220a0c3eb873902320ca2141d5b903022f541028003146227247a88aad0e3a487433e8bd70622580413d91c51dba4bdc9f2822104ba097c12483290e7a1cdc2048743053e0d2c31181571c250816453862109aa06060c08bcf040a2f5c2af800314624c349a48b550e3a0a0c69c8aad0bca2f4ca7c89c885b70b1c5564205913e004a0c0c55d26a504c60d981af021657ba020c5690d0201042dc855f07c604c40c0809305b5060654687d306ce0602098c66b05f2530a020c5df0abe01043b381311af62dfa098c4d30abe01043008d3907c6081409842f989a60f8c69c8601012604c609882f9139d04c60988a851f2e193c16d4205840a0be610a93e485ef382c70784f91b690bc60018356854f05540ab8dce8423084414982a70c0e388a148c291084a10cc6e442ef8422000c12341d38c063cb40e98f8701fe11e417882f71ace193475082ee85ef270c29689c485e3074c2ef84791f0e03fc30190a908ea00bc16989c305260e641b040bd9eae195405e42eb8516179417882fb217a19547e942cf8cc24cca15bc36906490ad601b86f685630da481a40bba40e02ea0adcd9111a20ac4665815b1b310ac64688d831b0d038e071853c8523409c2168dc685033f148f2427f8032))))) (q (q (q (ReplayFast.packedGroup 6 0xe3476d94152aee1b8455584910926152c32b818b04a604aa026c051051a0c1c71188cb009a126430391770b7a09c2028c1f103fe0a3418381c31196459c3b68d5b09e601a402882110276035479a8f2f00023d0c14c944683ff0a348e5864f2696232c40b9167099d07c659f8edb03e20c1c75782871c4506de5458a5a83631a4c37c874103fe4e84538415f9f760a9c0af406984e201a413c413583e20ef2095c13b011620d47a3406984ca01a40958263077e03d41dc82e1039e2fbc69c412b80d208b413182650006097c7fc812b04ae459c99484d1026a1cbc06a8f431e7a3d1c2178030826b0efc26893291ff204d407a884f03e2002406e413581aa0802095c069045a098c132800304be3fe412a813501da06dc0c7872f02560ee40d886ff04660e9c04692f71222431c8308ec7047a42b2095c84f025508ce07693231e86555c07d41cd99ce1a5a0dbc25f04c60994001822d00d2095409a8ff907720efc07a81cf036e459c99441b7807a03b40db808b0e0e418a0dbc12b0aa603540e68f491e8e3cd4791829d0e1904d60db813502561cbc7fc85e52646351c34b41b78bca06da034c26304be1c5c94e82350466006c132825f00d23fe420a803109ce3632034c2350466006c38b822d04c60994001825f1ff20e9c20a824d00220a7c0348ecb219642c48a98991057e04843f9423584be4bda119c26304ca425a095c4d1009e04aa116c26304ca479c1df405189a2012c028422b818e4a120afcdad02be3dea10ec4e30a8506fe0df891b024a23f2103c461093507fe50185b507ad07ce12181f318cd076e43696452c8d053e7b88dc7029e3c5a0eac1252725069e97b91ad2719061e18887cb0e2a1fb42b593de80a3014426841858ab62c7a062c5570189060e26d8b7682db484429f415d9bb2338a073c60101cd050e06c8142815b03f4056400f9b7a003a0a3c1d5056100263098008828b09fc862414381b63b7a0a0c725027356e413d912c826f04649d641158d8a1e043d48f0507ce153c0c340e78cf621f42ef939a81bf19ec2f0848102a1031633d8bdb0af902fe492931081771a143eb87dd0e4a1b14896814328ad009e308867d25fa009a036c54b04f9019e1f385b905e9001600285231eed00160c2806700da148c00280bb1f9e3a1c08a85cd264e04dc0739597162a037407c80bf002603cc06f86630cf2348c832919b1d6654ac2e2850b094e000c0628ec902720f0a062c3f9000203141488139028207941198b6a828305044b941398b6e16b416d813902ba31140a28978828316b42d88974826f075436595fe818b36547a78f5307c23d62033c0050006039c05d806d1efa3a1c2918357018a0b8c27880671f0200348b388dc818b01b405d8f7d0a4604dc033c0c509e243247478f8103aa4bc40334137800600141ab80e7022a3a1c00681372a32037209bc61901cf045400285231f92193c28589c5088e393c29186b3000a3f243278daf204219349d7800306ae142c743806d022a075409b8f2701ce111c05d8f7d1dae3acc2788183066104de7b082e102da2fba073c52301cd0456291847908fe23da05dc523262e02ec00289c5073e045419581472191045605d811509560caa08ac5cd017620fc08a86630cf2196208ac1410a46142c2e29283017601b47438ca9001a18647be8817262e0c0c08a81370662006c40141418a4600144e285cd017620fc40b93af1f921acc001864f1b5e40840ea8f2702820e5c0ed8abe8177205c29180bb0c9e191433c95ad0a16102c1c38003000a148c4e285c52a561acc722839b20e60b8475e40bb902e148c74380bb1f9211fc0d3850b1b5e102c11a8b151f9a11342e286972336347c332801107f6004c0daccc91ab2109c6aa41a78a461ac400281a703aa05fc28f41a78c92148c287872d1f91061600288ac81f7264409289ea80db00144568e870a4601b435886b30c9e36bc0e580fd0165035648780071d9101b607e81cf000a3a1c29180d500da0b9424280fb073503560e780d501b63f2432786450a46142c22e92e881ab148c7e4864f1b5e001474380d501b903ee98a81fe81cf00143598fc90c9e36bc81095b881ab036c6f2817f01cd02ae36c88fe800b03ec291800503ea3a1c5db86b303fa186406e400581f600142918e011efa035405593af1f92081c359864f072a145c28581850282125401586ff2b720c34278419f8b5e16cc5e940ab8a460354700819f018a02ac2e28f7d1a3e466c278419f833e03ec00285170779067e07d85231d0e03fc5ec864f0c8a1cb428540d58a46067c93186b10d660b6407f80d4833f18c40c78f7d01f6001429183a71d0e0e5428b83931d66125407f80f901e601c49408773034e06d49d78ffb1f9208741c385e10b96004c008819f1c0636049238dfa833f08b40a9819f045508b64209030836b069c35381b5022a171468f41b5800a03ec28b80f3035e069c28480710a46173499f86631f9e4f4432c801b056d069e00280fb0a2e3df429180ff24563a3c0bcc35509e103ee00285231c02036c06480d908f2123407d847f036a02aa002c5231c020cf40bc80050a163a1ca95864501763f2444785d1060203cc90a41798a463a1c19e817906760e4c700833f1d66069c038933f2a561a54333822c867f13fc76f40058c9e12cc00286b0867b) (ReplayFast.packedGroup 6 0x522488740d18a5a14ac0028201251a18640688d6f10fe037212bc08d004e00147bb82d084773b344284203804e02341018027000a0e441b0823b0c2207ca11dc391011a009c002836100061abc100867d2b5a00f453883d704423b348524027a5ee08ec12b8271004d09ee4818123148109c60028956804f009c7414257a5ee199412b92511fcd095e0028d7081731ccc05c406180c23baa11ec30319f5064652d8beb10a2138451c400f8006297c07595f315ba0c440758c71001e3a248de89512a5503ae0758c670006297c0c889f281d7000c11e8a5e8017317c4608c55000a31cc98d837f10b24db423b83ab01d606f4162800a84870d54026423d8cc2046c56e40618a6e018211ac265018908ce8de86411f71002e005851c845b002c94a421f801647a2068c48b0d560342108cd9d0c15080618d928c827318a435d92f70be610241108138821b58dc34a810c80eb1a64405807483ff19e434585451c7107c60f2895e83bf476c62d407580ea000c533803103e230c41f48aeb062201f626e948480eb01d40f895f3000601f44c482e903be00c203ec03118b616dc03e89ef00620fa42db94bb18b501f60018a4b03fe278a03ac1f12be601f401885b7000601d45b98a2513760fa411186f30f5a1d049d08a9c80eb15a462d82010cf2000c03a8a4a8403000c52c8ff909a600c4196822313dd01f65c7800314ce2bac1888ff909a600c40f88c3107d24c3464285510cee543c321407580fa01d459a41ff85d21bac7cc875d1cbd07c662d889d03e2315c01885b706aa198c6288b8103da1f24174849b228e27ba0f8c21f18b507a673c8c5a83a7299c4fc932f1901073e06380c91465070e0018a5880e7049403941c183820a6c14e8d248383342414c8d0a831b20e42fe829b20a1010e5ec80428317155419b85f682cf116c1fd40d3886600c205ccdeb1c5e162c72040b7801a1aca054c07f03d2037203ecc2d06260d640468c3306aa4c346178f8306ee08844f182fb2c723ffc0e7889d240209c203cc3910d6600347f540778b5a00c2034c0d319d1015634a82930826006c0158fa128cd01463338f0c80832a2409d80a92ac1002e0e187d700d2014400580410ce21a142d785bb118601dc02a8fcb1039015602a807900ee54b4415405580d2015402081c30fae19c4342807925ee088403b800b00a21fe41bf936d0be6188c6fb9005038101e603b800b00d2015402081c30fae19c434285af118616d402887f910463f2cad793a511c101de005806900aa01040e187d70ce21a142d788c30b6a1d74174950707560de403b82cd11c101de034805503861d74020800b05d20eac1bc87d72a0e01e403e82a10e4e19c434285af1186069c166818a8083002c02a8003105a010442d952d0806206a020c003105a002c0e187d700d201541d38041270a16d43c788c3265e218401f881a8017214c0e187f90fae01a402a83a70d0219c4342807706fe4db42f9800b0b0216140b395b90e2e0bc401b400b83861f5c02a806922721d743a2800b017202dc2fd87b724964b34142834482cf01a40e187d70ce21a143a293850b0a51140e9407780d2070c3eb86710d0a01dc46185b3006101de03481c30e8a01dc47580032c5a2984124816680ef014403b85df057a1d9c415818b031a505447041e38bc6110c23f85d483a7000c41e405580d221e404688bd0006199402a41c38d8201a20e0c0031031063603c807d0835062e001884a80d301a4466418785d20c720c1c125184104be7e682ae8257117c7d6411f9eae0a2c191837307320ce203dc11d1e2501a6001866300ab1cac34b40518006219c41b807b00fa33ca020c0150cce54ac02a8051008226844e686710b721a143eb87a5116e18f4034404180aa014400a8041025e265a020c007011a15a408f879d00262c644da89d700820dfc4e885ab0fe9047e28a80070ad2047c0978319103e275a08fc569025e004a02ac0510126276c16a80158126005461086df00a215a445d811f00aa273208fc5b90305015658c8be5057a0c6200ac01509ae21cc00a80930ad204ac02a811e8257005426b88aa802b0144095818701262eac00a85810b7200a200ac4e101262aec89c87d50e861f7436287d70e9619c42dc89d91802005460188d50c4a078c5964015857a0f8c00a8b2c830f04bc028856916320c644e38dd1057a2f12095c093011a01443408c9b0256061c5b289b715322d4c7de85e50ce216e445d91b316f21f5c3ee877f022a11542808b7a830f024c046818716a216e40c68b76830f02342b48fbd059622ec2dc8b19063226d415e8b5c825702343408c9b01262da46108b590b722dda034c0030ce2196c0c38a5a80ab135c85940518126015403480511ba231cc034812b00a2000cae881c1008216d463b4069800e000c99b85ab0b6a062c0958191008201a20c8d3f715b9062e99b85b50b5604ac530804114bd04ae001805102562e4c9e3805114ca04ae340812b14de3e32095d3f715963e32028c051011a4cbc14a809303a60642034d3f715bd01460468003052a01442da809303a62982028d0af09ca02340018a5b0cb6014499785b528022bd2028c2950126074a026c04d00a24edc1c7838d1db603f443d8875282a062c5ad84ed07f211ec7fc932321da43bc018842521f1014602693b7071e)) (q (ReplayFast.packedGroup 6 0x199c042829b09e2344a042c6630cce13c469740819a1e0a6c694405d9a1a0a6c6934055810a1a5432380870bb5014e34a86691992341c6af815902a60c7c0848cf48053036406480db0c8e1a540068028804f014c219802680a7053c65f815919d100fe22d83f880532fbc2ea4027996a3c9465b401f8bea3e6200ace6320820872009c009002a004c01f80a90006001c00f88db00a6180c1c5401f802a007c01f8009000e004c73d80b10006009c05b8055159a00a426b88f3187e2554527926b247e0ba411080a113cd015600a8009000e004c16440278006007c00a8009002600fc05483dd000e009c5278a270449009e01e82210d02009c08b4053800e296c6108af1191a25b464581270b5e4aa2013cefd2682076a00ad2f70442000c0099415007e1a049918dbd1a2202d47548190802702a400a86111ea21c7490e4009804e004c05b803f00a6002404e84a280a7014c0588013004e00fc05b8081003e015413e847080ab0274a20805d00aa00b419181890d720e5c9bf409d813e4d9a02ad4410e2607e430c805480bb0c847454055a8821c4c0f1809d0945014e01385e3002600fc05b80b10102000c109840d048e014c02a823f0ea501560588013042600fc05b80810006103412385590cca510400f80a916ae2f2c1cc95352849014e2ac9441035e027c02a84a2804f00fc05b849a802b00fc00a80268027028c009804b84824bda009c04b016205fc01f80b70025012e051801d003602c40bb817b02fe00fc05b8081003e1a040548053040a012c027816500ba029414783970165029600e8165009e45bc178827880bb007c30c861122de200a025c17f00a6029400d8177003e1a0402e94b500960bc406080bd0c2209d2060c6ff049609d205ec5e308d2110c0bb817f0a621ad2059c0bd206d014e05285e302ee05ec0bf808300b6014c23480fd175e02cc1478397019602f632a8e52814702c40bd8083007e005405b865b00061c4c0518221017a07e4308928d0cca39ec0d840bd8146020c058817b02fe02a405e8bcb1ab61994912836d01c902f601f8015016e02c4040800305de091c0608321021a030a051c0b102fe00fc05b92f70146004e06080bd0025030e73d802910a102f600a85bb15fa32046468c3f0f8e030a051c03f002a02dc05892f7010605ec389868103f218449468011156607aa04ec259004203e413940818516179404082b91c620bf411c809d017a021c08f409d8516179404082b9047238c417e808301a10206040809d0146047c068c17b02ee0ce2058c03f002a02c4013d4cb004d02c6054952d25ee08c406880ef217202c2077c1071d050346110803f00060e0c3e18a4c80531a0401495e70b5e3232060c03f002a0822014c68109ae076c01440b781520f7202ec1a501de57b402e40b59a22298201fc01f016a02dc01f952b0d020bc46a4403f803e00fca9681f2816f02d400180b7018220ec338943b12522672060c00314c2305456f40b79e1e0f2a05ac0a91162001430185df09261ab423a852909320c22054c0b50152000c33e866b016e50545308ea9001d02de33e800f016a19ac37c85b3002502d605b80a9815202d426f80c1015302a42f08386815319e4054800529c219f4638866b15c23ba463540b58cf230a405a94150cf219ac33e80d10d0a1f640018f5b0fd903465e3819f0b76311205ac0a9000a000c33c8f5b0cfa19ac05a8c7129c229545699357188102d600186791eb619ac661864500062caca9595230026052451e40a9816a02a4060c0030cf23d6c66240b5818202d4068867915c1034605b8679015230a406883112909030605b8679015253840608c2901a212e43c6833481a3302c1ef83eb1ab631aa060c67929c202dc33e8c710cd62b84774929718d502de33c82ea816b193432784070d4a3cca054c6792645026e09481a0811f04bc7a8407f9072063472b8eb680f3449c89484f92001007e00f85e12656007a02ac0d9011d007e00f808d15b5007e338808d003e08ea013c91110a1007e00f805500fe079c0fd882f004e151403c81cf01361ac40a18bd881370154322952a80ff0e543b14055803e023402a80d7072a04d411794cb27e5015600f8055004e01fc1c880f101e605aa03fc1fb105e498c04d8527016d015600f81fb00aa01fc3598527013501fe4178393162901560fd8055105e2c5202ac2d90335007e00f805500fe1a04734407f811a007c1a682dc80ab023400f8e7b0df21a047c38010803f184400f867d004e02a4357401f803e1af433e861111ca121c3be81d900aa0efc12e807f00790156179830100a9007e013801f004e0b34054c391016a13ea03fc6bd00fe19f424a8b1500ab14a45ec40278152047402a8027000a1a04001904901a902a602a82570a2a080c013800500060234a658ecd23661f5c3ef87390f3e06dc89e91d71211015612b800500aa14b40138003042e023476680a91d05026e1de83bb070239b202ac25701a214541018027000a000c06080c703ee0c141de86ab011a532c10086a90d2a179476691b30fae1ce43bf81c900aa14140be821b0bba1c4c04d81b3023a12940db40558bca000c28885c9095601542ee41c9886e07240d781ad0112047489e84571485080612b81f700060c141de86ab0406001468f86970c8e17542eb81c91d32) (q (ReplayFast.packedGroup 6 0xf40f080410cce004c00b806f0cca19a4152803f188629dc580812502c61bc43f040419f1a00fc01d403d808200f428a8667002617cc332803112a2010c8a085bb0b72093c3008ca48087010401e85150cce004c2f990e5002e199c33481a910a9010601d8031002e00a433386950cd2093413581a9066600d4672800119be099418f8ce10b760b0404b403f8cca199c334803e807b00f433380170cd206a201ec03d0062139c00b88170cca198c333866909ea0354676403d8cce198c35b403b8cc6199c01d84ef2ca6351a01dc0170076459c69f403b8cc600ec3328d490022005c07c8031005210946a085992a2500ee33286630cce124c0188d4907f234fc30084b0807300a4b2b4017802e19943318667007200c4539803b260e0fe424993231aae10b4113403b94e600c401c8735014200ea01cc6630cce029433186670fb5009e333866507f21a5401340358cce19a409d40279102075a00bc0270cca198c0088017005209cc12a8279006229cc33386690bf200d424d83f9074a11ec2cc849f007200f406a813b00d100d600b8029004e198c3328273002209e42fc803114e6199c34a8669008211fc2cc80870c1e118c01a82bb0fb60c9c06a8da918c61d4a020c0270cca198c008803114e6005c01486470c8a1a542ce80432c92010426e82bb198e220401d40438c8e1a542738cc70baa116c01d4041806229cc01380170052199433196490f2613746898cc71a760a7401d846319b500e601486470d2a03cc9a282830bad00d6675842d196500be01481c119a6333c14b8cd0804f005c5398cc91a2a357c01380310052199433186670d2a10c42158d511a6e0fe423182bb19ae0a741a7402788f600c493980a0802f00a433286470c8a198c34a8669005e009c02d964b007209742d1804118e2010c23f8017014e176c3f18295051201246ac8d5d199234f4690806508da03a416080350d62353c1c48d0703760ea410f4035805e009c12e86450c8e016cb2585a30082198c63880430cd2199400b80390d2a029c2ed804919920aac66e80351a4200a469e82c101d235646ae846d013226cc6b08d07037a08b4215805280930f7c4ad86690cca198c0ea810e8087220c4574041805e009c12e86450c8e016cb2585a30072199c00986470d2a1daa01fc2a51655009e018809d005e00c40138cc9014200ec23d86470c8a097401f859f083d00fe33186670b7e33d427a854b02a6341a013c04308f600bc0188433085e00fc66385bf006200bc33286630cce19a427a854b004e15540c5813b0082042c096849e808700bc01886630cce32fc6aa80a1007e354c2df8cf109ea054c2a58cfe807f199432386450cc6004412e859e8073199433383cd08b61002017c02f197a34fc02d80391a92592c6a0803f0b02160caef8d4a807f34fc02d964b1a8200a469980e90cca199c34a8669007e228c1e68d45056a4dac0e6403f805234cc0748d3f08b601249438d44807300a413b402f997a034c6a440298cc6199c0178043006200fc01c8029091249cc0548cbe808700a401c9411003a03da01cc039007e00a433286470c8a198c2d1862f002100e60178038807f00bc0404029805e00a401cc26304c232f2014c0391f1e00e401480310cca198c01f801111060bfc63885b9140100fe031802f0c8e1a542ea8cc9005e1c7466080310cca199c01f805c8073027c9e0402f8c8e19140178f8f0072024401880a30862010a01cc031014610cc01786950e3a02140eb8881220e00b432480892b36015423d84a90c960aa4438861d055a00e4333801d0cd204fc1e08f8f0b021664690831f19fa407c69840a3805e1a5438e808503ae2204883802d0c920224acd805508f612a432582a910e2187415680390cce0074334813f07823e3c2c080b11a4e33a467c8599020a083468c4089805e1a5404281d70112028a058c02f013f1a5438e8d2c810b199433383f9013d012669f846319a9010e3319592805f00c43318667005e35642158084805f199c0188663086a10b42788d56805300c433286470c8a199c3348295005200bc13493cd04b6504c20e809c80530a54014804300921cd40518cbf0062198c3338cc9015310bc052c4f1198d028e0248735013d028621a965a813f00c433186670fb613c401dcd530866357a01cc03b00723432024c043006201244ff809d836a021e02e92d119810176212842d197d012666e8cd7085a32c2021c26304da010c02e8cd5009204aa02ec6450c8e168c33286630d2a3524008862f0ba9010e07f87ee8053017404482950086027401886650c8e19143318667010e00a46a88433085e33046ab826309d6168c00884930961027602180891ab2021e16980550d2a075c38e87bb1f1e34e4aff408589e2357a021c031080a010c216842700523552021c04301033324031c26d1a91010e0188429084a101404486650c8e191433186670cd203fc0148cbf1a1a354c13184eb21b2152c2d18d1919d206cc67f8587032e1c3a014c0ff05a6015433286470c8a192c333869507f2164c22d95590baa00a4006862f0042018c59281f51d620eec130804280bb022401886650c8e199c34a805d07f2075c0408087085a164c042804f0289021665d829b1971017602e86470d2a0214040871d0bb5021e68a829b1a61021601884230cc6) (ReplayFast.packedGroup 6 0x39e4274804125ee0072020ce7909d257cc00c86790a8a1ac491093af0042152c0188001078616dc4fa401d8006010200cce790cf2151435893af08fe565c2748005000605c407c917701ba006c00c801d073212d4192801f0077170c01d40419846262ca4889a2804311fc07f851700410006002867903fe000413940358a8a03cc128849e805f038c1088441135640bc7b981571b9100560248003144601045c280310b6e00542ff89b8802b00c400a8b8300822e142db8003144600d45b3865d1f6618fc3e882e704421e7c772821d125d005602580310006288c0208b8515360c44017800f065200545b8402f9536000c511803516ce01045c2948d005e26e201ac041170a19740018a2300621aec3d485b7006a04542f289b8808301445b8800314460494020404b80162e22024c043170d01066ad83df27250006000809a807f00045cf403d8002421a01dc0010cb100e69d58ada803f000434b401394c604844b3400b9e1e002c01880670016024c01885b90265002e56d86710062139c42840098bc2083c4774007801600248ed8006802321d424d40078026001c008845118a6505424d4013802200c462d800900e20f9c9868243001e065462b4007800e00241aa8bcd0022114459f816f03f651940ef86992bfe06e40bd8f4b0eaa3fe40ba84e900e206a4018906d047a4daca43906f118a441c13783e5214e067414d89e280230024ae98c0680172e040018a590026007c008800b03da00e400483110cea0dfc01d8719044209240628c528027007c01e866115ce04e4009401f801607b401e80390432088c01d8ac910ea02fc5754011801607b401e803900220864111803b159200f4008800b03da00e4111803b10ea007a008c00b03da00f414a8039007e0dfc42c875b227e03ac8ca8010807f002c0f6803d0072004c57485f50ec200962d88030801700f401c8009007e002c0208ae5002613a4018872915d200942fa85b10f7e1d8489f81e12ace1a7a020c00b007e00f401c800900820124274802900f6338a024cc7918f650540c38c7c808300e401e800b007e010463c941518fa0464187404186520022005c03f00165054629400b8062002c0208ac88017002c01f803d00720dfc02494b30e721d741d582e9002101260048c2d01be2252005c03d0072002c6188c2f030e2b22005c00b15ad010609284dd0465002e01f803929661cdc39c913f0eba4db400585f5002100960098ae90b62009201fc03f0086010401e8223007200c49de8c31061e2b22021c0011fc10106004803d044600e42748041001213a4394868b15d2193c2a88a93099604741ef8e7d065d010601493a2803f15a401e803915d64b3c00f8ae8807f00f41118039007e31f41878ae4807f00f411186e910ea308201dc31106fe1cea01ccf0f0012316c03a8c52801300047f08008802f0004946400998b2000c00480171902009c0e985b90061005e01c8c59000600ec00b8a25004e262417494d30c55005e62c801700724cbc01ec9ef004f0004a95401798a60026001803b18b2196c0048017144900260048aeb0012316401e92f70442009c08b8c58807b000c50c400998b21784025965f000e54b40018671007a316c018800925ee0884118803f0b7602ec91f8988807f001c62c92f70442299c85284d3030900f662c800306fe00f453381a70ebe0eb408c908d02aa429201ec37f18b219c4a968003007a04dc4c49423019a4bdc3ae85f30442050201ecc592a5a000c1748989034e4bdc3fd822126da188c91f403b9e1e314c0468c588073009c62c403587ce071a014c37f0e6e1ce489f875d263636ac1d6402387d200c200bc11b1539001e003803080272b9ca0a8aea800f004c62c8029006a0484a6984e7000e005c0f285a51b4e49e48d981692b0e3a9c11087d70fbe0c5418b83330dfa1bbc0b08023038a00e40cc4017a9a6005c5c681190b4900d6001801314d2534c2738035236500e690581728053004c4b594d30006139c74489068027257c01c81c300262b5c9fc81e88027004c00b81f11701004e0e1801309d200a4001813b09a6005c60f80730dda058c56b8311254210cc3438f1e8073005c54e893100061c6c5124035986a1fa2017c001228d00a6090812512a5005e00b8028804f16ec018401780622b5c00b85bb004e000c0c08a58804f001c6294017802e009c0178c89000e3202017c1c30052009c0038ae712d200bc09092a8805f0a3401885b318fd00a600b8c58804f070c0018017186a505408d8aea802f3fe400984e903862b5ca488c1e802b0fa403e40138062000c52c8ad718a200544af401198a6505462b40018002005c33286670026004402783f91b460ffa008c0270002005c33286470c8a198c014802f002100a60138017006200a400086470c8a35542118d591f1e00be132859e804f00c401480271a8210a46a44027806200a40138d3f085e3522014c00100521a5431986630cce13c400080170cca191c32286631abe00442cf82651a8d004e01c8001805e004c01d80170052198c333866904d609340d4890f006a09942ba8000805f004c01d80170052198c33386950cd203d413591e722ee05c4126804f0576000407d890f005e1afc16f81cb1765000634a802905761994331831f19be339467480010ada0a7450240138076)))) (q (q (ReplayFast.packedGroup 6 0x4c011941500122b8c63b80130046505400d849b004a17b49f3822b000a0964ac2400980265054001800d15be298400e85f30012023a00ec31106fe503c1638229068d00360098023282a006c2fa8025045609146b1800c8027004c00d808100f617a41c3804a8027005c0098047102e459c00e80212026015480e4021802e004c0238817003a459c0108f9300aa3e72010c013102e005c0a6803a803b3e5480a814d1e7d004e001801320da1ecc46280171f1e0084467401b80c63e3c00e80370006004c024801b02760004035834900de01f201bc0130092000c00d803d037e15040008855003a015c01b8053009e161c7ce4053803600040298f9480af0934001871704be098c03f82b31191014e86f806f00fa053480a404f8a82162c0a694f3002900f600180130092006c01e401d8006004c024801b0276000401d8855037e0dfc04281230099006e009805300ae152c2a280630a660124001906d047a233c027810b003a006c17b405780c6004c02980490006021c025864d004e0224836946900ae09d2044d4070afa5654ab040878a96004a031c0130092018a029c013049a0124001854b026100160028052810b0014055400ba926002a017c005005d0006000800a8107039c0054081800a0a0203ec0051ff901b6002806c80f7001413e40779cba002a03ac0051ed901ce00288e880e300146bc406f800a5472034ce790015019e345800a80cb19ec00540618cf2002a026c00516e1012e8e5800a809313a400540418e52002a01fc00b04d608d201ac00b04c2099c0624015800a0052019cf130015008e44e800a800b002c0118ff9000a13b2018c18314b5005e44a800a8023005c008402390ea002c49680170935008602a80d31c11006e161804880271a44005400d804a2d1a005cf0f006a002c00d800d0446004c9d0401b804e0082009d4fd001500160028003002600d4a158032801b000c0194005925a4c341aa800300260014346864d007604ec5df8b3f252e042c0264005804624b4000930d06aa000c009803f03f620bc0d4922b1e962cfc00f800517da05d4960804d07f239b40bd8755020600344628003008204f4837948700361dbc01b80311be203846ea8d7505361eba018c031009340540a98f948083362c0188f3e807f24b498683550006004c01ec13b00773d1c01d8f3d0a663cfc16191671b1500ee02a8f8f1e7d008e496930d06aa000c00994152aee04ec24988cb1e8e0fe40238f3d00aa3cfa009c0130076000c0208355009600ec0018013008206fc000930d0a820d5411b81dd004a00f41bc8aed1192466c1dc82e70c4e1f043d287390046178476440239d4a4e8c0118a48807b00ec0018013007a0104986854103ba00940008855046e19cc0df835503fa1a843fe86c50c4e0b9c2c682492a2500f601d8013007a0d549868001000621542a086731db60efc1dd823703ba0b9c1bc86a1004a478201ec03b0026000c020403b823a55a40fd803b004e007c23280ed035a004c088906d02f2595201dc11d03f606b408880272ad200ec076854502b500ee08e835f003d004e0218013125a000c0244013823a004ca3c921f099e00f4aff4013925a0474001803b0026133c32b864f007e194c4969569004e347c12684652b2a03cc24f847f078616742be8064807724b408e916700760f0a02dce3f0dae36fa024c1fb002500a601d80290cf6237c02482071a3d012601d80e7005100ee787800b00a2010c01d4029808600a482c8049001e01dc6344053aa3a18142514049804a003a017c003145100a60248f13023a13a4000892d000600a4a0a802f001e01dc56d402f802a003c03b8a5d1b7631b2014c00f009224b43a880031e26237c08e865109d200048d2802500ee014c01781e101fa3db4974860506e231dc00a802903a21cfc54840298052338c530405387e231a2017c47d00ee009436d88170002127c543951d00a600bc02d8583058638f2029cca517362bf41bf80e2805f58844ff86db102e0004001853b0a6611f424f80c701fe2a1ca8e80530aee09cc12c821505f2063c0174053804a022c7d493e704ba0bb405c80610216014c7fa902f1db21b940c981ee809301240328025282a00ea032c04900ee002a031c4f10616472a018c42700610176215803080b710a40184055884a00c2029c435006101462db8030800f1444003400d81b20032027c3cd02cd0136013816e8097000c026400d819e0032005c00b18d5004e00580128093002c63840418016243a01dc00b18e900d60058ae08067002c5314021801627da00ed33f000d00668648006800b17a44178f4b24562fb416b8b14800300140008e7909d2000c9b5917f027615149d7847f0cf21ac42a5919b012a051c01d4001803239e42a295970cf21ac42a58001003a119400f40018cf239e42a293af003257cc35880210a9613a40d9803501da5654000401d835600cc0418b14803357cc33c8e790a8a1ac49d7802108fe152c01884e909a60014001889d2442006400e83c3087e0124020804f0d1a012c613800702ba2b7a027c68d14c2012e17480148083134c0ee82e90b6216dc2a08ec90d1a05445b886d9201a17b4a2d827a803b000caf98e7909d2232400e8221000a134c00394e30081012673c8545275e18b48cd4041859e3ee44c2401dabe6) (ReplayFast.packedGroup 4 0xc00a800d142e001c00b8011001a0dfc524877b130d006e003801b05d22614080898c8037001c1bf831d0756082c5284017801a0004532401185460036013942b003e0b3c2f080388017001c563400180d2134c008800b0002001c119804c8003001c0008017001a3082005c015000e000c0008a490cbe002c52d4011800e006c00080030062005400380030022292200dc007024a01340008003006201a4269801780c205b2008c65f0015001e00380170021001e00380490021005e01988170db60124033864f099600a40af4007800e005c2654019803217d40218ade8033005400c800306fe17d42f98a61282a177c31982e70756249452e4019802a3bd48d68019169e0c44330837f24ce46e200cc66124a9001e00384cd002f193c0334007802614cc0034005807e0012004c0350009001e02c80030012001c1f891e7003202b402f8016803301c400c400983464dca003c01b23ce131c07e845b005201c403a8009000d006e8f38003098e4fa412981a3000e02b400bc029001301e402d805d0011004e020808300d90036a488ad8800b010c0024009a242449427c8ff6800b00143668113005a00ac90f80d901ae052c91086db00ee0444004804b00ca096430f842106e20abc0398e051e7605648084009abd6001600a8017001e)) (q (ReplayFast.packedGroup 2 0x1c0928ac6800b285c0008a65000a0dfc00a4005800e0044006811d14c229240918905002601140078015002e014452e8005114e002421f82e9130d005e00381a90785004e0038025035202ba008c00114ca285c0098a610022006401780270035004600981e1002253d4017401183c237bc00a400d804e) (q (ReplayFast.packedGroup 1 0x309c0038009000a0034092804d001e05340058b4f0e8e1d7c1d582e9000e009c4f0400f800e00340028125009a50b4004c007000a0034092804d06fe) (ReplayFast.packedGroup 0 0x10c0018007001a001409280011856001c002800d024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32459 : (runProg 6 (evenMask 217) (s32459,get4 s32459 0) p32459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R Z7393 u116 116),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z5298,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨(R u117 Z2852 117),Z6835,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4460,(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z5416,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5825,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4940 u100 100),Z7770,Z387⟩,⟨Z1222,(R Z5498 u91 91),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z6325,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨Z641,Z5055,Z641,Z641⟩,⟨Z1564,(R (R Z5617 u43 43) u107 107),Z1564,Z1564⟩,⟨Z2613,(R Z6729 u116 116),Z2613,Z2613⟩,⟨Z3675,Z7209,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4220 u43 43) u107 107),Z7455,(R u65 Z25 65)⟩,⟨Z864,(R Z5340 u100 100),Z864,Z864⟩,⟨(R Z1817 u107 107),(R (R Z5754 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨Z289,Z4532,Z7639,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5437 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2080 104),Z5856,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6959,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4963 u91 91),(R Z7821 u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1279 121),(R Z5525 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2429,(R Z6442 u116 116),Z2429,Z2429⟩,⟨Z3522,Z7083,Z3522,Z3522⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5215 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1603,Z5644,Z1603,Z1603⟩,⟨(R Z2662 u116 116),Z6755,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z7259,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4296,Z7501,(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5363,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1897 u53 53),Z5777,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),(R Z6883 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4601 u43 43) u107 107),(R Z7676 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5461 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),Z6002,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3331,(R Z6993 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z492 u76 76),(R Z4995 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1340 u94 94),Z5566,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6542 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3570,(R Z7131 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z5245,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5665 u100 100),Z1659,Z1659⟩,⟨(R Z2690 u20 20),Z6782,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3827,Z7295,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4367 u91 91),(R Z7527 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1962 104),(R (R Z5799 u43 43) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4691,(R Z7735 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z6118,Z2259,Z2259⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5022 u43 43) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5596 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6702 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z7176,Z3617,Z3617⟩⟩,⟨⟨Z758,(R (R Z5268 u43 43) u107 107),Z758,Z758⟩,⟨Z1713,(R Z5685 u100 100),Z1713,Z1713⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6807,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3864,Z7337,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4072,Z7417,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R (R Z5722 u43 43) u107 107),Z1768,Z1768⟩,⟨Z2856,(R Z6841 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z247,(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7603 u116 116),Z247⟩,⟨(R u117 Z1053 117),(R Z5423 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z5835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6937,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4946,(R Z7780 u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5507 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2339,Z6354,Z2339,Z2339⟩,⟨Z3489,Z7064,Z3489,Z3489⟩⟩,⟨⟨Z649,Z5200,Z649,Z649⟩,⟨Z1578,(R (R Z5623 u43 43) u107 107),Z1578,Z1578⟩,⟨Z2630,Z6737,Z2630,Z2630⟩,⟨Z3710,Z7227,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,Z7462,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z5347,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,(R (R Z5759 u43 43) u107 107),Z1826,Z1826⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6863,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4556 u43 43) u107 107),(R Z7645 u28 28),Z293⟩,⟨Z1105,(R (R Z5443 u91 91) u100 100),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3256,(R Z6972 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z472,Z4978,(R Z7849 u116 116),Z472⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5530 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2437,Z6466,Z2437,Z2437⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z689,(R Z5221 u91 91),Z689,Z689⟩,⟨Z1614,Z5652,Z1614,Z1614⟩,⟨Z2667,Z6760,Z2667,Z2667⟩,⟨Z3780,Z7266,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,Z7506,(R u65 Z62 65)⟩,⟨Z917,(R (R Z5373 u43 43) u107 107),Z917,Z917⟩,⟨(R u117 Z1909 117),Z5782,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4612 u43 43) u107 107),(R Z7694 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5465 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z6022 u116 116),Z2177,Z2177⟩,⟨Z3341,(R Z6998 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5001 u100 100),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1364 u28 28),Z5579,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2489 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3589,(R Z7136 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5670 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2751 117),Z6786,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3832,Z7299,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4388 u43 43) u107 107),(R Z7537 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z5395,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),(R (R Z5804 u43 43) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6906,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4708,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨Z1197,(R Z5483 u91 91),Z1197,Z1197⟩,⟨Z2280,Z6138,Z2280,Z2280⟩,⟨Z3427,(R Z7043 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨Z1485,Z5601,Z1485,Z1485⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3642,Z7185,Z3642,Z3642⟩⟩,⟨⟨Z772,Z5274,Z772,Z772⟩,⟨Z1726,(R Z5691 u100 100),Z1726,Z1726⟩,⟨(R u126 Z2812 126),Z6812,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3874,(R Z7358 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R Z7444 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5315 u91 91) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z5736,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2862 117),(R (R Z6846 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z267,(R Z4492 u100 100),Z7619,Z267⟩,⟨(R u117 Z1067 117),(R Z5428 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2064 104),Z5844,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6942,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4951,(R Z7792 u116 116),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5512 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6377,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,Z7071,Z3500,Z3500⟩⟩,⟨⟨Z653,Z5206,Z653,Z653⟩,⟨Z1583,Z5630,Z1583,Z1583⟩,⟨Z2652,Z6744,Z2652,Z2652⟩,⟨Z3733,(R Z7248 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4265 u100 100),(R Z7472 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,Z5765,Z1833,Z1833⟩,⟨(R u104 Z2920 104),Z6868,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z297,Z4580,(R (R Z7650 u28 28) u116 116),Z297⟩,⟨Z1121,(R (R Z5447 u91 91) u100 100),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6978,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z484,Z4983,Z484,Z484⟩,⟨Z1316,Z5541,Z1316,Z1316⟩,⟨(R Z2449 u107 107),(R Z6486 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3547,Z7109,Z3547,Z3547⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5233,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1637,(R Z5656 u100 100),Z1637,Z1637⟩,⟨Z2672,Z6767,Z2672,Z2672⟩,⟨Z3793,(R Z7276 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4332 u91 91),(R Z7512 u28 28),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z5377,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,(R (R Z5789 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4620 u43 43) u107 107),Z7701,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5470 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u110 110),Z6054,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3372,Z7005,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5012 u43 43) u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1433,(R Z5587 u100 100),Z1433,Z1433⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z7152,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z740 71),(R Z5253 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2761 117),Z6794,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3840,Z7309,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4404,(R Z7578 u28 28),(R u12 Z152 12)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5403,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),(R (R Z5809 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6917,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4921,(R (R Z7752 u28 28) u116 116),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R Z5488 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6202,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3439,Z7049,Z3439,Z3439⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5608 u43 43) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2582 u54 54),Z6719,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩,⟨⟨Z787,(R (R Z5279 u43 43) u107 107),Z787,Z787⟩,⟨Z1755,(R Z5696 u100 100),Z1755,Z1755⟩,⟨(R u126 Z2818 126),(R Z6819 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,Z7367,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R Z7449 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5319 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5744,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2866 117),Z6850,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z271,(R (R Z4520 u43 43) u107 107),(R Z7633 u28 28),Z271⟩,⟨Z1079,(R Z5433 u91 91),Z1079,Z1079⟩,⟨(R u104 Z2076 104),Z5851,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3211,Z6950,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R Z4955 u91 91),(R Z7806 u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5521 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,⟨Z3506,Z7075,Z3506,Z3506⟩⟩,⟨⟨(R Z673 u30 30),(R Z5211 u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1595,Z5636,Z1595,Z1595⟩,⟨Z2658,Z6749,Z2658,Z2658⟩,⟨Z3757,(R Z7253 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4284,Z7478,(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z5358 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R u57 Z2940 57),Z6873,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4596 u43 43) u107 107),(R Z7665 u116 116),(R u7 Z310 7)⟩,⟨(R Z1127 u94 94),(R (R Z5453 u91 91) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z5974,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),Z4990,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1336 u94 94),Z5549,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2453 u107 107),Z6510,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3564,Z7122,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5238 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5661 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2680,Z6772,Z2680,Z2680⟩,⟨Z3823,Z7282,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4344 u91 91),(R Z7520 u116 116),(R u65 Z70 65)⟩,⟨(R Z969 u91 91),(R (R Z5382 u43 43) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5794 u43 43) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6895,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4648,Z7719,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2255 12),Z6077,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3382,Z7018,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z557 12),Z5018,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,(R Z5591 u100 100),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,(R Z7161 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z5258,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5680 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6799,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3860,(R Z7322 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4435 u43 43) u107 107),(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5409,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5817,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3045 121),Z6921,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4934,(R (R Z7764 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1217,(R Z5493 u91 91),Z1217,Z1217⟩,⟨Z2310,Z6262,Z2310,Z2310⟩,⟨Z3447,Z7055,Z3447,Z3447⟩⟩,⟨⟨Z629,Z5048,Z629,Z629⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z6724,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3666,Z7199,Z3666,Z3666⟩⟩,⟨⟨Z799,Z5289,Z799,Z799⟩,⟨(R Z1759 u100 100),(R Z5701 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2833,Z6826,Z2833,Z2833⟩,⟨Z3882,Z7384,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,Z7405,(R u1 Z5 1)⟩,⟨(R Z807 u76 76),Z5300,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1764 u100 100),Z5714,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2853 117),(R Z6837 u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5418 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3092 u64 64),Z6926,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4941,Z7772,(R u1 Z389 1)⟩,⟨Z1223,(R Z5500 u91 91),Z1223,Z1223⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩,⟨⟨Z644,(R Z5196 u100 100),Z644,Z644⟩,⟨Z1566,(R (R Z5618 u43 43) u107 107),Z1566,Z1566⟩,⟨Z2619,Z6731,Z2619,Z2619⟩,⟨Z3677,Z7211,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4231,Z7457,(R u65 Z27 65)⟩,⟨Z882,(R (R Z5343 u43 43) u107 107),Z882,Z882⟩,⟨Z1820,(R (R Z5755 u43 43) u107 107),Z1820,Z1820⟩,⟨Z2885,Z6857,Z2885,Z2885⟩⟩,⟨⟨Z290,Z4544,(R Z7641 u116 116),Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5438 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5860,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4965 u91 91),(R Z7828 u116 116),(R u12 Z453 12)⟩,⟨(R u121 Z1280 121),(R Z5526 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2430,Z6446,Z2430,Z2430⟩,⟨Z3524,(R Z7085 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z679,(R Z5216 u91 91),Z679,Z679⟩,⟨(R Z1604 u91 91),Z5645,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2663 u116 116),Z6756,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,Z7261,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4301,(R Z7502 u28 28),(R u1 Z43 1)⟩,⟨Z907,Z5367,Z907,Z907⟩,⟨(R u117 Z1900 117),Z5778,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6884,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4603 u43 43) u107 107),Z7677,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5462 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z6005,Z2164,Z2164⟩,⟨Z3333,(R Z6994 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),(R Z4996 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1358,Z5574,Z1358,Z1358⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6545 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3572,(R Z7133 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),Z5246,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5666 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2746 117),(R Z6783 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3828,Z7296,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4368 u91 91),(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1963 104),(R (R Z5800 u43 43) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6901,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4692,(R Z7737 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2260 12),Z6122,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3390,Z7038,Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5023 u43 43) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5597 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6709 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7178 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z761,Z5269,Z761,Z761⟩,⟨Z1718,(R Z5687 u100 100),Z1718,Z1718⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6808 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3866,(R Z7343 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,Z7428,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5310,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,(R (R Z5723 u43 43) u107 107),Z1777,Z1777⟩,⟨Z2858,(R Z6842 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z261,(R (R (R Z4480 u43 43) u100 100) u107 107),Z7604,Z261⟩,⟨(R u117 Z1058 117),(R Z5424 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),Z5838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6938,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4947,Z7781,(R u65 Z418 65)⟩,⟨Z1228,(R Z5508 u91 91),Z1228,Z1228⟩,⟨(R (R Z2342 u110 110) u125 125),Z6358,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3491,Z7068,Z3491,Z3491⟩⟩,⟨⟨Z650,Z5202,Z650,Z650⟩,⟨Z1579,(R (R Z5624 u43 43) u107 107),Z1579,Z1579⟩,⟨Z2632,(R Z6738 u28 28),Z2632,Z2632⟩,⟨Z3712,Z7232,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4251,(R Z7466 u116 116),(R u65 Z31 65)⟩,⟨Z889,Z5349,Z889,Z889⟩,⟨Z1827,(R (R Z5760 u43 43) u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6865,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4560,(R Z7646 u28 28),Z294⟩,⟨Z1108,(R (R Z5444 u91 91) u100 100),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z5867,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,Z6973,Z3257,Z3257⟩⟩,⟨⟨Z473,(R Z4979 u100 100),(R Z7851 u116 116),Z473⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5531 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2441,Z6469,Z2441,Z2441⟩,⟨Z3534,Z7101,Z3534,Z3534⟩⟩,⟨⟨(R Z700 u110 110),Z5222,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5653 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2668,Z6761,Z2668,Z2668⟩,⟨Z3782,(R Z7270 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4311,Z7508,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5374,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),Z5786,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4614 u43 43) u107 107),(R (R Z7695 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5466 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6030,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,(R (R Z6999 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5009,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1365 u28 28),Z5580,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 Z2498 104),(R Z6566 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3591,Z7139,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R Z5250 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2755 117),Z6787,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3833,Z7300,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4392,Z7553,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5397,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R (R Z5805 u43 43) u107 107),Z1977,Z1977⟩,⟨Z3018,(R Z6907 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4727,(R Z7742 u28 28),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R Z5485 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6142,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3428,Z7044,Z3428,Z3428⟩⟩,⟨⟨Z618,Z5034,Z618,Z618⟩,⟨Z1487,Z5602,Z1487,Z1487⟩,⟨Z2564,Z6715,Z2564,Z2564⟩,⟨Z3644,Z7191,Z3644,Z3644⟩⟩,⟨⟨Z774,Z5275,Z774,Z774⟩,⟨Z1729,(R Z5692 u100 100),Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R Z6816 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,(R Z7359 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4112,(R Z7445 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5316 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z5738,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2863 117),(R Z6847 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z268,(R Z4508 u100 100),Z7620,Z268⟩,⟨Z1070,(R Z5429 u91 91),Z1070,Z1070⟩,⟨(R u104 Z2070 104),Z5845,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6944 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4952 u91 91),(R Z7796 u116 116),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u125 125),Z6386,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,(R Z7072 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z654,(R Z5208 u91 91),Z654,Z654⟩,⟨Z1588,Z5631,Z1588,Z1588⟩,⟨Z2655,Z6745,Z2655,Z2655⟩,⟨Z3737,(R Z7249 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4267 u100 100),Z7475,Z35⟩,⟨Z895,(R Z5355 u100 100),Z895,Z895⟩,⟨Z1834,Z5766,Z1834,Z1834⟩,⟨(R (R Z2926 u116 116) u128 128),Z6870,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z298,Z4584,Z7652,Z298⟩,⟨(R Z1123 u94 94),(R (R Z5448 u91 91) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6980 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z485,Z4985,Z485,Z485⟩,⟨Z1317,(R (R Z5542 u43 43) u107 107),Z1317,Z1317⟩,⟨(R Z2450 u107 107),(R Z6494 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3548,Z7112,Z3548,Z3548⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5234,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1638,(R Z5657 u100 100),Z1638,Z1638⟩,⟨Z2674,Z6768,Z2674,Z2674⟩,⟨Z3799,Z7279,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4335 u43 43) u91 91) u107 107),Z7513,(R u65 Z67 65)⟩,⟨Z943,Z5379,Z943,Z943⟩,⟨Z1931,(R (R Z5790 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4628,(R Z7703 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5471 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨Z3373,(R Z7007 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z551 12),Z5013,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1435 84),(R Z5588 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),Z6614,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R Z7156 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R Z5255 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2764 117),Z6795,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3854,(R Z7310 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4412,Z7582,(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5405,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),(R (R Z5810 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6918,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4927,(R Z7753 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1210,(R Z5489 u91 91),Z1210,Z1210⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6210,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3443,(R Z7051 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5609,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2585 u54 54),Z6720,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3651,Z7195,Z3651,Z3651⟩⟩,⟨⟨Z788,(R (R Z5280 u43 43) u107 107),Z788,Z788⟩,⟨Z1756,(R Z5697 u100 100),Z1756,Z1756⟩,⟨Z2825,Z6820,Z2825,Z2825⟩,⟨Z3879,(R Z7375 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4195 u91 91),(R Z7450 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5324 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),Z5745,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2868,Z6852,Z2868,Z2868⟩⟩,⟨⟨Z284,Z4524,Z7634,Z284⟩,⟨Z1082,(R (R (R Z5434 u43 43) u91 91) u107 107),Z1082,Z1082⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5852,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3230,Z6953,Z3230,Z3230⟩⟩,⟨⟨Z436,(R Z4956 u91 91),(R Z7813 u116 116),Z436⟩,⟨(R u121 Z1268 121),(R Z5522 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2415,Z6422,Z2415,Z2415⟩,⟨Z3517,Z7076,Z3517,Z3517⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5212 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),Z5640,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2659,Z6752,Z2659,Z2659⟩,⟨Z3759,(R Z7254 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4288,(R Z7484 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5360 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6879 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4598 u43 43) u107 107),Z7667,(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),(R Z5454 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),Z5982,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3321,Z6986,Z3321,Z3321⟩⟩,⟨⟨(R Z489 u76 76),(R Z4992 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1337 u94 94),Z5550,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2454,Z6518,Z2454,Z2454⟩,⟨Z3566,(R Z7128 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5662 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2683,Z6773,Z2683,Z2683⟩,⟨Z3824,(R Z7288 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4347 u91 91),(R Z7523 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R Z5383 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1951 104),(R (R Z5795 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4652,(R Z7721 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6086,Z2256,Z2256⟩,⟨Z3384,Z7023,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z559 12),Z5019,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1459,(R Z5592 u100 100),Z1459,Z1459⟩,⟨(R u121 Z2541 121),Z6650,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7162,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5259 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5681 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6800,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3861,Z7326,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4436 u43 43) u107 107),(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5818,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4935,(R Z7765 u28 28),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R Z5494 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2313,Z6270,Z2313,Z2313⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩,⟨⟨Z631,Z5049,Z631,Z631⟩,⟨Z1554,Z5614,Z1554,Z1554⟩,⟨(R Z2608 u116 116),Z6725,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3668,(R Z7200 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z800,Z5290,Z800,Z800⟩,⟨(R Z1760 u100 100),(R Z5705 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2848 u53 53),(R Z6827 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z3883,Z7385,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4064 u91 91),Z7407,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z5301,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R u117 Z2854 117),(R Z6839 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4468,Z7598,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z5419 u91 91) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2019 71),Z5829,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6930 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4943 u43 43) u107 107),(R Z7774 u116 116),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R Z5502 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,(R Z6341 u116 116),Z2334,Z2334⟩,⟨Z3470,Z7061,Z3470,Z3470⟩⟩,⟨⟨Z646,Z5198,Z646,Z646⟩,⟨Z1574,(R (R Z5619 u43 43) u107 107),Z1574,Z1574⟩,⟨Z2620,Z6732,Z2620,Z2620⟩,⟨Z3707,(R Z7217 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4241,(R Z7459 u116 116),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5344,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R (R Z5756 u43 43) u107 107),Z1821,Z1821⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6859,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z291,Z4548,Z7642,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5440 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5861,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3254,Z6965,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z456 12),Z4966,(R Z7830 u116 116),(R u12 Z456 12)⟩,⟨(R Z1282 u91 91),(R Z5527 u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2431,Z6450,Z2431,Z2431⟩,⟨Z3528,Z7089,Z3528,Z3528⟩⟩,⟨⟨Z680,(R Z5219 u91 91),Z680,Z680⟩,⟨(R Z1605 u91 91),Z5646,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2664 u116 116),Z6757,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z7262,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4303,Z7503,(R u1 Z44 1)⟩,⟨Z910,Z5370,Z910,Z910⟩,⟨(R u117 Z1903 117),Z5780,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4604 u43 43) u107 107),(R Z7691 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5463 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6006,Z2166,Z2166⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4999 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1362 u28 28),Z5575,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u104 Z2485 104),(R Z6546 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3574,(R Z7134 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R Z5247 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5667 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2748 117),Z6784,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3829,(R Z7297 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4376 u100 100),Z7533,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5389 u43 43) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1966 104),(R (R Z5801 u43 43) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6903,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4700,(R Z7738 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5481 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),Z6126,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3424,Z7041,Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R Z5026 u43 43) u107 107),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5598,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6710 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z770 12),Z5270,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1723,(R Z5688 u100 100),Z1723,Z1723⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6809,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3868,Z7347,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4088 u43 43) u107 107),Z7438,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5311,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),Z5730,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2859,(R Z6844 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z263,(R Z4484 u100 100),Z7606,Z263⟩,⟨(R u117 Z1062 117),(R Z5425 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2058 104),Z5840,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6939,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4949,Z7783,(R u65 Z421 65)⟩,⟨Z1232,(R Z5509 u100 100),Z1232,Z1232⟩,⟨(R (R Z2344 u110 110) u125 125),Z6370,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3495,Z7069,Z3495,Z3495⟩⟩,⟨⟨Z651,Z5203,Z651,Z651⟩,⟨Z1581,Z5626,Z1581,Z1581⟩,⟨Z2635,Z6741,Z2635,Z2635⟩,⟨Z3713,Z7242,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4255 u91 91),Z7468,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z5352 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1828,Z5762,Z1828,Z1828⟩,⟨(R u104 Z2907 104),Z6866,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z295,Z4564,(R Z7648 u28 28),Z295⟩,⟨Z1114,(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z5868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6975,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z476,Z4981,Z476,Z476⟩,⟨(R Z1312 u28 28),Z5532,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2443,Z6470,Z2443,Z2443⟩,⟨Z3545,Z7107,Z3545,Z3545⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5223 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5654 u43 43) u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2669,(R Z6762 u116 116),Z2669,Z2669⟩,⟨Z3783,Z7272,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4320 u91 91),(R Z7510 u116 116),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z5375,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),Z5787,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4615 u43 43) u107 107),Z7697,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5467 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z6041,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,Z7001,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z547 12),Z5010,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1366 u28 28),Z5584,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6593 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3596,(R Z7143 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R Z5251 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2757 117),Z6789,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3835,Z7301,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4396,Z7567,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),Z5398,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),(R (R Z5806 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6911,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4728,(R Z7744 u28 28),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5486 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6154,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3433,Z7046,Z3433,Z3433⟩⟩,⟨⟨Z620,Z5036,Z620,Z620⟩,⟨Z1490,Z5606,Z1490,Z1490⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3645,(R Z7192 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z777 12),Z5276,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1743,(R Z5693 u100 100),Z1743,Z1743⟩,⟨(R u126 Z2815 126),Z6817,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R (R Z7360 u28 28) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R Z7446 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5317 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z5740,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2864 117),Z6848,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z269,Z4516,(R Z7621 u116 116),Z269⟩,⟨Z1076,(R (R Z5431 u91 91) u100 100),Z1076,Z1076⟩,⟨(R u104 Z2071 104),Z5846,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4953 u91 91),Z7799,(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5516,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,(R Z6394 u116 116),Z2401,Z2401⟩,⟨Z3503,Z7073,Z3503,Z3503⟩⟩,⟨⟨Z657,(R Z5209 u91 91),Z657,Z657⟩,⟨Z1589,Z5632,Z1589,Z1589⟩,⟨Z2656,(R Z6746 u116 116),Z2656,Z2656⟩,⟨Z3754,(R Z7250 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,Z7476,(R u1 Z36 1)⟩,⟨Z899,(R Z5356 u100 100),Z899,Z899⟩,⟨Z1838,Z5768,Z1838,Z1838⟩,⟨(R u57 Z2933 57),Z6871,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4588,Z7654,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R Z5449 u91 91) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u107 107),Z5962,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3263 u125 125),Z6981,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z486,Z4988,Z486,Z486⟩,⟨Z1322,Z5543,Z1322,Z1322⟩,⟨Z2451,Z6497,Z2451,Z2451⟩,⟨Z3550,(R Z7118 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z705,(R Z5235 u100 100),Z705,Z705⟩,⟨Z1640,(R Z5658 u100 100),Z1640,Z1640⟩,⟨Z2677,(R Z6769 u28 28),Z2677,Z2677⟩,⟨Z3800,Z7280,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4336 u43 43) u91 91) u107 107),Z7516,(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5380,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5791 u43 43) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4640,Z7706,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5472 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R Z6062 u28 28),Z2253,Z2253⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z553 12),Z5015,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1438 84),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2521 57),(R Z6622 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7159,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z5256 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3858,Z7314,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4416,(R Z7588 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5406,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z5814 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6919,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4931,(R Z7755 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),(R Z5491 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6226 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3445,Z7053,Z3445,Z3445⟩⟩,⟨⟨Z626,Z5044,Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),Z5610,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2586 u54 54),(R Z6721 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3661,Z7196,Z3661,Z3661⟩⟩,⟨⟨Z794,(R (R Z5282 u43 43) u107 107),Z794,Z794⟩,⟨Z1757,(R Z5699 u100 100),Z1757,Z1757⟩,⟨Z2830,Z6822,Z2830,Z2830⟩,⟨Z3880,Z7379,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4207 u100 100),(R (R Z7451 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5326 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5750,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2869,Z6853,Z2869,Z2869⟩⟩,⟨⟨Z287,Z4528,Z7636,Z287⟩,⟨Z1088,(R Z5435 u91 91),Z1088,Z1088⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5854,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3231,Z6955,Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4959 u91 91),(R Z7815 u116 116),Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2423 u43 43),Z6425,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,Z7078,Z3519,Z3519⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5213 u43 43) u91 91) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1601 u91 91),Z5641,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2660 u116 116),Z6753,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3760,(R (R Z7255 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4291,Z7489,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5361 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6880,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4599 u43 43) u107 107),Z7674,(R u7 Z316 7)⟩,⟨Z1129,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1129,Z1129⟩,⟨Z2160,(R Z5990 u28 28),Z2160,Z2160⟩,⟨Z3322,Z6988,Z3322,Z3322⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4993 u43 43) u100 100) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1338,(R (R Z5553 u43 43) u107 107),Z1338,Z1338⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6526 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3568,(R Z7129 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5663 u43 43) u100 100) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2688 u20 20),Z6776,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3825,Z7293,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z87,(R Z4360 u91 91),(R Z7524 u28 28),Z87⟩,⟨(R u84 Z998 84),(R (R Z5384 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1953 104),(R (R Z5796 u43 43) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4664,Z7722,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2257 12),(R Z6094 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3385,(R Z7025 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z561 12),Z5020,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1461,(R Z5593 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z6666 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7168 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z5682 u100 100),Z1706,Z1706⟩,⟨(R (R u117 Z2771 117) u125 125),Z6802,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3862,Z7332,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4448,(R Z7593 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z5411,Z1025,Z1025⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5820,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3055 121),Z6923,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4937 u91 91),(R (R Z7768 u28 28) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1220 84),(R Z5496 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6286 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩,⟨⟨Z632,Z5050,Z632,Z632⟩,⟨Z1557,Z5615,Z1557,Z1557⟩,⟨(R Z2610 u116 116),Z6727,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3670,Z7203,Z3670,Z3670⟩⟩,⟨⟨Z804,Z5292,Z804,Z804⟩,⟨(R Z1761 u100 100),(R Z5706 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2850,Z6832,Z2850,Z2850⟩,⟨Z3884,(R Z7386 u116 116),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R Z7413 u28 28),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z5304,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1766,(R (R Z5717 u43 43) u107 107),Z1766,Z1766⟩,⟨(R u117 Z2855 117),(R Z6840 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4476 u100 100),Z7599,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5422 u43 43) u91 91) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),Z5830,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6934,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4944,Z7776,(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5506 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,(R Z6342 u116 116),Z2336,Z2336⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩,⟨⟨Z647,(R (R Z5199 u43 43) u107 107),Z647,Z647⟩,⟨Z1577,(R (R Z5622 u43 43) u107 107),Z1577,Z1577⟩,⟨Z2623,Z6733,Z2623,Z2623⟩,⟨Z3708,Z7221,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4243,Z7461,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z5346,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R (R Z5758 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6861 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4554 u43 43) u107 107),(R Z7644 u28 28),Z292⟩,⟨Z1103,(R Z5441 u91 91),Z1103,Z1103⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨Z3255,Z6971,Z3255,Z3255⟩⟩,⟨⟨Z459,Z4977,(R Z7838 u116 116),Z459⟩,⟨Z1288,(R Z5529 u100 100),Z1288,Z1288⟩,⟨Z2435,Z6462,Z2435,Z2435⟩,⟨Z3530,Z7095,Z3530,Z3530⟩⟩,⟨⟨Z683,(R Z5220 u91 91),Z683,Z683⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨Z2665,Z6758,Z2665,Z2665⟩,⟨Z3778,Z7265,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,Z7505,(R u1 Z45 1)⟩,⟨Z915,Z5372,Z915,Z915⟩,⟨(R u117 Z1905 117),Z5781,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4610 u43 43) u107 107),(R Z7693 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z3337,(R Z6997 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5000 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1363 u28 28),Z5576,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2487,(R Z6554 u28 28),Z2487,Z2487⟩,⟨Z3575,(R (R Z7135 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z5248 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5669 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2749 117),Z6785,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3830,Z7298,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4387 u43 43) u107 107),Z7535,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),Z5394,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1969,(R (R Z5802 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6905,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R (R Z7739 u28 28) u116 116),(R u7 Z339 7)⟩,⟨Z1182,(R Z5482 u91 91),Z1182,Z1182⟩,⟨(R u12 Z2262 12),(R Z6130 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3425,Z7042,Z3425,Z3425⟩⟩,⟨⟨Z609,(R (R Z5027 u43 43) u107 107),Z609,Z609⟩,⟨Z1484,(R (R Z5599 u43 43) u107 107),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6713,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7182,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z771 12),Z5271,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1724,(R Z5690 u100 100),Z1724,Z1724⟩,⟨(R u126 Z2809 126),Z6811,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3873,(R Z7356 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,Z7440,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5735,Z1788,Z1788⟩,⟨Z2860,(R Z6845 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z266,(R Z4491 u100 100),(R Z7610 u116 116),Z266⟩,⟨(R u117 Z1064 117),(R Z5426 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2059 104),Z5841,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3120 u128 128),Z6940,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4950,(R Z7785 u116 116),(R u65 Z422 65)⟩,⟨Z1235,Z5511,Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),Z6374,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z7070,Z3498,Z3498⟩⟩,⟨⟨Z652,Z5205,Z652,Z652⟩,⟨Z1582,Z5629,Z1582,Z1582⟩,⟨Z2651,Z6742,Z2651,Z2651⟩,⟨Z3715,Z7244,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4256 u91 91),Z7470,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z5353 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1832,Z5763,Z1832,Z1832⟩,⟨(R u104 Z2914 104),(R Z6867 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z296,Z4568,(R Z7649 u28 28),Z296⟩,⟨Z1118,(R (R Z5446 u91 91) u100 100),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z5872,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6976,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4982 u43 43) u107 107),Z483,Z483⟩,⟨(R (R Z1314 u28 28) u30 30),Z5540,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2448 u107 107),Z6478,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3546,(R Z7108 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5229,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5655 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2671,Z6764,Z2671,Z2671⟩,⟨Z3787,Z7274,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4328 u91 91),Z7511,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z5376,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1919,Z5788,Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4616 u43 43) u107 107),Z7699,(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5468 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),Z6046,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z548 12),Z5011,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1431 84),Z5586,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,(R Z6594 u116 116),Z2507,Z2507⟩,⟨Z3606,(R Z7150 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z739 71),(R Z5252 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2758 117),(R Z6791 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3837,Z7308,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4400,Z7572,Z141⟩,⟨(R u84 Z1017 84),Z5401,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R (R Z5808 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6913,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4732,(R Z7750 u28 28),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5487 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6162 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3437,Z7047,Z3437,Z3437⟩⟩,⟨⟨Z621,Z5039,Z621,Z621⟩,⟨(R (R Z1495 u94 94) u125 125),Z5607,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2581 u54 54),Z6717,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3647,Z7193,Z3647,Z3647⟩⟩,⟨⟨Z782,(R (R Z5277 u43 43) u107 107),Z782,Z782⟩,⟨Z1746,(R Z5695 u100 100),Z1746,Z1746⟩,⟨(R u126 Z2816 126),Z6818,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7364,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4120,(R Z7447 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z5741,Z1803,Z1803⟩,⟨(R u117 Z2865 117),Z6849,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z270,(R (R Z4518 u43 43) u107 107),(R Z7628 u116 116),Z270⟩,⟨Z1077,(R Z5432 u91 91),Z1077,Z1077⟩,⟨(R u104 Z2072 104),Z5850,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6949 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4954 u91 91) u100 100),(R Z7801 u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z5519,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2403,(R Z6410 u28 28),Z2403,Z2403⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z5210 u91 91) u100 100),Z663,Z663⟩,⟨Z1594,Z5635,Z1594,Z1594⟩,⟨Z2657,Z6748,Z2657,Z2657⟩,⟨Z3756,(R Z7251 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4279 u43 43) u107 107),(R Z7477 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5357 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z5771,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6872 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4592 u43 43) u107 107),(R Z7658 u116 116),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R (R Z5452 u91 91) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,Z5970,Z2140,Z2140⟩,⟨Z3318,(R Z6982 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z487 u76 76),Z4989,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1328,Z5548,Z1328,Z1328⟩,⟨(R Z2452 u107 107),Z6506,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,Z7119,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z5660 u100 100),Z1649,Z1649⟩,⟨Z2678,Z6770,Z2678,Z2678⟩,⟨Z3821,(R Z7281 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4340 u91 91),Z7518,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5381,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5793 u43 43) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,Z7712,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3378,Z7012,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z555 12),Z5016,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5590 u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2535 121),Z6638,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7160,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z5257 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5679 u43 43) u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6797,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3859,Z7320,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,Z4420,(R Z7589 u28 28),Z194⟩,⟨(R (R u84 Z1021 84) u116 116),Z5407,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),(R (R Z5815 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4932,(R Z7756 u28 28),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R Z5492 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,Z6245,Z2295,Z2295⟩,⟨Z3446,Z7054,Z3446,Z3446⟩⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨(R Z1499 u125 125),Z5611,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2605,Z6722,Z2605,Z2605⟩,⟨Z3663,Z7198,Z3663,Z3663⟩⟩,⟨⟨Z798,(R (R Z5283 u43 43) u107 107),Z798,Z798⟩,⟨Z1758,(R Z5700 u100 100),Z1758,Z1758⟩,⟨Z2831,Z6823,Z2831,Z2831⟩,⟨Z3881,(R Z7381 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4211,(R Z7452 u28 28),(R u65 Z24 65)⟩,⟨Z859,(R Z5328 u100 100),Z859,Z859⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5753 u43 43) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2876,(R Z6854 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z288,Z4531,Z7637,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5436 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5855,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6957 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z446,(R Z4960 u91 91),(R Z7817 u116 116),Z446⟩,⟨(R u121 Z1271 121),(R Z5524 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2427 u43 43),Z6426,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,(R Z7080 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5214 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u91 91),Z5642,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2661 u116 116),(R Z6754 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,(R Z7256 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,Z7495,(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z5362 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1895 u53 53),Z5776,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2946 57),(R Z6881 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4600 u43 43) u107 107),Z7675,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5459 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3326,(R Z6990 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z4994 u100 100),Z491,Z491⟩,⟨(R Z1339 u94 94),(R (R Z5558 u43 43) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3569,(R Z7130 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z5244,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5664 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2689 u20 20),(R Z6777 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3826,Z7294,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4364 u91 91),(R Z7525 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5385 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1954 104),(R (R Z5797 u43 43) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,Z4688,(R Z7734 u28 28),Z334⟩,⟨(R u71 Z1171 71),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2258 12),Z6114,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3386,(R Z7032 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5021 u43 43) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1464,(R Z5595 u100 100),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6694 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,Z7173,Z3616,Z3616⟩⟩,⟨⟨Z754,Z5267,Z754,Z754⟩,⟨Z1712,(R Z5684 u100 100),Z1712,Z1712⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6803,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3863,Z7334,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,(R Z7594 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,Z5415,Z1028,Z1028⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5823,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6924,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4939,Z7769,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1221 84),(R Z5497 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6318,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,(R Z7058 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z635,Z5054,Z635,Z635⟩,⟨Z1560,Z5616,Z1560,Z1560⟩,⟨(R Z2612 u116 116),Z6728,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3672,Z7204,Z3672,Z3672⟩⟩,⟨⟨(R Z805 u76 76),Z5296,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1762 u100 100),(R Z5707 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2851 u53 53),Z6833,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3886,Z7387,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32459 ok32459)
