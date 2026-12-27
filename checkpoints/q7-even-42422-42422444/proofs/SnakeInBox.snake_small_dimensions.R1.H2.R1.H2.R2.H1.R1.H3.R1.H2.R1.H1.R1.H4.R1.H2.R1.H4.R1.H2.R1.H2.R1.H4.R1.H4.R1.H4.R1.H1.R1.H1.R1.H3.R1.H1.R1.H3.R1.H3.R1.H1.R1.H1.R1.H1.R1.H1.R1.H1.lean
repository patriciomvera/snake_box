import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 999903577189629984) (lf 90117)) (node (lf 12148056227) (lf 8855301932278463594524) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175112393) (lf 1130507971215212582) (lf 16175112393) (lf 16175112393))) (node (node (lf 352267) (lf 3539321) (lf 122058139484240) (lf 352267)) (node (lf 1351106279510409228) (lf 9150539918246993887276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 8634112179761805312100) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952559) (lf 1130525565012131902) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 123157382692916) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 1103473177566429196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249018081) (lf 738665111585325064) (lf 17249018081) (lf 17249018081))) (node (node (lf 981886983952621714) (lf 7379562404179991855128) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078618) (lf 8265123232001670463546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 1130500273828397082) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 891813890684928012) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3211609) (lf 828759099599880230) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8634031075386093895708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 126457528238156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 104461456883754) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 702645113813434392) (lf 891820483728162884) (lf 112711552835717)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 131957099724906) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 134703462678598) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 1080989262411497483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 7379562420672666271798) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830104726) (lf 16844587028) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 101164197216264) (lf 3416479) (lf 3416479))) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327662) (lf 109964048269376) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181492323) (lf 134701314785312) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 122052099178516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 91265371340838) (lf 4630683653)) (node (lf 1450151) (lf 9150666010240467468316) (lf 1450151) (lf 1450151)) (node (lf 48933703852101) (lf 125358553464916) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 1103489672657010736) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 1053936877918584843) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678124) (lf 8043681235024925491252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040845519) (lf 137997836353544) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 138004682096728) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 16644104312) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987383320) (lf 16442392596) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326221) (lf 8191264170624869285896) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293663) (lf 8855473066865280729112) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922744) (lf 125357211287616) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 134705073340448) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 101165136805910) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3285391) (lf 882802289893998640) (lf 1368199)) (node (lf 58827026571307) (lf 8043618180232095678508) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 8855491117547673960538) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 134703731900490) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 954868679756480523) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 8412670159695316156468) (lf 16174817457) (lf 16174817457)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 7010456377123196321800) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738707987) (lf 8412526029114077249560) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 9150666024534118629430) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020317460381850) (lf 1130511268676403222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162395) (lf 909804095509004300) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 1103492970386636836) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 101165405175834) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 999906875724562464) (lf 155655)) (node (lf 125906229436579) (lf 8265042150715703230492) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081609) (lf 1130512369261789222) (lf 16712081609) (lf 16712081609))) (node (node (lf 42333143932933) (lf 3391869) (lf 882809985938522174) (lf 42333143932933)) (node (lf 129754184655012) (lf 8486511174787770613804) (lf 129754184655012) (lf 129754184655012)) (node (lf 1495239061920104516) (lf 9150639028225121796196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958515) (lf 1130514570298343492) (lf 958515) (lf 958515))) (node (node (lf 29139004465171) (lf 1053962166686400519) (lf 29139004465171) (lf 29139004465171)) (node (lf 6863008549520194945170) (lf 9150620987438333214772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16376307922) (lf 1130507969470382092) (lf 16376307922) (lf 16376307922)) (node (lf 17248821441) (lf 747672310840082440) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 9150449835259330035736) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 9150593969139103825978) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 1130511268944838682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 891789697402585100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3440987) (lf 891813892429758502) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 119857237147676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512067) (lf 131955086458956) (lf 13490512067) (lf 13490512067)) (node (lf 1126030764565946570) (lf 138001997414442) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 918828891648401540) (lf 954846692946640920) (lf 999906875724660804) (lf 918828891648401540)) (node (lf 12819243183) (lf 7822239241346715402292) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 137999850315814) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 134703731048522) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 1053968763756265479) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 7822320307239519846454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 137999849668628) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7305766411889671651336) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 8855392002071987912728) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 112163071557696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 16443179040) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 12348751892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 1071961172301299754) (lf 13221568645)) (node (lf 12416589989) (lf 7527082324569524437036) (lf 12416589989) (lf 12416589989)) (node (lf 12101460473106039078920) (lf 126458065109076) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856929871) (lf 1130514568956166192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 900818890580885556) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 8855337974269622157364) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 1130494775062216712) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 891787497707831304) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233353) (lf 8412417942723020161048) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639157) (lf 119858981978166) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 138004682096660) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 8781650052977196253192) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 9150666008041444212760) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 128655746220096) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 1103473179177041956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 891795194960723990) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 909831590682116158) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 136354072559706) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 16845832272) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 9150539922645040398388) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 8191047997842755108872) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897410068490) (lf 9150395792063801491480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 8043645209526441345082) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 134700241453078) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 1071933684510261260) (lf 3293467) (lf 3293467))) (node (node (lf 12013854883) (lf 8855247889082935050268) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 8634085142770878251080) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941383) (lf 134701180977188) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260741) (lf 891802890870751264) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 828753601907441700) (lf 286739)) (node (lf 12148056197) (lf 7822338307344378200092) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664420122824) (lf 137999850078246) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 891817185730150462) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8634103141776224976940) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 138001863344196) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 1053965465221333003) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716796102272647188) (lf 9150666023434607001652) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 1103492968776024076) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 7231916385199915925512) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 8265042148516679974936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 8634112156672061128762) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17181712606) (lf 134700509823002) (lf 17181712606) (lf 17181712606)) (node (lf 3309863) (lf 855768595756695572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3162463) (lf 999900283486847014) (lf 872488965)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 8486511196778003169364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726117) (lf 16845045802) (lf 15906726117) (lf 15906726117))) (node (node (lf 253969) (lf 10201653272) (lf 108857557385286) (lf 253969)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 138003608412254) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 9150485880549023481910) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972287513) (lf 16443179028) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 8781505937789120135176) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 8412724187497681911832) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 116561118134336) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442819) (lf 108859503460384) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 7305604289999667413014) (lf 3260721) (lf 3260721)))) (node (node (node (lf 882795696314450053) (lf 3424615) (lf 101166881570864) (lf 882795696314450053)) (node (lf 1515685) (lf 8633886968994110799916) (lf 1515685) (lf 1515685)) (node (lf 13490495625) (lf 131955623329876) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 1130525564072607792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 837769590141796359) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 8043699249423435006004) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418129) (lf 1130500272620437512) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798647) (lf 7231799291609604079624) (lf 7986798647) (lf 7986798647))) (node (node (lf 12349284502) (lf 85772107743256) (lf 12349284502) (lf 12349284502)) (node (lf 106115288719513) (lf 9150593966940080570422) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224275482) (lf 1130493676490096662) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 738667307118788620) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919820312) (lf 7527046286976412385308) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5570617411) (lf 8486421118188385828936) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 134702523777060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 891797393312579610) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10268778629) (lf 3359091) (lf 1071961177267748926) (lf 10268778629)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 8634112177562782056544) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 138003608961118) (lf 1974385) (lf 1974385))) (node (node (lf 96766755176584) (lf 1117002667811340360) (lf 96766755176584) (lf 96766755176584)) (node (lf 3557187603) (lf 8634058110177997701172) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 76973665845260) (lf 1728659) (lf 1728659)) (node (lf 3113076) (lf 855758700152094728) (lf 3113076) (lf 3113076))) (node (node (lf 120407060603027) (lf 8264961083723387158552) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 8486403096093294919738) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312652513787934) (lf 1130534358420930582) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3473693) (lf 693631314334793740) (lf 3473693) (lf 3473693))) (node (node (lf 55528894341157) (lf 7822239228152575868956) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 125357748158536) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023753) (lf 1130534359360454692) (lf 15504023753) (lf 15504023753)) (node (lf 3260743) (lf 108856349114400) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 8781505953182282924068) (lf 1106053)) (node (lf 125906229436549) (lf 9150503880653881835548) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 8855464088253328293964) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479126669) (lf 100064618266635) (lf 999903577189777470) (lf 112710479126669)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 9150666050922397696102) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023669) (lf 1103492972668338246) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 1117015860944044043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134152566751396) (lf 8043618185729653817398) (lf 134152566751396) (lf 134152566751396)) (node (lf 16577716375) (lf 1130525561656688652) (lf 16577716375) (lf 16577716375)) (node (lf 3285391) (lf 855785093397463048) (lf 3285391) (lf 3285391))) (node (node (lf 10537353356) (lf 7822338305145354944536) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405471) (lf 128655343566906) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 1130525562596212762) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 107756703186964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 8781505954281794551846) (lf 1409392645)) (node (lf 11208532105) (lf 8634112140179386712092) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 8486529211176512684116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 138004682096682) (lf 16175177933) (lf 16175177933))) (node (node (lf 647199) (lf 10469212171) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 9150449850652492824628) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 138003608223824) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 1117024658043895920) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 9150503894947532996662) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 138001997414420) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 9150593950447406153752) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603345245797105700) (lf 138002265882656) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3441003) (lf 855780692129726512) (lf 319495)) (node (lf 1450121) (lf 7822239236948668891180) (lf 1450121) (lf 1450121)) (node (lf 58829979639883) (lf 125358956118106) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 138001461477438) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 12214255627) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 8855355988668131672116) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 1103489669972656136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 9150611981338590085174) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1130500273559961622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 101164465160204) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8265096218100487585864) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 1103489671851704356) (lf 15504007367) (lf 15504007367)) (node (lf 3440961) (lf 84667764391962) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490135177) (lf 3424633) (lf 108863999836230) (lf 13490135177)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398221003) (lf 128657893703776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657386792661942320) (lf 1130512370872401982) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570207763) (lf 1053954470104891403) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 1130488178260787212) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105581) (lf 74772696530952) (lf 2105581) (lf 2105581))) (node (node (lf 837756402579759250) (lf 8264979098121896673304) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 1130493676758532122) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553))) (node (node (lf 10773348923200854310916) (lf 9150422815860589019164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342723) (lf 9150639012831959007304) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974503) (lf 101166210785318) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 12348686368) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 891820483057057824) (lf 155653)) (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 8043735291414593568844) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974501) (lf 1103489671985922086) (lf 1974501) (lf 1974501))) (node (node (lf 614411) (lf 3187075) (lf 130854232637520) (lf 614411)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194289) (lf 1130534361105285182) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8634103146174271488052) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018049) (lf 828753600028393480) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 7822284261949826400280) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8634058113476532584506) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 138001058578458) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 101164465651724) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3227993) (lf 7010555472807673069606) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8855392004271011168284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 9150639015030982262860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407411962059) (lf 134702925594666) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552966797) (lf 819738698689216523) (lf 891820484265033796) (lf 112711552966797)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 136355146301546) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 138001997561926) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 1117018060974129252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307581975) (lf 7527136373262611120182) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254024700054) (lf 134701180551188) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 101164197281800) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 8412670144302153367576) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327646) (lf 7822338327135587500096) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 137999849668640) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 101166210138132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 891809487940616234) (lf 4630814725)) (node (lf 12416508041) (lf 131951865233436) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 8634112170965712289876) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 1103490772168654896) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433745) (lf 1080958476085461003) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 8265042163909842763828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071978770998051014) (lf 1103472077786349576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 1130534363252768862) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 16643981323) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 8634031089679745056822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048137830297449857048) (lf 16845045780) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162383) (lf 74772696924168) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 126454038577176) (lf 35736342732825) (lf 35736342732825)) (node (lf 140750441922736) (lf 8634112159970596012096) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369543845) (lf 138003608223776) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3309935) (lf 891809488611885104) (lf 1630343)) (node (lf 58826892337187) (lf 9150422824656682041388) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 9150639022727563657306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 138002266783818) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 1053947873035026439) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 8486457135990288580660) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 134699301863432) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 7305604282303086018568) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 8486313005409049673752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 131953610063926) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956382669815962) (lf 1130512368188047382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 76971182817292) (lf 3195163) (lf 3195163))) (node (node (lf 3422871587) (lf 8412526031313100505116) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 116561655005256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 1130514568150859812) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 7305793443383040573466) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 108857020432416) (lf 155659)) (node (lf 12148121765) (lf 8633977032190565351452) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 116561923440716) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 1130514568285077542) (lf 2040049) (lf 2040049))) (node (node (lf 42334217805837) (lf 3416479) (lf 882809986475393086) (lf 42334217805837)) (node (lf 129754184654988) (lf 8634085127377715462188) (lf 129754184654988) (lf 129754184654988)) (node (lf 1495239061920104460) (lf 128658162139236) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 134703328395332) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 14630469643) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 1103489670241091596) (lf 134154714497220) (lf 134154714497220)) (node (lf 1157561459784024256) (lf 8191102041038283653128) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888187405) (lf 105563317338136) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 123157785346106) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401054597152) (lf 1130512368456482842) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211559) (lf 101165136265236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3473755) (lf 909828290939273254) (lf 1597603)) (node (lf 11745419427) (lf 8412724189696705167388) (lf 11745419427) (lf 11745419427)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126029664987136202) (lf 138002265882666) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 918828892453732493) (lf 1008889888475185176) (lf 999906875724726340) (lf 918828892453732493)) (node (lf 16040468655) (lf 8043600170231632674868) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 138001460928574) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 138002265931850) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 1053968763756265483) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503578646) (lf 8043681236124437119030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 16844668948) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 855758701360300040) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 8412670166292385923136) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 16845832224) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 111056043720724) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 909835981346619434) (lf 11074117765)) (node (lf 11879620745) (lf 7822230229749414133804) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 9150639019429028773972) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929839) (lf 134701986218032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695879) (lf 1080962874132037643) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 9150485879449511854132) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 134699301552136) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 74772159561736) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 8633778871607937433624) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 8412724203990356328502) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909840411) (lf 1130488178931875862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 675616911396077580) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293649) (lf 131951596797976) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 9150666030031676768320) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130494776941264932) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506491) (lf 891795195497594902) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 104465953325118) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 8486529217773582450784) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913600174) (lf 16443179096) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9731940489) (lf 954873081225707592) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 738665108095631368) (lf 2056427) (lf 2056427))) (node (node (lf 102815008792731) (lf 98966247473176) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405433594008) (lf 8633941019886220738618) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1576312652513886286) (lf 1103503964563554326) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3326235) (lf 7305586270103599759372) (lf 3326235) (lf 3326235))) (node (node (lf 1017911383462019235) (lf 9150395794262824747036) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 101166210138144) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 101166076264484) (lf 548883)) (node (lf 15369412773) (lf 8265060165114212745244) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1103503965637296166) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3539325) (lf 8781541996272953114686) (lf 95117487743109)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 8855491124144743727206) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 1103503967650562116) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 1080987063388209159) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 131953475846196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14161600663) (lf 1130514566540247052) (lf 14161600663) (lf 14161600663)) (node (lf 3219847) (lf 7305703361494888349704) (lf 3219847) (lf 3219847))) (node (node (lf 1279039888305586188) (lf 8855337958876459368472) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 8855473085556978401338) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17181712606) (lf 137999044706330) (lf 17181712606) (lf 17181712606)) (node (lf 3326247) (lf 84668301131796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1071957877524906022) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8634103132980131954716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8634085149367948017748) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 134705073340458) (lf 15906726093) (lf 15906726093))) (node (node (lf 647185) (lf 10200743947) (lf 647185) (lf 647185)) (node (lf 1071961176731410598) (lf 7527109350565335220276) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 1103458883646619656) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 16442392656) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 1080992560946429959) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 16845832212) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 8486511163792654336024) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 8265123235300205346880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 134703462531104) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 101165136347158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3457383) (lf 101166881636400) (lf 1105927)) (node (lf 1351817) (lf 9150395803058917769260) (lf 1351817) (lf 1351817)) (node (lf 110514207752328) (lf 136353669906516) (lf 110514207752328) (lf 110514207752328)) (node (lf 110620845065368920025317422) (lf 1103512762401538096) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927837191354318982) (lf 900819990092513334) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460909) (lf 8265060178308352278580) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 134702523547656) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 6862963498122637312024) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416639129) (lf 123157516910646) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 1103473178237517846) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 747674506507747340) (lf 3227925) (lf 3227925))) (node (node (lf 87046201075363972919820304) (lf 7822194192156302082076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 8633995070778330677320) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 138001058660388) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 84668301180954) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004101) (lf 3252619) (lf 891820490707484740) (lf 13490004101)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 9150621011627589025888) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 134706147819630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9150566944242804670516) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 134699569807372) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 882780298318970888) (lf 2105595) (lf 2105595))) (node (node (lf 120409073885339) (lf 100065759117336) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 109963645616186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422429726) (lf 134700509429786) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3490077) (lf 855760899175350284) (lf 3490077) (lf 3490077))) (node (node (lf 55528357404677) (lf 100066027552796) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926090784102505085681668) (lf 8855473093253559795784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 134701314818086) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 891809487940616224) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 891802891542118436) (lf 1204357)) (node (lf 8412526040113556504708) (lf 112160655638556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 138000520839210) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552868493) (lf 105562176487435) (lf 1071961172301447230) (lf 112711552868493)) (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 129756131049612) (lf 131956831289446) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 15033491552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134152768102564) (lf 8633913996089433210934) (lf 134152768102564) (lf 134152768102564)) (node (lf 16577519767) (lf 1130534357749841932) (lf 16577519767) (lf 16577519767)) (node (lf 3293443) (lf 882806691161735176) (lf 3293443) (lf 3293443))) (node (node (lf 1286284) (lf 8265060162915189489688) (lf 1286284) (lf 1286284)) (node (lf 105015911309487) (lf 131953878499386) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 1130534358689366042) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 108856349032468) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 1368229) (lf 126454307012636) (lf 1368229) (lf 1368229)) (node (lf 48933703852103) (lf 8634103163766457532500) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 134702523875376) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 105565196386356) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 1103466580228128776) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 138004682096720) (lf 991349) (lf 991349))) (node (node (lf 48929945346069) (lf 16107233392) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 138002265882644) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 891787498379329544) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604253569890156580) (lf 16442327072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391797) (lf 7305703369191469744150) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3457387) (lf 8781505959779352690736) (lf 581639)) (node (lf 1515657) (lf 8633895976193365557292) (lf 1515657) (lf 1515657)) (node (lf 58829979607107) (lf 8634112174264247173210) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 134703329247300) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 1080966172666970123) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 9150503893848021368884) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298487312) (lf 1103490769484300296) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023607) (lf 693629111553441800) (lf 2023607) (lf 2023607))) (node (node (lf 50029725442067) (lf 9150359763266782461976) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288703129) (lf 125356540198966) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967331868874) (lf 134702523662358) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277079) (lf 855760899175251980) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8412670170690432434248) (lf 13624729795) (lf 13624729795)) (node (lf 15504007335) (lf 1130511269615927332) (lf 15504007335) (lf 15504007335)) (node (lf 3473729) (lf 7305703371390492999706) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 108863999901766) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 8265096202707324796972) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173263995074) (lf 9150666047623862812768) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 202317723467824) (lf 1130514569895690302) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812127763) (lf 13690830859) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8634085131775761973300) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 134699569905676) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007277) (lf 6125057697579801018376) (lf 2007277) (lf 2007277))) (node (node (lf 981871590655615122) (lf 8855274908481676066840) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451705688242) (lf 8412670162993851039802) (lf 137451705688242) (lf 137451705688242)) (node (lf 14967070879) (lf 1130494776270176282) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 7305658327697637818380) (lf 3244321) (lf 3244321))) (node (node (lf 10773348927598900822020) (lf 102265050841116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 128656283091016) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040039) (lf 134702523793446) (lf 2040039) (lf 2040039)) (node (lf 3195211) (lf 12348751904) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 107757508788256) (lf 286725)) (node (lf 99517413499043) (lf 105563585773596) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 8486457149184428113996) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040037) (lf 1130511269750145062) (lf 2040037) (lf 2040037))) (node (node (lf 1155085) (lf 3219847) (lf 7305793463174249873470) (lf 1155085)) (node (lf 130303739076749) (lf 8634058105779951190060) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 1103490773510832196) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9150611980239078457396) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 137998104870924) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248952545) (lf 7305658325498614562824) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 8043645190834743672856) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 8855419042361449857082) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7231979437793722482700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3277145) (lf 855785095410728998) (lf 1597575)) (node (lf 10847144912192639614982) (lf 9150539909450900865052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106405347334) (lf 128656551526476) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9224444023324234498250) (lf 138001460477994) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 774704907479523460) (lf 864774695634010119) (lf 8191246189211708604484) (lf 774704907479523460)) (node (lf 7449600047) (lf 7379517383576880857140) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 136355548954736) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 1130525565549002822) (lf 2023651) (lf 2023651))) (node (node (lf 10256632912558071889926) (lf 15301640199) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170161703) (lf 9150449851752004452406) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830006422) (lf 137999715434516) (lf 135254830006422) (lf 135254830006422)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 8486457120597125791768) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 8265060184905422045248) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772459235) (lf 16844668960) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 104465953177620) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 12348686378) (lf 9463472261)) (node (lf 1515687) (lf 136349911810076) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 8855473099850629562452) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1130512369932877872) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 11543085067) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 8412616116499787612212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 1130493675550572552) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 630578715964833800) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 7822122132363240767512) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 134705073340436) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1071931485487497224) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 9150638986443679940632) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441873584) (lf 8855473088855513284672) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074083391570215076) (lf 134706147213344) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 882787995705966614) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3342703) (lf 891809489148756016) (lf 1122313)) (node (lf 58827831877675) (lf 102266124582956) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 128657491050586) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796814) (lf 12348989520) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288604689) (lf 1080969472745799744) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 8634031088580233429044) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 137997836746760) (lf 1745107) (lf 1745107)) (node (lf 206716307144792) (lf 693629114774667272) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85232590831888008332066826) (lf 8633886957998994522136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 76971719688204) (lf 3244315) (lf 3244315))) (node (node (lf 6644097059) (lf 8486313007608072929308) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 134701180911652) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7453376403172240179226) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 108857557303328) (lf 286731)) (node (lf 11611185285) (lf 9150485866255372320796) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 119860458373196) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974473) (lf 134701315129382) (lf 1974473) (lf 1974473))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 8781532989073698357310) (lf 80999653353768227677749252)) (node (lf 129753983254668) (lf 9150593961442522431532) (lf 129753983254668) (lf 129753983254668)) (node (lf 1495237412451287052) (lf 9150666049822886068324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 138001863278660) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 1026943867054456839) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461703204) (lf 9150639001836842729524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16376307908) (lf 1103490769752735756) (lf 16376307908) (lf 16376307908)) (node (lf 3162371) (lf 999873890375516168) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 7527172385566955733016) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 9150611983537613340730) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17181712606) (lf 1103492969715548186) (lf 17181712606) (lf 17181712606)) (node (lf 3227943) (lf 882787994900283412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 3490139) (lf 101166210482214) (lf 873787397950718084)) (node (lf 12282290339) (lf 8855446047466539712540) (lf 12282290339) (lf 12282290339)) (node (lf 13893165251) (lf 119860995244116) (lf 13893165251) (lf 13893165251)) (node (lf 1126030764498763978) (lf 16442327082) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 918828892453707908) (lf 1026904284635267083) (lf 1071964470836396100) (lf 918828892453707908)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 138001997799494) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 138002265997386) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 1117019160485757030) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 8265042165009354391606) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 134701985955860) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 855758701897170952) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 8634031095177303195712) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 138001460477984) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 5906235412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 108857020432426) (lf 13221601413)) (node (lf 1450149) (lf 8264952087519248678956) (lf 1450149) (lf 1450149)) (node (lf 110514274869385) (lf 128657088397396) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897103) (lf 138000521101360) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 109963242962996) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 137997836435464) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 6051207670890045292552) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165338640520) (lf 8855139800492854706200) (lf 101165338640520) (lf 101165338640520)) (node (lf 136901614297269) (lf 8486511180285328752694) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 134700240994326) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 693631310173995020) (lf 3326223) (lf 3326223))) (node (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5570601027) (lf 131954281152576) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780423) (lf 137999715483684) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522875) (lf 82469278318614) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 104465953390654) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 8265042159511796252716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317645164718) (lf 16845832280) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456909) (lf 1008916274136809479) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 8265123228703135580212) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1103512759717183496) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 747672307484590088) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 7527091320773662916632) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 1130525562327777302) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 7010456379322219577356) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 123158724870216) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 891803990382395424) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7231979450987862016036) (lf 548899)) (node (lf 99517413499013) (lf 8633995046589074866204) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8486529206778466173004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 1130525563401519142) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112709673787525) (lf 3383707) (lf 909831584239665214) (lf 112709673787525)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 9150639029324633423974) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 1080987063388209163) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098979476296319140) (lf 136351522422836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16577716423) (lf 134699570298892) (lf 16577716423) (lf 16577716423)) (node (lf 3252619) (lf 792708306576998408) (lf 3252619) (lf 3252619))) (node (node (lf 1286298) (lf 9150485864056349065240) (lf 1286298) (lf 1286298)) (node (lf 106115691405495) (lf 126456320278586) (lf 106115691405495) (lf 106115691405495)) (node (lf 2097377) (lf 137999044771866) (lf 2097377) (lf 2097377)) (node (lf 3162411) (lf 12348293140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 7231979452087373643814) (lf 2483101701)) (node (lf 11879637157) (lf 9150611967044938924060) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 9150593983432754987092) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 138003608223786) (lf 15906726061) (lf 15906726061))) (node (node (lf 385035) (lf 810733698323546123) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 134699301371912) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 16845045840) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1080992560946429963) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 7822338321638029361206) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 138001460477972) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 882780299124572168) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 8634085116382599184408) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 8634058116775067467840) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 891795194289324054) (lf 3326257) (lf 3326257)))) (node (node (node (lf 73735) (lf 3359083) (lf 7231979457584931782704) (lf 73735)) (node (lf 12416589961) (lf 98967589650476) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 1130534360165761072) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8412634130898297126964) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 138001058430984) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 675614716265152520) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165338640520) (lf 7379472332187444281368) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622839) (lf 8634103147273783115830) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1130494776001740822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 76968632680460) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919787536) (lf 8412490002516081475612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 9150503904843137646664) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 1103486373316771876) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 828753601236353050) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 107764488208452) (lf 110511187435657)) (node (lf 26941055131661) (lf 8633995055385167888428) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 126458870415456) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 202317723713616) (lf 138004682702958) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1543675923) (lf 13422362635) (lf 1543675923) (lf 1543675923)) (node (lf 92484965266054652776169490) (lf 119858847760436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698569875) (lf 137998104690700) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 891787497707929608) (lf 2056429) (lf 2056429))) (node (node (lf 120409073901723) (lf 7527109335172172431384) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 7822338323837052616762) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 137999044313114) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 891789696731185164) (lf 3522845) (lf 3522845))) (node (node (lf 10773132750418740527108) (lf 7527109337371195686940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 137999849701414) (lf 16712081639) (lf 16712081639)) (node (lf 3342663) (lf 104465953177632) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 891802892078989348) (lf 1335429)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 125358016593996) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 16443179050) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 123154362793995) (lf 999903577189843006) (lf 95118293049477)) (node (lf 4228243499) (lf 128654404042796) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 136354877866086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 134703462613062) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9150422830154240180278) (lf 1499191) (lf 1499191)) (node (lf 135254830104774) (lf 137998775795732) (lf 135254830104774) (lf 135254830104774)) (node (lf 3318163) (lf 891813890416492552) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 8855355973274968883224) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 136351925076026) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 134701180551200) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 5368971284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 891803991053746214) (lf 4630618117)) (node (lf 12416589991) (lf 9150638988642703196188) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 8855464092651374805076) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 138001058758704) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 981879282806915079) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 7527172400960118521908) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972615) (lf 1130488177992351752) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 134705073340504) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 16107044875) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 16442327060) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 891787498916200456) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 9150611964845915668504) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 123158187999296) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603345245796859940) (lf 16844980256) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3424565) (lf 891813891356016662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3211631) (lf 7305793455477668479024) (lf 1122439)) (node (lf 828759099600830600) (lf 100067101294636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 8855473103149164445786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 134703463465030) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 12482723851) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 112162266251316) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 1130512367248523272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 6051225685288554807304) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 126456051843126) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 138001058545686) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293463) (lf 882782497342128140) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 8634031099575349706824) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 1103490771363348516) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 855785094605422618) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3473785) (lf 111063023091786) (lf 106507)) (node (lf 1351106279510458380) (lf 8412670155297269645356) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173398212802) (lf 131956428636256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194349) (lf 138001460625470) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403111059) (lf 1008922871206674443) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 137998104789004) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754267570412) (lf 7010501413119470108680) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 981886983952629915) (lf 9150422813661565763608) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 137451705688218) (lf 9150539925943575281722) (lf 137451705688218) (lf 137451705688218)) (node (lf 1008928926708908190) (lf 137999044395034) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 828759097855049740) (lf 3277089) (lf 3277089))) (node (node (lf 10773348927599370608644) (lf 8043645193033766928412) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311491) (lf 9150666034429723279432) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 138001058676774) (lf 1892553) (lf 1892553)) (node (lf 3244363) (lf 104458973855776) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 107758045659168) (lf 548869)) (node (lf 125905692565667) (lf 7822320292945868685340) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 8634031101774372962380) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876169) (lf 1103490771497566246) (lf 1876169) (lf 1876169))) (node (node (lf 24740152582149) (lf 3375485) (lf 7453367415764194721854) (lf 24740152582149)) (node (lf 96768634421388) (lf 119858310889516) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388872717) (lf 126459138850916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 1130512371275055172) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 945853788618670227) (lf 1008926169741606923) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550824083) (lf 125356405981236) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497220) (lf 1130500272888872972) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248952513) (lf 747672310303211528) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 8855301930079440338968) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 119859250413626) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 1103489671180615706) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 855760900920426508) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3359067) (lf 882806693175001126) (lf 1335443)) (node (lf 10847144912193109417990) (lf 116558702215196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946594) (lf 138001863180330) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 918820095555379332) (lf 900803497418096664) (lf 107758045757508) (lf 918820095555379332)) (node (lf 11879702695) (lf 7527091336166825705524) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 137999045009434) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1130534361642156102) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856673923078) (lf 15301640203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568218308758) (lf 134701314785300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3514795) (lf 7231979435594699227144) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 8634031073187070640152) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 9150503900445091135552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 138000520839200) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 12348686356) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 882809985133166634) (lf 11074084997)) (node (lf 1368201) (lf 7084360466799689891884) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 9150621005030519259220) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1103492971191943216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 864790088797028363) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 8633977045384704884788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434569) (lf 1103473177297993736) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 882780298318872584) (lf 2007253) (lf 2007253))) (node (node (lf 48929945329673) (lf 8264843990133075312664) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 116560447045686) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905995) (lf 134706147213332) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 1071931485487562760) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 128653061865496) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138004682096672) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7453376400973216923670) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 96762929479728) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 131956025983066) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913796782) (lf 16443179088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5436088337) (lf 12886007872) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 8855392017465150701620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 134699301928968) (lf 14698586323) (lf 14698586323)) (node (lf 17249018103) (lf 693629115311538184) (lf 17249018103) (lf 17249018103))) (node (node (lf 85232590957989897477251082) (lf 8855247886883911794712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184537) (lf 7379562422871689527354) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034767) (lf 137998776270870) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 999876089398591500) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 8633886960198017777692) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 119860189937736) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 137999715794980) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 891797393983979546) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3293521) (lf 5906235424) (lf 548875)) (node (lf 15369347237) (lf 109961632350236) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 8412724216084984234060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040009) (lf 137999850012710) (lf 2040009) (lf 2040009))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 891817185193279550) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1495239061920055308) (lf 131956697071716) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 134703328460868) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 1026943867054456843) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460461703188) (lf 128654940913716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005383) (lf 1130512367516958732) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 7010555456314998652936) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 7822320290746845429784) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 125356808634426) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843422) (lf 1130514567479771162) (lf 1843422) (lf 1843422)) (node (lf 3260711) (lf 891795194289242132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3539291) (lf 101166210547750) (lf 1089541)) (node (lf 12282355879) (lf 123155772080156) (lf 12282355879) (lf 12282355879)) (node (lf 15503777987) (lf 8412724220483030745172) (lf 15503777987) (lf 15503777987)) (node (lf 16175177963) (lf 16844980266) (lf 16175177963) (lf 16175177963))) (node (node (lf 139271) (lf 1116976279532273688) (lf 909835982286176326) (lf 139271)) (node (lf 16040452263) (lf 8633895980591412068404) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 138002266234954) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 12282175639) (lf 15436144742) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 8633977046484216512566) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 138000520839188) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 8191210127429340741640) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 9150539929242110165056) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 134703328296992) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 122052099571732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 108857557303338) (lf 13221798021)) (node (lf 12416491657) (lf 8412526040109193527340) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 9150666041026793046100) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 134701986283568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 12080021515) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 7822338320538517733428) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 1103478674856214536) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 828744803935240200) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268885128) (lf 9150287705672744402968) (lf 10268885128) (lf 10268885128)) (node (lf 12953526455) (lf 8634085132875273601078) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 137998775877654) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 76967961591820) (lf 3178773) (lf 3178773))) (node (node (lf 87046200935750735069642768) (lf 6641602571436743295004) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 1130500274499485732) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 855768595756744730) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205143287027277830) (lf 3539313) (lf 999903583229689918) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8633977040986658373676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 125359358771296) (lf 129207314784459) (lf 129207314784459)) (node (lf 1076488969238724782) (lf 134705074077790) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 8486484157588052852788) (lf 3557187619) (lf 3557187619)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 101164196823048) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 7822239225953552613400) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1103512760656707606) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 7305604284502109274124) (lf 3440925) (lf 3440925))) (node (node (lf 55528894275619) (lf 7527091322972686172188) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128805) (lf 1103512761596231716) (lf 16175128805) (lf 16175128805)) (node (lf 3227975) (lf 91264834125856) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 855774095059959844) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8855355975473992138780) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8634103159368411021388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 1103512761730449446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 83571943604235) (lf 104459510874174) (lf 95118293082253)) (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049668) (lf 128658296356966) (lf 129756131049668) (lf 129756131049668)) (node (lf 13651122103079349665842) (lf 1130534361507938372) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83417800140907063963435012) (lf 1117015860944044039) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152768102578) (lf 7084387493895012302902) (lf 134152768102578) (lf 134152768102578)) (node (lf 14966907031) (lf 134699570364428) (lf 14966907031) (lf 14966907031)) (node (lf 3260675) (lf 792708307113869320) (lf 3260675) (lf 3260675))) (node (node (lf 10537353356) (lf 109961363914776) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405487) (lf 8855491099955487916090) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 1103503964831989786) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 104457765650452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 855775194571587622) (lf 4630585349)) (node (lf 12416508069) (lf 125354795368476) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 123159530176596) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 134706147213354) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 864776894657298443) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 8633941016587685855284) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 137997836255240) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 134705073340496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768341) (lf 15704342539) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 108859503460372) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 882780299661443080) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 8855446045267516456984) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 119859653066816) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345245797105732) (lf 134703730999328) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3277107) (lf 828753600967917590) (lf 3277107) (lf 3277107)))) (node (node (node (lf 188423) (lf 3391851) (lf 7305766433879904206896) (lf 188423)) (node (lf 1515697) (lf 7527091331768779194412) (lf 1515697) (lf 1515697)) (node (lf 58829979623499) (lf 123159932829786) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 134702926594110) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 8633995059783214399540) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 1130507969201946632) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 675614716802023432) (lf 2023655) (lf 2023655))) (node (node (lf 12349284488) (lf 7822194189957278826520) (lf 12349284488) (lf 12349284488)) (node (lf 136901614297241) (lf 8855464076158700388406) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 137998775959574) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 792710503452540940) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972785569808) (lf 8486276978811053899804) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 112163608428616) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 1130507971080994852) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 7305658335394219212826) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490069641) (lf 3408249) (lf 107764488273988) (lf 13490069641)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576194228418) (lf 9150639026026098540640) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317723713584) (lf 1130511271360757822) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812111379) (lf 1008918473160097799) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 8412724202890844700724) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1103466580496564236) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 74772159660040) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 8043618169236979400728) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 8043699252721969889338) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321423) (lf 1103472078994309146) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 76971719786508) (lf 3178785) (lf 3178785))) (node (node (lf 10773348927599370608674) (lf 8043618171436002656284) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943860034904068) (lf 126457259802696) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175128777) (lf 1130500274633703462) (lf 16175128777) (lf 16175128777)) (node (lf 3490121) (lf 108863999754272) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 101166210170918) (lf 1597573)) (node (lf 56628540203047) (lf 8412670146501176623132) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027628456416746422278) (lf 9150621000632472748108) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545428901930) (lf 16845832234) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 1105931) (lf 1071961172301512766) (lf 112710479093893)) (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 129756131000460) (lf 9150666053121420951658) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007251) (lf 138001997496390) (lf 2007251) (lf 2007251))) (node (node (lf 30238650327059) (lf 1053967664244621323) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307680295) (lf 102266795671606) (lf 34638307680295) (lf 34638307680295)) (node (lf 122059885166742) (lf 16441933844) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 909828288926007304) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 112160387203096) (lf 2214846491) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 7822320312737077985344) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806307) (lf 137999715434528) (lf 6778806307) (lf 6778806307)) (node (lf 3375405) (lf 5905842196) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 891803991590617126) (lf 2483200005)) (node (lf 11879637129) (lf 128653330300956) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1130507971886301232) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 7822320306140008218676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 134699301470216) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 138003608223832) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 16643981319) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925142) (lf 8412670160794827784246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601361141784) (lf 16844980244) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293453) (lf 909801897425715208) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749213) (lf 125354526933016) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119024) (lf 9150611986836148224064) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789637) (lf 16442392608) (lf 15369789637) (lf 15369789637)) (node (lf 3473717) (lf 101165136740374) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3244399) (lf 882802289357127728) (lf 1237127)) (node (lf 32438747504683) (lf 7084387488397454164012) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 126458467762266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 138001998348358) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 900825483422728199) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 8265096207105371308084) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 6125012661583527231496) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738740763) (lf 7379508360984463310872) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 128655075131446) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331803290) (lf 1130507970141470742) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326231) (lf 891789696731086860) (lf 3326231) (lf 3326231))) (node (node (lf 3422855203) (lf 7527082315773431414812) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8855392028460266979400) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 1130512369127571492) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 891813891624452122) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3506553) (lf 12348751952) (lf 221195)) (node (lf 1351104630041640972) (lf 8634031084182186917932) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 136354475212896) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 138001460691006) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 1053958868151468043) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 9150593965840568942644) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 1130493675819008012) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018097) (lf 7305649318299359805448) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983818403986) (lf 102264782405656) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 137451504287898) (lf 116560715481146) (lf 137451504287898) (lf 137451504287898)) (node (lf 1843297) (lf 1103478676064174106) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7305703363693911605260) (lf 3326241) (lf 3326241))) (node (node (lf 11611185315) (lf 8412580074508629049372) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 131954818023496) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 1103486373450989606) (lf 16712081637) (lf 16712081637)) (node (lf 3342667) (lf 104459510726688) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46746e380d900fa1bd471c828d234206f40dc81b51d8635c46cd8235027a468a11ac057229245948c380bd053608d470c51a18e32467415486ef2341468e1258ceea343454c1d2519f910a1d8a8cec6f50515455638c86f50dde030406183a505b20a2c38c86ef0182030c1d282d91caa0eac8a180c504e21bcc37686eb013603ac23c8ebb1b8e0f146778eb122ca0cb402a80831c320a548aa519b91061faa8ccc4a500b606ac8cbc0bd0e8e1c543f7841ea32b02f43b19193910a1d1238cc7191ce946463bb81cea30f03ec02b9186a31f1bbc1d280d3075612840e680bd231b455c3bb51458dde1bb40be48bd8d5e1a8c02f80610682451238cce390dde371c38c8e55076e0e8418e832f065a35c470c805703c20a6c1248255044237c46778789006a037c09e87b18e1e1cac03347199c7222f41398df104ea346c02582930f621bbc3768dc722ca093c677871903060294060914302fa0c74197832d1b3635c470c80fb03c245f238cc05501ca459414980810e3206f40dc81b51d8635c46cd9149027a462e07d9189817a461e3a391858e2a1d6409147198526020437783a9074a0cbc19683ab1ae2386409e8718a30306d489c47b1917a38e404086ef01860a4415682a91c32395413982751be2346c02580a5030646041d083ab1b8e1ec41278cee8f631c640a18d488e3303948b28059039a1ddc3bd877d0e1e1c5438c87430e5e1ec405e806f058e131c75d51819c7222f41548e5504e637c41568e1903c20a4418e832f1ae2093c6778dc722ff016411087890e1e1cac070916522fa04f40018066a2fb016409e812122eb08848b9c75b10c21e3a8b5c12100ce453e3ab914d91061caa89ec779226b22143a848bd8dde453445e916b074244d48a688bd22d6459c89e8e38917b1bb445e91671c721bac35686a3037a06e40da8ec31ae2366c07d914f22e545ae1d58e390dda1bbc8a68a610dd62a1413388bd22ce02048c080d122fd44f689e8d70a29b453471c5153876e39d28a6d16b075645f48ba9167010245340688291055a0aa470c8e5500b2454a8a6c08100be1bbc1d4831d065e0cdc70c805903c20a6c110878d0e2a1d1c8c2916705be371c06984a12299461637983c4a307455475d516ba2d645f68ba91671ae2460c71c913da2fa03cc07d913ca30735c402b917522ce0eac8c180d105220aa472a8e390102454a8c1d17523031bbc1d4834f1ce945fe1548e5522a7454c6e3517d80ae1bbc1d083a5063a0a4415681291c3245ee3ae81e1044245e638e8790a2ef166c30d87298e5221528bac6ed0dd61ab435181bd037206d47618d9b0a9645ce7589171a20a149a42bc88b10ad45be07381cca2db1e4405e871d0e9545ae3779135074145a637786ed22bd459e6e39165833a1bbc376819f0342366c8af8d70a2c707841105161a26a35c28afc0fd0301457615f915b817a45663d5915791061d0a8aac6ed0dd603a415f87ab0e1e1d0c05e84a3094a451a8a9c6ef0dda039415f87ab0f621c3c38c87430efa02f48a48ec30afa15fc0e98183229605f46cd5151849a0f128a7cd9b1b8e452c8a4807f0dde1bb4375854b150a298413381650ec61c4c3a2914d817a039c75d514b830a35228a4c6ed0dd612c425691479d4e441475851458dde031c06483a8a2871bbc8a0c0c101860ea2435c6770e4b1c94435513f878a0e9289ed1391b3544ee1099102a2731bbc3768180a26f0cb473a5135865e39d21d1c6ad0d46148a1d0c3a3019a0e82899c6ef0dd60ac433780cf0749100636384010a0d44c641d85888e4f1c9c43f512f825e0d02896c099093d44ae36686dea1ab21dc390c72111124352885d10b0f8944a643b87bb91161eea892c6c922491c8e43c87230fb20eba893c2b5075d449617b83168e531ca4443c8870de120ee889883a8fab1ca43ea511b8d86446a891c4e10aa1448639487d507611f0e44a87c2a23f1b0c17c8361062d205e40b8723111b2234378511d8d8e446e2728508a1e30c3c3dec6f121e21ef288cc1c7222f0ec488ac7d722271c8444486f0a2231aec370482790f6205a3b6c827112a1db2409c813221f2254413510d904e442e44a887486fb1bbc1be484d90f61ef2168c2e505a2034a271c67d0df90f363788887111a1ca43918827109a21142a785b70b721a341e680430baa076c27084e307e6005c3f188830e19442600d80290821441e28b850f020d14961ed8524a20b12dc1ed847ca2071b241ac8314a2031e2487fc8830f550dfe377837ea1fb21843ad50fb886217642f186b6a1f30be418a50f7819600b287ac6bd0b7a43ce378884521e321ec44650ef897211f2876c4c101a543ae35286b10a4143a625184da9063220c41850e78dd61bbc5cc50e589ae438e3f590e19106201a86fc2ab0cd9149625b84748a3f1494353851ea1bb1bcc2ca50db99c2152c67550d98e121bf286bc6f1075e222444587d6a177223439187bd11121c8443b90ba8dc71b3c29c86e2a1ab1aec37850d38a9e43463788827219f225444350cd8d761b842dc90cb90ee210e4458842a1931bc43d2886d111d431e22b8552a18b04140ca50c3820a05ea860c6bb0d9e1b8a85fc4e909d600b285ec6bb21771b8c347830ca173192432580bca16f0ae433d50b585e60e141b9427b857209ea36fc6bb0dbd42ce26684d31821) (ReplayFast.packedGroup 6 0x2a16040805903c247c4135878b125322143cb4909846a45948ec80af03720aec32c8617095e020414c86f50dda1bac0d5854b12122a14144825104a624a405e87470e2a37f43c691f09253038466a4659810206e428b86eb0dda44148b48d8f1c163abc0d581e1096a480c89b42bb8102145c37586ed220a45a414c8273125219cc15c82bb0cb2363c7058eaf035601648f884b522d92ed68e1878c8cb31bb437586171d72196402c92071211196625786171d721bcc37686eb0cb21c543c691f11af6372c2a58251078a2ed232cc85f0cb124a628b91690532481425786170ca6217c38a878d12523854499c05923e124a637686eb126617e4494920918b524ce37686eb12663184904d1f1240f152c6bd520581021bac37691050532382c02c91f10f1a1c543a386eb0dda44148b48d8f0532145c75784b5035602f4901c0e51b7102be8b286ab0d4617b4057920318bb1bac62e8265192d480e057916523ee1a8c35585ed037245a411a91d905321bd437992031af647c43c4870f0f561a1c6c980e90ce6324a901c6f5015e480c144808122ca1a8c35585ed046a476437986ed0d0e326c3398c5d1c1e3a7c0f084b304a646a489b815f18bd480e8b286a30d5617b454c47378e86220c39b5201809a02a28fcc43f1c6128c606d82790585279602280a493af275c4f281f1146131763778b94815f08d471480af22ca1a8c35585ed23b21bd437986871c5e19cc5f9843b1c6102be2199165037245a48ec8235015e31748d491f8a3ff12bc2598e9a8e3f1fd438ec0bd0e3e1d32283c7890f221c3c38e872b0fe6141a62ed16523ee1a8c35585ed037245a411a8c5d23b147f638a91b98e8e02f262ec6f50de61a1c5c9d1a905321bbc37691b71afa38a47178ccd096619cc62e8b9302be39b605e87430e8e1c3c38a872b0fde141e8dc806a815f459435186ab0bda06e48b4823523b21bd437980af23fa1a1c8ff8506988b21cc3f749c18afa1472283c07913821ab434d825b08a2183c2838c99188a14cc73651ff8ce638ba8fec43323f147ee3c888370fe547e68fb86a30d5617b437a86f30d0e47d2649c6ef0dd6324c5c98265058547de02c805b1c1147d604082990dde1bb437591f5095219cc6498c5d1726099416187ab0e1e1d0c3c480bd23e2057c6bd51f59c1e3a7c8f884b323e902be2199165046a476414c80af016603a47178e0f1d3e47c48fac7910e3a1fcc21251f38d5a1a8c28e51f183c2088a8f3c0e71b4d47668ec91e719a247a606f8da6a3cf096c71e51e38de61bbc35786a3068247861e283a0a3bf0f3c21351d9846a477c8b28df7054647840ce81b9036a360403f91d8a3c345946fb823523d2386c8f191e123cd478e0f082a300b21bb437591691b02478c11185d11c8a441472486170a2e39448f7c54b18c947b63068430a3c7477c15180590f1a1c543a391e2a3d7174421051e98102386a8f3d1df0546476671e825104b647628f2c05922c6386a8f1c0bd23c3369c0cf81a11b0245a46ac51df8dda1bac25784b323bb39248828e44a3b7174421251d99b4e373c66891af1ab1475e8828ea4a3ab1d6409051d39b1644146c751d180ce000c09051bfa37e02f28e7c08d057e473639c91cb910a1eb28e4d1c5017947068e080bca38f21cc3ac51c58eb2470e4398746a3831d2487e8120a2cb08ec8b251bf8e960b143d9c71d0f6546f68dd8d99035e352a8ddc1a7035635b28dcc007084146de03f80811af946a607480e119c9459615686f30dde46a48b251b59afa069c6ab4dd39ba609cc70f51b391061d5a8d4c235033a06f40dc81b5234e020414f91a91b9e35446bc8d9f1bda039425a918b027a374c1218cc4a363061469251a9846a469c14f8081037206f40ce91a91b4e356472884b5235e46c4668518b80ae462a8d8c2431c7946be02b803501be04f48d6c067235702f48abd1570e5546a611a91a7037206f40ce8273048a46a407280e91b7946a614f808123521eac38787431aba39c402b84b5017946a614f82c30ce639a28d3c2451c3d469643087669bb71bcc37780c1227d1c666ed8cc50872377a11ac6f50e3208d4144915322aa39d28b3c5c7084d455637783b7065a0e828a9d167046a37c470c81db00b2455437791a51caa0aa471c80810536469c8a983a9074a0c741db82210f1a21cc45e874701a6128405e51539c720a6c04080590dde06f47619149017a1d1c38a878d22c60c748a951a78e32469472a8dc70dde037c67791a7037246a48a9d153074146a635786a304aa0d028d3c2a90dde0b4c1d251a5846a1c6437a9161856a0a2289bc29500b21bbc05e915d0e8e0eac38a83a10f1a0c741104235846a1c6413886ef050638e472a8081052645840ce81bd03723b0c6b88dc72292015c07280bd0e8e1c543c691371c3245748d1d16307560c741d05137a2c2067411a87191c7202041418e55052606f47619149037235c402b8dc701ca02f43a1870f0f5609c415f86ef075644dc1d05161846a1c6414186f30dde4584156916587520e9419683c4a2c3371c11a8719050639548d18cef1c72386402c8293010209c4377916522c20e841d59182a29b45343c4517f834e04828b0c2350e320a0c72a8e3903c20a4c18e917f22c1468e1278e74a343220c3c4519d8de61bbc1d483a5069e0f1211acd1b0e32)) (q (ReplayFast.packedGroup 6 0x1cba5f9c6ed0dd633848828cdc9257016465447158c2e382a32cc6ed0dd612bc25983719c16441470441e580ae482a057c1e522ca1964705823523b202bc8f18df501021bac37691051c1212cc6aa829906e2368a0f2c0af22ca07948f1470f81d202f20f2c25103c90c9e44a87c486430e941a783a883cb01641908659015e08d48ec82990dda1bac12d81e5220a35946f18ce103b6038401a83270e2a0b0c32382230f121c3c395892a8e2b01643d787150e5e24ae033885f827a36e2193c2731c55079612d8059015e08d48ec829922ca1bd437986ab0d4617b442f892b1bbe33148d484b30ba21a1c6f38673087a2fcc28386070c1e088c1138c831932079419390cc98bb10fc756492b846a4764057885f0b9e0c8437a86f3125617443238cdd0d0e31744e5492ba3b246a40ed91650d461aac2f68059046a0a6411187890e1e1cac4958cdd006a019c62ec1411d452f0e1ea849e925708d425987890e1e1eac495823523b20a6437a86f30d0e33943398c93199924ae3c4870f0e5600d42838067087a04f46de485f80b20a646a88cb91ac6076c07084b30ba2088c283843d1acd0c868b286a323b219643778c5d07421abc05783410642355c71580570dde0e8418e823505321bb437586ab0d4644142f6913701a211f46fa8e29005212cc2e89181178624ac11391b50f1a1c543a3885f017a0af432951378dd61bb488286ef0d5a1a8c89b83a498bb02bc62e8d5718ba196405791d922ca08d47158df51c3e1bac376910500ae0a641a7914301a211f47148da500520f1c25985d101ca06848c084270fde46dc8fe51438dd61bb488286ef0d5a1a8c1d49137837a149a62ec6590642398c8b28321046a47646fe86a30d561bac37691050bda0a6472f85d118ba2a125cbc6ed0dd61c4e8828e9e8643020432c80af046a476414c91650dda1bac1908e0b1aaa368c882837109663822190d1d904b646a412880810cb202bc11a82990dda1bac38982731aa2378c89b91050342377c25983208cb347648a19203046a482430b865922862e5c257808323b20a6419081a10e2609cc89b51a38dd62f2289bc2511b3d1c4e0f080590dde09ac3ca87970e1e1c4c3d5878b23460afa2e7c6ef06c60d4c1d0432183c2016414c86ef0dd644dc05e82730e8e1c543c691f122c6173c18e832107420d941ac8b0f19461b0418691290dc1482632c9143046a12bc04191d905323694904825b199948260d091af2411482e05e87470e2a1d64094520984a23732903c2510511480e07280e104b633028f7c1a1034e35d232cd143046a02bc8ec8d570dea1bac30b82511aa20a2432c515ba3960b0a8a1d165015e478a67fc27319fd2e5e8b28b971bf932a60198066972f08d48b291d91bea185c37a86eb04a20a246e5865984e62a721b8c1a104b6094466491af1b950b0670585d11d3502be05781b922d208d48ec829922ca1bd437986ed0dd646dc8a183710b920b04705910523ee38242598b970cb2191c3438ca88e73221439c4ca98dde1bb46338b9b04ca057c484d15b058519668b291d9172e08d432c8908972f03a47074909846a459437586ed220a382425991f723b20a6437a86f312120b0c3d5870f24061a1c630490984e6372c1288dfc8cb319cc70742c1846a45940dc9169015e0dc42e49143236e476437686eb0582441432c865184e6378c1288e62858308d42e881e100b2476414c86ef1212194413587950f2e1c3c38987ab0f16458c18e83a107560b043398e9e8ca308d42e886510c8e476437a86f30dde1bb43438e9f18ce2e6c074815f226d242611a85d123b20a6437a86f30dde09cc6ef82530d0e3a7c8d484a90ce624241328b9a9213078402c86ef0dda1bac6308b972412057c38780bd0f561d1c163871507561e341d085cb863a458a2e4c6ed0dd635ec6c785d1220a362a1b8d143037245a48db91d922ca08d437a86f30dd6185c1b88d7b0b9209cc6bc82510b961a1c65045cb8de61bac15c83c5179117260dc916903c2016414c86ef0dd609ac3ca87970e1e1c4c3d5878b22c60c741d083ab057e038454e890919790dc611a9143015e45942e5861723de385428b8e090b9a17246548617240e15341b852038e861e54135826d03ba057c6e580bd04a6038466445cb846a450c30b80af0b9e172c2e89203240e15349058371a19e0dc4873520b995a145c65850cf8d2e1bc48678870a4131d0c3ca80bd02be09ba903c6ed0dd63192902ce9f0a2e3ae2901c2352286185c8f7c6ed0dd647ba8e1d0f30b71450e0dc9169236e02bc11a91d90532459437786ed0dd637d46be80590ba238a48828517238638ac71a84af0356152c05e87430e8a1d1c38787130e2a1eac3fd878d2286088418e83a107560b1c3238c64a2871bac37685d11c52441471584af0dea1bcc00a84630c8e1a1c63342bb80960292057c1b922d208d48ec829922ca1bb437580af220a145c15d8df51c6a35f471584b50106470c02c85171c6a1bbc0d59143017a45743a383ab0e2a0e843c6831d044d450e28b8e350a9606ac0418059228602f48e1c0e91c5d450e138808300b21d143a387130e2a1d8c3fd878d044e088c18e8011002a450c0b2845d030611fc04580ab1a09242637a825305110aee0dc80af0a2e45a411a91d90532459415d86590c2e2a146bd89091c29) (q (ReplayFast.packedGroup 6 0x236493e82d70cd62d8c6e3864721722ed65da8226a4fb1bbc58f8a5d04ca369293dcd1d036a067402a92231b5a037c09e80670e56220c3ab8126a4f31a0c6e352778dda2d2293acdb9220a36d2939c75b033a49ae02a813d024d49a60ce80550dda1bbc09e8121039a03cc9354d1da4d234728c6c0bd231a07523d8c7b10e8534768b481b71ada49bc0da8d5f0542353c06f819d00aa49c405e874311061cac68e80330286019a938c0811aad49be37686eb095a12c46b291051ac549a60da80550646488c6d680df027a019c39588830eae49a2936c29b1c4949ae0c1817ea4d306d46d6813d033a015469a80f50245499e25680bca4cb38fc1918d58a4671bbc1549232a4c71f545b55193802e02f48c987108f3b20dc3ce52619b360dbc71c47e790e61f9a3fac7d30fe9196637584a10cb2386492fc2ab24bb1a0c33547378e6e02f292dc7450179438605e84dd21c21d0a92cc0df1b45495e70d836f1c7d490609c9240a4ab32640e6525380aa035c046806924a3324c39d524f81f60482926c6ef036a0aa41d2524b810209a2924d16902991f1e44587c6a48f015406f81a1039a0484922d1c70ef5490e430879aa43f45a490f8d1d2483050c6a749a790221f4c3a042bb81da0a0c15d47d990f21f6238ec71d1021252e4a5810d022228824a5c9a70226252a91fc4391b1148f641b871a8dc31b84444c6f110ee222c444523b8d5a14728abc0bd22ae01a28ecc8610e911c9e393881aa2431bbc1db83a08f8b44843e2487990f621e28adc74b017932ae6c291691abd20568b48d828b9f222c40a432185da0c3a12fc25f0b9e0c848ec9169195638fc6af80571b5a06848ad80cd019e06dc7408e2501ca1bac040829324763a0c335866f0ce2171c4848a85096238042f58e78a47712d491e515ba2d232ac6af8dad0342015c71f86ed0dd61bbc0c080291c4a456c91d8e83247a1284257847d1cf548f6149808101ca02f43a28e59110a1e5c122826b03c2380291dc6a30d5a486c91ac4c1245f12fc293522d8bf219ba8adce3f1c4a0a4c04080e50dd6034491682af1c022a140f085c704d619943cb867122b548b6159922b848a3962913c25b19ad44ce11b8e58995745a4379913319560f0c8f04cab8d5e1a8c37a8345067e08dc1448caaa2671abc35186f519561f541a29133067d1f561d587d521cd43fe3ca90ff057d478637586ef23c1476619085cf0de60f0c8ec51e18faa2daa8eccd750b9e36041908d850dd60eb45e443218b9e0c848f08d80a26708dc1444321a4421abc3519169246a06d419091330681173e12f85cea27f0edc6c145cf8b9e488435786a30dd61bbc54e82d307420e940dc825704820d022e7d0e70d5e1a8c2e78d8519560b4c3ea8257245d32ae3758a9c8fab1bac3ea838517911f563758b5e8b9f095c2e7469b875e1f543e245cfa2d21bac2e782d31539173e3758bc90d5e1a8c19f90e70dd639641c28b5e84bf439c35786a30dde097c91085cf0d3645a491a81b5227e0d041d2824123b12596176830d8d820c3234dcd830b9f097c91086eb0642173c90a81b51aea352c6be9227197a04f44e3425f84be48b49158d8484bf48b434d87c5112a1ee418e82f312ca48d4712825f19563804912ce59046e08f46eb82731c7d32ae18e92351c4a02048b48d5f1cb232ac13982771c7e342412a8cd7244a06740db8e811b5a46bc91cc4ad0962129c91bcb971cf5489607691691abe1bb437586ef030200840148dad034246bc25080d308fa0aac73d84af1d0532ae72c8cab04e2375c186824f0492335c71f92251a1209d4712522581c2488c8b48d5f1a6a03d409c892b0ea2489291ac6ef244248ce0da83a892cb0bcc18e922d0d361f1444a87b90dd61bbc6c28ca724420e841d48d7d0372352c6ba8d830b9e0d641db92271b0232f4139813d061a2592916d22d246635f48b48d570646469c6fa5233a45a0e0c919469b8d360e0c916837705e648ce6be922ba2d248aa918c673194148be120833ca45b48b491782511b0548be6bc82731b02095c6c1522d87061bac9168385179248bc3798257078548be37983c0a45b45a41c1922aa17742ec378522b8d5e1a8c3758b5f067e09141a252298b32433234dc69b0d5e1bac1ba82f305da2d7c5878349062d489e12a824f1b0209cc6bc5169836645a2912c6ed0dde34d408b818302fa05fc060801b0149488e0198d34a4430ac415480aea3b306d437991d905620c841e2513f836a1bcc37782b5015e0ac4190913ea43f04f409c8d208ea31d44442872ca42f35f430b8d8ea1b7436c65e5211899e115c75551e1a4220ad437986ef23c2484490b82b5015e0ac435786a30de61bbc1a081b9227d487625f85df0cdd486e375920ea4330a4c14a8df4a42f0ad4899c0af0de60f1437783a1046244ca1b8c4b1095a0dc290ac6ef03720cbc1d4521381d62792692cd25026e3542908d20d05621bac19080cf241f19bc2fc866a86431bbc190520980be06e4904520d856a02ba905cdb903423592904c32f026547be8f78d4b033e353a901c19d1b4a067c0d08d7d22d2355a8fec26b23c702f48c9879699ff220c3ca4ca9995233fc68251b5827a019a8c0c6ed0dd638ac8828e28a2872ed48b1513790e61e326f3cd571a563334662c139024132a613c82751b9932663bd8c9390e6) (ReplayFast.packedGroup 6 0x12c45cb8e62a2e301548b84d1d8cb204f406f81e7033a015468e92411bbe4a146c28e3f01f6493c92387570306061c44192691a121cac03482bb006a375a942c19d1a3a490409e80df054245aa920cd1d03ce196409e819d00aa35ec700924f0eb221cc3e78df5053a0e361b7838c9a3b079c32c8d1d1af6380492081851a514a0e64987aea483079c6bd813d033a01546e5836f1be9372e07d807f1b9534760f3813d01be067402a83231b0a03ec68e9185830646140e64d1d83ce0c8c6c2807f01be04740ce80c100aa49a473e9283005e00c401a80371a12375c73b80a5014e0aec138849124ca39ec14a84a322b9196609e80df023a079c0ce80c100aa1bbc1d58659063a0e8468e83231b0a01fc92092691cfa4a0c0178031006a00dc6848dd71cee029c15d849124ca39ec14a84a3235601ba941c1e71b0a03ec09e80df033a0154034872b11061d5c091526f83c23892934ce7d088e39fa920c1e70dde0c741d083231b0a03ec09e80df033a01540c19241039e46168c2877aa4831bbc18e83a1064639fc2c38e7ca3ab04f48dac0df1c0b01540374d1d87561bbc32c831d074204f40f3819d00aa35ec700807f01f60e1468e81831b97058c8c287649a3b1bcc37789fb038e16545c54659827a037c0f3819d00aa34741128d7b00fe493c3ab875b1106218439587490cb202f47028dcb22e300d40334e0581be015403380311a060aec90c8df68cb30dc470a81bd1c020eb432c8df69bbf04f406f829522d5347668e822580aa04f40ce8ddf249e1d5c441872b0eb621843c7813d01be067406780cd00aa1bac8b5806705360a8c00282250b8e19bc71c4ddf827a037c0f3819d22d60a6c6be4d1d83ce065c0c1813d01be04740ce80cf00aa1bb43758d7b00fe03ec92787570eb61d64441886110e61cac3a4876502c6059468e8e0b220a11e42488e091c1e381421e803700d1347603f819d0d5e1a8c2a58e15037a0d1470087d5070e116405e41e7836e34740f38ddf1c29079e0db9169236a0e446b081e687231bb435186eb0d5a020404191711c55079e0f38391036e06d48b4819d00aa49047128da501be04f493480bd0e8e49bc439800323a949a606780cd0d461bac35682a524d238e2937c3911b4a04f406f87b0a4830e448b4924124b2079c1c881b5033a015493780032446048414e91c8a50301548d6527f853a0a4c71f526f836e06d48b4819d019e033402a86a30dd61ab492c87b1017a0a7414f8e8324d319bc2f585268f6301543d8525981be477e0718dbca36b079c1c881b7036a067402a8e811b8638d406f8081053a46d405e87430e8e220c43987770eb249a41d68e71047a39428dac1b70dda1bac8da8eaf220a3a942528eb883cf0e4468e81b7036a067406780cd018e015437686eb063a079c70a8e811b86037c09e8e351ce2020414e82371bda00d48d780670e56220c3f591b51d5e441423e8ea500560f1c1ea82331d2a171c21c8422a36b033c06686eb095612bc7528ec322cf17ac33741e79a3a079c6efcdf51a3a377c1b883911b4604f40da8e0124b2067402a8081053a46b26efc0331a510dc637686eb06e1079e0f38d61896a49c48a441e7872206d402a81e70fd6220c3958d61006a377c8b38dac9bbf358401a81e70fd6220c395839100aa377c6d2916781be46d273ac2a51c71377e0f387ef10e61d1c0ce805500ca020414e8ddf017a037c8d4823d1b4d35860f387ef10e61d1c0da819d00aa459c11b8e751bae367c040829d1ac1459e0f387ef10e61d1c0da819d1c3e08ec0408dd71bbf015414e8dab1ac3037c05e4719875a0b1a0f3c1e71ac208ec067805500ca1bb43758de3220a11f46ef83c707aa1c6420f4e759c3e08dc6e64d6180aa06d418e81e71cea35848d34e75819e033406386ed0dd639ec882847d1cf200ac1e39167046535860408391033a0a748d782451b55079e1c8815904be06d40ce808303ce185c7128da5054a387c11b91af1b99079e18e80551ac2079c2e391df1cea17ac6ef82371cbd39d66f882371ce9079e06780cd018e1bac119866f03ce37c26b0c083072206d40ce80cf019a1bac937866f010601542e391df0bd639e46da8d611c5149be7418dc71c72358614e91ae872334740ac825f036e06d48b4819d00aa35546a78d5f1ada037c9378d5701020a7405e874710e61fbc1c8831d1ac2359430b92711ae1358606780cd018e015437686eb220a11f46b1802b078e0f541198d610b8e49f621c8420872345a40db8d6d24de06d46af8d1d1aaa355c14e8d4f01be067402a8081017a1d2443087d107220eb46ae823d1ab149ee2c284dca4e3033c06686eb217317843374d1d836e06d48b4819d00aa347485c8d4f1abe35b406f82a124de49c405e874710e61e348b18d56a173019485c927b01be46a46d3527b9a3a45a40ce927b054245ac920d241027a34828e8d1631b4945ae02a91d1106e1e441108011000a45aa85ccd1d036e067402a927b054249f485c8dc3027a474441b879122c638d28e8c0550e661d748e8527da4f60a8468e819d00aa037c6908da5027203d48b19173024142e693d82a11a3a067406780cd00aa1bac85c88610e921e3c1108227001a171c05e866f24e712d48a450b9a4f60a8468e9169036a1abc351821d068a056412f819d019e033402a86eb24e6)))) (q (q (ReplayFast.packedGroup 6 0x185c92080bd0e8e21cc3f786491b1e441423e8d8b078e0f5491f841e8c930dbc1b882250dea1bbc6d582371b3e0a241398a64871f097c6d2836f21cd0dc611280cf019a1bac1b8866b22ca0e3c1d6922a871f0dc411280cf0dd6033433591650de60f0c1c7872f2202079c8db819d00aa460c0f391b7033a01548ae86eb0c922f22397c2b923460ae43778b6d044a09948d3438f8de6089406786eb019a0dc4335916507860e3c3978bcca24304f4923472f875a4894712438f844a033c37580cd06e219ac8b291010de60f0c5e683ad1d060e3c25484af096648da1c7c1e7236e067402a890886e3089437986f5071e0dc48b283c322021cbc11d82889bdb04f49274d79a3fe3a9c2558eb08e5f1cbc09e81491af238c46f68273224135e674081bb1abd1cbe338872f1af137b61d68a689b97061c1d68a048e5f015401a80670e5e21cc3d782c30e3209cc7124d79844a079c0ce80551bda06ec8a48d511bae35e48d88dcd06de372a8a4c23b044944ce3a180bca243089489081bb1bdb37b411b8e70a24304f46a882371ab93586002806a94bf0eb41b78a5e871f08946b0867103ce08948db819d00aa0dc48b29101017a0e3c3a188830f561c648995101a4fe0a5c712438f817a24243a188830f561c6471282731bad0dc6938822583ce067406780cd00aa1bac1c7912103724524335867123d608946bd8da31c0238541b8807f01be02f43a188830f56440438c8df6a203461c8a44225a2920e3c02a822522b2370c06f91871ca20eb488081e11c6945668f580cf019a1bac8a4866f0b8e079c0ce805522b235d406f91d3236e35f48efc1e12509474e37686eb095a12c48e95159a3d6033c06686eb229219bc2e3819d00aa1bb403f91592472477c94284ad096249d291cc1e11b49456606f807f044a47ac06786eb019a45243358671033a01548c3927d247202f41d69159058d49f606780cd0dd619bc25684b124de0eb488081e1230149be2ef8e44a473079c8a4927d00fe191406786eb019a19ac93791eb033a015438e9238a4fb461c6c0526fa4f2369a91cc0cf0dd603348a4866b0ce219bc8c385df1c8a39342c2843d09b908968f580cf019a1bac8a4866f0b8e44840dc838f044a067402a8cab1b5a49bc740807f01be48e494251eba24206e48f582a124d947ae89081b91c020a746fa5149a24206e48a4914ba2960a8c1528e00a29738641508e82a293496489081b9071e47ac6e38e831d8638e40f38d9b00fe067402a9149017a1d144428763019e1bb4375836f2296058c0b380130a963ac4882847d1d4e0f5474b843923323aea8f5d259224206e41c781e70dda1bac8f58e151d02366471a836f24fa12bc25991d7a3ae3aba93ece3503c2079c6cc807f033a033c02a86ed0dd602f43a28747110a21cc3cb87ef04de185c757910508fa3a941e383d50ba249f474a51eb896a49640f3819d019e015437686eb23d6097c8db8d7d242e02f430b910508fa1d1c2e48d8b078e0f544398d890fde49f28f5c4b524b2067402a807f017a1d1c43987ef23d64a343a48861106a4a3c2a58e2aa51f06742b9528d819e015437686eb08aa11f41e383d51c4e37d49479180a3d712d492c819d00aa01fc05e874910c21f4489081b90dda1aac35186eb251a44142f691eaa51f174493e51eb819e1bb43759121037212d40ce805500fe02f43a488610fa24a3423e83c7220a1d1c43987ef251e368c6de8db5087a47aa947c38f22421bcc2c986eb0dda033c0dc84b5033a015403f80bd0e9221843e8928d08f211fc88287431106201c377928f06de2e545c58585172e1744707528f9cfa39e42c2843d09ad4a360ce86ed0dd64a2473d854b2517185c63252898dda1bac377836f170e0e4c5cc854b0a9218547058caf064b0c9418f90cea50f185c5c15121871e4482942d16d04451f3e375925c871f08940dd81bd1abe353c1c78d5d075a095c6ac438f844a06ec6aa87cf03ce352c03f81bd1abe0a846a780df033a033c06680550dda1bac1c782230b8e19bc6b885d11ac644146b284af017a1d1444287971aae0dbc30b826e8f9f07846ab438f837608940f38d4b1aaa06f46af82a1033a1e3443987cf1aae0dbc1c752418dda1bac25784b324e9347668e8226a30f033c37580cd24b9440614a80cf019a1bac337866b0b8e19c41118d1da2020b1a112c2251a3a461c0de8dac9a3b347411281e7248235d293bc2571ce1490619182a1248149a60f0836f04e209a2920c0fb033a0154094875b10c21e3c8e85187823a448635186ad0a4134761128da28cb31bb43779277070a2e1a326c6ed176d089632c8d1d044a19348c3831d224237f28c3c6591a3a08940de8e1503ce35ec09e80df033a0154927875711061ddc0ea85851c1d193668e81bd019e033437580af0cde047435186ad0bbe149a112c13d01be0154112877b10e61cbc3ac8067027a067402a80030245089611281bd027a037c0ce805503aa07340c191870eae1d6c44188610e561eac3a4878f00ce00bc00080050062193472885851c9919360ce80cf018203343758295057e0b1c05e822304e219c432680a50cd6346a8c3c19d01be04f40ea81bd03ce01548c38d990b0636528c3c19d01f6048a112c225063a06f48908e7103ce360c03f813d01be067402a8e1f230e0a6c05e84a7095a) (ReplayFast.packedGroup 6 0xf1c23d52019cf20e941db8e5e9d2b079c37786159c0218541d24e83863a0ea26f6c3d5196303b424f464987520cdc2934615876e37f22a4c2351d0502ae35186eb0dda02ac882923a872700c404843258ba21922055c0990a9649cc0d5807f00aa3aac0718325052202f43a488610fa238ac05592211cf502ae2a58eab1d621bcc37a86ef06de02ac15386148157152c0558eb0864b152c75580e301323ac42a49273035601fc0f380550dde38ac14f80bd0e8a1d1c3a4888510e621843cb87590f1a1f4419283931cf60ea418e833724e237b46dc439386de0e4a30ac6871c9219cc5cd43939d561bcc37785931b7216145c54325853e079c3778e0b064a39ec1d4831d04d90c9670581e1053e32bc0d5807f06de09bc1c98615064909b602a9162815706ac14f928881331bb437580ab0132441425d847908fa3a9423f83c707aa3a5401b843904da3ae22a6cc930f3109b603f805501c61294136829105623a040d491fe84db129407186eb0cd619bc33885c709b2438c6ed409981563abc2a68cb1013201fc02a8eb901c6128c1368291055e0ac470a8e811c6a07840d480bd0e8a1d1c44288730f2e1e3413791630c320c92136c26d243535862518055079e35826edc0551ac310f4210426d81563abc75c80c5097e3a946b08e811c6a09b46ed91baa333458c3c4850722cf220c2e387ab2332199a136c6ef03ce0e941d4843d01563abc1e784a301c6026403f80550dd6459c21085c70cce19c413682931ca245f61db8e7084db128c05e87430e8a220c44288070f2e09b28b3c31d1d5e128c071807f00aa1fbc3f8887310c21d1c3ad80bd0536385419b8dc31bda49c26b0c0ab097e3a9421e83cf018a128c071809900fe015437581a91c6a0a7405e87430e8a1d1c441888510e6201c3cb87ef0842171c333867104db136423f84570902120c1368e951a3205861389200815702ac158829101a2152c37686eb02c248fc73d8e7d08fa0f1c94a416181560abc155829101a215242a581ab013201fc02a86ed0dd605846b0910508f211f423f83c707aa45f42e386650ce248547268e9f1d1a03842589166a42b06ac03f805501c6129c94a80bd1d0e1d0c221888323bf201c26c517d835601fc8be8e4d1d3e3a3407084b1087219228bec1ab00fe015407184a7252a477c7044d6180aa32bc7558e0b01c6129c0f080bd250a1d143a3888510e61e5c3c6826f044216841924161815603240b040ab8156486a45ec1e70dde0ea418e8e490bc20a4c70581e122fa36e2172c2d1076e22f2055c0ab0a961a8c35684bf09764a5c29340aba46e4a4c14e8d610a9606ac04c807f00aa1bac9388eab01f6038c25380bd0e861d143a38883110a21cc39587630f2e1fbc3c68163015619bc2e392151d3639b4705832303c208a2055ceab01c6031425f8e9b087a0b940558268a527152c37686eb1c56058425d802508f9297e13a8a5e9ac3017c04c8161053a48dc2a581ab00fe01543758eab01c6129c05e874710e61fbc3c68d610cde171c90a8e9b1cda47c47055215894e456602a843d0849358603f854b1d56038c0d58055094e02f43a388730fde1d1444287970ec61d0c441872b018a12fc74d843d05ca09a405581631a27004c20f42e580aa3582055c1830dea09c417280a50156013424b42e58dea1bbc24d8d1301162de20b0c54b2526460204cc15d02c202648ac921505620b9474052159ada079c37782e51d020ea41d2831d075644846e151998ce20b1a8acd15900fe1bb43759215097611f41e3929b05220ac473e9199247d4a6e90a92378976486a90ad1590a9602640b0815d03ce1bbc9388e7b05620ea41d2831d075644846dc51598a961bb4375836f246e00940659158813302641728e810562376e90a8e7085cb0dbc71a40998dde017c91b8099247e0ac40f383a5242a152c37592970976034c33582e51bb502662a5805f246e4a6c37686eb252e12ec23e83c701320a4415892951cf9026637a86eb0a964a5c37684bb08f211f41ea849f078e017c0f3866b01a619bc07680990bee4a7473e92151bb54a760ae843d252a099c50552979cf60ac494b529b80be079c37686f50dd638ac25d847908fa38941ea82b1242a127c06980ed1bb54a5e90a8e62a46f0dbc94b9236a533171c942529786de4a4e2a581e70dda1bd43758e2b097611e423e83c707aa127c9498e2f252b01fc8ccc0e3087a4662949c291052e034c0768e1aa52339b474f41e7a4b2079a947c36f02d14a362548b96a4fb455470f474d8e9a02f293ac36f0dd61bbc30b8b98a4e335b42a58d64a48f491c14e829f1cf239b474152479c4a38a47368e74a44b39d491251478dda1bac8a3523f8dda1bac73c8e81220a152c73d5237a302152c71a52259c4a0a7c74151ff817a1d0c441872b00d547ae23f8478a36304e4091422580aa04f409141e7844a09040f351a784be485c6cd51a38c2e118a73ac29d1ce9459e8b380bca30f15948c1c41b0d461ab429351678e86220c3958055006e10e4035515988fa38aa870c58521c145268aa8e70a1cf324c4054e6d8dd6459a397c29d06de004c00a816908b609ba0f3c1e7044a091471e41e7844a49c40f3464980aa39b21c7c71f08490dc61b78b6c83cf0dc46e3805503ce08941b89165220236b48db819d019e1bb4375838f1b4a)) (q (ReplayFast.packedGroup 6 0x15243ca829f087a12e425e84a100fe056402a86ab0d461bac37785ed1d1a185c74180bd02be2e62746c0551c920b048fa4e838e8e21cc3f78db5887a01546da461584821852736c0bd0e8e21cc3f7843d1b6b0f3c20f4615879a02643ca84b901a2079c3778db50c2a39ec1d283b71cc5185604c84c10d4612f435585ed079a152406881e70dd61bbc30b8b910ba218526dac3cd013213042a48795053e12e425080d100fe079c02a86ef02be02f43a388730fde1e3474a81e10ba235841148e831cf51e5604c84c1079a1e546da91651c4936d604c84c10de61bd43ca8687087a0f342a484bd02b21aac35185ed17252e5e14c82a31bed2e4e02a80651c3637d42e88b928f2b0f3406881e70dde3894386c3a5076e387a1e6c09903ce1abc35186eb0dde0e0c1e680d501be03840718da71b4a0dbc3868795195a2e5c6dc8db51b46145c8ed83451a9e371c707c32316e3185c58d4795897a3a7a386c3cd01be035c0718cfd01c2369c6d2836f01aa079c03286ed0d561a8c37586ef08361c3465691db0f2a3aec2f684791c1e12442e887d508a62dc2656c061054e034a386c09909721c323cac41b0d561a8c37586ef23b617b46dc8dc71b46185c91f46519d563aec30b86508e1b0f3407180e1013213049538eab1c9a38bc1b786170482194620d86ab0d461bac37792711c1d0f3604c91f9053a0dbc3288455097239b438683cd172e0fd637584a92172451a1e6c6ed0dd6026425c847d07aa44147438cad078e11e423f84550aca01fc7048e8d0c8a2e5c0f0803700aa110c035872b0e5a220c44287890f2a1f94111826f07ea16841e64e8d88aa4a32386ce6d0132194425c91f90dd612cc2528ebb21721bb437584b908fa0f541e3807f00aa383c74681e1006e10e4035872b11061c3400b80f71a7d3a4622184d699631bb4375847d07aa009423c86f5054e32c40694e6d8ca21bb43758099097211f41ea910503ce15f423c847f078e47e414e807f0352015405e87431106201c3a388730fde39b42bf8b971d46111c26b4e6d80aa107c3eac43f08723a42328c09903ce194494a87d5195f4a9474d4b6b855e39b23eac09923f2194494a84a106de12bc25184590faa3aec15792968fab1bac37784a107061abc35187d523b635e46578e190a2e0c8c1a28b1a8fab0e0c35786a30de61bac37792b50a2e0d143ea83c316d54ad61c186f30dd61bbc7228db507864ace1d68b6aa52f1bac33785df1d3d3846037885f99320752328d1f9053a06a404c807f00aa02f43a388730eb2194470892751d36145c6b280fb10be048a708c65123f20a7403f81a900aa02f43a388730eb2026462e92af2562384494b8b9b1d36145c6b252b18dd642e2957c055195e03ec760c12302823b02950c2a70f9d4a5e376809903ce31742be857f23f20a7403f81a900aa02f43a388730eb21d1444287970e86220c403836f0aca1bac70881e104de115c5cd8caf1d4e199433890e9240a359a753c055253132be75385171ae12e6e0d4807f1735317625e84c11d4d19468fc829d00fe06a402a80bd0e8e21cc3f780990aca194493a8caf18ba107c1e890d2a4bf015475ac00700d5194604c86eb0ca23ad475884c121713ad68fc829d00fe06a402a80bd0e8e21cc3f78745110a1e5c3b1872f255e0abc94b4651a4be47e414e807f0352015405e8745110a1e5c1b78eb51c1639240f0865104d13ad68fc829d00fe06a402a80bd0e8e21cc3f78745110a1e5c3b1872f2542107c21f8eb4a55f47e414e807f0352015405e874710e61fbc3a288850f2e1d8c04c872f25424aba92fc0990dd64ac475884c124bd4ac68fc829d00fe06a402a80bd0e8e21cc3f78745110a1e5c3b180990e5e4a8495782ab252f4a5c20f52af80aa1bac953841f084e10fc2e3866f1d814a9e2608ebaa543015495351f981324a8495491f8a51b4a348a352a988aa46042528e2ea3f31bb40f384b90afa15fc375847d07aa0f1c23c847f08aa460471391f908721fac441880709ae38ba950c09903ce4a2495092a51af14a8695082a50352026403f8055017a1d1c43987ef0eb238ac95492ad9c52145c6ab80fb2557048c0a08e30a5530f3c8fc52a7887a107a8fcc05523f1384602a8e090a2e355407d812302823842952c6ed0de612f4951c5950af94a8604c92891c714a5e21f8ec0a5131bac260928921730abc85c5289835248dc9499289252e145c6fa929f9c62355c94ec14125370c8c8b55297a52a3a6c2518e9ea52b12ac2528eaaa5270a5c1508df6a51306a403f8055017a1d1c43987ef24ee38a40d4807f0a2e37d45cd8d56a4ef015471583cf23f347e420f52378982476e375925e973703ec055c32303c9026637686eb013202ac91b91051d4a4a4c93b8b9b1d0248ec8a4cec322920a7c259807f00aa07842e89284973749dc03f81a906de3b0c8ed8e511d721bcc37a86ef0ce61a1c5cd51db8dd61bb488292891d863a94259829f00aa02f43a388730fde09047618ea5096601548ed8e14a52702ac71a52898dd61bb48828ea5087a3ae293bc0e124ee3942938c5ed247f17445c8523781563abc91b923f1d01452670a914922c948fe04c80ab015e45f60f386ef055245f41d2523b833e370a91bc09901563b0c93a8e34a43719cc32a921580aa1bb4375843d22b2191c26c847f083e) (q (ReplayFast.packedGroup 6 0xb02386d1491c6915ce35684c30582079c15386ef07520cdc351841b0982149a261c4c30ae606a43ca84bd1cf115ce261870d01321bb437585731bb7389473c8549220a4a2c73d45738e1a489403f8055017a1d2443088350986026437686ef0ae63afc71a84bd1c51130e16084c3035239c2261c70d244a026403f8055017a376c3a288850ff63aec7408549097239ec1e784c29d771c34912807f00aa02f43a288850ec61d0c441872b1bb610f404c8ebb06de45f60b4800300d53aee71a84b91d631d1c43987ef24ed39c611e8e589bb701fc02a80bd0e92218441a8eb08e1b026437686ef098212fc3ca870d1a1f343c73c4795835206ac740470d80fe01543ca80bd0e1a376c14e8e589bb71c3470f47958e1a12ec21e90e31cb11c3611e82c0879b1d1c43987ef0e8a22143b18d611bb60f3473d42c183ce1abc35186ef05820aa41d283a9076e0d0438684a10f2a476c11a9273096648123cac4a1094a3aec8eb470d8f2a1c3416081e71d7639c2386c70d0f2b0b0437782a903ce1e52386c70d05821bbc15481e7074a0edc73892a51cbd39c68fc86f30b2639c48be51f983ce0aa437783a5076e36aa738c0990dda161462b470d8582079c15486ef074a0edc386819f1b551c3638682c1046a1bbc15481e7074a0edc6fe81e705820aa437783a9063a01fc02a82a30ba22ed2386c1e705820aa437783a5076e1c347344bb5976a02f2386c2c1098239c425f86ef0552079c1d283b70e1a397a738c1ab24751c3616086ef0552079c1d283b71bfa130416086ef0552079c1d283b70e1a39c273fc29b22c51c36160807f1cfe0a6c37782a903ce1c3273fc43d03ce0aa437783a9063a015405e87430e8e220c43988070fde1e3473f8ddb002a08a273fc64505521bac2e3866724f219c493d42c1858239fc73e4eb1813215ca73fc2c101321bb43778db5970e0dbc717438f8ba2317a192c6eb24010b061c783251c020b0404c807f00aa36d48ed914b0a9239fc37686ab0d46106c2e885ed18bd36d604c807f097a130425c8e790a9239ec2e883cf1ac2130c689c7ed085722143fd4325864a0e3e25084a50952128c8ed9146864b0b040f386ed0de64a8c0d482c100fe015425e84c10972452c05e874710e61fbc1928e091b6a382a192c07f0352015405e8745110a1fec3cb84b9097a0264192843d18ba3a6c1c784610c2e38a2192c07f0352015405e8745110a1fec3cb874311061cac26084bd097202641928e9b071e497c22e432580fe06a402a80bd0e8e21cc3f78745110a1d8c04c832506de344c0b4432580fe06a41928e388583026403f80550dda1bac160842b23ae3ac47408e011cf206ac03191051cf6476c8a58549017a1d0c3a28883110a1cac3fd84c3078e005492f843323f1475e37686eb094e128c8eb4eb18856476c8a5807f0352015475880bca3f34a642184eb18dda02643778eb11d7f0dbc5c34eb18e92218441a81a9013238d42b78e318b0238c274bc055017a1d0c441872b00d6001494242dd85ba034a215c2c101321bb4375842b1cf2441425f8e7b0a924a2c71244c3a3463892215c2c100aa026426184a100fe06a48a580bd1d621d2443088350856111c0d484a10ae63afa215c6eb0dda02648fc8e9718ca2f9c2158c5f0c8e18346334e978e8a22143fd876303521284062809900fe451c71c845d06de11fc240848302ce3a5c68d9269830648c602680a6a3f31d0c441872b24bd3ac604c86ed0dde343e5c3836f1c51130e0d484a100fe12ec25f8e9b1c120a8405e8745110a1d8c3cb87fb071e11743978e28871f0a84062807f08fe12042418e871a1e0134714926901510b0603f8055094a10f41c791db2296130c74081ab0581130e1c791db229610f4252807f00aa06a4160c0bd0e8e21cc3f7841b083e10941e383cf1d060b04758438f887a129403f805509863a0470081ab23f215248a585d1071d47e606884a500fe015437584bb1cf647e46b092018b8e1a0c33351f98fde21cc3a3926d0179130e252841b00fe01540d491f92296130c05e874710e61fbc3a288850ec61d0c44188070e5606a421e84a5013201fc02a86ed0dd6107c21283c7000e004c23d806902d2059423f836f09ae38e40e285d11b4547e625d81a9087a129403f805521c602f48fac29d233b0a846fa50e380aa1d143a3888510e61d8c3f7841f079b06a404c807f00260f3c0b4836f1c55026692c809903ce0f3475d50dd8a9242e615881e723393aee37690dd0af939fe73c85171abe39fc07d81a70282462268ec1e700aa1bac37782b1074a0ea4335866f07560c7433885c70bbe49bc68e8e089d6b02f43a18747110621cc39587ef00d2001c20f4ea3817a1d0c3a3888310e61cac3f78eb5083d185621e84a500aa185414882b11c4a38040f08ea3083e0f1c1e78e831cf53a8e37587eb0fe6220c41b88070f22137411186710b8e199274ac1590dde067c8f78dad1d1b0cdc1d44615894a1bac335866f0ce2171c30a4e838dda1bac23e4615884a438c26e43cd879a026425e84c10c2a39e405781e701a21bbc1e68099097a480430ac3cd0132130430a8e7d015e079c06886ef079a185473e8795874a0edc7344615879a0264260854909721bcc37a86eb0f2a18543438e8322ca39ec71f861724613a0e04c84c10de61bd430a8687079a) (ReplayFast.packedGroup 6 0x58616080990dda1abc35186eb0dde058425080bb094a12a425191d7228e0fd468e826d220a145c73d8e0b071e4a22136c26d094a128c25080990dda1bac3778e791d3611f495483d506de3a1c22183cc84db129425191d701321bb435786a30dd61bbc8c0826d220a145c73d8e0b071f0d146b2836f06462c62136c4a3094a12a48a386eb0942460433280990dda1bbc73c836f170a131c2fe8b6e82cf1bb437591dc82c30b040b380af05821bcc37a81670d0e0264136861502ce489403f80550132058416086f30dea1a1c13684c3035202f43a288850ff61e5c3b1874311061cac0ac86ed0dde0e3a261c6ed0dd6152473c8e250ce644143e7438fa28e38e4930872f1ce22e14266845c82cf05840f386ef02ce0ac41d4838f25620cb472f438f85820e3c26192191a39130e0f386ef05620ea418e807f00aa130425f8e091d4a0a540d580bd228638a21c7ce45097e2dac68e8db51c35059e0b080990dda1bbc0b392b1097e343a0b3c16102ce06a40d387951cf2145c6af416782c209b41c7809900fe015437686eb098639e47009105052a39ec71280bd03c21d1475388850cde19943b187fb018619c4484827104ea09cc6848dd7009602a4052847f0306118413281668987026437686ef1d7e05841368297071e38a426180630bbe10cc221843107a6389a1c7c09900fe015437580d1098212fc3ca8e091cf20a8405e87430e8e220c43987ab0f1a0e3c2e386670ce20b1c32c831d22c638a21c7ce0900aa47c4714426d8582026471841618582026437686ab0d461bcc37a841b04da1a1c0b0916522a617b430a838f1bed058616086f30dea09b434380991c6205840d486150a910586136922501320b047188161087a01fc02a86ed0dd602f43a187451106221440387fb0c9215247128673229213648f58e7a8c9309b4912807f00aa02f43a288850ec61d0c441872b01320b0437986f50d0e38c421e864906de39c2324c6ed0c9118563398b9684db058421e80990dda1bac13682b10cd619bc2fb8be684db058495881e70dda09b40d487950afa15fc30a426d887a0b0403f805504da49fc751426d858209b46309293052a3802630c26d02c210f4261c07f00aa02f43a388730f1a1d1444287630e86220c3d5872b01321bac6fa8e251d2e01ac2e38003000a19940b482210ce20e14163426d8582386a0b0c2c101321bb437986f50dd609b40b091650d0e38c426181a90f2a152471284b90ce61f3e73d861718c1130e04c82c104da05848b286f30dea1a1c7189225087a01fc02a86ed017a1d0c3a28883110a1cac3b187cf1ce20dbc26185489ce3026403f805522f938c637686ef24ae2e1a3e7c6f30dea1a1c3768e1b0c9338e4261c67318cd058613680d103ce1bbc26081610f2a3a348dd4161898209b4068841b03ce1a8c37786ad0c920582136c43d0582026437986f504da1a1c5c984c3035215245cb86730f9e38fa5cbc6ed18cd1f3e02a8df70f9e174428344c3858209b4057826d098610f41608b9301322e5c2b98e00972f01fc02a80bd0e8a22143b1874311061cac04c81591d2e01ac2e880030a9249840b44b93a2962e5c8a944c38582056421e826d08361a8c35585ed0de61bd43438b931c7109b6068843d0582079c02a86eb0dde130413680b703561e5470a8e51074a0ea41d5831d233238d2136c2c1098609b46edd2191b6b0a6c6fb426d8986079c06886ef02c20ea418e84bb00fe015405e874710e61e346da826d1c1536d603f80551cd9130e37780d103ce05841d283ab087a0b0403f84c2996301ac657c72b11061fac20f47cf83ce034437783a9063a47946fb44c380aa1bac70d8df5052a02f474b91670e850f363068b6e82c310f426184bb018a034421e82c100fe0154375927f017a1d0c1e688830b8e201c333867109b2438c23f8e7b1c7e120c24089091a12058473b44c389760b0403f80551c36389414b90e301790b060f382c1054e130c2508caf1b6a4a443e78549095e32c23e7d2730132079c3e792a51d3d36d665784a1095632c66588eaa995f128425284a90946451c5b58cb11d3515ce37686ef1d7d130e26182c10ae6455473445738986026437686ef1b6a39f2261c2c1054e079c26181a91d29130e2b982c103ce0a9c37783a9066e0c741d291550706130c3758e710a920b96172866a8ae7130c16082a700fe079c02a8e31248e02f43a388730eb215cc9588caf1d024a9473c4caf8132079c37686eb0dde1f3c9578cb11bb60dbc5c18617195d376e02a92ac8f9f1bb437586ef1d4a38d4761910506de4a1c757457380fe015426182c1054e38c492380bd01321bb437585730f9e376a718c4c30582026403f81e700aa10f47189225017a1d1444287fb1d6238942a49149196239ea758c74710e61fbc3a288850ec60b0404c807f03ce0154658841f1d62004c9474e31a5420b023e7c74910c220d404c86ed0dde2e1c2b7836f1c6115ce16082a70f9e130e16082a703ce1bbc26183830752455474a831d066e15cc72f82351ce301fc02a8e1f053e02f43a388730eb23574927813d1b55397e25f8e5e8e1b49140ea457389860b040f382a70dde0ea419b831d07063a5403f8055087a15cc11a91870e1a12e4738829f017a1d1c43987ef0eb23aea8a4c3cf23453aee20f8013079e04a46b24e71a4fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac1e691690132097c0b08e75063e015403286f30c32451c6b28d3b1c5600cc09c80810f6202f41e19241075a053c4c5461980de1c4c37680ab079a45a404c825f02c239d402a80650de6020c1c78619017a12bc22c8d4902720f0c6e3814f075a261230cc09904be0e3c02a874311061cac30c86170e5e34aa30cc74311061cac02a872f1a910c7e03780ab0132097c3899169079a21bc73a831e8c2b0eb40e6431f8e261bb437781e7030203cc8b4841b1af2026412f8055063e020c05e874710e61d641c786150c2e3b0230ac05525550e3e30a8d70863f01547158d651a76020409c918882c3392470d86171ca901be1c792b100de0e3c055831f22d205840d681a31a9d0586055838f00de0c7c8b481e7079a1bb4377818101e64a4c02a86191bea35546948e0b010204e4091875b10c21d240b080bc8c330e3c37681e7015601bc18f9169079a1bbc0c0802100524a4c37586190cca47b42a34619871e1bb40f380ab00de0c7c8b483cd0dde0604079929300aa171c94f91f1010207843c88ea7106e1d740b08d65064604a20b0c6af0d460d14055809904be1bcc22c81608a8f358c3b18d38863f4a4c04c8d811b1e362c6bd80e1063e145c6a58d95035a4a7218fc0991afa078412f8619010636040708ca700aa1bb437586ef0c9a36648e99285017a3a9c3a3866510e619c43c6890922c60994368831f170e151c867406f883601bc8b483a28ec70c8c09c916a80df02646c783cf095602ac04c8d8101c2365404c8055087e107c3f588830e5601bc0a48d748e9f49fc8808e1a871f02ac260838f22d21a8c356922e871f0264260864d24b212fc25080551b02363c6c98d8b052e020c73640ab8132097c0f380550dda1bac37780ab071e361465585490302488c0148d3502721d3c040829f0c2e39ec882847d1cf2128425c92591cfa3a0421e81af22ad1d3e712838f8156079c37686f50dd60e3c3a782a70e3e1c4c23c847d1bda32b23a7c38f0132079c37686eb0dde1d8c3a7910508fa362c01481808e9f1d8c055914b071e026412f81e700aa1bb4377871322d245140c08183004200a40798b6f0ff6185c7058e9b1aca34ec0f08323006604e475681250eae1d6c44188610e9e1e3c08c822909fa171c744844b08611fee8b48e2b1aae06b43fd4b6f80aa35c471c8e19035a0c8c8bd8b848ff71bb437781e7030203cc8b4809904be015404184af0c2e37d46958d5702720c8c090875b10c21d2405e80df1b491d8e055914b071e02640f380550dda1bac3b1845508fa00a41e391391b3635ec2e484b3084e1fcc41b8791013201548f88d7c8ec7106c05586a30d5a1c4c8b485228e3f1bb437787fa8e2702648d3438f84820e3a324cd57224236921c7c099071e1c7c32680ab03ce1bb437586ef229619246c99169030203cc38992590ec51c7e04c825f254e12e475586171c5d1926351841b071e02643568648871f090404c838f16de1934055914b0e3d2dbe04c825f03ce317495284b91c52185c74d471f81c612840f380550dda1bac377871f22d20604079876308aa44148c08e091ac634e40408323027247023b1c4a10132097c02a8b6f010202f43a388730eb22e1430b8e0b1aca1d8c69d4b8580aa35c46a487631c312dbe250805500ca38ac6fa8d5701060c8c05e91c51bcd1c7e04c825f0dda1bac6c58d9b220a485a1c7c0ab0e3e090437786ed03ce060407991690132097c35786a3068a2dbc25c838f10df06b46b88d650c2b185c6ab438f9cea038c250809904be015430a886f010202f43a388730eb20e3c02a85d11ae235243b1c3231989185620d86a30d5617b407184a10c2a382c3b18d6496df45a48c1486f9c7217446fa476386462d7238fc0e30942026412f80551b360a948db92170972193405e87430e8e220c43988070fde485238ac0991b3635ec2e8841b0d461aac2f682a501c6128402a864d126202f43a388730fde4562055c09903ce1bb437782ab24b202ac6c28e7d228a0604010871f013232ac69a81392446015425084bb097e39ec73c83cf0e2902ae8ed80990d461ab426084bf0ec602ac324c6491b251d8e04c84c10c9a12fc250925900aa38a4040829d017a1d0c441872b0ec502ae04c84c1097e12ec35186ad0156363c324d1690a4d02ae05580990982193425080cb24b20aac0f380550dda1bbc32491690302009c079886f0b8e358430a87f1053a21846ab8d2b0eb646c2437c6af0d4608cc11e833e8c930264260864d0942031492c82ab0dd635f414e86490c2a11fc24084830b8e362467c8667009a0b5c05440ab8132130432684bb094249640f386ed0dde21bc7058e2b1b1e0a8404080aa90df0264260864d094247d41e78083087a496402a91968ff745140c080210e3f1c7c06947cfa36234fa3b1c09900aa362c8b48d631a721cbe019813900cd02ae8b481811aca03cc055471f81da066a38ac43d195e01a232cd19b0e5519360d681b11ada45a46cc4649810610f402a86eb0c2a02f42e387430cce220c33891de8c2b0154041871f1ac1130e70085490dda1aac35186eb0bda39e42e88c5a87eb21bc3f087df07690f3607091e88133496404c42c1875a2da2136c6590c9902661608099015e026416090b882c319641e1864c8133058413680991cf90e3e38a8e18813302642b9426d9c5e) (ReplayFast.packedGroup 6 0x3a48f3454781d606544f244c38de6164c3768e1b1b4a38d471783ad0a9616145d942358de6021c1e186ed0dea126c0cb83cd0dea0a2c37686f30dde164c261836f046a152c4fb8b7717022da4530808b038e33f2261c6f30b26386c6828da51c6a38bc24183ad0b0a2e920b3c06f199a0dbc37686f302ce0f3626092a2866f01bc86d857319990b962a5857284c301641918bb4846b1bbc68c8dc31d72061c24189f482cf1bcc2c9806f0dda1bbc86d8ceb19ca33042c28b8082bf0dbc5b840ab8e6e0242043c6ab0d461bac37780870156469c0d481a70f2a39ec7008e250a92357c28b86170bda39e426185d102be2e42055c0ab1b0a48dc32640aba46e1e52043d1b700de059c11a91a704c2026435786a3068a1bbc1b780871c1635941918b1e810f1abc351834501560dbc17280ef010e0cdc1d1d2751c310cde19182551ab9021e1b786ed0dd61bbc4688b19163611641c7861708b603ec70c81e1173604a43ad875910c221cc38b879b0eca005c1348163005e021c1388183014a346a172c06f0dd61bbc6648cb91c1e33ba130c235234e059c055806f199a38946fa8d5700b203ec19181290eb621843c7824b1b9a076c11042358556059c375921d0d461ab491b852682cf059c11a8261234d099e16780d284c3096403786ed0d561a8c37586ef1992335c6708cef06de185c5c190db0a2e17b491f8cdc846b476c26084bf23e5079e0378cc101ce33920b3c06f199a095470f40ab81560a7414d8e0081574674712409984b2335a037c6ef03ce01bc0b380ab055a0e941d483ab063a0cdc04c823523de098425c871e846b026405582e500dd026603780ab03ce1bbc15683a9065a0e9437983c504ce01bc05581e70dde0ab41d48337063a0e941d5871f01320984260823484cf01bc05581e70dde0ab41d4833702ce46f42e48712815702ac0378267015d0c7e43087548133059c04c825f2406185c905426780de02ac85c42618dda1bbc0f3818101e645140c1916902ce098489081af1b8509866a781a51ad9059e037816724b2098413382e58a8e4592133c06f02ce496413081e70dde0ab41d48337063a0e941d586ed04ce45140c086190e3e060c07984bb0c920a7c11a426783ce01bc92c83cd04c3059c0f386ed0dd61bbc0558261030200a423e80d1094212ec5c983a284c3059c055806f013235ec6c08295063e02ba0b3d25900de059c0f386ef055a0ea419b832d074a1bcc2e583c50dda1bbc17281e7030203cc8a2818300de0ea418e83a50756026412f80650de61c7c90f92490c92066c14f826704c208d44bb89530982028c16d859312ea25ec908897885cb1bbc03781e7074a026437587131afa0a4c6c082e50d461ab491a45cb80de059c0f386ef055a0ea419683a50de6172c1e286198dda1bbc0f3818101e645140c1806f055a0ea419b831d074a0eac03080550e3e487c32480c5094202048c780bd1a4200cc3d845cb80de059c0f383cd8dde0ab41d4832d0132360a0b3c06f0d5e1a8c0b385cb22d20f349269233076e0d022e5c0df013235d20b3c06f03ce1bb435786a30dde059c14883a507520eac18e85cb22d245140c08341030603cc1db8ddb0c91172e377806f03ce0a441d280991af60a5489f8d8082cf02ac03780af0b96128437686ef02ce079c0c080f3228a060c037916901561bac158866f074a0ea41d5831d0c92347425588bd1ac9172e037816724420e8e37686ef03ce06040799145030645a40378055074a0ea41d5831d243e192404080bd0e861d1c44188730eee1d640e681211a9d059e055806f070602646c78d7b02ce12bc86e41678132363c041806f03ce015437780bd0e8e1c4c6be887305621e342e583a8815701bc04c81e70d5e1a8c37782a9074a0ea41db8815068101be04c81e700aa1bb437586ef015601bc6c28e3f195645a40c083cd005203cc0b38e7b220a11f423d8e79094212ec25c847f1c4a48942a48e81010206bc3a580bc82cf02640378cab1a6a04e405583cd2446097c04181671c0238943a786170a920e8c94081af1d02172626092b0874712842558b6b1cf1059e04c806f1956059c0d08dac82cf02ac03780991956361437686ef03ce060469a8139079a24ac39588830eae03cc02a812280df02ac04c86ed0dd601bc88281670e9e151c2e481a3074645a46ba45c98dd61bb4882809903ce1a8c37786ad0b921c546c545c98dd61bb488281e70d461bbc356872f0c3217223a5c0550e861d1c4418873100e1d643a587cf1acd1d2e21e867309b1172604c80550b911cbe04c805522d217266c091b71b36038425980bd0e861d1c3a5888310e620dc40387ef10c602646cd84b31b02038490d8d928a8f12ec95841678dd61bb40379105013201540b380b10172193425c8e8307460f1c1ea91691b12362c3ea80371961059e05592930dd61bb4037910508aa02642e481671b16382407091690a8d1726055806f0dd61bb488281e70d461bbc35685c90e2b45a430cc181005211f425c85268b934a4c18f8455013201546cd8d811af6172425980e10c323a0c1ea8d8908723a5c283800d0445186604c84b90e2a364a18fc6eb0dda441404c81e700aa12ec741802907aa44e46c48d811b1646dc01b843901c201ac39588830e8602f42528d9280df026412f806f0e2645a4437806f0e26)) (q (ReplayFast.packedGroup 6 0x1d6643088348eaf2184412475590c21df2388c8850e211d3e44287e48e9722143c146f191261bc23a4c8910de11c5e44786f08d2f21c434b42f58f6e0bd200bc717002d1c4638880168a93037c02a85488e8f016473f474581f6015c8bf4547833e151a190c6c106410c6636483188c4f1bac313423380c208ca284c6c70a111576376855c8c571bac315455f8dda157a2b0c6ed0ac1156e376855a8863018c218413380be04ca03dc05d00f5171636285c48a1b1b1c286450b8d8e142a314c6eb0c5118b6375862c8c4b1bac31243178d920c5a18dc6c906350c5636483148dd31b0c37443818dde0e021bdc6ef06f5158e37685628c9b06a4326406f80de2fca3a1c6c921f11cde0378cee8e5f01bc675471f80de339238dc06f19c11c560378cdc8e2701bc668470f80de3332351c06f198119460378cb88c9301bc65e461980de335a2e5d0ff04d5172631e86fc8adf05240e74549a4aa019a2a3c07f01ee06140b144c38b0e111c708445b8b6200b222cc27f079b1efc1c7c86d0f490e36070892a86e319041444337852e03941d682be85cb472c3cb41cd835209b492281cc8583190424b426d83520164191924e817b01fc0b480bd04dd097e2be84ed0ac1058631a828a817b490c3b340ab8fa61ffa04cc8830ec1021e05e8e63017a39640438099017a079c04181590d5e1a8c8b4833f04be1bcc1df826d08b202ac11c874f02c21d3c71e8dab035a015c07283ad1ba645720b0c08322d2353c6ac838d075a0582055c087017a02640f382530155090e03e80db04f200ec04640bd810e026405e806f19c2090c705824f1bc6076c73d929322d2359402b832304421e2444187ab0d5e1a8c1a28e4902b2097c37986ef078636e407283ad162e0afc1328e2a817b096c1b840ab8de60f0c8b482350d5e1a8c1a283710106056412f929304da116422d8457071a0f3406080ab1b46367c191923923a21e4441b871b1a4203d416040ab835a4a4c8b4823501560cdc07283ad017a45743a18271110627943bb8183071d02ae17280ab075a32a48ae40ab9a0e373c70d8277007602aa1e6d169046a4a4c1c686ed0dde060407983cd1b46367c690832303b600fc1108017247a1e421e6d145030606b49499169046a0cdc07283ad017a45743a188830eee0e3e0e681371a4a09cc6954337846a37dc6978dcf24ca076c8ba8336871b45a46a78d591aa2068c07283ad22ba09cc6ab437180de335c668829706e10586375805b11c6358c0b0838e86e3020c8b4806f19a246a465c8cc100ae06b41d68cb701ea04dc1b881b719d612b48c4437180de45a465c8057230a451219bc0f5026e048204cc06f013208f411f8cd4864b00a420b42c1807e005a0f3c06f19a902660378099010e09640f3423580ae01646aa41e782b2097c8b4806f199233846608cb90542068c19181e719de185c66641e7810601640378ce503ce128c05e874710e61e3411a822903c2333211ac2ab0649021e0378087046a32f41218d82846b08d49158086846b1bcc11a83c30dde0b047248db91c560eb41b842e581ca036468342c1810e08d437983c3048e01bc66882c10b920f3211ac08700de0cdc043806f05ca08d4043823f00de33bc93a8ccc846b021c15386eb046a130492e4235810e01bc11a8337847e335a172c23f19c108d6043823f066d059e8f1826e82c312fc5b54087810e360c037825b1979021e0438e5902bf01bc913415d84f2036c8ae408782ce021c94986af0d461bcc1e1823502be382c7248db900b20eb4072815d1d5e06ec1a28d6506462c9a0afc235010e059c17281bb0d5e1a8c1a286f307864a4c37586ef02c20e346d18da51b8e353c191815e871b09b40d4807f075a03948f08459071e015c05e874910c21f441c68617173637d21c6c1a91c3238e4191838c82c31bac377816124ae498a11ac087046a172a0aecdb9035201fc37686ef24e602f45db8b6d0e860574441877703a6160c75643a3a3f6088e02c822284d315bc05e91d9106908d637980870786059c94981a900fe1bd4159864905ca0f3402e84c301d6034c25e868723ee151c1b78651046a1d14442879704d207841d1426984d209bc139861704a637c22a3ce391b4a38bc1d686731799130e04381670de60f0c32486f50dde0a2c0cb84c30c32021c0b386f3078619240cb84c305ca1bb495181e100b20dbc94981a900fe12f42a388850e8a1524328c6511d3d151e1b7807f0f2e49d413482751a35130e6d28dcb1a090f3603786eb0dde33bc6668cc10c2e0dbc95942e5810e1bcc1e184c3079a0b04949854705ca3852324c6eb0dde058492b8b9882cf059c06786eb019a483a30ccda314be340a261c6f3010e0f0c2614167810e059c2e5ce2b06de392437986ef078636e41d68b6c8ae71d2405e43cd8dea1bbc1458197079a0dbc2b985cb0a96370c52f8d188b971bb43778b6914c20eb413a8cfc8ae71bb43778da71a0e39440c3854b13ed0f363768e1b1a0a369471a8187075a152c4fe42c180de1bb43778ccd19a2330486d836f0581059e0b38df506de021c6fb86ed0de61bbc1e18da3075a2da42a583cd1c2908d6251870e82cf021c0b392930dda1bcc1e18235079a151e02c81a900fe130c1b781e10ae61d14442879704d209c42a345738a9239346de8eb901ca499a2a4c4a3017a) (q (ReplayFast.packedGroup 6 0x2f3a71cc3ef21e938c62de8e2fa1964442705c05f1c1538a62cd85ba9c4f013c4f24e25890612047ae4e1f8d76386e44490c09c330ae486b4e158fb24302708cc5d083d383e7b281411e95382e031851e9c1309cc9254e018bd608ca046d2510119225602088949bef13f429e4751888a13f43a880689beb0de41d04df181ea03ec7a64ded85520e9a3a8c7510231379e02b91888a9b15349254de384ea377e0f0924a9bb7077413b924a9baf16b436c86b69ba70b64320809b05150b9614982bf05ca492a6e7c29303ba09cc1354dcd8ce60b1a6cac4b71b29372e0d091c9024d0d3636a834d0dd1371e1c1837a9b8703b40544dbd872a36e617f837a9b6b0aa41d44dad8b3216e26d5c35f062d369e10583149b4b0d6c18b4da386c20c5a6cfc6c1110d366e31786fc9b3313043364d9587b610c26c9c7750321363e35f871690b31f5442c4d8b8dda1bf26c4c6ff0df9361636986e89b071afc29488170a0910666708cc0881f103c00f84189b031c5c392867a9afb013424883d5082135ee1758d798f6e0c326bac6b30b8935c635f90d09adb139c2844d67a1a232c26b2c8250919358e2e788430b6e1a4427f4d6189ce142a6afc2f906313576051819a8c3f221c3be861e9ab31b6c293433f8db60cfa6aac2130635354638286fc9a9f01e40ab4d4b8e0a16526a4c7170f1a188269fc4070b8934ee36d812f067d34e635d86e09a6b16943124d2f88de156a695c3e50a1534a636d812f0a4134963cb887f0dbd348641385009a3b1c1c17083c49a3721dc36f45c98d8a172268cc7070df9343e43c85010d1a1b7a684c68b0b6d341e2d485a700593416412848a9a07139c2ad4cfd82e633e6276855c85bb0b3416e47d98fb20ec2677c2b904f933ae089819099cb0d8c1e24ce18eea1bc266ec6c1110e0bb4193837699af1b1c37e482b8f0e20aa66ac2ed06ed3346041807d198933360418081196d332644486de998b133c2454cc180fe01f465ec1c7031d32e643c86de996f166c3104cb189c2154a657c0590fe631148bc91b9001a088a655c083095e1f425e1c479178611f2654c7390fd9329e210865900d531860c5808c98bb19640344c5b808a029a5f9c57909da156a5e6c1b301fa05e25dac0c50186224c2d5866a8ef302343bc81ce97670eb40d18548974b06b41918120973713b42ba855a972f055c09949798c6225e25c9c0a3032d17a601a806a88b716cc22d45e78bce17a435b42e785520b9a5c8c7f5083d059e040829d06de059a136c32304da45cc1104b8784b23c7a5c2c1db22e245341104b8385ee0c525c0c44b08612dde25387d096e3017c0dc80d296df06ec0994b6d8c6618aa445d1b323211e7614d81e1010201648dc915b226e1e744454b6b81ae00c40334b69874a2c6e1d38b1985fe0dfa1ccc39901a52c5e0de897a950b19b433585ab0c551006272840094c3161c26b4a5f8792107a4fec65d01a527de2e3843093eb073c04787798e721de24f2c83d08292616260889292f70ac487649798b4a18aa39dc7530e7525de317862a92eb381487384d692a7111c2c38e05125732640e74909890e023a471c587039d0a1614286fc91a3111c70248bd8fa2464244ac4fd0231224e158866c91231ef4186488f84e202a2445c22104de0c741b6839e906b20d47024885992601aa441c4bf10f70f4c21848738d921b0c1b548718c6a0a22437c1a701f6048a436c3d308961052432c6330df9218e87985ba90c3009c07f83170435216e2e1841490ab0db41d5839e90a7324c033485187a61052423c067108b1cac8d982248b97020413981dd0b9520fe2a6806a907b0f641eb86b6907306ac3e8483785620e9a41ac72b2366048a416c7c30f711e160fa87850f31205606d803b04f22052412c7950e9104a68e3812890471e3c87e81288e8b04f43a243438db60cf219dc33b0d520d0a40dd1fb0841130e02a84c28b970a4c2e5481580fa473a0aec07d02b9204602c9284900b018c87d450780b6141a401c1a1235d1ffe0718e908ff7129c93d43918aca0e4238cc2970e311fe604191488fef0a845cd47ef80fa494a112c1a104491fae0d08dde872701f41c947e585362a12035c05500d5019e02a806680db0154036406980aa01a22ddc6bd0b75058e03f816284430164110409180fa0242135c08104d5059603f816482d301fc0b4442380b6108a210c05b0841023603e808c88bf020c22f441f80b6107a213c05b084d109602d842484530164114422780b2089a094c0570251048e02b8122824b015c092412780ae049a090c05702411176041845c88c3020c230408f80fa023a3f0c4cf09110c463608310861f1b0418743138d820c4a282c6bf0a09140e35f85028a031afc280426f810209ba231c08308c51b9635d86e489ff1afc27f45bd8d7a16f22dbc6bd0b6d16e635e85b88fbf21ec42847d590f621123d0c88b0f411f4e43988228f0b21cc3c2475390e61d4a3e8c88322651f3e44187f88f9b1f843ef47c18fc21f323dbc7e10f811ea63f087a88eeb1f843ba47b1907e20f23d2c83f10591e5e41f881a8f2b20fc4024791907e1fda3b9c83f0ee51e36436885a8f1321b4429478790da200a3c1c86d108d1a5e44a86968efb225442a47678fa621923b2c7d310711d8e3e988108ec320dc431475b906e1e1a17ac86105e9) (ReplayFast.packedGroup 6 0x18ec37e4f2fa00610f48024f0d925645c248dc68f061d19f633e891a9db321dc3dd8ebe925b018c030903f23be40f2480c5f30829216e36f869710e919f62bf885b068a018c02e867d1e75235e35886a50a4519f642d834523ae032c06480c700c2017c02e8ce31e0e3b547a185350a523b64480892d23b2174436d8f4511ae19b4340917d0cfa459a785c2a125353ba612b90669dcf1ef475f4ed98a6a14a448086d723b134de38391669a271eec189485b868a475c42d8d130a6a14a488e89009a27018c69b913090b70d1421f8fac898b009400c885a868b018c02e8345098a3c74223907a8e77062c39d47f98ff23f440c48f748ff3062c0c28f6e898b1fe422391e3098924e6031805f1f6a04e47cd48d59162226602f805d029d13562378624898b1fe42218447068a131426a84331162018c01280192146403446a88990829235602f80631f96018481f85c3203a45c439591b3044a002c401829b209d22660318061207e017c7e580c9018e476436d889906c60e9c84847f9868a018c02e87f90b0e3bd23fcc34500ba018c79e47f78aae15f2257c6410146127a1a2c4d3068a10ec8eb89390dca12bc43b45c183b646ea257c72112710d1626a84cb098a10ec21e85c10e0e1a0426986f9068a1fdc257806100ba3c22257c4ed0a8a01743fc85571e8e12bc79f47f98192031c031805f00ba3d2429385d10db61b5c1d38f2f11a912be1e784af1a2611723fbc4d309aa131421d843d0b821be43838681068a33e406380c900c2017c02e8ed71e12474c77386db0fee0e9c79647678d7e3e421a2c0cb018e018402f805d00a600942be8f0b1db23d2415185d1068a3ba403f81a70e9a1fd43b386530c2611f42578f40868b032c063857d00ba01847858f490ba2018c02f87f91e5e0d1429386db0dae23521a2c06300c2017c35386b10d6a17b41a288d48ff30084063805d00c23c2c7a485d10546032c064806300be00941d38f0d063a1b6c0f0917f0a4e1e2c35887f90c4e11f47a045c18b82017421a843d08763cda6e5c1a72315170601280190866170430184148b8310cc2e086c723da1bf244cc05306460a8444c8dcaa3db032c063805d0dda15f439751eb90ee1eec18651e983e216f22e0c025003218e42e084128e77023c39d8118994f00540028ca6a3cf0bac86e4ec98b3216da763cec9086a3b1a8f2c72b2336107a654cca9011d478e031805f087a3f2c09e900ca3c31b4c8ec51df80c6018402e843b088e3c128eecd791b59476e94182c2a3a7032c063806300be474c2be51d980c6017c2728522a3af382c06580c700c6017c2be86d323a713b42914fb39e4604fc7674f8b9f6604f40a18f8a9f673e5409c8fb29047208c1144f2f80be017476c83231e5d47460b98194a39f03d46f34d759aea0c528e5c60508291fe621589290c2e1fe4137854506da06028e4c7310fe210f48e2c41f000e01a28ded14f024d46ee14a88108a0f141c11151b18d621ad40f551af85fe0e028d3c3c9086e107a8d1c1db233b0a8c111519989ae2216442880aa32f0114075807aa32742fc28547fd8946120422e83f30fce1ff28c8c4bf0861463e06280c30cdd4626248918787aa11d28c2c54b02d1460e27783e10d6d46062ab8524a2ff0a6c114517d863a0c8c1d48f2aa2f71f6437249e393c61ada8bac0a30c82126a4f1c4bb0c460f8423b494993c645d44a48111143d45d608681131345278e4b089e3021e2b828b9c877108616da3b6c76d031d459e37786fca2cb139436d86b6a2c71b548acc3550dd1455e3498310a2ab0fbc8a9c59b0b6d3a9e346868f1d4d0d2e1a59124a2970fb42db5149a2921e0c2dc868b0d2644448948310a2931efc43e83110d1e44428a3c5990b6e12243ca8848891f1c5c3c3848ea28b1b6c28e514385fa0c623f0c8250fc144fe32385a10c3544ce32080a305150c9600d8324a24301340564ebb8d823aea880d01f2056185c81948698faa21a287fc59b0b7235e66bc884aa1f7213418650f984160c6a876c6cf0dc1438e35d85351991437636885a1219d436e1f890f4a1a3133433a50b98b321af486750ab879e464a804c07902a9401e1f885b69f9f1e5c27f4f978d763e468898f7790ee1b927b9c6df1cbe21da7b6c6bb1e3f14ac6644ec38b723b063c187be9d7f0bac1874d939b261bc275dc7bd12c9343e35d852b0e9222343cb8d0e9d73115c30d4eb188ae153a757c52d09c21402756c59b04ca115c3104eab89c214b40888ea78a02207618787b71039175e2eb86b69d4b0da46c24e9f8e2e1c9433a4e9b8e2e1e0c2db486b90d61c5a74ac5a30d6d3a463678d389d1b1ca430e4e718b3616e2736ce711cda3e5c0c48f729ce339c47e7455189c243442a84e8990fe4302743c2ed21e13a062768560905b1b3c179830f105a0caa73fc6c90df939f62958e1a9cf714ac2708d219a42223273cc81709fd19e633c8e77a226219a73ac6bb19911c0e36987030dd139c67c8818b1ed939b60c281871eb5398e0c48f769cbf1b04889437384ca221c19383729cb30204149915a8be30f5c27284170be210425c0c3d3170112be25783cf0ba2109a72ac5d10849394667c847c980713f42408c029c9b076c0fa4e4986b60c6a722c141024d15c62c085709c7f38fc2c08587201138fe8558585200d38f66528aa31c32)))) (q (q (ReplayFast.packedGroup 6 0xf24211488f84e60cda283cca70a0d0b164058673053246e426e84d9038211fc44782c4970b0fc4714438d871a398c7e949f597ee191c5fd49d18db6145c1a0497b988e0fc460f408d8062023249cc05d01d625ea496c4470b0e1372495c0eb18b5240e4e889d507e2274a2d7c5af00592396383868691ab0dfc1d448af8bbe4642046c0d7011a019a450c1050ab206023fbc4b90fed227e07e9208913b18cc2d8846d0c49225e3828f3e8ccf06e41d346658cca034433348478e961e2a422c04d01491fe636687f890770bac86747f98b3245cc88840538ba2467200cc05f00a600643fc843f087a3f323fcc05f00ba3b5c21d8ed48fd7138427f4715807227d22a6c78b0441131e41d858a898b155c0bd4019898e006409c88d4871b062c0c28f708033014c1c684370876017479a84c7027610cc262854d004a006488e91ca8a9b017402f814f115d13161c6852f223a240a1c6c05300ba0e342528f42871b0e3402e84c700be053c44b8ef9113e0684030805d1e1203d412b8f17052a03946f3438d80ba131c09b8ef8868b068415dc0f5024506fe0d78122818f35b420840bf85720ed2029c06300a63fdc05f82571fe502fe263806300a601847f688a11272031c010838d052a1cac67f81bf030602fc7ba87f902f23fc41b68de2817f131c450805300c606fc0c1805f1f6a03d449c80611fda0e3439591b3174a1ccc3d9829501c202fc00c80a504e20afc1d887cd00c636c437841bf80c6017c7da80f5127201847f6838d0e5a1d2c89a8033023213dc805806100c63fb421980250032110c79784c5082a3fa42da81db03f209cc7f840539142018c02f8053037e0aec0d088e485772284263814300c6018402f82bb207a3f2483180f50fd50aee45084c70286037c01982bb125506fe02988a101be131c019806300be06fc15d82571dc63ef215dc57f068906fe45084c700be018c7e480f50286037c019884680a72284263814301be031c05f806300c2008400c818303160614029903d1f123f9c052817904e20db40df82bb203641348b881db053615320dfc021018e05e41b6806300c240f48318f13071a1cac67f8ddf2099014e263818b030622840a180df00c602fc030805f00a6006422187151f7a3ee47b58fc3014e0294248827104ae3f1c7dd8f130106128c1c6872b0e661f443d981bf057d1c560c184c71142110c0c58063017e018400c871520523dec81d80a7014a125412b92068e2b131c07a81831142110c77a818b0286018c38a8f8104ae3dfc3f5c84507191c5645084c70e2a095c44f47159e723c4c05f8019014e029432080c7004205ec0d084430286037c031805d0e2a12442ab892d20ba429437e87eb0b0a129c94d831d1e0a42145c2889c9e733c4c22380631e723c1425190ae9e730204041904a9e27018c14a829b20853c160d0814301be00cc02991ac9deb06140c1814301be018c05f806100be014c00c87f91fae3f7c7d88fe3014e06842488fe504ae020c2518fdb071a0a548d54ee383423d22429c8530ef52286031805d098e3c744508f3c868b16141a248a9831622a2455c08103c21c42454c0d9011d228645485291dea0174031805f1da604ec0638021029e22844558ee30a3e15d40bd4ef5915213dc031805d09fa3ccc02f8ed3027603d40cd843300c2018c02e8f0500be3b4c6be8f391e76020c25182571e260a540748de703423bd2450c05d00c6017c769813b1dea053c0c288a091530174031805f1da604ec0a7911d115127d60c589f48e7700e406c873a9f971ac42854ef39de63bdc21a8ef49f5b10d476a4f6f86461faa7a4c13d125724ac033409184f2024238ec71d09b53d1e0ed82209e8b099485a4f4180c6017c3588f018d4a149a774c6b51c171aa429347278e4e13fa263c4c70aca382a760d129061d2e1606480c70e120e9a49dc7d11bce1cac0018066913f018c7a0889f087e24ce21e907e925b3a742218e8491370784408467d83e20c4c76085bc898f19f444d84c70b29239e14d8932898f018c26388e7113e018c12b9063088e4192473c43d087e3ba483f44c780c2131c21e843f20821c2406480c700be403c7e687eb063a0c8c1d39096898f018c44f84c71259227e83d8803888e41e2263c4c7052a239c07080631006094480e48038282111c40181ad2535200e38480c9018e018c84783a706a622c2263c29511ce038438480c9018e018c2638803201a05042238b85063a0c8c1d3908e90070a5444f880291cf018c02f88e59f96111c7e444c7852a038438480b9098e24ec47288e692771c2406480c700c624ec806814125362e148478eff863a0e9a49dc06300be3ed2472c29501c21c2406480c700c6017c1d6908f074e0c743f58b8502923f2a263c705098e24ea44dc67d00c6017c02e8f411e023cf44968f3b1da6094477f81db0b2a1c2438282571dea3c4c09f80e711623d141d6889b098e23927a2c05d00c603240638f2906a60e9a780cf4100ba3d147a184a504a23c042ca806100ba3c240ed805f1dae032406380530e12095c77c8f170342039c14a889b1e5a0e9c18e8221226e227c8dc489b852a06840298323075a088444d916c9e8b3d0402e805f08763b542ca870904ae3bdc78a813f11620324063805d11ce0eb41a983a71e553d06031805d1e3a3c8c21d8f209e7f) (ReplayFast.packedGroup 6 0x9f4064861f0b361afc44687d5200e2b7230fc6bf08aa2c1456a8a4f01161d243ca848d07d6182456240898d7e022477a427d81920db422a827d160e2b74044c3f10d7e1d2444691770f2a1f5414f848d170a022c04481dd0f0a376a13ec6bf147e3bd430f86f115aa293c57b86450f52022c382827d056a1a1a6bdcd7b0de143264f389d9142a28cc7d8c1f121b53e2617f839507013ad636c8eb49acb1afc6b24a3fa1521afc51f8d6594a22c0c56b83f10116359251fd0a91f6122fe02580a685b70b5c14442cd8b36401a064c0c919fa0b6c16690c91c2a451451f851d074e22fa166c0c301a20b3423b828b003e029a16dc70705b63eec144828b0096029c0618f88a1931ad42ac837ea15f1d243de830f0f2e1a5428150a98226343a852cb8505ae41960f68288a0c707b41864cf982b233e27e8c70522cd3eee25d86869eeb13d40bb855c9cc7132c7314f139e26140a753cea71ee538561ed84b708ed0a1630182849c170f547ba4b1b82f62c6a142cfbd050928fe7058a3e95c30bfc1ce837a850b032414280cf08fa0f7c8828ae11c1706d40dc8e0b06fd2b86067847d07be441451fc37b06fa1aa40d98526850b1bbc6c480c9050a3eec1be837f07060bfc1d382cd051207b451f8ae10d82313482e8c4095c33e74570905d15c928fe7e88a3f0d7e417470a4fd1961e1afc82e8b069f770324142910502f600a4183847d06f603447e842858dde1c1c16d828905163eec142847d0d4200a4825c37f1a330dec0da817a8193247c0ba8d190ab2412c02f80630192418c1bd8d59074d418e48f806300be1564705504b88ce247c0ba817708d6412a82ec59b2385413e17591eaa09b0284145504b85ba0a2414580a103fe00b268cc4670dde3464350837b072e3e269168f88a087344c36f5041a17e142281fc0cf074d40f68868552a07707b487a44098812142a80ec6bb0d7a2c126c5c6c71b1523c600c88f0a03744ac585500f8a561b92806c2eb0621032e01280caa0171b0c38086fca00b056465840cb819611f2743c6c11d0d2fa6295852f17d1400e0d98ff781fa05ea7f9c3df0a393b9e7738b4e9fe314ac7c8491ba226223443b884d123644427f6d18308f93fa62cc8e9a902f205c2814fe790ae219c33a483b89c220ea7f2c6d30a393ec635f8fb09fc721341894fdf822604444a84fdb87be00a436186ef0da6149c8c182ff0265344e68988769faf00b41838fd389e21ada42cc59b10b24552409c4e11962204c27f4fd1874e13c40988d589f9b0fbc7e3cd6310ed36263618d889f7b1c142c94fbb897623927dcc2d9051d216642c86209f6b191c6244fb19dea2c1a76cc7b7061d38565e08c9118de2d6c51b81c70a563852760ced9218128fe6518c7916be28fc29582eb02263b048604faf88163e8610b85c4948329040898c4e9f3b1aec35f8ae89f130b6c4724f818d260dda7bfc40b093d251e0888113128d3dee35f81131ed53dd610785c49ee3338479f48c9803223227b5c7bd06252fbe294852b17dd2fe6294852b17f13d261f78e2891d700644754f3f838e06326dfcdbf0b02161c6e04f398d7a3bd2797c84d104e1404789c695061d3bd62cd8d489b271afc0898d929c7f3bd42c085871c7e13f47d04ef59dea42a42c190049e131b3c5584f05a22621dc75ed0c1156136fe6df85851d793be6294852b15953bd627e8faf0b063e72771c0e323311de606c8778972f06ec5cb495381c6254a0b3c1a902cd130e07184c28237010408d492d81c624b238ac0d90e293b5e07191c88ffb0f2c3fe4d2989da34a2731c3ed228d37360748dcc8adf037c2b74571894e15c2136c2a104d9024601d8090915701644554e5583564612726c6c722c9380601a8e4c9bc712cc72a490981ba2422630c03918c11fee07387fa872304741c8471981ca1c623f7c0310fdd1fde0db87f6898b06dc26248a9807222a269ac2af1c0134160de883699ab0d646aa439381ae0e4a487c6ed0dde05fc01486eb02fa033c23e81b5010d1b8e35d86e291870be41bd48c18c6234d2412c7011b090d9e1b387028f3f2094317879f0c6224844678635118607c446049078096086a460c07d0102398c46148bb8bf218342184825919e1e7c41288bb08fe1b044608907119e1e7c4874ccd8ba2141a487c90f104924d60b9855e923f157447fc6b506fd230641286c11181209645d808300fa020449a88250c6e247c0f8827f0f4e1e5424683e507e2143447f491180fe020466a490f8d82020c04085f9126216846a449078c861c5c04180810f1a18842d085f31261230631f863b1bc62482412c9350c7623023cfc8cf0d82209437c88cf1176333466885950f3d23f637c8594831f33840c748bf8d520dea3cfc8bb010601f404089110c6a18c445f890f03e209fc3cf87a7221e1e5424683e507e223f4285807f0106137c2738553120d333645d8d050e523334462863f124d1ca636087289a0b1b0404180810c3e020c03e8081219209f43398d04917722ec31e88fa91f3432413e48bb924e1b0476b88bb0c6a190447c4ed7810201f40f88e6384fe1ea436086f091771b0445d86331cc53ad617f833c9cc7378c46048f991f2378e3948ccc823713f408d4ddf9d6a00040078e109b6304f47854ca78d6a0d0262dd14f00d12ece0a180331765311e17c8380983f)) (q (ReplayFast.packedGroup 6 0x7b4042828c802f180c00b83e9161e044c35f8c8b14a22a721f4c6030192060c14280170d7e31946458b0f184a138408983f1102d0bd62958b4a83e7044c35f81f3111a221c426910f1d7e2bdc5ad8c59200a3e220f9c6bf150e39ec54740178c060bd40c181f3050a005c1f486bf111a1f5482e915503e229c43048aa287d3182c64842f5a28e005a0f9c0c908f211ec25d802908ce033c06881830915056e087896a802f44340648455002e0eac0ad859b226207ca131d00506fd07ce35f8887221e2bd455884e119621b3c867815905d20dfa0adc6bf111a21e458385ef0c022c2c566852f2255005e0c186bf01920db422a894b13ba0a1444687d522aa005c2fb8acc802f295435f8ef504c6221c887888d0faa02042cd8af5119a2c2c2708cb10d9a376c867815b20ba454c17a81f307d2005a4eec18308f211ec06880cf0052122e0bd848a9297180c583448b96360df2064c48b019218e431b863b0df233f44ee8a15180e288453f808b187607c436087170e920e3c3b98281056a247c0ac819112963ef46198cbd19ca2eb252dc2eb14371b044484a1593ba122c06486c10c6e3104481863b15052776575848b819218e470a86370c76115467e89dd219218e431b863b0d7e28546b2811314a2122a50acc171606436c54849dd88aa277450d827d1429207640e8504942b032431b8cfd146e286c50a89dd0116364c0ac891e9437032467e8a5b0c72286a52dca1513ba032431c863702262c12527c6bf215d27760648cfd142a18ec4ee86391c2a18ec08986bf0f7a3afc48f8a5d0ab2451250aca1519fa032431d845506da18dc31c89cf149e02245244a1588aa032431c86370d2f2b7413e8b068bff0bac3688696832714ac57c40c98326032467e8a2681933ef450a85ff142a1b1469b8193176228540c980c90c0211545338a5a958b0e0c8934a678d8231345418c3718a62f8c0e385350de21c5c44690e30f9a1edc3c688790d160ed431082732179296e0c98aea947b21dc3dd830d0d26433250ac0c90326282e5758a151899064e7de81930bfe282a263c1c9098d282e0c98cfd141629142f78a5a94173ef40c986c51a6e282c51e85ff179d28f653381131416064c30086bf158a17fc37786f10f6e3afc51e8b50958b044c35f8cf8947b0bfc51e4a679416064c2ff8b149417064c3628d371416044c5338d0f177928f63628a3c94cf064c35f80c908aa282c08990a91d4e14bc3008be914da352437882e91db1282e5058192947b13b48a286db1d2a3652505c6bf111a21e4580852b225617bc58549e78ab21ada4ecc6db1d29248e3ea91548ecf1afc73c41938ece064c0648a67124633f44f389d9147a07c456283ef0c12282a533c767032603245338cfd13da27740f886bf20b9299e67e860b1469239682790c08ecf064c7de8cfd0ece14ac51743b38d7e2ac473e8b00832703241d9819311ca299a694c6bf0f79299e08986bf124629443778d891535248e3778d89191123964728fbd2152044c35f8ee691cb044c8548ea70a663ef469489b488cf0b8447241938192064c1d981130d7e45942338923111a213457b81131d7e2972491c46702261afc446884d1d7e2d6a233c1130d7e1154233888d109a36f44918af70c16299a491c2ff1a92182c55144678226119c3778f3f22da45cc7c483951b1205d449182d1078545ce3058bbea2db0bfc22a916d1a931afc3788775111a21340898313061e1a4c6a4827704e633ac86b815907060e028b6c60b15253cfe35f87050e0e1bfc5df8c6d19f31bc43ba8cf91e7d459606483b3228f044c7d8c6bf12350ece58783b31f621c1437f86bf111a21e458a8b010a563af21d9c3b31f6144c66de8aba9f632c1c7d8910d8c162c527d8cfb10d7e22343ea85f722aa2b327d8cfb10b1a2c027d8c6bf111a21e4295901a87671c1c55d86bf08aa2c1c77a86f10f9a1dd448f815905fe0dec1c1870514aa2c040e38cbd04ea0eca761cec314e93c7e0f882eb21fd376e3688b558d7a1b8256bc78322a52b5636691108327064c626860303260324519caeb142b1b045418c41120707c482e419399fa03240c989ed120628544ec8fb10c0628ca562c6bf111a1f542dd85990bea28e2481c6031205296e35f8a3b145e1b3478f4903819233f40c9890308aa296c50d49038d7e2754481878494eb0bac1864a5b84fa28da3cac1f115ee1d9c27e8e2884fb0fc435f8749111a3bd43ca87d5091a09dc5c241938c0603240c9827d1c2a115408986bf0916296c04586f10e92364c3db879502b23afc24683f116322d5252dcc1714a307c47b5448b82261afc53a8a9107e21ef43a48ebf0f2e296c28184df228909f635f845515ae29440458d650e921e5424683eb0c022b1a0c9c60304fa032456a8ac50d7e1d243cb87950de21dd408984551bb62c140458a3f1b26122c0c981590aba164c26f85010b0e182c6364b058d7e1bc43db8b049bb71afc378877502261c1438386ff123e05646c9808b174e3cfc6084a3f8d7e28fa56acac50d7e1bc43db87490f2a115456a8ddaa1b7022c67c8d929bb7044c582808b091a0fc42c990a918dd2c1660e8af783e20c4a56ac6bf0de21edc382891f02b2364c045811321520c4c0f88c0e958b1afc54a8a3f14f109f6301827c947f0fc43c2c59b1d35187e3ea85b684fb) (q (ReplayFast.packedGroup 6 0x44744ec8ed91f3a22248608aa8955b3b645698ac3155a2bfc56f8aef15d90ca64ec80cb06512fd6270845717cb14a427fc3eb099613fc244878710312bbe1f586cf15dd0ca688e832917ca2fd46348c2b10f230025fac52b18662d242958c3310ba2cec1f58b3297cb4474568832895df34943f54ad197ca31fa194cc3718a60ca46198b4693b344745fa8ed90196315c7ce82ff0dde1d2488987a510ee2b444ec8af295a334dc560c159032927665688ac107d644ac3b389d915dd34de6588add18ef115c5874c57a23a2baa5fac0cb17ea447462986c10e921e9417f837f02b231a46588c2b08ae328a62ac4e1218d2fe600e802b0821276626f89d897eb032c5fa8bf898271a343b349d98d8a27625fcd11d0d822f8c61b91130a6a3dda5fac6c117db444c5f28877201d2f965f68c5717ca14bc42e4be598260fac5f6487d87fa17123c4c78913291166295852f0a662642201c4590619032e0ca80cb043b18f404f8f7e819705cc4dc911d1cf6032c10e83e5080617cc6de887d1db22bac58a8ebd10ee173c3f58af490fb1b0443e8c5317ca31a427087670e4e14a45fc82eb21ba2fd25f2c6c116a231cc62a91e718ed21f65f28ef510f92f961dc887d9d2a3dca3c4c52d0a622faa1dccc37065314d45f1421d8c7a1714101c251049a0ef2065ce7b0d8a18f44dc8d371a1e44741bc839507720eec06583e507fa100c2e185f31cc608741018ed9161e2c5474a901b10fa2c4c58587890c8e16842ea4203872a0de41c181730652080c63484e10ece31fc2948c008e4f2d442948b308407080c295852f0e4e13845f242039d2a1b7c43a87c30e4e080c2708b489cc707ac12e805d1cc50ca662983291d2a23ac61b91111cc614d443a81eb16521f0c10e8202865323ac73181eb043a0ca2393c7271deb14ac2978bec8e4f1c9c37243298dca21d43e18b4704070bac3678328819726e41cb8e7b02d605cc31e85c50406032c731912d092e11940694e7b82de05ac0b985a90b4e43dc73d8e629dcf1b345854c5598aa138461a4ed99db22b2c57f852915d13b6676c8ef90a6a2afa76ccac30a5e2b7a75acb3d0a5e2cb24dccd0f0c061c2a4cac9b9132a14a44d548a78032229a753cd9306f5005e00b84969d2b1b3c3668b5c8197032c24b4abd899e134c55e461d8b42191c30e4e7d8d763c1273dc57d1e8139e66c983809cc7364c0168e3182de0dfa717ce2f2132161c8004e2f8b0616047fe4ddb9ffe425c2c2909c9b270c14183802c9acb16a40f54d63823244f40e74d49910e443c8634d2b8d821a3c66444c78a6e131a687c6c50c7a459a67cc2730ced1e8e7f187a299c31a4c87d4cbd810a0662619c6cf1ee5305e1c191ae97d3133c6c04bad857219da5a7d11507692d2e3678b5e963707c471891e9160b1a3c6bc4b0383e2296c5a74ad783e235ea548c63b22cd299e3608ce08d2f07c434b4a518d8243c251fc6bd0f0928864269156942b07c452d494b8d76386c5ad4849911a1f542cd84e50915205e359837a8e47447400b4697911a1f542ddcd2b0b750d9e28583e506cd180686586de8beb1b3461045ef8dae1ada245cd2b0b6d0fa617f839b06f5005e305801681930ad43919110802f005c0648c52850b0e9c1bd40c9802e0a1406443679c5e454a142c5f90d8231240f9c6cd0dc1032600b8aea81130fbc8aa8fcf1091005e00b86f90b26005c31c863708aa02242fa80c90509058e0f890f48193032400b80890c7218ec31b84550bde11ec23c91050bea033c06886bf08aa058c1f484e1102e36f4304894b04fa2cec8f38c2082c7115462c8367102d022606480170c7218dc50a80c9002e18ec31b86390ce211542f7847901a2033c23d802901120db43008dbd03e60fa424581630d2d122e547827d18250fa6543827d181907ce35f83e9192102261b68183091602240f9869681132b740448b06802f182c00b436786ce3f6a142c60905090ece1f883ef17a50a166458c79184a325c7318bfa802f3ef400b82850c06322c35f8b0f153a328c1d98c78942b319450a8c8a850b180c064801719160a146328a15994631e461284e10a5627761f88766802f182c00b494b951e29c454c8e6314f1005e7de8016919b013c20a48178d7e205a00bc603002d21e61f5852910bb13843b3485b85d6216a3b4c3f11ac5195e1188eb482c714ac27086bf22ee3ce44468887053e21e4413910f225614042a78cb10216159c2b4865702c6467c42e43e998de39f45ad426395ae206427f401787d2005c064845504c6233435f876919222a8c0f8888d110e21348878a751962252c5b2476989c21afc338836d13ba45dc79c8fb1111a221c14f810b10f2443c2a78cb1096a06ac0b187690ec22b5432b49dd8d7e31bc29588871ee6443c3678cb116b6252e0ac8b18919b1afc62b8c6918b22a1c1d9c52b03e242ea131c6bf15ea2c541d9888705fe443c131460188f2034406786bf08aa180440bc887221e32c40ac8b6906f91a5e6488aa304fa30aa300cc0d18b209f454345ef8d2e29521f4c0c907d217bc142c467050917be35f910508f60f7c2f78c91185622343ea90a48bdf17bc6378a3f182517de0888ea68bdf14ac7b986cb0a390fa600b80c908aa27b45838af5162a2c04270852b07d22b74233c2d722650fa61f884ff10321e0c3c38b85091a) (ReplayFast.packedGroup 6 0x2a3c446884d0faa1e52555d11d15da2aac2a78c37160214cc5f689ba95db2aac2a78b010d7a386c6238b5295ab0fec2854aab95da153e88e854e946726e40cc485b8d7a386a371cd791c5116ee35e81f1111a1f54426830d0d2616ea201c2eb080519e610082110059153e0cc854f0cf21b8c7578dbd10b62a74481cb5f142a2c3a42dc52b0d76166c42d89031cf9216e54384e10d76295442d8a5c8dc72aac2a746798a9e06640658c4d146631346d28dbd135a2d1c29c86cf0cf207b4881454f83321aec7f886e2802f18e400b84970aca11542a74a6d8d761c5c3c186f10f6e444c43b8ebd18661e5452e46e38d762ec454191130de221dc3db86e315d607c450a90bd15aa2d1c29c8c49135a1b5c4ecc23113b11b8e35d911310ee1f5c3718b47069626b40e483b1070636e2371c6e317da26b20ccc199019629b46484aef86c63472536c19915460664651819914da1af44818b1495db066463f4ad38c72127a3d0c7a10fad2aee17c8aab86b20c5a53ac4ef1bad29b60cc8ca31abe07b477c49a7934e135a534c52b13731af47c849af8faa32e434585b890b71b3c42d49259c52212627e83128cf31b7c8658e708c9718e48b346098392445a2bccf051c5106662bc8199019631ba2bcc579033231e22bcc6bd033215e4304884914f5182635e87170f06455430445798af2066477c81f1160118263078a6c8af31af4577905c8ad31af470c4547813e066a200cc5718f90d961758111061d06660cc827d86ca1c0a0e5c30706fd066606585790332072c5e08c591b563074645827d191e18245f88bf5223a310213ecb070d82444c4338aab1529072e0e585470332072c6d584010d7a1c5c3c1856904fa2a84304850114e22fd4541427d880206640e58dab0d7a1c5c3c1856908ae09f453a86090a022b4c5f181f107da38a22b4cadd184a30a453c81f10c1238a42808bd70acf0fbc60545478c163282200c5791b561002280c6bd1091072e0cc8579039614042a386bd0ace29e454e84570fc20f941f8850d1505159e35e82b90ace2fa461245678d7a240c35e8add08ae1f8413e83e50a1a2baa2a3c579039610062008a868a031af45d48a69176e2f2422b87e104fa0f942868bb0839706642bc85012236447c17c86bd0a8e159c53c8a9d12ba072c5414567a2261f5c05f81c9133e271c4dc89ac8a8f447c4d74501a23e0be488d8ba9176e2f244c58bb1039714b4409419981961bbc2bd8199191e0664065847f0af236ac5e08c59223a0db46458a95160e310436087490f4a072c560912283971b0488987d70e921e943cb84e10572249c49285690ace19e432583b50396160c92d8501233e1ce42a388a91962185c47c4679a2261f5c15c86790b0a0ed20ccc6ef0af6066453ac6bd154232846d589031625282e29681111e5e2232194ce5f0ced066635e80cb0af22aec194911d03322a7454187170f064554263c60f14e1066688e911f0d7a1b4c15c84010de2221c38b87a90f6e443c3c18a0b098e07c41408a751b5a02140cc8159224632c42b28499192e2d7c17f8357025e44bc2f2851e8933115415c86bd0de21ea414080850e2e1e0c71483e50931131e58791550c1e2b32200caed15e90ca655d86bd0af22d3c6d5832912ba29544468827098e29c42008aa915050ca66d58abb0d7a444c3eb8329138e240c4b5432985720ca25a7c6bd135f2a1c4d782b9169d2aee5e48a690d7a36ac4818aba9b570be46d54aef83da2bba576c6bd12063192201c1f108051e8e35e91128af718e46c4427f83e21e8c13f457982e63d0467e84ed0af615e42b0837f08ee0bfc00f8aed018602a40cb4f4182e613b42b091d708d60dfc7a08d929eff0d5c3744f41813e066247cc2b911f1397e72f88669e7f14a41f787ea969f07245a74f398d8207c473dc88d109a1f54597c30d0d2616e21fac3f50cf52b5e15c90b71cf60eba263c4d3098d22460f888908c87182c3214ac78d7e248e491888c94df2cbc5378ad7158d204e22b83f1102605641bf4f05a21e210277cc6bd20b92e1635f90f317092bbe1af87428913133424440cb95de032c17c8eaf82e60dfa744c53717c139ee39287da93730ae44dc4d3788aa125a623c349062d2fb61ae83168197181c06549b9910e435c88783831372315243cc4b908f1032e30280cb05f244ec43c4ad189de1ada4dcc159188d21e630289b9223a21e461b88790c0a2b4243cd11d0c0a032c69b8bed18ca21e46124bed8c0a2fb46068c6917ce0fac29a8c13982639d2731d1350fd92fb635f86051cc62fd45f68c2a9cc71afc5f68c009a6f302c6298be31762132c35d8535098e386c4d6834b168d2f9615c886a8cf30ae433c4ad395d62b4c5f28ac695a714a45694be588ae13845f28acc90f321e45fd4d258996131a63bc6471759315e3238c74963304445284aef8c0a2bba579c6f907892bbe8e880ca95db0e9c1be4ac382e62c62556c4b908ed2aae26790b6955304447574aa585d629424ecc353225d17de29985f68197181c06544ff86c6055a194c1c90769032e0658329223a3b644ec8aad154a2b6c5658ae915e62c34270845709fd2a9619480cb223a27645568ed91f3a2aa45528e1b15552a967ce8ac315da386c5524aed89c20fac27f87eb08ae1e5c7448aae95a7138463b84fe9587386c5534aa98652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x311e8c7868698673e2c7d98eee984b09cc1d74c238cb6189a60ec6d71fa52fd60de8380902705c440949098556189a01ec03d12112fb617c831697d306cc07e8132976f0f540164b998c2e09aa5b7c3df08e90e662d28398961b3ad429a8b0c96d30e0c19f4b458d823e725a1cd95155a1472598c2b10cdd2cb625e843095932b245514b2b973a0e145b24b1b88d6125a587cfbb08f12c365948b2d0a562cc2581cab7062d2bee36c8a7f0d6d2bb61c28b9895cb0f4c55b4ad9818603041d24ac9994609945ce4ac38db63f4a55bc2fb05fa00b2557c3ff14b12aae35d8e95199129fe1808a7e87330e643134a7f860600b24cac995131e14e45ec49958a6614ac4c847898f1226547448c3494b3450c18c82fb0059295628c814e94971b6c27883030d6d25fe4bf83b99dea0ee24eec6db225d0cee097833a8e4f1c9c5a2497f9802314c2948c7e923f41b482983ad1ff5240e1c2897e9093016c6ef468397fe132c61443998b4a18d431584bb041e0a24341839882cf07840b3483b899a36021b3c4cb06cd204e27a855c8f0b3b9c8884399851217cc86f40258b4a18d43138025073205cc48f837d056206f45b4450395b2132c564436787d614a4853434d99fe1dda012c5a50c6a189c31584bb0d8a066401286a9069a0d9c1ccc3990c6a028c14685c3093d0e662d286350c56189c25d8e0b08e90e5e1cb839886cf06640b9891f06fa474c58b434d8c6a1bac86c402586fe0dec0b58173072e034c01284751a1e0eec8994199812e0b641454017819623f40658d4b223a0d9c54e801703320d9c1a68c4d0a062c3c0f88b1b09fa4522281cc4d0a660d2c4e3434d83320d9c36d80cb069a140c64f434d8196005c0cc8ac30db60d9c1a6878510260bfc35e86ef057220ec58681f10e2e0e3c140808513b920ee28180ca90271af455b81f1111a43d442688488f0b1b6c065850318950d9e0cc80cb0db62b0c17f86ef0d7a16542c787850df21bdc1b34795825e0d4c80445038e0245621a6c0cb069a2a8c065834d06961b2417f86bd0dde2f3c6528c53139a3abc63486db09c21d2437887970f9a02fc0a285950b1e140c37c83678aee0f947f68496869b1c041a64199a23a1e54409819906ce2a7435e859b1506295452e8a870d9e20ea0ccc8131206032c2c7856523a2066456086bd0aa22d2478f8af492ab292c297853312a9292e535853b12ad2496492852f0a66265a492cbe3112314ec4d64813802e1e5417c8bed1026313429989c690272244299881312e522465a388138d9e166c86681ed06311e563ca8813194629fc58a4813a23a22443ca8a9d0c1e204c35e892314e1204e5258a5905d6204a448d11d0f2a005c3078891124a2c3c5fd81f11c71249630789250d7a248c5664891833231323cad11d05f2032c448858f18a615941bf81590f2a1af42a88c6895173f14768843d1f8529fe5518f1f16c929be1e98a6d8a462dbc28e4a158d9e2d8a4ecc1730ac115e62bc90c6935f030c06083a68dc712047714017a23a005a321c3591a3912664d7888c802f26e400b43678f2a032a131c3f106cd005e00b8263093247446298c6910ba0fc4615449981961e5417f82f90d7a190c24c8c688d2f1be424b464395022ba450a8b4484c7032c17f82f90f2a098c30786e31899098e06582ff0f2a0be4174860f1026276432184e10d2e098c1f78a708c87190c54349d995ea138413183ef1599204e57590ff03e22a0a371cc6509c22762321c1f10dc607c452d8b2a83332bac78f8b46802f032c00b86430f2a29b44098c6309c20662409c0170c8629b40658795102529b600b864318a51e562ba8cfc8c87032c37786432015005e3ca801694672a7c0f88b10802f005c06588fd8e12165200bc6bd01963abc629801718c61266443885d221e0f9447e8194802f3abc6298499019618e438286ef1cfe31a427086bd110e217488783e5002d126662984991d5e31a24eec58f0b2a15dc37c86f71fda126a24cc4e1093123f60ac8cb108aa23f424b49d98d7a1d9c1f78a6e91cb0d54412489181960d7c41246e387de1b8a409cc69102630aa42dc23b068112665518bcf0d7a32947578c690e921e940ca81590aa612640f681f106322c523cac0cb0a131c042ca436787de2f520cccc4b13ba308a065c367019631bc0cc836701961e5435a82f905fe14244484795a23a06641b380cb1d5e216c44887950db62c1c6208c591a563dcc75586cd137e27646434891960e1e542dd485b988e2d6c36786bb19921e562958c408b7730cc5ad454f9b8e0eba1b3c3670a9e0be42dd8afb15160bfc58145bb8b7629a42a745bb8b7628cc1b3854f05fe1e541b38a8e8f2b249457645bb86ce153c17c8b0086cf153c35a850906ce153c17f82f9033216ec2958ae51686285453f45bb8a9e0d9c0cc85bb05fe2a740f888e516bd16ee2a782f906ce066417f885b155d0d9e2a782ff0d6a06643ca88910b76297436783668f2b153c35a85090f2929a635a8508912306644488a69150522463ca854f0d2f0ba434b47958a9e0be40cc82ff0f2a14ac575479594da2baa34bc6bd112116ee2cd86bd0d2d153e2a78a8f0f2a13942dd8aaa960b2c142dc4b4f8dae1adc2d7c5ad0b5d1e562a7879518f1249635e81f1111a21343ea892495db285459e47958a9e2aac0cc86bd186e) (ReplayFast.packedGroup 6 0x333c6718cdf19b63bdc2c384a521ca3e2a29fc03300da1cac8cd853f1f163a742c384a31dc514fe74c8ea90b0e1294771418f809a1b143638db3197e00cc036872b23363e2c86480d71b6d03e60a784330df6112c28b818f08fe14fc14480f88a7f37046d78cbf1b7601046df84a71dc5063e0c1869f031e156c801853f030a045c65d8d8d1b22365c6c38033094e1b8a29fc69f0ab61b1c6e08daf1b6e35cc6dd854b1805063e04286b90d3e3854292855d02b221c40c780f98d861bdc2ca86c50d8e1b2407c811715be30d46178ac314f5045e2c185871d6d03e637b859503061b2427e81131c7e39044e78afd05722ad206bc491082d004e09a843300f2055c07c803300da1cc43ab872d0e721cac8cd80130336053c34f825104ae035c0c481b31fee156c28b811712a6062c6d98f8b1b6d045e1f2845281af1bec147803308661b1436386c901ae13f429f89e1143e2b0c4e940d790ea254c06b811692a710cc6858d1108963e2c6864117811e090c08b4875886637846ec8f8b089621d208bc4331c82391c2258f8b09063a7207cc19b0d8a1b0c36386fb0d9232fc65985fd04a2095c0c58cc3051e333c4eb827913aa276c4e984fd0ff1004e03c8157029e10cc09a803300da1cb439c80131456062407c811704a2095c28b88759a1a37741218e42822f00cc219806d0e5a44d407b8117112a1cc43aa819b0dee16444a98875089627c46864a2b8336017c34c869f1e8203f428e84290d3a1a84225824504a201440f5802c92a73a4c7b98dae8027066c03c814f0d321a7c20d80131e821472009c6f70b2a062409a8433006601b4396913500f2055c39c80f901ee045c0cd801309fa21d44f88cfb033e254c68a49f182c6023243ac6c50d8628ac51a40f99ae633dc128825718c235dc13c8d7e802700cc03687310eae1cb489a872b23361b1436386b90d9214fc4f889e1143e04643679111002603e443a84230b3217fa654c0dd1f16120c65450c99f160f1c1ea841f094a3aa285ec44b19b12b2e0718e108dc31ae43704a0d8d861b1c3648be11596044c50650bba1763a1472d843f04b6336285dc437088a397412d8cda8fb31b3c3ec50af829e096c0a850a9a14a18348544bef987e2fbc63650a98d861b1c4bf48518d8a1b1c42850a58dee165284ecc310a7226924d9c52b0a6626ca4f5ca25022227aa515c6c50d8e287c2958a2aa13304444e45065881e3362797c0411e5d417635e888ca0a70e148b083aea09f025c14745b9856a16e280ec6bd21e52b0e0f88a3c949b110c8304a47958600b24e7ca47139e071c526493588de24d25fac1b717e93bde0708ef685df0bbc1874ef781ca03a477b501b8b0a074a7ffc05501c20a4c2b94815875a0a5c40a40238056008c00e8ea69ac73ffc8b84cb98db604bc2914c2381ea06846b149f1928a27c43ca8a0693cf011465c492d8dde279c1bf459d8b56308a007c00701c601ac39a87630e661ecc00784a90ce637347d8892d0716445a1f3c279002a001c3c587390e9602440fc859d07ce3a6a807cdcf0c8e239a5c1c349170533362598ccca013068c073874c8d3742d41c2869a831306246b9818b19ed06260c4818519f53e7e12c83c49f273d947c981871f3d206e0f084b3103519ae158866aa00b12e42ab918690a7214c0eb50018972461a0bdc54502f53ffe94182be9ffb1d540ea4ff1879e12ac210437585e60dd27f6c1b702f10b960ee827305c91c360d0870d024138be09b8f589bb7076c1114c858c1e465a471c0e711c531ae7178dda987331ac61c852b190928be6578421001e204600a8810937726ec5de898b038a28124ddcfed145e070c4dd4fed8392071c4a84a6188762982556c3d515593f9e37c82889fc718ec1444fdb88de1582582c12f02a928f651e868b160928f651e91109fa703848ed806a9fa3128c26c4fcf809e086a24cc6bd093136263768d889f8b12e423a4fbd8d6a1aa429049599f7a256429589569f872a04546852d12b53ef629c853314f521a633a88690b6d3eee239855a868f0d1c8924fb9868e2e0a2dcc59b0f0641942dc4fb3864e0dd230dcfe70c353ec602a91fe8f6b03a416184d90ec61ed27d7c03301ee061406f8165161a01a215dc1af05753e7625891a69f2312948d34f8b89560f3c20f4f7f81ee067c0b24f738b0606942b74f4181fa13123a8c0330ea13cbe1e484371e3f13f41f94f0da05e0c8c8364f0581c201aa1c3c387075d3bd62d58e889dcf11543124ed782263afa768c2ed06e93af60898a509d6b1b3469c4d7b8d7635ea352c6b30d4a0d02757c63f1f961712755c8171d1318d43134dcd853237321a2c1370689308e3178c229cfb19047d74d3f8c7a34fa49cc1bd1271024606d809098c303646304e798d82407272fc6d50e023dfa162c7af058938a602b91c09c37037c786481b8ba2206c0294e11888600dc0344e0b8f1e1cc403380050445377e09e8ed7087a43f41128013000638426e5c07f1b950b667e880ca85970b6416580d29b57043c690432182260c826c0c1ed0b791f663ec91109af3025c7dc4d2b819a033c3354cc98262148c5968520958729fc5614cb981d602a2650c22d03d52c368cf872c8e4f2c343934aaf881a2aba64fc2ff15a12cae5958bce992f00b40b78e7898f313bc1f14c5785fe2772568c6db15a1)) (q (ReplayFast.packedGroup 6 0x9047ab48239eae095c7ac400d835a015c191800d2372079489b801104510036005800d10452a3e7b184a5094e2a3c7af4cbba29a01aa630c3b71a09215614982731ac621549254c5d894e438261acf4f1d8a3d94618c1491c09307e7ac82371ea1093e1278f509807017407780d297c3068c14b87d0844f45341134bdf844245347024bd9852a129402d80e9098212ec7b38f6101063d3c0d28bb5a37231145948f8a975f00441104b9581c601aa12acf5704aa3d62594c43b1ec92bfe1998f5895fb12cc2124af9865a3d6244dc08111352b7e2e884b3188a44dc210801500a52afe07482a3087a33323f2c2730fc9093e1278f58956b3d2c547c5171ecd2a267a58e0f253526560a58f58915f08dc7ac481b9ea61e661228f588a233d9421d8f62873f10fc7b2414b9e9e06740cf81a503463d347b38f5b17d204d40a585171d8a3d947af843f073e311464991c4873f3d545f487990f5e14447a982ad046e08f41b18f511eae0e7c0ee827306da492a288c5171eaa3d7c5f4814b1d8a3d9421f81350a22146402f8cf519e6206c7b482b1162e34141d483ab076e0de47ab86b7058e19c45da481b9036378c0038c5c8bbb096c7ac45d78bba175a3c4c44b115d14d629a8f37087a429a29ac43508723d0a22cc789132a116429d8535134129ee2998539185d29ae31d82d703e529965e38b95070a2d7251acb5b17820e145c7498b94ba0e14532490392e6240c4c54a2b95462a3c2958a82943f2ebc5018113157128365b28113154925664ac8fc293e3056c4d649ed8a361ada4ebc9d71f5612147b149d7890e12047b0488581c622144eb41278342049a4f0c4a50b0e10ec26e40d7809a1b1436380d6885712044eb8617101210ac22f40d787aa035a4ebc4811fa109b60ed826c93ab038c22384dd21ce01a2428c04d10a1274e1ea8414939f0dfc0da837a82b73f7c0ad89ec934b1acc46a498f820605e24b1cb4716fe0e145d8401d803a00ac20a49618b423ae22f7c4e50bdd1a6e15c869a92bf430488590b4871b0e347c949538d7a45da48cca850c51224e25590aa90eb1b0486b47f9830e073a38ac3cf0956109a371cd9509350c2601580290611101e2038fcb1a7d1b862b08fed0ab51966154837f036a034a211c5a500520c1c744897906fe12ec0bb8474872718fc2068fa0861f21c414680ed014d07ce105828883c70bc4084830e822f12ec449410ba4a20e4a07cc6c30d8e1b245889099189d02ee07180e11c9501b60ed81e30619004e05d801309fa01b408880f90a5e1ae44cb85fd03e6270a07cc6c3139901b636186c9162a1b24362852f0a66257c0368960817702ec00986c30d8e1ae408580f91355042e0a281471b52096c65f40bba14a1b1c00986c3186a268429d89950bfa02ec61840f98a6a263c2fe81f3134902ee36686e080db1b2436189690bfa1fe44b1401380260d8c0ab83630dee3e7a009c06d002601c405d88510d8e1b1420a83d504b60f1c85486c30c22094c12382590b8e37446fd8e3b1cba39840ed82950956088c8fd8426817701b412d80bb1cb6110473340bb80da02ec12d8e5a817701b400986a10d861b1c35c84fd17c2096c12389dd21da2ca2036c135021642a400980f902ae045c29f806d0e5646848cd86c50d861b1c37d86c90c22091412882570b8e02ec21184fd17c22afc5ed8ac3051229aa211c5c71d0a380c6ec85df0846376a29fc445088e3a2a211c2a3052a394a0c7c1db03130a5411140bb983e10942118e0301760054111414f8e7222a208bc6c70d8a103c23f8135022e1964223814f1afa14fc0c7414f8df6126c34c86f70d861b1c364869f029e16540cd8ed9141a21d428e852b1e8206245034659826a42a407c81170cb21cb439c86c70d8a103c23f8e9d087e094412b8de51c961b8c0488d14822f1b1c362840f08fe04d437b86c30d922144026814f0b2a066c28b8ed9022e21d42238dbb1a2a3adc0d2871490eb2f640898a088cb301b41d1c447087e3a72085c01303de042c6698cd909fa330c85486c50d8618442e3824504ae331c667829503b6088c3c987f5074619642208ce28cb31b1436186110bbe33b466786c717be19cc67143a399b2336c85d8c1e821707bc66190a900261b1436186110b8e1b1c207847f19a6091412b8cc7199e0a540ed82230f161e4c39c87f5012232cc026810b10da336a0f7c25119a5042e085843b19c5042e36286c7183e108c66c83c7082903e636286c30d8e00bc00280330072010401f8cd91966330c308886d1afa08ec12685c719b6337c6638ccf19c612ac14a843b07461092009c07902ae09440098033007e330a009c079026a053c0ab801304a2095c07c887512a6114c36286c7009a10cc3718417031e042c2c38e9d19c6432432c806c821701e409a814f02ae0d4c009825104ae03e42fe887512a6114c36286c7009a10cc3718417078e1b0c37b85950d92273c61a8919122e150457f8c6d18e62d44410810b05d61c440f791dc939f1b1463786fb0d921fe457c8ac305122a224a9c44b0a2e42f46d78dd91d26045c0d28e1a90eb1b0c37b8595029e1b1436386fb0d920f9427e84530a2e045c61a8c2f15be2b0c1448a7a822f36fc08b8dba81f342a403c81570026094412b80f9030610cc09a86fb08a61b8c14491208dc7063c23f84910a7e) (q (ReplayFast.packedGroup 6 0x496a0b3c0fd1e9a02ac00a8f5705523d6c7aa836f054e3d4c0f080bd01a2178407980291252467c13781690c26185c08ec54508fa3d8200ac0151ea603f47a680ab055a3d6c7aa836f023a0eb47a7411d9a1a0b9460f40159a1a02f405580d101fa3d3403f8029023a3d9c25a80151d8a06ac7af81670b8e093e227843082cf34340b341ab9a1a17440b3c5c1049d005605e805901fa3d3403f85e1237231148ad917902ce3d7c2e8801500a5059e05e80fd1e9a01fc2f080ab01a2040407f802919ea33cc0b381a9886620120b3ce971f62171c01b8c5c823b19a46868d0b017a016407e8f4d00fe17848dc85171ebe0e7c56f40bd8156030c07e8f4d0bc2008405881ab03523d9c7ad8b170bba0ab47b48ec51ea6145c7af839f199902ae7a780bd1ed219a407e8f4d033e0474010800d0156034c06a85db1ea6178444d8f54823b04747af80ab01fa3d3403f80ff0bc200a42e38431220e10cc5c0844f1eca3d9c7ae8f6304c23b1208ec0bd1ed2008400680ab01a603542ed8f5301fa3d3403f85e10ba212cc7a7819f195e204200ac015084d02f600681671eb603f408080ff19ea33cc05e86b70262269205ec0ab023a19b43388cf319ea003407e80ff0202059c7ad8421017a3d8401080d301aa3d342f080f306720ea41d3836d07560b447ab82c70f5a467c72a85191ecd04766798cf5001a03f407f810102ce3d6c21080bd1ec2171c2f3811d1ebd02f631180bd0d6d108605581671eb6040407f8cf519e6175c598411d8042003405580d301aa176c7a980fd1e9a1784255811d033e3d3a08ec511145d02f619c88d48157176c7a98af91eaa078425081671eb6016407e8f4d00fe040408e85e101e600342108f5f097a12dc25f8f670ac63d847b481ab0a9632ac30b915b0e9a117c39580bd0f3a45e4055874708c233543028af1105a318a210cf630bb63d4c57c8f550942016407e8f4d00fe17842108f69098212ec7b38f6103562ed2231cc451f1510860f084a101fa3d342f080530ba21e4c44d87f5035610847b383cf09723d82210c4a11652108222fcf611ed2128403f85e100b21d3405591b9192631148ad87610c262304230854b1ece12f47af8f630ba20f3c3298421099a117a230c4a10052006c2318461079e0f2c23f8f5f1eba104c219844d1869059e07e8f4d01e61d6454791a502ce130425d8b991ecd059e54791a50eb22be407e8f4d0bb63d4c08080ff19ea33cc0b385c70bce3d7c7aa81a90bc203cc01481e106de226c473816909561e2c2a28f61125211f4309826e82cf00a43ac8af901fa3d342ed8f5301fe040425881670cdd2e667b08e5506de3d520b3c0590c26059c7aa44b199ea33cc6768f67096212b47af8f6113db2e644f64d11894a3d8a547caf901fa3d340d485db1ea6016403f85e1151e15ca676cf63094a145c7af4c5b894e3d8a3acc75915f3087c7b147599ed203f47a681a90bb63d4c02c807f0bc219a42b991b90eb2311457c8f5f0ba22046408842695f303f47a681a90a2e3d9c7b285711ec519a607f80fd096a12cc7b391071ebd176e57f810101fe009c1198cf319ea1b5c2ed86b68bc30a443348f69004e316c57c85e104652be662d823d1eae0a5c57c4a4b804e34d43118a4a8cd3316c14c8cec85c70b8c3344c5b9ea60a6c7aa4b998976188c72849d7816e06c40a5832f1eb51d7e2198581094e087c3b1876509ae11fc29285450ebe15b2225cd951d8a1604253821f08963d74708875f0e561cd441887630ada1ffc2a2847f0a491d7e0d28f4e84c301542c084a7043e1f4440387ff04c211fc292854504d11d162548f628e1b12a415291b8884b135c23f82550a49098610f8f6113ae128c26b42558a8a15b2096c0df029201a205ac29f17310036685800d1ec6111c7b2400d9ec6087c00684a71ece02d46888ec4816b3d943cc8f531ec600342538f67037a3d6c0dd8f4b06463d3c0db8df1043e161c09f82550e1900367b1819d1e9e00347ad81b9036a06f47a58df11ece02d47b281230ebe1d942b840b5827e3d92006cf63043e04b42128ec5001a3d3c3cc8f5300b2067415085730eaa02d47a581bb1ece161412a8cfb03a909561d68254816b1e647a98f63043e00340ce82a104c100367b1821f0f323d4c03f80b51e9a06cc0da8f4b001a3d6a212cf4f1ec6087c3cc8f53084a01fc000800b1e9a06cc0da8f4b1eb604f462d8ba4884b3d3c7b1821f025a1e647a9819d19e2344474b8f6705420a542c28f5b1ac63814398875521ae075210fc0e31a1504b6685812d0f323d4c150821f1eb6358c6b98744825b171c0968f5f019e109462ecb811eb9109601b8d3e825b10940964a5f886a297a096cf631aee3d2c7a781bb1ece16147b2858f19f610ec0968990884b3d8c2528d771e9606cc7a6807f033a1e647a980591e9e039c0dc8f5b054246e462281bb1ece033c066843318ba19c42128de30b8e19b47b44cfb99f63d926bfc25b1c5d35de7b18f4f094a039c6ef8d0a9ae7453c7024d638372383a69fccf70f323d4c02c819d235a01fc7a681b3036a34fa688c7991ea606740dd81bd1e9634447ad4d3f95123d6a688cdb11e9d34360708d0a8e8b06e40da8f4f0e8a3d2a57ccaf91eb5342e2ee8ec499f73d3c7ac814904b63b1267bcf6502923d3a3a2c7451e9908f611e8f5899db) (ReplayFast.packedGroup 6 0x6be1e6830c83571bbc91083a482cf18fc2e2414b87ca3602092c6350c55048e2d9811f88de2db205ec6bf0aa102ae0c5881480c3039c5bb40158cca19b425d862a801f11647d4400d90363d64006829504ae3d5a006c5dd00c202f405580b9002a3d2c00780d50bba3b143a28f631e9e3da4253800d027a3d9c7a98f5918c23c2c7ad40bd81560c7405e8f53017200547a5800f01aa17747628e0f22d502f618e80b9002a3d2c00780d50bba3b144578f511e9e04f48de9170801b34447af85dd1d8a129c2548f671ed217ac00640ab99f602ac00a8f4b001e3d3c0d080d50bba3b1402a893a802b17747628f4f002a05247b24015817a3d4c09191a1002a0c743a38f54817b2bfc00ac11f017a048c4188f4f1ec600547af85171eca3d9c0d28570802b003c7a78f6301aa17747628015087a12947aa829b109206940a5816682471cac0078f4f1ec603542ee8ec51eca111c618411f8bba0186078800f904634340308f5f024608a400784bd03563d9a007cf630bba3b1441187991ea634347aa800f0b8e239c8d0872b1eca33dc468400f83ca3d6c1148f6300c23d7c2ee8ec510461e647a98d0d023e3d2c0d78f671eca383c2238e051702003a08fcf63024601847af87991ea6208c68685dd1d8a145c7b28f6719ee111c2c0844b024a3d8440584d7023e38920f2c22900c207947af42299eaa3d8c09180611ebe208c3cc8f53052a17747628d0d00aa020444d8e592372171c3b08c9304523d741e9824f1b2a46447b08f690c2e19cc32a424f8bba3b1441187991ea610cc0924229806e110c5ca41e5835a06c455a41239ec6316c7b388230f323d4c14a8d0d0bba3b140f281231eb601847af806309522c5c7b441e580c23d7c28b8c5b1ecd01867b18f550f323d4c2ee8ec510460a542528d0d087a141c2e38abf1ed2106c03081e51eb60ac4114824f16e23d2a127ccf519e606bc7b38985047b1a0427142298f323d4c04084a50bba3b1421e8823052a343410fc0551d4507963cc8f5303c2020425285dd1d8a10f441182951a1a015475184a50bba3b1421e88230f323d4c14a81e504421e4c8d0872b1e0a001c5c841e5835a3d2c41187991ea60a54686831d132906ae7ac89d7035e3d2a0d4c43d1729069e0ed8035172a07e40b4c75b0e6504a603180d2820300d465d40619ebe3d4c5ec8f69157e342a006c23d1eca111c25e806100aa00347ab85171e96383c0808c9302d204a40694169843e0ab41578f5b1eaa3da40d680810e19059e5cb8f66825304a400a800d1eae3d640b381351c1e0ccc09941678e5633fc0b38f5b046e3d4439987b31eaa223c7a74167818608dc7a880d5001a0cb411981d910aa3d52094cc1f006a03540354125852a343400a800d192644dc7028129026a383c18e8132823f0f4c68684dd0ce61e247b4400f9eba00dc2238169110a3d8439a87630e661ecc39591b3088e0a54686800d096e36545c08f5d0ebe3d9c28b8f4b02463d6c0b482c70756003c08f8eff1c89047e05c81a702ce3d32007c0370e5646843968447052a343402a8cf105623d547b480810e8e12a43e8800f023e22aa091cf4b035a2a22090c5a50b8904761e9878880430f3c213401580423d7c6888f6301562be40108f5f002a3d2c2f080f31e9e06846ef8de71afe3b12055c0811ea90086092811d002a3d2c0d485e1024204942e380151e9602ac1918f5b024604942f185d901560c74014801b0042009c0068cf519e63f5c1d4412385523d5c7aa8d0d1135048668580151c1e02cc05c81250b8e00547a585e101e6048409141259ec600547a58125035306847a741698ce219cc4c28f6882cf00dc10f888509b23d8423f9180824b00a4092801502ce3b14707821f086210cc7a580f31069059e014824f024b00547a585e101e6128425e84b71ece3d847b181af0106087c6f385dd1c1e3b12055c0151e96178407980ab094212f425b8f671ec23d8c0d78083043e0792090d0fd1c1604762f28f5281573d8c01481210862171c00a85e1043e3d942ee8ec5024a047470784471eae1d7487e80ab22f21cc47a98069000a08a2092cf65002a047487e8e0f088e1cc40804121802a10cc09090fd0e62177476281251ea602ac7ab8e0f0203343470240ab801a33d46798101054e32b43a280ab1ec504962ee8ec5024243f4398875d22f210cc2f08129024a3d5c0598100824b10cc2f0812500d504a67828125800a0882090c5dd1d8a047600a8f4b01e6383c0924101802a3d2c02b85e101e604041548f5b1eaa06b4040812915f246e2080c0151e96178407980290042003467a8cf301a6300c06a8ec51e9e04f40d081211c5243f403f80010e623d340348103020a06a205ec23d1ea502ae2518f691ec217ac52582e2802b1784079802919ea33cc07e80ff02023d3403f80ab017a00547b482ab05620abc7ab8f5b1eaa3d4c686836f00b204747af85171ece27b47b08e55095a465208ec0ab002a3da41578f53023a3d541558f5705623d6c3a38f59063a03f47a6836f1a1a03fc1c082511ea20a1c139898b05c9047605580151ed20abc7a9805901fa3d341588f5b1eaa0dbc0f082ab1eae343405e80d100fe178407980290f1644dc494919f237209bc0b484ab0c26047200ac0ab002a3d5c1538f5300b202f407e8f4d00fe17840b3866915f2)))) (q (q (ReplayFast.packedGroup 6 0x2bc6089881c841308244f0439f84260e7a4afcbc119162a545c7826512bd2b9e1f58c1895cb0d745f649a38a7614bc4d14adf89e22b4227ac4f50ab52b4636d8cc8958322fc1454abf8b4e206a4d8c9b10a56268a55bc39b073a034a4e5c33d06820e6c5b8404786a6011a2fbc5f71395274e1ca834f0cad013e02f9175095e013c4e94a5f89de297a55ac3630f792abe09b8c22953f18ec16d4a8f98022a267488b3294ff06543ac81508cc3198433180d2896b29fc5908a7f096a2d9a53fcb73070a2cca3b6c6bd1d351ab63b685528917139424542c985920b5406942cb82d60b2a133c2df04cd006600c86ac89eb006427a48e78032239a434c01910d11fe600c87f88bc700642f145078032141a52cc01914b116be00c85ae94bf00645a740478032011a171c01905c5196600c86589497006457d4a478032341a133c01904cd28c600c9192945f006475342cb80320b2a511c0191605282e00c8c96940b00645db439780320e5a4fec019208127ee00c8ab693e3006455749ed803229fa33cc0190cf127ae00c8d9285bb006416e49e980322c5a069c01901a500b600c802c93c3006485f49d788b63a224ddc6c9065926ce3b48d1a8bc314cc2f049ab95823b424d2c4fd14a1265632080a3051916e639285b90ced263e00c8fdb02ee34bc237862f0a0e18a458b8969812a126a40bc81702492506206850a84bf130412f492f8c6611bc08f86290b562612479cd2f0d62047a478c01909ea3eec01648ef8d6e116e00c845a91d7025c0b048d38c6a1bf21adc607082d093e1ad824e919307b480e8dac8f7b1c241e241d78f7a0c620e8ca69063102c60eb80b103a122c68d0872b1e09229e252841e9133151423a47bd8d6a142a02ec63f19ad006600c805d125e17f4479436588aa2e6a02eceb51282183c4588eb500ba0064478835f06aa234c1b291e111d50d96464801911de1af444c88a70f7a0d92458ceb50c0e181447842a7870a309485a405f81460a9a02ec96900be01740aa88b093173c347e0496980be017461949678a161ad418b494f86fe0df435982ff037a20dc744494d8d7a3fa249dca691b490b0649582c12425036e06d8f8301d23df206dc0db01ba414246bc6f7078915562aa84b916dd0b1625482c48d5b1b6c29188d70d5a1ad4473491b8d7a1afc61f448f87e2123a473cad1148d13d627a84f300592356254867309b91d6e09284bb1d11019e3ad8b0d00cd234631a85b30c4d20e603f8838915f06d41bc898e91572f4460283ef18291eb63d689fa9037206c875489b83e23aea449c287129a044c4b3452d98a614b463f40678066037c0a18066911f020414991b8910b0d2489248698d6a13a42758679063121860db84b9227200a474148458936211424b485583da2592424c599229519ee267867a867f04bc1a9833e906b02448e68a30905b1aec48d48238b46059a40fc4bb08e9056e0ad89f1144e043457541078262041a40dcb2d11ad1f663ec877a902b27cc0898b469023013c2e1886c8ff307fc106802c8fb3471c43747ad8f5a28120c6ca6703191eee3dd89eb021e043457447bb9356253c089896886eb0e141ba47ad870a27ca3cec10d0bc21a54528479985da2c6214ec2a1053a407a3a2c9b7130e071c4a645e7833e1d122bbc5770bcd05fe0cf817e824f04fc0934789834249aa3b3c0e713c117be36385ee8ebf02047ff40178b6a005a3aec4a514bd0aee1ae90f8827704ec15d475b830a3dfa3acc1b322bd0b1607282c48e9b0f6c7f944c38292130a3a3c01b10c11d1606c87f88e1b0da441246a7a38e44dc5d78ba48d2301341ea849108251a1612c8f228cff0eec37e46698aae43ba29ac6a7194d08a61148535087e10ec21b8f34845308a4334844508823cea334d0a1088e3cca114c2292145122e35d871722261e0c43b91110d16122a32dc6bb111a39d43ea868b229519567e386e48c470adc32786768c3b18ec66b45eb8e2e1d9c3c186910b6d179e1f380ca8bc719048268d928bc31afc6d543e78c82459a178c7a30fad08a611490b0831b044c0c641f5993a32943238ca28077076c02c8279007601f43c583e70e721d2c388824303ea0bc40848a508bbb1af435f8bda8bb702048fe42ad84ba08ce15682328bb3166480345c18d7e34822bbc63322cd15c61ca82ff1a7504863188120898f15c4263857f145515c62948a828ac71b0473d455183e2210c3dd8b2e8a43047c3588fda8a231b04505450788b625da271c6850cfe1bf226cc14511c513560a2889482ff050c7d7406380c62b920bcc17902fe06dc2ad40b38a7a207c3e9919b0ef6107c05c80b3039d12d61c28ba089670514471913d112906a60d484a523c912c6041889288fb08b44ee446184ca187222fc5770b1d112e21180252095109e382832c867726ec7fd40478dae08c4897833b025e315c35a86af0d421acc290852315b212f40de842f01a62bec1548071008e0972210c62b051a12ec8c4441b8c6613521e6c6010b790e7e1ae831a86df18d414643398c723542199c38503861f62196c6eb1b350b9632d8ef485c7197c4fe42d1838645ea023c04702a50abe1058b82854f19041474215842a357a143c287021e04444f4428794460434573426f953e2a342678a7684c326cc84e424f8e120f02114c53508863cf20f2c59910d1) (ReplayFast.packedGroup 6 0x28ac6458461171d0eee77c8c4d1b5a2c62119c34712e225bc01583c500f20d6488185fd0a5608cc12e83bb165114ae1e28347055a190c4b8896f06b224ec303860f10a601e42fe842908a60ef41f282b50a5619dc65281f510d519de42982f70e2e1e0c392867715c63b243238c8a8a571c5c5558725194a07d433b42f798a214ac63e42ad95760d1c1ac82f7055a0d1c4b8896f078a0d6421489330df24542499c34712e225bc1e2807912662d02156d103068e25c44b783c500f20d644d482ad16531aa435a84290a3a2ca41e049a9868e25c44b785b1078a01e437c862b07b624ce1ea8452855b2e0c1e283590bfa0ab21a3c359062e24cc1a3821113512dd6129845296e311b45b64b67897218a2316c5b10c592d7e3238c868a5b14b44e64b4f87e2313a5a6cca31df23242545ce95222126a64c083c586b20f14381c25306350f161a383c48ca30f4c3548a6c878b33541e244ff80521b5c4d443c586b2194427f8707078913fe1ac831709fe0bf435486b506b22bfc3818a8a95cf2b9c61e4b4b985e0fac6074a8b94da10bc3084a5f88da25e24dbcfbf20d60c8c816493386b20c6a328c359049a0c6a2d7c6d70b5e17b217bcfb905ee04bc328485b806e06a2328c6db10b50bee17d8651088a111c82f46519e2a110478842fb85f63c5a324c19f034219248b486508873425c221908a877f0efc49984390886423a1dfd0891e4e10f48424137826e0efa09ec6eb0b5626da09bc13d1de604dc54549b7983a297c016413d827204f44db4a8b9d8e3b2a4dbcf9908723e6a09ec143027a3e3421c8f8e92ab2554540853112b526760a891968e873ee43a183a893274474207499197fa2f542678bea931b264c4c684cf132124ce79484351e55200e4018932933726744db84cd13350efe54583bf1f5a3b4a4cec4cb09a626725a4c46d12dd050681781411f6d2d062d8862a965f0484502897886cf42cc6138c4f06ce31ea499d07b12663c8a0b4c1691c01005600a86269637293486f80150b6243da526c45b0c4d0bee5269066855b0c5417d82ac95ab03648c64abfa0223de413b901e956b18f41fe8d7493eb27d45ff4ab181be07521dfc44308723f22156c2ad077d10261fd8408955f420c83e86172089200e4018f2108763c72401c43f10052a760ed803b03112a6635983e294fb2dec1328a7c952b09945404a918996309a53ac3ef0bd71afc2f54a61948e27b4726468d97ee326c54c868d184128064468d390faa3422044cb2f011227ce2f989d39d2a34e2044c9d31a72022474a49d39d2244744e98f9715622d1c27e882c85eb0bd459f49f18a5e26ca10cc2dd209e034a102c02b05ae1fe47f141d18a1a086410281d08813102418b49d3947e2d6a2f7c63d07fa2c6a0a5c14b0635168e2d185ee938f070c48d49a9885e29b2257c4af140a45d2449cc43180e21245ee428791260a1c4d449998d522bea4c0c6a915f610a44fd497381ce2aba4afc6c91aa121a6434850a83af084c0eb491b9402072451644098d6a102246ac5a3157d216607488d48e9b039c3a6470f81ce1c3a0ebc9f103ad214e35d891a88431084313442b894610aa258c05b0961211e06f8852835310f40d4475181ca2f82030c1a500c10c3e31a830e85470a8c66645ff8d8217fa3a6c4a514c11c3e0d2901a828f051c3a843998c6a0e6236cc6d30e991a3626690b68cf31c1454842af855e14cc2978980855f260c29d8b9e81130abc15d8088850b273c14242098dae1acc10489fa8a3f1ad456a42af81120abc2fe8a891f2e34e429d86cf12e50d9685390610ce642b21a4c84704450d061f783ed133102262f985f9011108c6748872683570fbc1f68b748297052c4b3408981120d1c0d580898112285469c41318a5e14ec4d4408981120bdc118834913ba02242fe8130841310bc2f6413185ee1b641a48231067a0e0c0d58fb913a607b409882090d7639d424c868f152a2e3c1b98c8a841314ec4df8ef9138d04c64e98fb917f629c45b9813104ca094c38741ab85ee1b641a48231067a0d040dc81ab170604c617b86d9069208c41a086c9026229d433c40898bfa2a24346808913e6147c88e8ae512be216410483ef16be2c7c52e885d06c927ce29788588a3f2b9428f4859a23a2b945bf8c4d15062d1c132869b1762147e4b88ab5049e25bc6da842f0a3d02262fe8a89223a02221b2c26516920d9442c42098d9e1b7c43b888104121f3454e89f3179108263e3884322aa0822044c089112314bc448468d8bfa2a2488e83b9011339d434686cf16962d1c0448b5a967b084418d4ad595aa1022598c67906352bb62178afa881310244fd49f385722bb41d745e19cea1a343678973168e17844f94b2f969634e24b7c35d14451016748896e843310144fe4209989a2dfc5d88f451505075e0eb850b043208222d6c5ad18f12ca60de8db496430a0c6e14971842239224b7c9710a5614e44b74b198a5631c22a5c16f0059019e7ee90691e3241bc7fa8fa50a96019a2afc1751632157c35a8bf4963305d42b04b1796f62cfc61d8a7d1e8a2eaa4b8c9710a662cf2586c4e11d612c0e624853313852b8e624852b18e9064e0c98ae294f72d342958b4092bf257c5ad49b194f626c257fc31b0422288a57dc6b505fa29b228fc1bd0372147a57cc52f07d6304a560cac10511)) (q (ReplayFast.packedGroup 6 0x124c0cb421f8d5e1864129831480e701cc307821e849f2e2c5de838516a5087e0398605043e446c207421f89f2087a119c0c3018a19b210fc3170d6a1acc10f407380e60c6c1298156843f0f8c57f407387d601ca0d4c5b112ed04f61b9831a80e713e4127813d00e6114412983150d6a1acc1f18a22827b093c3038079223a17f421984f908a60f941928b3d082e0f5c1e3823303da093411d813d14da1b2c29683bb04c104f60f683a1079a424484a90971e5a416481b829501c6020c2558f8b043e06a43f9819d000a45e409e898b04410f3651a83cd1655093e03c911d08b2093c3818079074208a419d840f22122cf42df8bf91656084c32d808889f3019c25d8aff005213e430585fb0cda199406684730302065227cc31b15fe0f541b944658fee149a1e6ce9507990fae4cc8da6871b1af434b437396ea2a3c1298228849f0e84127433998a23ed462640ad97c62fc487985bd1b5a0fc4455406780ce2b9405642779e624234221909a84c728d459589630a560fbc28288190f2e1e0c43f8d090dbd02b687c80ac84231d0c1f58c3e815b098c305860304c6084403c83a100ce2cf436480ad06720dcc31c896f0dda021c044846517862cac9098618815b01e459e838d04c61f543068a8f081e02b442983a110ca02242fa8b2b0e863e1427c8743062a40541748651208e09dc4918a9a90cb084413184278d92109a3eac5f904c517d60448b2b06cd098e0338b3d04c617d41098ab512dd17d6033821104c60dcc1c685f5104a1f52424cef921ea0d1c5fd83ef0b32310a3eac0790112214c0fa8aa3194a2f945e745f58bf601e403382630bea02241c6885316560d9c044831b03da3be465145f5967a2d242d58b6c84c73554108882504c632447488b5a89f307b41d9c6bd111a3be487a87d50766224a24cc0890d7a22343ea8ca318a60b34615426384c60e34424860f063607b435e888d0faa43d41a38dad0d161a4c4bd8e75093213e41f885f5217225ec7488b368beb17d44bd86d116712126108882504c61842156d03b0635098e2fe838d0bf62a3c18d81ed055a2124297826321e921265a38e9118a514ae595852f09333a445a342ad855a1d0c87a42118422182c108860f0c0a14ac5f8838d0422181424c852b191e01e451a85fb0cca0e8434b8c6f0de21f0458b8529213e1ba65af8c8a8a57126410880790c1e17ec33283a10d7a1c5c39286e9096a27d442481ed0a552126538901917fe33e482446e9871a084435e888d0faa17ec18d81ed1b5a38e462446978d7e388453e8c3a8a573be45fd44ef896a28d4532901d0a55126610880670bf6182c75286d30df22bfc014801f0b6213bc00a86970c56033406883db138108461c68079063607b41098853042202245958367111a1f547388ca284230844033837390ca0c6a1b3cb8d16b23224179837284230c6c1c68211042607b41b385fd10a6324444687d521ea36b44bd42f59d220bd21b3c211046317f44e942118636084c0f6838d151e126410888531946223464887d51e92314a108c231063608440338367169221244bb4367893201e4595838d04620c6c10883a110920d9a24cc2310bf20e3437443678426103c2fc8a8f12ee365412983be84630c6c10981ed04622d3403c823116560c6c1098a8f071a0e840338865081e0d9c84b90890e862fba118c0790636084c54781ed071a0e8403380890932219420782312116425c1568ae709a62d2a432c21116922db4424c5b11445126651a897f09311d1e564904887d70fac1f78c1a8e870fb41f78c088dd33a541188e748dc3194444687d51946455464846978dc211cc4b74373971a0dcc54946518ca22a0233bd0b31321196e0908631140a18aa156c65b14ea302a033c31b04220ab403343bba45226c2156c981062d019e3818066827b1d1c099406797da43e409e83170d52019c100c7010dd1019e03c831b04260c5c10889fb05d21abc09e86c904020ce40338c33055a0eea033c31705fa1aa435a83a117d22e5c1568a6d0112385459580668403084c100465198960dcc5be46438dd62192295c5990b6e21241f781ab166a0e145d144ff965607d4838438d94d20c5a19dd0971e5a10f4848413da1f204f2100c61102f31aa4576413d97da080409e831b062e094c10889fb05fa1aa435a821303da01e419d85fb0dd209341c68afb00c60f6c0bc8697015a13fa1c6c3a118662fa45cb8133018202941c6852b18d639b450e8531141114ae2958a34871b0e8448f838d0a5627fa19dc459067514ae35e87170f060e841a38dad0b3629947368a3889ff0e844818e6d12a110e635a86a905fa29bc4fd43bb8112240c4ad897d137a271435e837284030eec1008211144600a44f083170ca2142a1ddc31522861ad43548b3114de142a1acc4391e59093e25a906c827b0c6c108813d062e093c35486f90dd10d1e35e91c285ef46446ca8628827b0c6c108813d14460ab62d883170d5225dc1ed8afa849f0c5c35486b313f62bec1ed862a827b0c6c109821104021844364824f13f604f2127c4ef09fe1842119c999062906e63598b7113f501e61a3835904661ef412782cf078a01e40aa81b9049a1d0a119c35917da0d1c1a583470c860f14307893b0c0e0ab411981ed041617f45a68e951cea0bdc42988870e2e1df43c183bb1872) (q (ReplayFast.packedGroup 6 0x84c6af405180ce0d7c0e88089194a01e4033835f03a202240bc8b2b074201cc0fa866500a210cc185813704e2082c80c8bcf04ae091412d905b20723cc415e803502d201aa09bc089026d05e603c806706be01cc0e8817903e7082c6af4179811232940bc86bd0112328c64e8aa3179e39dc63b41d180a201e4033835f037208240f981d1026f32945958c91026e2a8a104c1b900f2019c1af88530412082c31a81f3173a2f3c5b291130fae414a104c06706be214c0dc807903e62cac71e41f380e6274a0dcc06704a2357a0d4c08915462e746528bcf16ca2b2434d41798112324209bc569179d01ce2fe805180ce0d7c028861080c73654441862480a3019c12d807300c6082c033805104ae017c4c9406380a201cc033835d04a209146af8319223a103c09b82fd0d661aa435a854700c617b469581330a4504de3598b6d08de05e2028c07900ce0d7c028820b1abe2a3c1d0807304e221a42e3830b04ae091402f8137011206a209bc13700cd06ae31a81f283532cac1088f27202a40d482a8e0103b60a541a441378c6a04c612b81f280a30144039409f977e0ae4549405190d2019c1ae835f00f2095c12882451abe0e845478051077e240c0ca8be9026d01466af8319151e177c1048051013e0e840988b2b042206e2098c2fb074204c429581a91eed04c61ac827702620abc4aa867315ad04f6050802c80e7019c122825104ae01e41af835d223a06ac2078d5f151e01cc1d0813d0373422c7938447211106ae6af831905d206ac1b88a8f00e6022442986e083571acc54780730742171c31981ab051e02844fd8439113a177c1df41ab8c6618ac547807310a60e840dc8891035506e681b9059202e0a540ed822300763e1c3488358835725540d589c91c3226220d5c53118a505e60bc804d033506a61d0835912c628d43b483ef06ca30a20cbcd9503520bda0c0c963146a0fbc5328b2b120628d47648e950a76180203dc04900f5052e0448aa30112328c5ce8bcf1e8a2d92039c7ad12c601cc131413d827a28d41f78962827b084409e89a30bc104f61a083ed03560fbc29d813d17460ccc508413d93de2ce44b682d1164501ce087890280cf01cc6a58bed00e6209409e80670cca01e404483a109fd019e18b806715fe007c35486b500e6052c18d820b02f30bf40cd81b9032a02a40608180827b2fb418b80730dae1ad409e814b973615d457f83db0a3904f60338a7f02f22bfa039cbed00e502b6068903e80e72bfc05680730c1617e430181970112052c09e83e50812214c0fecc911fd2327209ec0ad029618e4535807900e618340cb8089027a180c3058a8f0bf20e844b38c910452314c1f7849707b642141df81fd0ba2091c81a4229a11a41241f7823c8297019c05680730c1a065c044813d0c06182c54785f90452103c18b819505d205646488b9d02963ecc42042298112259c4298c910e863fa40feca3f1929065e00f80290c5e293209ec0790c0618343058a8f0bf22cac5328a35011218bc2d8862507aa259c29589631f9a44aa056c0ad00ce01cc44e81fd027a01e41d08197045210241fc83fd071a0aec11483e5055908a60cb80ad00ce01cc44e81fd027a01e404483a10452183c44e81f50e8d08f66258a9516f908a60338967032e02b4039889d03fa04f403c83a1047a18141c682290577323c637871717e21c9426986e90ce908a603980ad113a04f44b3831b03da21220cbc0ad00e6227409e807901122cac302822907ca065a114c07900e602b444e80891656183c25a8605146a04f44b3896307de065a0fec20b1329065e51a86bd1fd2299209ec42f00e604f2056c0ad085243e403980ad032e0f4c21781fd00f20e84039823d0c0a259c277838d063607b412986f107661f045f88c6f162e14a41ac41fd87ba230431286110df23612056c079015a022403983a103fa183c2fe84fe83fb02b4039813d047a18144c980ad00e604f411e860503fa259c192831503da094c11482ba864b1ad454c423d80f202241d08b2b0c2207d40eb839f08b2427a09ec13d04760c6a0fec23d0c1e0c920fbc1f7000a07f2192c073047a17ec30283d512ce1154056807907420c941b38703077d0d9e1d089f517c62fc44a9908d07e22f4a192c079096a1c0c11442bb90922fc211ec3d507c201cc056823d0c0e01e44b383251b4e0aec4cc432581122cac429849906cd08f603c808916560e8411e81f52126426c8468435132102b603980ad0c5904f600f80290b5d02b609e85fb07aa087c307870312ce08a42ee831b03da02b209ec3d5027908f654786d70bda091c114407380e6065c1b98aff07a60c9411e83bb8c72125a1b9caff00e6065c1e983dd12ce0dcc4bb860b14d601e4214808916560f4c00f84bf0742180c5478211210e411c217918f0cde02a415590891f0a4154241827514ed0dce039806706e6177c332437387ba007c0cb842f046618ac31a80a9033508f62178664843f084c090419787b62bfa039c079074201cc0cb8087047a18e410f423d80e608f419285fb0cc90c9657f82618b622dc211ec0790742065c043806700e61b2438586431cfe199411e8495033508f62d68afe832f01cc0cb86c9062e1abc11e421f8d0239fa0cbc06715fe11b4044846b0052199469581970bf601e41d08b2b0e16087c73f41978302) (ReplayFast.packedGroup 6 0x3d1a1e6c6f9093d071648d81c5138e2ee21e4c50f10090efe2cd90c70c3e20a21dcc6a106fd0ece32385b8875f1b047b543a1894612043ff439d806e01a456580df1fdd0c0e5f880af17ad0a6e8c18474843718c41ce41e1804e006c10d405980b2078414d85da820f1b141fe840b0b7e27b401688e7121e041a0b4ca0902d228b2083c303020d0e7e36a82008737328c564839b19390e762d2801487371684746439389c2217486983e51a6d0e1651b8385160d0e361fe840b13d90e160898c4086e7281424d436792122c6a1b2ca810226276a16ac401136904de17f82d70c7605841bd837f012e0e741b2813681e30bfc1bd837f07360d9407882d511d50d962d8816f08b61fe404e836e86bf16c440d435d98560fc46294359815e159a1a4c67718f62a445fe4205840a00b21a3c6bd068e3fa454b43478d7a058c7f48b08864b07c435e832486030c0423e434185fe328217bc6eb05ed041e2788106825304bc4ee85351f7a32e4596842d02510cfe37588d2867702740cd43338a8e105210cc21f1aba014410c431982c209341b7425f86321ac412f432d902623c2192c88d14420d1a031d11d00c50c8e1698ce4839b039c0e6431b85a644ca0b3c16702c10c6623789d884bf1bac237841b126a05cc2af825e80c7018c4dc836311fa353c1dc406391fa018a0ccc199072d0c5e44f819484c721c41b78261014227ac51780ad04c50c5613086eb1d560dec27185e2861f1b745aa86cf1f2e019c2fe8726843308647488ac314b90bf61698288851b11bc09288170d620a3217dc37b0eb6374c1cb42d19dea198c142420b87de082a00cc051223a00641688a371882451c58342d18916014416882e705f62b74416811318150bee4ef8a11105a13f47cb42f586f62b1443840c987060322168c05105a20bd410f42f78b56292a17ac2e7105a0f9428682e7015e1e540ad42d18d76444c173887707da1e142fe8acc843f0b9c1f2850d043e0b42173c6bb1401087e69c86cf043d0b460288f0916a90b2e2cc81f1068d064e2fe8192857719cc3da42af80522b7a13bc32304ed0a8e35f848e85430f2c215428d931e24bc479427785421a9a131c0ed0cb108f617a8f96844718d4438836f1af202740b383970eb61acc718845a83030c3c109801b003e35840c086b320950606092875b08e9059e40b837d1d5612ec16540f18c6a3a244e78661002902be1f883ed17c501e6383832c80eb01d407840198be6006202eca0509e900663038019047a27cc36e86030e16059c03c805d0d561abc13b822280f327cc11e82bb0032059c0c080790c06199428684e50db60ffc1518b43010e02bc56c82e680f301e406541818302059e00c83b91f2d01e617f8eaf081a09dc4fe4019a23a3e5c03c80190f2a27ca00cc23d0c060aec4f98f97051a2494131816717f20062146c6bb0e2e34e439282ae803318fc362812f08be2e04146809d00310af686884890c8a3b9a15dd11d00a234e43668a3b1616451c62442af8d9a1a345e342ad85fe0cfa11ec607223a08f2151c4e507fe2b4420683ff14c108f67cb8925047a27cc1a8825916090a3e31f8288847b44747cb86dd12fe27cc7cb823d124909de1168d6484c704bc46a423d86a21ef2114c12f02a106062d28121081a27cc1ff89ed0301088e1c989fc843f205441642199e1234e2085c10b16d5084e187804d06dd08460ed803b00a5082e29787ea84131bac47741f380962c820ebc63b0431019e0338f9683a311544bc41b98c8e3a320d5d183093906a62638a8c832f1af443141818dd639320bccb4f184d05a626984cd1425022e5408c09011628920afc3f10af1052e4cd898c826f0b8c3134131805a11cc28340799d6a2c0a028c88500a101ce1e4885a80cf34e436686cf14f5018e20289b880a30144301807900ce06e4031835f165628d402885f9026d018e031807903720e84028806700e618ec098407380e60144031870500f206e41d0806706be2e746488aa3026226ec31c8ac90296328c61587c90f1a32dc7568455173631a2098c15f12bd01ce0288063084e0222031c07900ce0d7c0dc806301122cac028835d026231fc0398a6b159104c603c806706be018c0448bce80e72e744e68b6503921f1485a406380e6019c1af8079037201441ae813100c6093c59586bb120614e40b48179070a2cec692860d151d05e64818b2b0a72387c58f41699c3e2c9a031c06706be018c03c81b900a20d742fc816917122d445dd8c6d18e62a342cc86bd22261bc43eb87c1054e0d1a0b4cbcf19221af40b4406380ce0d7c028835d02f2018c74a86df10ee1e8c4a5413180a2019c1af835d026205e688e860d08b104c6028860d026105a630489cc826301442fc862f032e019c12881310a3e0c6209bce9516a904c603c81b900ce0d7c54783a106ba060412d833a80e729ac02840638bf20146033835f00c60224652807900ce0d7c031807300a206a431f813080e701440eb813700c60224033835f00e607d40b4808918a61afc5f2416983e62a8a09bc07900c60224033835f179d01ce2f9805080c7019c1af816900f201cc1d080510c0e17cc10f85a50c62018c033825b048a095c1af813716562f3c0bc81ab154505e615c8ad7075e408c78790570fb6038c21e872505462eb20b4cca5026f27cc028407380a2))))) (q (q (q (ReplayFast.packedGroup 6 0xea203bcfeb01d63de40248001049e40b419a851720523e8c0c58039195240ac1ea89eb228101d601880011e0601d47db833501fe2e5a03acfeb049e000c87e87312369000e7f581a10002093c81680d50f120894437831d00063f546fa83ab00ed00c67f5902500623c0c07783bd205e00c478180ef20420eb414b81a301323de4127902d0b0e01d40a28fa280eb01f456a88df00ea2292018c1a301323de403e824f01aa0154018902f025a1cac14e87d0813340b407580ed1e0640847f583ad0346130c81740778b0e052442f812c8003093c81680d5000240bc04c8f0302aa3de407690211fd6161c0a48077204e074c05c8187025a409439883ad03463ff20e9cdfb1bfa12a425284a3206640a4815850f0a2a12444f1418782aa3de403b9027009a40bc04c8f031fd60524816858701da4084000824f01aa37ec6fe80b9025a275439a86710ce61d8c81984d7130a11fc2f885d68173026478180331f4501de81780991e0605547bc8feb029240b42c380ed204200041278077073a1cc439a87550ec6100405c8ab107560eb481289d1135d0596251902a82ab3fac04c8f03006240bc000824f205a161c09681490e5a1cc439c87550bce3f540aa9027078211fc241825482ab0264781902f0062093c096872d0e7240b424383c0813303ac7bc8feb013203ce0c58fa2813303ac7bc902d01e6409c2438099205240bc7f585870002093c06a803d0e7a1d043aa876309ae02e4471813f01f7145c7db40f3813240a400080c51bf637f41e9844d079102660758f7900fa3fac0779021205e000481680d51bf609a48138049083e11fc241902b07aa1554556900102aa15147ea8187033e02640b280f301f6082428c8fb68133129402d85870ed6469404c87630ae61ddc3b382b703a5107e8168feb205e1d3440484178e7203ac7bc8feb078322a47d142699fd603ac7bc902d090e1d344058c451f210956802902a80ef03ac7819029049e035401b80690e5640b4003d19b0eb900068169031000216048174001a062000481480071ef23fac03e805b205a129c12780d5018a069412a80612372496c40380771252135c781847f0906121c077902b204e40840248451082d095621081a5205a129c12780d5018a01dc405883309ae11fc24184872056409c12a918680ef00c41278c930781001e000902920623fac0d280ed2042016c81684a701aa001c649888f203d001e7f581a501da408402d902d094e035480f888f000e311403b40079fd603ac781824f000e0f0203bc24f205a129c20f4001800201dc7bc80ed04d101de818800100ee108678180ef04d309a4810407780ee40ac05b902d094e093c06a84210e561cd44188763084910867f58031049e0f0203bd02d094e093c03b880b192609a481080ed01de3de47f58f0300620f06096902e84d30a4c80f4077849e40b406a84d7090612047bc902701da408414c8268800340b481884a700ee3de407580ed204210047818feb205a093c06a83c100aa202c4038c9300c200040344401849e40b406a84dd10b219c4200903280ef01dc7f54269823a40ca03bd031034a01f481684a7049e035403b87d104d2201c2a284d708fe120c2104077849e015478180770b1e23b2127d02d018a37ec6fe8433205e111c220843b1e06409c81480ef01d60f4c08e90211ef23fac81986730b0e0a642149031049e069440284270a26015c7db4429a05a40bc2238f03087640a47f5858701d63de406a85171f6e04fc20dc1a108363e8a127d02d205e110481384471e06012421d902907a627b44f58feb0b0e03bc2c783a9077a093c8124427a05a129c03e80d50e3a09a423f84830a8a1086292902a8837062c44583448753030406189eb13da0ea220bc3d508ee104c80f86130b86373c8084409888a10fc8138405823a40a2200c5df04650ff67f58f030783050c7d142fb9342071c4a2427782e609da12fc25f019507fe0ff832c838b07143a241b98b4206e2085c13902150b865208b1085bf111c77142cf8c921a8a08bc025022d09de4a78cfc84cf11543f0424185f238c2115c6c1110e0c9c4d5420f841e2652098c177026107a635f86f0839b1b04746869314a106ee4a482190f7505562ab8fc4816308ac0f4828480cb09640aa806506c6200a032c0b100ca0d8c12c8eee816301941b180b104b2055478e40b180ca07341b182df059e0b8413380b104b23c942e882411e0502c617082cf05be0d8c0e681bb04ce019409a818307563fc43f887f30eaa45e405882770b0e1a1213bcf21210608fc125902d2346404a133c9e909820f0437c8a8482ab0d8c25e815504cd06ee03281cd06c62e1a032c36300ca055a0aac1bb02a907361b184b904ce06ec0e6806502a9073612c81cc84db2d840318b56839b0eac0c183630972099c0ce81bd036e06ec1208135039a0bec767826d1db63b8476f916f04ee1dea136c7d922de3bc41368eec85f73c1c7958ed504da3b920e6c3630972099c0dd83ab037a06dc12081351e42060c1268efd1df63b3476e81cd1dd50b461b28a52843b087431e8a4710fa282a08bc5a51cfa1b141468e89024a297c51789eb022e0dfc17d89cf05a2430c17b42138c7e169401281210842047c10943f986aa195a1f5d1110d9a2fda1f1c217040e00b21f0c05b010612ac8dc43d7852a) (ReplayFast.packedGroup 6 0xf401c902900b6011400089e92066001c81580832042118c1624039800227a481981bd000e40ac25e803901a60a44154901f20422164339880f05421d84813865307a611344fb403da05e10cc21d919702a240a201cc00712724402005c7190ea21eaa003c0391ef200f402280070016409c248844d018d002e03b80391ef200f4022804b2062002c7ea902f1f46000c00080a7092240b481384410b0213f429e8fa301ee000c4109135011e2252003c0391ef200f4022902f1f4600048148075014e11fc248902d000e409a03ac04b206240bc8148fa300163f5407b80391ef2000c0c180ff02ca409a01ec04b2062115401e902c80973e8c0058fd501ee00e47bc902f00ea1244816902700963c0c071808f028d012e03a80391ef21244813902d08fe40bc7d1804b000e40a2025c07500723de402580a31f4640bc248902709fa40b4220850d00163f54055844f140d02ae7d1808f830a3faa025c0391ef201d4248850d204e00047d1800b1faa03dc23f902d009601dc052404b9f4640bc27e80410882000c022804b1e064044565872d0e9e44d479783f7023640a40f889570a2e054a03acfa300ea409c25c800b1faa00e47bc902f011e007c02284751e061514222817f1fd5023e03a902700723de400080a700ef060c7f58fa3205e002c7ea80f7033e12cc8164075807205947bc4007800e3cba005c0391ef240bc000902d001640c425c8557036e034c8c48291204e110403a8183098a05f400d8103014e02941bd847f04e227a41549033204212a415d4075a05a40bc01c8f79001640c425c85572312409c7d184fd008201d47db8feb0b0e25ca03ac00b2062155c25c800101fa1d6403a8b9705fe2adc1a1407580723de400590311fd6155c3ac80fd097246248138001205a40bc022807508fe124c03b8669145e27a4526407788823e8c27e8041078e0f6c1f990290fce202c3a6407580723de4817902d001640c47f585870aae12e48c4902708823e8c27e80031f8a46041e380b32051002e81680391ef240bc22a8fa30006160401e80dd1fd6069405580e7039e1dec3bb877f238e1f4c3b1813b1f6e06cc07e800b204e12440a287fb011e12dc03a8076811f000406980b708ed002e0738581000606940e7877f0ec61dec3e987530eee11547d18001088213543fd8009001601dc047806081bb00e47bc8455205a00f4022902f0b02129c7d180030002060c495847f0922409c02084fd0882037426b880b188a471c3f387d31f3a04ec1f983f70a8640a47db83c7043e12dc5e6851b13da272a06ed02d01ce3faa01ecf0301c600f205bc613052201144f3802d04e20764468901f04d60d3409f40ab8b063e8c00183c707aa0f6c813902909fa10dc05940399f4600e47f5408d9f4600e60c5803880d30964810403da05e40ac7d18f0300660154001902d088e1604253806913aa1cac398875700ee00f46fb902680ef20c48cd84a70b0240ac00184b7097640a48198afd0b9a229c2a0864f222215ac1e88839207900f6817902d0b023c0c22384a700063e8c01980690e6a1d8c26b847f230e1514781902f205a111c7d18003006601a439588310b02129c2b54039807240840468f03000600f403b87ee8073093401c408d84a600e604690111f4640b406e80390006000412c902104f2090c8178feb0e7e161c3bc80ab0f6602dc0d29025058640c44f481a0811b06b47818003011906b60428abe818f0f540638524828b10ec0a29028834319cc8194187888240ba0a8c51702a1059688e8165009a12441ea835a82cb44746be4155887640ba0a4d1c7068905162198d9507aa00f488e8049120105061a28fb6827f000c15582b120424094099c0e50c2903fe7ce8e63112903ce23f8483082201347bc40ef9596439c1d040d58d52080205cc037025901ce0018433089a3c0c0718072813311fc248816509ad00f601e902c811f0a44069407388fe124481584a312e9000e0018fea807b3c0c223902e800f001c3f140039f460514817400180023de407583fd00023de40758f0301da408400190311fd640b412780d5203e00c602a81a5094e223c64991b480033e8c816800320623fac2c284a7049e035401c818b007a409c00089a7011d0006000902d018a11fc24191872055000600180010d6a15142ae8031030640b40019031094e000445790250362407c0398f7901d603b478190211fd61d7c2c283ad0eaa0ff45584073806203cc7f540319fd640b40019031094e000406a80c10b0a0694039902500623edc2b687650efe073c09f902e807b121c4d3803c80e7000c818902d00e61c3c1d6902101de3c0c7b9902e80e7000c81881a5205a1614253807280eb016c81440738eee20c42b6403181fe069419a81330ada04d43b2877f039d000e000902d0062409c03980751e062b2c39587310e6a466c8d987550ec61d748148517205e3edc001886f204a3f540d681031fd6161c2b783a103061314815407580e640b406a80eb00ea3de47f590290a2e40bc7db8587083501de13a901e80e701cc7f580752052145c817813f1f6d01d6018902701d63de481684870eba105c3f640738062409c8168f0300ea01cc81440758a2e0502018d02d006212a42528405206500c6817803100ee3c0c03a81491fd501de00086a90d6a012403b852307a6)) (q (ReplayFast.packedGroup 6 0x16cc1a040b586a60c02059c3510ae1013e107804e8157152c1bf409981322fc2054c03511620f5a04cc6050d8230042f9888907d5025639287870f06452c1f685970579023e55b8db8811b1b043a4407785a60e541a783bc80230044109407587da0b9a034c7bb043e252202ecaa516a1012e5298a8105a2293a022c113149d007e2d385c4801f0144025800f05fe0dfc00f85570e45007e03483ba801f0114007870504be01a431c805d00ee2114022870500ba003c03a805104be1c14391801f0cd21bfc5a28707011231fc046838306f902360448a4522322f3a03bc09515a50176028806900b901d60348d6080bb18e402e849680d34474025863900d201d4022800f0c061bfc02883e50dee1bb42fc860d082a0f6403b8c9f011101de1a38c9080eb013424d406980a2011430186ff168a0f9423587230cd20dfc17f80890bf207f202ec72308de11ac33489eb06fd0116025804480af0e5c1bd404b8c7211bc29081230c5204c40ba896905c501162fc8045001e18e424d804b108a459c34f89d8809703b462340458c721bb473f87230aae0ee4325400f8c721bb400786fd008a0b5c350863905160dec04d89e90d0d003e02b855f00ba05dc03482dd06e2003c2f783e2801f014402b804b0136157c022806901a60fa416e8371014601740bb87f90e0a1c1c37b86ed0af618e4340860d0476094c128849705660fec6fa8e2714aa06ec0074073979e31fc0e38a4480d3015c5f9405d91fe158202bc0450c721bb42ab83b90dfa0b5c02b846b0ff23f9a02bc0450aae072a022c0451eea156c279804b01420812025c6390935011614680510e4501063308ef4807b465c0cd40398ab2430a008c5a5024a081c10b842308e600b2004c159182d001e0708dcf006a20fa001c09d051500067f58003000200240d2902d011a039c2c28f790072409c01e847f2462060c0e7877b008a00240d2902d0b0a000c073808d1ef200e48138001007a11fc9188183039e1dec8e3804d015200442b2800720563e8c1e980f30826340c0ca81410eb203f44f589fd07c6359201ec08d1ef200e48138011001240b42c28565000200f402a805b1e0640a48cb83d30b1e23dc12c811d204240cc33989131176182c2fc860301a2033c48b81290432243201ec009205a16140738007205612b40d280831f46000c01e91b924b622f44948183030a3f540228039204e40b407380072056002425681a501063e8c00183d30082473c7db4041800202347bc8039204e0134052827101fa2f34016836d03b2492c80f403d8072409c01e8fb70082011408e9033053e407a022d02d20520554003902b079e3114453902c808302347bc8039204e0134004902d0b0a039c0d28565000e40ac7d1800300021dec40581cf03aa43a40c18185056e02947ea9021050603f4801805d2362156a01ec009205a161407381a5000637e401e8041238e1dec0ea829d21ad01061a28fa2807b3e8c004902d0b0a039c003902b095a00f426d8149101500f67d180f5001240b42c280e7034a000c15b81d50ef6471c0df4039811a3de4004902d0b0a001c81584ad034a000c24080ef1e06061c1f280e709ae20343aa81cf03060b02008c009205a16140738007205612b47d184330022409c02083cb0902135c40587e71e3e40ba008c039205210cc0468f79001240b42c281a51f460004226902f1e0600440399268807310cc0468f79001240b42c280e7034a001c815800300020f3c01c9027205e229c3f88c450eaa202c02588e28073001c81583cf001240b42c280e7095a120426b880b188a229a008c033025a32642b74009800e40ac00484a3205900268179031001240cc00884091e0640b4046803d1ef1004601c9025034640bc003902b01063e8c0228f030066037c14e8010808b00e4812807500ae011414b806880af40c402d902900ae03ea022d031001240cc2608039204a068c003902b01063e8c000915b0f6602347bc804500ee060c0c280a51faa09c40db80d305560cdc81040778346001c81580830fa21ddc001813300d10026004808d1ef1004602a8010801340bc818800900ee3c0c01e902c80ef111c81640098072409415281a3205e001c81580831f46002478180550066037c008d1ab02590026004902700724094152902f20620044814805b205a068c003902b0106000c00080e70b0e402445e87630097060c04c92308023113428b899c801300e481282a5034640bc003902b01063e8c00184fd00963c0c00880570012016c7db9029011e3de403b80ab090240b2055c00720560f2c7d1804100060fcc3f187e90f9e0c7c22e81190a8a060c0c290031fa9023e242873a8023001c8158083205e00e481281a3054a012c7818fa3002210dc81480771ef20364242814f24b501de2199031232e145c8574011800e40ac041902f007240940d182a500963c0c008807581ca01a2008c0072056020c0d182a500963c0c1e58fa309fa010400191b924b61d4c3f3892907e611fc2428f791256279c0c18271112a004405a901e8097015422280df235602e201cd02f2062001c8158fa300060004816808d01ce161c7bc89e9206600e4781803301de111c09689d5204e1cac39a8673009a33fc3b19021013202a40f98271203e40440ee80b4807309640468f79206240b4073902f0b0e) (q (ReplayFast.packedGroup 6 0x2bc04c417d9bde37544c28dea82eb0914669416d83e22ae20b2c295044e3c120aac66503ea39ca0a9c25700fd048e6458647191d02fe6408b5f190502be733843d1cb902660b68bf700a22b3404c8051159a1b0405f8bfb024602bc0a987170c160ecc5ff40bf824605945f88155174205d405f82ff02fa0bc417a417d82ca23245f840bf80a22b340b28bf102462dcc176894d07ca05f46ae80bf060505f60288acd141e3af42868be282eb2ccc0288acd05d61b440b28bf1129a42e455283e509f6137c2858be2824705945f88123059629c2091c0511599038e0888122815f01445668175015e3ce453840af8c822f5c37c8153223a3a944cb8be3015e038a0bac16517e105b62fd815282cb18140a9415584fa054a06ac0d51601054e6008a89025230020a7c19b032a02140b7828103da008c10e4131826216ac3ad414d860a0dfa0a4c30f0479051e4448046828b20f40d54141a23a268a032c06519c904fe7488b3e8277011c545412394a21a542e040d383460a5c06987550245007e1ff801e82534354023d11d22221b34347868b0dca011c624813f0a5e2fdc09d8607190d011e09486e50bfa011c492413f80a21e1209dc9a50ed904a647e86e522221b3436e897f0bfa2b8a015c1290a99002e015800a826700ac3a8406180560182096c02b1f6104a60158710824700ac2b9411b80561f4208cc02b237d0436015915c80ff01fc73540ff986605344e640d5957a140a067c1f11d8502fe07f850a81031efc3c18dad01010256443877d129a191c89f90dd1d3e13ec3fe4083835e09ea040c5fd1939013e027808117ce17f475a8c5e81030204027cc69009e181462c40819f2e013c62c80810c0a31a2040c52f0101013e0278081a23a30b2027c083010231a40278c0d07e203643068be68103182c041404f89ee1b7402780510101013e04184f700a22bd45618a870c1a0b5c027408380a2020c63484f715ea02045618a8705ce0fc46ae8c0c8107183c041805115e9020e6338be707de43d40f681f1150e020c4ca8c0d158e319431a80951b1d020e0228a28810330b45148af5022620b4634407f802634c203ec6f7078621ca015c02b00fa21dc88886cd12621b9488e89050a5e17f447a40118022112a03ec7210057014403e807f223a00aa03fc12d00fa014453388c680fb01f404188c480fb048c03e808100fe02fc67787a70ee6330448e40bf80a2250c0a2894300fe02fc09186c1083102fe305891480ff250c067807f01aa02fc47288a2817f250c067807f01aa02fc08c40d59cbe181446c8927017f01f4040840280ff033c091894300fa02040e1810d017e09fc0a0402b805604b403f807d116e231c67588e08107046c4a1802b025a01fc041807d0252242c45c88e9123a44744828cb109c220bc3568775038633ac45988cf06c203546d14129805622e4096811b00fe020c03e890b11d2071c35684e1223a241208dc0cf0236048c09688e9025204cc48e412999821dbc4268ed71ada241208dc1230d82046c4a1812d010601f404088dd11d2236409486ff0e0224f448e8cc1038e1dc43b987870fba33141d888fb07060a341fc8937037224c2094c12d11d2048c185807f026624740e38129031a2412099c30b128600ac09f813a824700ac45c411b8056048c028811b1169048e6b6807f00fa241409187cb0ee633ac06741239222033e02888ce8057250c096814700a223a4015860b00fa020446288cf127a1b0447c40bf80fa020405f402b833600ac8db80cf0dfe18ec30e8d8900fe020c48581331209033e015891d127a028c06784cf11f5033e03f80811fb100ae09186f90dfe00ac067891d02e2054c0b980a311f6053c0a488da82a702740a8c45b0c550526051807f010224f447d8cd110021e1c19387170d120dda077c45b0249033e09186ff123a028c03f808300fa23ec88e893d12162414662882b196100ae05187f70056054470a87f70ab23f92015c0ef0fee02740ff81230fee028c01586f30fee1d6429286c30da63ba4293829b019e2282015c0a3005602740b786d9005903be09186ff0df2052407780f3812e0274051827702d605bc43880410056116c1b340ef8246052407786e708e61d641ed83df08c903be09181490fee1bfc37c809d01463f9c079832d005a14943ac80ef218a3c02079c097014603cc468816d08e2198486f41518db211ea0a7c937010601f466288010efa0c9c03f80810c423e0446e4149814602740a4847b14b205cc03f808111ba337446741498fee1b62091c6c30292048c37e4149a36e45a404180811aae38ac1c888611c69051e38080830102051c8db8e2b10c2164a0a3c0510275051630588ca8283182c3028920817f33bc3d080be827f243c8db413b8f3e402a099cd71196104c631a8198825b09f44a141298f3e362a091c0510f3d046e03f808119b9046630288ac8207447418740ff89d6139c274802b067600b2033c5fd223a019a07dcac305ce0f9428680510dba34e47cb86cd03263b6207bcd3d1a5a19cc6a3405d80ba2c0207aca19174e071c608402b805603ce31a85b301df189c40f862a81db34c469986fc814b02941b880a681cf0bec4c140e38222293a070c29303ba382206fc05106d503760f681d681b314bc32a40d3834604ca063c357045102e62d5835e816f) (ReplayFast.packedGroup 6 0x1a41a98363214a001c01a803102a600cc04880bb026a381439987b300263834080829501520afc3688d3902d900d6010809902a602bc01985fd000e01a404880bb026a3814396874b0e56001402a80130572018401a8e0d01522a94700403580260014010809900d2429401b83530122054c05d81351c0a1b0c00380550e56019c15b86c9006a017426481c1023500d636180210132054c05780330bfa01a4852803706a6004c0028091017604d4702872d0e96001c02a872b00c200d40358067193a368403680a880d70ae40fb81f903be2942030c2b71b3a37941d6867300c205f2019c251006d00c636286c30d9200c45df8ab9164a020480640318d8e1b141878bc0800f00dc1288021013201a48528091006e0d8c1a98005002602bc36286c30bfa01ac0188c9d000e36846ce80a90066027c036c02100d21ae40028013111a1f7c36886730122054c05d81351c0a1cac8cd8599129a1d742e9403382a61bec1444007a14a001c018c6c70d8a0522003d0a5000e1b0c039400782a602ec09a8e050e561bdc0c18595176619cc0038e171bfe37cc4c280311c25001e0a986fb05121b0c64e867319fe015414a80610066001c0be403380da388a003c0a90d8e00cc36186b90df6001c13980e1034e2a040d4826f05e60e4c04a406d9c6e2614719406b8042054c0578091017601a409a8e050e56468467f800500261ae47068de51c5a403c74f4069806e001404880210132004c05786c50d861b1c36480d7006609442fe806b1c1a36ec6f281430152273418e80df00d205241d581830afe211a035c153017600cc035872b00aa1b1437b86c30d8e1b2433980ed1b4236746e2829501520c7403e8069062e26140368593027205244e640ed8d8a1b0c0a189cd027621dc42189bf0d8e1b0c4e686c912d6054c561815b135a270c4ae85d900be267a06bc03704a200dc00280910042026400980af0bfa349c69e81530176015414a80f71a3e348c2f480a90e560c74030807d130a3512036cd4d1ade01844c28d6a808f17f404c4037808e1ccc3d9872b015e004c0108091000a054c12e80990bfa399c3398e7300020a5405d80550d8a1a6435086c9006e36a415f806104e239bc0f089851cae0cf45cb8f6f1ab5011e010809102a602ec37b86fb00d600cc0764037856e0ae439987b30e56399c6d4867300c20cdc7398e6f130a395a002c153012202ec0108099002602bc36286c30d922c4c002825d03da17f4000829500da054c46b8da901f21b243618b130d8e2f2c5d88987178a14cc08886cd2085001636186c91626054c04880bb0042004c05786c50dee035c14a803707560d3c1e182c704da0e0c3d782eb192644dc2f4806b000a00cc0c4900d0da21ee43e1832b23aa347a01bc013015e008404880d70d861b2458986c7006e21cc18e80a9025a03e45e58bb1130e011c0888d12825b09446ce40f98d922c4c36380f90bee314207cc6c30dee27340e4859518f500de0a980910176004c057802101ae0a5409a8e050e661ecc1618353006e1b0c3648b130d8a2d845618b56806f054c04880bb002602bc01080d7052a04d470287330f660b0c13886c30d921b1401b86c91626054c04880bb002602bc01080d7052a04d470287330f660b0c36280f903e2323a07cc6c91af62c4a06bc153017638346d080f901ae01ac39587330e6a46cc3d987630e321fec6ff8e13028e0d4c6828e17053212a442c8dcd038204b20a3c873063a0cbc3c48d5281f3368404c81530dee0eac1e180d700d61ccc39a87b30ec637343fd8e171c2617f44c240d78066349a01bcc8d14661b0c3648b130d8a323406b80371e0a059439580cf2342167c0c44037806600dc33e40d78d8a1b0c64686c9162616646d680cf10962d843db835301f20c4a036c1351c0a1cac39991a10f660b0c138806d191a32740bc859903b2033c5ef406d9af6088409d912900d9024600981530dee1b0c36386fb199607bc661828904e6035c0488ce681af054c05781ef04ba0d4c01080990026332c66182730df60a2437b86c30d8e339c2ca8067035102462ca89588043004c05786c50d861ae4219809119c6331c0a38cd902aa330c30881db0b8e062454e879319661fd442880d719b6337c252802082ab02440f741478122338c2208ce6812302440a3853f1d65051e0488433028e094473341478d8a1b0c30885c7028e3a740578e0d00261ae46f2818f153a1e4c68a87f501ae1c5475441478d8a1b1c20780af1c1a004c35c86fb07a6214446686e31a2a37942e38a9c812310cc00980af0d8a1b1c221843d0122380c703840f10a2204408e847f1a02372470b82990ce620d2048c43d088602441288e5b0d8e204472e40918026111c21986c50d8618446f485c7087a111c2218433031e1e2c39c8e8f0d8a1b1c207847f01223a844288d168027054c69680131c9d0406057815319c638347258de5017604040c740af815e091473340af848a08ec0a98175015e1b1436186110866051c71d8dd11c3a05fc0038e730c2619920a3c6b9028e08bc34e86fb002a05520b6c6c50d861b240b68bbe82f31b0c3628c8d0d8e1bec3648fcf120e396c24f817882ab1b0c0aa40af82ea1794057417f806a1b0c364867316260a6436286c71fa63c140f88735191a30f43b18a151eda2162057c5fd048a)))) (q (q (ReplayFast.packedGroup 6 0x8c0548241042a12ba054c0310dfe003c05491750e461fdc5c940f7869e03da0decebf01ad03de07b8a508377032408980e083733e0c8288279202502ee05d818c836f13841df4099889202620d9c41d013106be21d8098835b10f404c41ab887e02620d4c4430131069e2228098834314c404c419f89a602620ccc4370131065e2238098832714a404c41918a8a15f2027c55d009d06362b0804e831711cc02741898aea013a0bbc177009d05ce0b9804e830f13b402740578186015a0c2ce810af902c611680b083030ccc207417f8be60062004cf7100124462087c10f069605320bec3e51b0602620bcc051019105d600788c281ef0bb417580f6801f44740074171917e060207ac02701421244518400f8c76003c16d407989960262007c00f00f2180c2ce8147003216640f68143032d01e6048806703da0144007838301b2180c00c807902e205640b9804f01f603d4085417186fe0ba40afca1b019103d6270815e81bf0c1c718407980322d1403c8b8501bd003e0288467001d03b65a2838305fe0dfc37890d702b21dd407681350321003e306800f0c060062007c099001e013c048806702e203642ce8147070616642da8b45111a1db441383ef01ea30da0b8cb4501220e0c0338ac701bf037c61b40f59cf2006479f80df9762446406f407981ea445c092406f947e0362033c8fd0e0e18ec03c806f00cd01e630683c502e201e422c87070c7604ec6a1806682e31c1c191407980f205b630180d90a0200620b2c171009d05563018f390031054e2f981468033006464840af803202ba045c019011503fe00c80fe829b00644e640f5803203d2025c0190095052600c82e0828f006464e414580320e6a0a1c01906b9050600c8364827f00641a4413b80321eea09cc01903e904de00c8b2a826b006450f412d803224fa094c01915b5049600c8ba682470064613411f80322ba208dc0191501046600c8bce821b0064652410b803230aa081c0191739040600c8c7e81f7006462940f98032298a07bc019163903c600c8b7c81db006450140e9803227e2070c0191489037e00c8a2481b3006465140ab911a213405540178032005c6878c9081af00645b240d380322a8a064c019162902fe09180be8177139c0274019825208c400c409f826e03c203ac0e501a5015e068805680cb1bac032875b024a2dbc03a812480d31bac034809e816b09843fc40b3856e0e1a043c0b5011101be03786f505f901be379832304a6079c1d580b30c32021c169845500de016c37686eb04e21c4c14b91a9226611e443c871f094212ec32681190ce61cda059c6ed0de61bd437582710756066c1db8237062e0b3c04b80a30e2608d490c920d235227a439780b30ce22c3c08c84ad0e3502ce11a86eb075619ac250810c808f0fbc02340af817602cc0578a0d18a502ee0288b14815f0c6c52240ab92ca07b44ca4005800a0512054c0050629027e00282f6812b001419f4079800a01e2048c0050cf1023e0028896811300144734081800a15da03fc0050cfd01f600284e280eb00144964073800a0b62036c00513c901ae00290d880d300146eb4067800a1bf2032c0050d6d018e31a8db9011e27a45b3401185fe004200cc0190d7617cc444813a8033014400c405d86b2026200cc06500ba018c04c8067043e02240348d5d032a056403586cf222221dc3e385cf06ea00644f8820b009e09dc5bc4019800a1b3c08180890dd6225c5758b7f003228f2035cb4707de0362034c06b168e08642978af900d23dda035c21f043201d4367911111021f3443b85cf0f8e210c03583ef041616f402791d100da29241538ab280db154453c406b959e15445394069954e154452b4067a23a0264031805d176214bc033821913662ea2033c6cf164d01962458063a23a02644a5852f1881017602e80630132050403185bb00c9017602e8063223a0f14032809900ce14bc09f406780c60e140318ec116b5017688e805d029101961e28063160d018629b8098803307b443880c90031017638480650b25015635e888d19c2065a01bc4cd0131001e1f78006806b20ec04c403387de0262018c00507cd009e2d98027060a053408f8d188033022431a837d04c60dbc079801880433f2c2d385a9081a02aa002c00504b601fa009c44101310016009860d0009004e018801301320e8c010403180260264010800502a61bdc37d8687023a14fa010c013013200140a986f70df61a1c671843b0882336c08e8cd88027339c00981530d8a1b1c01880331c9e3a3c207885107a6145c23f8d17119a35a46a080211bd100ce04c84431d6500c67508099087a3aca010c2790215004e010801319cd00860098eb3000a001c0a980050dee1bec34380130d321a7c22180211d1d004e0a98031002602ec0748cce8063001467186f702a61bec34386990d3e183404c853f0043047428e40138dee16340098ce9004220343aa86c70b0230dc3648b01197e32d40d2811309b100862c084a7000a19c436286c709ba136c2198447088211fc8324013800a111c003c60d01310016010809102a602ec03481351c0a1ccc3d9803706c60d4c0028099002602bc85280070bfa00d401880330ce61b0c36386c50d92015415f8295052e385c6ff814900ba26146df40558d8a05b407d8bc0806702bc0108099006e) (q (ReplayFast.packedGroup 6 0x21c200ac02b002a05841b78249005600540b0836f049603fc015801506de008417f837f000603f41068026802b00ac0108db90c6a000c042801b224a0054050809302e22b0415a80ec802b000c015802100360bfc1bf83e90c6a009c08280fd00d2005435280ff047e08e4438402785fe0dfc1f48ae10c6a116c0778015007201a200dc02b00420bfc1bf83e90c6a000c013801b005205dc02180a7018a00c2021c02b0c6a008401382ff06fe04146dc832f01362adc03184690c5212fc6ac40278006010c01382610279010e00182ff1b720cc431a806508b6024c12b8ac08043000c015804300a20324070802101f5011e1bd830706fa01ac40b40438c6a010c35983070c56013c1be8319008e01ae060809302f6062c4f5404f80861acc31a862b135e0c64023c0f502e1010e31a828506f6273c0618ded05622b040b080f50c5100ae88e810d0022036400c86bd0056051c38b894d076619040a1402b80a2004400c86bd00062234413884d019203ec02b80471e2500460bc911d00060384301801101b2013c07d86c12226221c3be810d111a2134433884f063a044c75e8f7b008a078c17786930d1e07b402183e5104604640968147027244fc2ea8623079600aa027c30b006b00d407d40118616180c08b8011006a447407d4035800603240708021822600d2006c00d003e032c002804f010218dc31e911d00d6014409480211625013e0c3818902e6013a035c00d003e032c36080d90102001431e86f9223a03ec0858591110e15940c4910f16190096360888d109a0c440f6860702fa0482006c00d02f20c2c88e8025028205540a4402581a600340bc810d0c060092006c07f01a601ac17f81790d820c2c047809702f20ebc069806b05fe05e4377911d03da07c405b80190b4a048404483e5020e0134527808b0019025e03f80d300d60bfc338817906161b0406c888d109a023c57b801903821b041d7911310ce33e40e6408fa23a04ec09a812f06a62da470c407f9b7a01aa039c1f102fd01ae0bc86c1111a21340de8179223a0c2c02bc1bb01f501062b18018806b2a9406b402d82720512012c3250031008e44d80188043036422b811f09c22d1444387171a921df43c38159227e051c2f9807f0031007e0408631000b1bbc00f802500d6001401186ef004a01ac016813f010200840e1801f01f61afc0ca81591ace115446086451d3e0432016c60701010096011801f01f61afc04080250232043438b82b9071e014406488750706181c0a780350215008601180210386007c07d84e10d7e020406c80d700a2032417590dd02a5008e30180808043007c07d86bf05fe00841c08383004a3e2408c8e19021900860ac801f01f6070c04086ef004217243018dbd0e1602f42b2858e804305640e1801f01f61afc040802103a2359a010c159000601cc37780cb00d603640e1801f01f6138435f80251a9204940118122803f065437780030102015c0f6801f004217142068407038605bc02080cb00d600b44f580b103d50086359802080af014404080030dde023c03580cb032a05bc272805712820c141bc8203165d015e377806b0196015c30185a30435023e0408603004a032408c810d0d82296c37880d705fe0ae43e6854e811b2bbc0a6408180a2032400c8f39004901fe1f88cbd09190106526862b0976226200bc6f9000618cc00b403191322462012c00301a5008e17f86bf1b8e3862002c19502de05640bc80030196070c07d808d09c21e942a984550a8e0542001c02311fa06540b5816f0082001406c809f0c6a37b441b8002800b065401188fd008205cc0b58159004a00640028ded226601fa002c19500820de40b786ef0db600c432080a3132a00143fc4031a23a009400c819502e605640184041a23a0dec0ca8173037e009400c905d004a0be4064819505d205cc0ac80190d7a213402080d9061a35240f6899502150106426802305f20324174819511fa1bbc04790630c6a03cc1b74023804a006435e80231aba042c020800f05ca02041be815901b244740df8d48810301040b98080808335740858101004a006435e810d0082025c0c3911d031a050c13340979aba0434080809701b2042c22b80250032042c35e87e1223a050a04bc041004618d41bf837d05d20be41c1813102be032408c81ed22c221d2020c02302d602a42d580410eb6025c1648160815305cc0ac8d5d004a006406c807fa23a00c608580fb028606da011c07f02e6008c5c9810a804701fc0b98147004a006423f8081021a02a401180d9027200c40f284550176050a040c00f06f901fe05780d9004605d4007837b1d560df4174865d0cbe05ac06e815e8047009400c8023021618d40a3859902021bbc08680a900fe219c42185b71b5a050c0f68cd704461c2a03fc0df0c6a19d433d8645056a000e00189d6804718d437780a30102008c899870b00fe059a057c1470202009400c81c90216190404080230e16043402883b30192206488e80fb015e2aa40a641c9804a006422b8031001e447408081470b3203ec2708051019214446cf814d0bfe0ab406b40318c2600640a38599021a02a409c861a804b17cc0e1860300a2032401280d9041e051c09c80310215070e0b98194838317cc09c41bf89c203ea054c10d099e0402018c72912c1008e01886ff001e) (ReplayFast.packedGroup 6 0x3c012800300310016019894c800700140038003001e0094004911d002201440cf801f191e2d8c6288b130b320bac0c98033019e2bc45508d5d1485002663a819f1935000e0088007001e003437c911d055e000c00983e5003a103c010802b005a0314004804d10da00c40cb907a8013001c0078011000a003437c82af0006004c88e801d081e008401584a1018a00b423f83e5004e01440cd849b00123654502819f006241ec01782de8043012401183728027000c88e800f000a003401380510026008c01e83cd029600a406a80210f3a005a009c0350026065c78d4035a0ee06a47914031a0e601ec78e402d835e06b4791402b80563c8c0d481ad20ee21ec83d402b8026065c0d78f1b10f63c72014c16900f2067c50b4003818e000a013c39f0005008e6428002801b458c001400b86d2000a000c0030c1e000c2fd802702ae000c0008d95223a009c6c2860b0df201c4302800d10da008c83a90830016189422d812b0171008e25f866c801b000c6ca802701a210c443d86051d4a0f7483a86f90c561994841800b817e00cc19c4001800641fc83c81ab03323c8483a825920a200a4302824704a61a44000901320fa002c00683d7005a41ac1589083208a2abc2e887e4801b000c83c907f03563c84302824704a6404c0cc90750d2241f400580d1019a03ac12c80491cd2014418e8509223a1b4c03684150d6a0c2428e8191030a05cc052400b801a00c418e84ab20fe06ac790819904b24144000829500463fe4072800b1f7e26dc6e583a7036a3f82005c00d01ca12ac0ed829500b6008c3338fa720d600fc099802b0346002c03a84b10f02063c02981e5021207ea018c00d20fe06ac790825920a2000414a802707ae1e3c89b90fd005a41ac7fc80e5024e0f847df819d0cce315c1d2402d852a00ac0728ff8805744dc1f081a31ff100a6001907f03563c84305825901b63e0c828805b1cca094c80981b9048e000414a81db153a00ec7a380530366420c332861300520ac4822906b00b20e2c2e54029801a0c7400082950cda3664056908120d606c40ae83ad1ff1009e0018e6520fe001c0139079035606647909075232e01ec12c8f830c16091c129823320a2000480982112105009e0138029007a3c82014c003000e365488e802720fe008c0d3907510f60f4c08e84bd104a182c84190811ff206042c1897905a9009e0068ff920fe0144011896b004a44740738fa70326251a012c8250005008e001800f223a209483f80218342018461b401f833e1a0a00cd11d0006181461b8c6f0066000c2fd894d18e9005e00b80111881005e0288003003230dc4128355003230dc5758b4700061c3400b401b86aa000a00cc00d000600645d881c700a22bac00d8ea50c1e067c1fa8563056a0ae40f68fe71505006e001805115d6056c7ca8355154a2d1a00cc0030c16314200bc2eb02b62942004c00d050e002200ac033103900463028002801f183c001400d84fa000a004c1c51f29001e2fd8002800b182c001d11d02f2001c08180030616015c36086f10f6e001400680770379001e001830b00ae3a1a001c0070006040c36086f10f6e2154003800505a600241b18af3051100260a6879901f5001e00288fd00121b0400780110be6001c338802c8023005417680110d82001c3a487b10f2200240c18005075604040cf80fb004a064c3cc8115002e16242c581ed034a152409083e50131005e75d8015801e040a008c607001301040138018800f001408680670012001c0078179002a046c00880f0802b05e400b810d000a0444046400780a200140038015002f0144064810d000a019c00680f7000d00561b1813a801323f40024007821a3474002c00501f6001c0bc86bf0de21edc07083210205001e00380150019001600b80050232001c07d810b0012034c15c81e90f52006c14080850335006e0028119002e001c07d810b0012034c6c7872502f207c400c86070035002600481031b1e1e0c02880c91d7607b400f82b5004221c406c4021859a0a3c00c401f8012040c02880c91d7607b43cc811904560e240f487cd01661afc443910f1b1e1e1c3c183b503360654042809d02b233740ee801f01b231540b282cd003218fc52385c507ca0ca430b848c803f09c40c18613012a0e64135870b00321e6c2bf82a30eaa13440e7401b806e42da002c0510192001407d8799029a007c010801b1d7607b4090838d0816169437580868043008400c8023004f07c406940239d760012010c051168a0084002401f80a22d14002801f004302ac064401f81b20144002801701a6099406482ed003e04640398082803f03640a3846110ae219c63b8118800b00140814017800e0432002c0170009006e00d80030019006e09b8103045605e2003c007003603ec080860d0c06064c2f58018803703ec02880c91a52180c00c801b12ca07b40f88a9f01a5006e3018019000e007c0408021003603e2010c60300321c1404a806e8037180c00d401f800e0144022805501d207c4004804a8037058c00c40118c06008a003c0fb0c06001c00c400f803e000c0654009802a0244007816d00a2040401a80fb0232000c070801100321af4004810f00ad003e00a800f00063aac1bd83070036008406080b50c760b5c56040219d56197417182dd008e058200dc6ef00fa))) (q (ReplayFast.packedGroup 2 0x5e0078013002e0684002801b8022002c4df4017a23a00440048c410b32005c00cc0cf168d005e88e801118820034000800f000744740018a8300be01744a64013a23a003c005801112d62c1c57581a1006644742f58aea8003095c000400d84a20002005c00b0001002600d80008007005c51340018002) (q (ReplayFast.packedGroup 1 0x321c5ae80031385001688e8c48800704440d082eb0029000600b800d0002003c0098003223a004c0088c4101c6006a001c009000a44742cc80190005) (ReplayFast.packedGroup 0 0x3c0288011000e000c00080048007002400580130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35865 : (runProg 6 (evenMask 217) (s35865,get4 s35865 0) p35865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7458 u80 80),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z4988,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,(R (R Z5707 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u116 Z2704 116),Z6416,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R (R Z7760 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5275,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨(R u116 Z2909 116),Z6592,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5402 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3302 126),(R Z6802 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4826,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1499 u85 85),Z5559,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2459,Z6252,Z2459,Z2459⟩,⟨Z3488,(R Z6994 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3726,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5017,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R (R Z5746 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6457 u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z3974,(R Z7798 u104 104),Z292⟩,⟨(R u7 Z1146 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R (R Z5870 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6638 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4683,Z514,Z514⟩,⟨Z1355,Z5431,Z1355,Z1355⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6112 u74 74) u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3331,(R (R Z6843 u28 28) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u127 127),(R (R Z5597 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2518 57),(R Z6298 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R (R Z7079 u74 74) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R (R Z7623 u104 104) u108 108),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5054,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1829,(R (R Z5778 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2818 126),Z6502,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1204 u20 20),Z5355,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5972 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6700 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z555,(R (R Z4730 u63 63) u127 127),Z555,Z555⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨(R Z2267 u43 43),(R (R Z6154 u74 74) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3380,Z6871,Z3380,Z3380⟩⟩,⟨⟨Z768,Z4895,Z768,Z768⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5642 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z6338 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3570,(R (R Z7253 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R Z7708 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z5227,Z1027,Z1027⟩,⟨Z1895,Z5832,Z1895,Z1895⟩,⟨Z2863,(R Z6546 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),Z4431,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),Z5376,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6770,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨Z1436,Z5506,Z1436,Z1436⟩,⟨(R Z2346 u110 110),Z6204,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3441,(R Z6895 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),Z6378,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R (R Z7357 u28 28) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7465 u80 80),(R u1 Z9 1)⟩,⟨Z899,Z4995,Z899,Z899⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨(R u116 Z2709 116),Z6424,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z265,Z3874,(R Z7771 u104 104),Z265⟩,⟨(R (R Z1124 u85 85) u94 94),Z5293,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2937 57),Z6608,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z446,Z4633,Z446,Z446⟩,⟨Z1282,Z5410,Z1282,Z1282⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6068,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u126 Z3306 126),(R Z6814 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,Z4836,Z657,Z657⟩,⟨Z1556,Z5570,Z1556,Z1556⟩,⟨(R (R Z2475 u46 46) u64 64),Z6264,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,(R Z7017 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5035 u63 63) u127 127),Z943,Z943⟩,⟨(R u107 Z1793 107),(R (R Z5751 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2769 u85 85),(R Z6468 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R Z296 u69 69),Z4010,(R Z7809 u104 104),(R Z296 u69 69)⟩,⟨(R u71 Z1163 71),Z5317,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5902,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6654 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4693,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1363 u28 28),Z5444,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,(R Z6120 u74 74),Z2253,Z2253⟩,⟨Z3341,Z6849,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4865,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),(R (R Z5607 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R (R (R Z7133 u28 28) u74 74) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R Z7659 u85 85),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5197,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1844 u52 52),(R (R Z5782 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2828,Z6512,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),Z4266,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5360,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6741 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z564,Z4745,Z564,Z564⟩,⟨(R u84 Z1422 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2308,(R Z6168 u74 74),Z2308,Z2308⟩,⟨Z3386,Z6882,Z3386,Z3386⟩⟩,⟨⟨Z777,Z4901,Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R Z5649 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z6350,Z2625,Z2625⟩,⟨Z3594,(R Z7273 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3828,(R Z7735 u28 28),Z163⟩,⟨Z1044,(R (R Z5246 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1900,(R (R Z5837 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2874,(R (R Z6552 u28 28) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4467 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z5380,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6776,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z625,Z4797,Z625,Z625⟩,⟨(R u84 Z1440 84),Z5513,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2405,(R Z6218 u108 108),Z2405,Z2405⟩,⟨Z3447,(R Z6900 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z851 65),Z4949,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z5689,Z1720,Z1720⟩,⟨Z2656,(R Z6386 u108 108),Z2656,Z2656⟩,⟨Z3637,(R Z7404 u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R Z7491 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z5002,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u116 Z2713 116),(R Z6436 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z270,Z3878,(R Z7778 u108 108),Z270⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨Z1957,(R (R Z5862 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6616 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4659,Z456,Z456⟩,⟨(R Z1312 u28 28),Z5415,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2228 107),Z6078,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4842,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5577,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6274 u104 104),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3505,(R Z7059 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R Z7594 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1814,Z5769,Z1814,Z1814⟩,⟨(R u126 Z2803 126),(R (R Z6480 u85 85) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4046 u63 63) u127 127),(R (R Z7823 u104 104) u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4707 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1374,Z5452,Z1374,Z1374⟩,⟨Z2257,(R (R Z6130 u28 28) u74 74),Z2257,Z2257⟩,⟨Z3355,Z6855,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4883,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5616 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6321 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z7181,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3787,(R (R Z7692 u28 28) u104 104),(R Z87 u74 74)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5204,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1860 116),(R (R Z5787 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2837,Z6524,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z4313,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z5365,Z1217,Z1217⟩,⟨Z2046,Z5988,Z2046,Z2046⟩,⟨(R u57 Z3033 57),Z6756,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u108 108),(R (R Z4750 u63 63) u127 127),(R (R (R Z595 u74 74) u80 80) u108 108),(R (R (R Z595 u74 74) u80 80) u108 108)⟩,⟨Z1426,Z5492,Z1426,Z1426⟩,⟨(R (R Z2318 u46 46) u61 61),Z6180,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R Z6887 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z781,Z4926,Z781,Z781⟩,⟨(R u1 Z1674 1),Z5658,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R Z6362 u28 28),Z2632,Z2632⟩,⟨Z3610,(R Z7300 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3833,(R Z7740 u28 28),(R u84 Z181 84)⟩,⟨Z1076,(R (R Z5257 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨Z2878,(R Z6560 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4506,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1245 57),Z5393,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6029 u74 74),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6784 u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z632,Z4806,Z632,Z632⟩,⟨Z1464,Z5527,Z1464,Z1464⟩,⟨(R (R Z2426 u43 43) u63 63),Z6232,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3455,(R Z6928 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z882,Z4956,Z882,Z882⟩,⟨Z1729,(R (R Z5697 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u116 Z2695 116),Z6400,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3647,(R (R Z7427 u80 80) u85 85),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7538,(R u65 Z19 65)⟩,⟨Z910,Z5010,Z910,Z910⟩,⟨Z1764,Z5740,Z1764,Z1764⟩,⟨Z2738,Z6448,Z2738,Z2738⟩⟩,⟨⟨Z288,Z3915,(R Z7788 u104 104),Z288⟩,⟨(R u7 Z1139 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5866,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),Z6630,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,Z4667,Z462,Z462⟩,⟨(R (R Z1339 u74 74) u94 94),Z5423,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u107 Z2234 107),Z6092,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3324,(R Z6839 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4849,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1582,(R (R Z5583 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z6284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R (R Z7074 u74 74) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7604,(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5047,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,Z5774,Z1822,Z1822⟩,⟨(R u126 Z2812 126),(R Z6492 u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4119 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5350,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,(R Z6680 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z548,Z4722,Z548,Z548⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,⟨Z2261,(R Z6144 u74 74),Z2261,Z2261⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4887,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1639,Z5635,Z1639,Z1639⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6328 u80 80),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R Z7701 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5212,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1885,(R (R Z5827 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2851 u63 63),(R Z6536 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4367 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5370,Z1222,Z1222⟩,⟨Z2053,Z5998,Z2053,Z2053⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4777,Z599,Z599⟩,⟨(R u84 Z1431 84),Z5497,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6192,Z2339,Z2339⟩,⟨Z3425,(R (R Z6891 u28 28) u74 74),Z3425,Z3425⟩⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),Z6370,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3616,(R (R Z7338 u85 85) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3860,(R (R Z7749 u28 28) u104 104),(R u84 Z187 84)⟩,⟨Z1088,(R (R Z5267 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z1921 u69 69),(R (R Z5849 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6576,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4539,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨(R u126 Z3201 126),(R (R Z6789 u80 80) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4819,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1485,(R (R Z5541 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u107 Z2438 107),Z6240,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z887 u20 20),Z4977,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1739,Z5703,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6409 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3661,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7461 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z4989,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,Z5709,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6418,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5276 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨(R u116 Z2911 116),Z6600,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u46 46),Z6052,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3303 126),(R Z6808 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4828,Z652,Z652⟩,⟨Z1553,Z5562,Z1553,Z1553⟩,⟨Z2461,(R Z6256 u28 28),Z2461,Z2461⟩,⟨Z3489,(R (R Z6996 u28 28) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,Z7579,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5018,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1789 u43 43),Z5748,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2757,(R Z6458 u85 85),Z2757,Z2757⟩⟩,⟨⟨Z293,Z3991,(R Z7799 u108 108),Z293⟩,⟨(R u7 Z1148 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z6640 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4686,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6114 u74 74),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,(R (R Z6844 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),Z4862,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u127 127),Z5598,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6300 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R (R Z7097 u28 28) u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R Z7636 u85 85),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R (R Z5055 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,Z5779,Z1831,Z1831⟩,⟨Z2821,Z6506,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z321 71),Z4243,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),Z5356,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2024 u104 104),Z5974,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6708,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z557,(R (R Z4731 u63 63) u127 127),Z557,Z557⟩,⟨Z1392,Z5469,Z1392,Z1392⟩,⟨Z2268,(R (R Z6156 u74 74) u108 108),Z2268,Z2268⟩,⟨Z3382,(R (R Z6874 u104 104) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z770,(R (R Z4897 u63 63) u127 127),Z770,Z770⟩,⟨(R (R Z1656 u80 80) u94 94),Z5643,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2602 116),(R Z6340 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R Z7713 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,Z5233,Z1030,Z1030⟩,⟨Z1897,Z5833,Z1897,Z1897⟩,⟨Z2864,(R Z6548 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),Z4453,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),Z5377,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2102 57),(R Z6010 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6772,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4794,Z620,Z620⟩,⟨(R u84 Z1437 84),(R (R Z5507 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2347,Z6208,Z2347,Z2347⟩,⟨Z3443,(R (R Z6896 u74 74) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z825 1),Z4946,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R (R Z5671 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z6380,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3632,Z7370,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7469 u80 80) u104 104),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z4998,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,(R (R Z5716 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6428,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z267,Z3875,(R Z7772 u108 108),Z267⟩,⟨(R (R Z1126 u85 85) u94 94),Z5294,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5859 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6610 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R (R Z4647 u63 63) u127 127),Z450,Z450⟩,⟨Z1288,(R (R Z5411 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2187 u74 74) u110 110),Z6070,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3315 u127 127),Z6815,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z663,(R (R Z4837 u63 63) u127 127),Z663,Z663⟩,⟨Z1559,(R (R Z5571 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2480 u46 46) u64 64),Z6268,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3500,(R (R Z7043 u28 28) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),Z5036,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1797,(R (R Z5752 u63 63) u127 127),Z1797,Z1797⟩,⟨(R Z2770 u85 85),(R Z6472 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R Z297 u69 69),Z4022,(R Z7812 u108 108),(R Z297 u69 69)⟩,⟨(R u71 Z1165 71),Z5319,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6656 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4695,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1364 u28 28),Z5446,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R (R Z6124 u74 74) u85 85),Z2254,Z2254⟩,⟨Z3351,(R Z6851 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,(R (R Z7158 u74 74) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7667 u85 85),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z5198,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1847 116),Z5784,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2829,(R Z6514 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z329 71),Z4303,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,Z5361,Z1210,Z1210⟩,⟨Z2041,(R Z5982 u85 85),Z2041,Z2041⟩,⟨Z3018,(R (R Z6743 u74 74) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z580,Z4747,Z580,Z580⟩,⟨Z1423,Z5488,Z1423,Z1423⟩,⟨Z2310,Z6172,Z2310,Z2310⟩,⟨Z3388,(R Z6884 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z778,(R (R Z4902 u63 63) u127 127),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5650,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6352,Z2626,Z2626⟩,⟨Z3595,(R Z7274 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R (R Z7736 u28 28) u104 104),(R Z164 u20 20)⟩,⟨Z1046,Z5248,Z1046,Z1046⟩,⟨Z1902,Z5838,Z1902,Z1902⟩,⟨(R Z2875 u127 127),(R (R Z6554 u28 28) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4474,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5381 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6779 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4798 u63 63) u127 127),Z628,Z628⟩,⟨Z1443,Z5517,Z1443,Z1443⟩,⟨(R (R Z2422 u43 43) u63 63),Z6222,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3449,Z6910,Z3449,Z3449⟩⟩,⟨⟨(R Z859 u85 85),Z4950,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨Z2658,Z6390,Z2658,Z2658⟩,⟨Z3642,(R (R Z7413 u28 28) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R (R Z7526 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),Z5005,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1761,(R (R Z5737 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2719,Z6438,Z2719,Z2719⟩⟩,⟨⟨Z285,Z3879,Z7781,Z285⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z5863,Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6618,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,Z4661,Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5416 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z6080,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3320,Z6832,Z3320,Z3320⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4846,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5578,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6276 u104 104),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3506,(R (R Z7064 u74 74) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨Z969,Z5043,Z969,Z969⟩,⟨Z1818,Z5770,Z1818,Z1818⟩,⟨(R u126 Z2806 126),(R Z6482 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4047 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1177 u85 85),Z5329,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u7 Z1996 7),Z5954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4709,Z540,Z540⟩,⟨Z1375,(R (R Z5453 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2258,(R (R Z6132 u28 28) u74 74),Z2258,Z2258⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4884,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5625,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6322 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R (R Z7192 u28 28) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R (R Z7693 u28 28) u108 108),Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5206,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5788 u63 63) u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2848,Z6530,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4322,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1219 84),Z5366,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,(R Z5990 u28 28),Z2047,Z2047⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6757,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4770,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u84 Z1428 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6182,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,(R Z6888 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z782,Z4927,Z782,Z782⟩,⟨(R u65 Z1689 65),Z5659,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R Z6364 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R (R Z7303 u80 80) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3854,(R Z7741 u28 28),(R u84 Z183 84)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨Z1914,Z5845,Z1914,Z1914⟩,⟨Z2888,(R Z6566 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z387,(R (R Z4510 u63 63) u127 127),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5395,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6030 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R Z6785 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z635,(R (R Z4812 u63 63) u127 127),Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5531 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6234 u80 80),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3456,(R Z6937 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z883,(R (R Z4965 u63 63) u127 127),Z883,Z883⟩,⟨Z1734,Z5699,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6402 u85 85),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3649,(R Z7437 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7547 u104 104),(R u65 Z21 65)⟩,⟨Z915,(R (R Z5011 u63 63) u127 127),Z915,Z915⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6452 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z3923,(R Z7790 u104 104),Z289⟩,⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5867 u63 63) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z464,(R (R Z4670 u63 63) u127 127),Z464,Z464⟩,⟨(R (R Z1340 u74 74) u94 94),Z5427,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u107 Z2235 107),Z6100,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3325,(R Z6840 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4852,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1590,(R (R Z5585 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z6292,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R (R Z7075 u74 74) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7605,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5050 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1823,Z5775,Z1823,Z1823⟩,⟨(R u126 Z2813 126),(R Z6494 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,(R (R Z5351 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u71 Z2019 71),Z5966,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6688 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z550,(R (R Z4726 u63 63) u127 127),Z550,Z550⟩,⟨Z1388,(R (R Z5463 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2262,(R Z6148 u74 74),Z2262,Z2262⟩,⟨Z3375,(R Z6864 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4888 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,Z5636,Z1641,Z1641⟩,⟨(R Z2585 u54 54),(R (R Z6330 u80 80) u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3564,Z7241,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z7704,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5218,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1888,Z5828,Z1888,Z1888⟩,⟨Z2852,(R Z6538 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),Z4411,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5371,Z1223,Z1223⟩,⟨Z2054,Z6002,Z2054,Z2054⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6764 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z606,Z4782,Z606,Z606⟩,⟨Z1432,(R (R Z5498 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2342 u110 110),(R Z6194 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3427,(R Z6892 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5666,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2643 116),Z6372,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3617,Z7346,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z189,Z3861,(R (R Z7750 u28 28) u108 108),Z189⟩,⟨(R (R Z1098 u30 30) u54 54),Z5270,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),Z5850,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6580,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4551 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z6042 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3204 126),Z6793,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4823,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5545,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u107 Z2440 107),Z6244,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,Z6964,Z3471,Z3471⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4978 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R (R Z5704 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6410 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3663,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R (R Z7463 u80 80) u104 104),(R u1 Z6 1)⟩,⟨Z895,(R (R Z4990 u63 63) u127 127),Z895,Z895⟩,⟨Z1753,Z5712,Z1753,Z1753⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6420,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z247,Z3868,Z7769,Z247⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2913,Z6602,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4587 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5406,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),(R Z6056 u85 85),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3304 126),Z6811,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,Z4830,Z653,Z653⟩,⟨Z1554,Z5563,Z1554,Z1554⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R Z7588 u28 28),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5019,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1790 u43 43),(R (R Z5749 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2766,(R Z6460 u85 85),Z2766,Z2766⟩⟩,⟨⟨(R Z294 u69 69),Z3997,Z7800,(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z5315,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6644,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4689 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6116 u74 74),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),Z4863,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),Z5601,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2538 121),(R (R Z6304 u80 80) u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R (R Z7128 u28 28) u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R (R (R Z7647 u28 28) u85 85) u104 104),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5056 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,Z5780,Z1833,Z1833⟩,⟨Z2825,Z6508,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4251 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,Z5357,Z1206,Z1206⟩,⟨Z2035,Z5976,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6713 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,Z4741,Z559,Z559⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨Z2295,(R Z6158 u74 74),Z2295,Z2295⟩,⟨Z3384,(R Z6877 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z771,Z4899,Z771,Z771⟩,⟨(R (R Z1658 u80 80) u94 94),Z5644,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2611,(R Z6346 u80 80),Z2611,Z2611⟩,⟨Z3589,(R Z7267 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3825,(R Z7714 u108 108),Z141⟩,⟨Z1032,(R (R Z5234 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1898,(R (R Z5834 u63 63) u127 127),Z1898,Z1898⟩,⟨(R Z2872 u127 127),(R (R Z6549 u28 28) u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,Z5378,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6012 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6774 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z621,Z4795,Z621,Z621⟩,⟨(R u84 Z1438 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3445,(R (R Z6897 u74 74) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z827 1),Z4947,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R u116 Z2649 116),(R Z6382 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3633,Z7377,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R (R Z7470 u80 80) u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5000,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R (R Z5731 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6430 u104 104),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z268,Z3876,Z7775,Z268⟩,⟨(R (R Z1127 u85 85) u94 94),Z5296,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5860,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6612 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,Z4649,Z452,Z452⟩,⟨(R (R Z1310 u28 28) u30 30),Z5413,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6074,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3317,(R Z6826 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4838,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,Z5575,Z1574,Z1574⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6270,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3501,(R Z7045 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3739,(R (R Z7592 u28 28) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z945 84),Z5039,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1802 107),(R (R Z5767 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2771 u85 85),(R (R Z6474 u85 85) u104 104),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R Z298 u69 69),Z4027,(R Z7814 u108 108),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5926,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z6660 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4702,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1372,Z5447,Z1372,Z1372⟩,⟨Z2255,(R Z6126 u74 74),Z2255,Z2255⟩,⟨Z3352,(R Z6852 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4867 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5613,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6316 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R (R (R Z7163 u74 74) u104 104) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R (R Z7668 u85 85) u104 104),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5201,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1848,(R (R Z5785 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2831,(R Z6516 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4309 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R (R Z5362 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2042,(R Z5984 u85 85),Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z6750,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z4748,(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨Z1424,Z5489,Z1424,Z1424⟩,⟨Z2313,(R Z6174 u80 80),Z2313,Z2313⟩,⟨Z3390,(R Z6885 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z779,(R (R Z4903 u63 63) u127 127),Z779,Z779⟩,⟨(R u1 Z1668 1),(R (R Z5651 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2630,(R Z6356 u85 85),Z2630,Z2630⟩,⟨Z3596,(R (R Z7283 u104 104) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R (R Z7737 u28 28) u108 108),(R Z165 u20 20)⟩,⟨Z1047,Z5251,Z1047,Z1047⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨(R Z2876 u127 127),(R (R Z6556 u28 28) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4485,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),Z5390,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6780 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,Z4802,Z629,Z629⟩,⟨Z1447,(R (R Z5520 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2423 u43 43),Z6224,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩,⟨⟨Z864,(R (R Z4951 u63 63) u127 127),Z864,Z864⟩,⟨Z1724,(R (R Z5692 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2665,Z6392,Z2665,Z2665⟩,⟨Z3644,(R Z7416 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7531,(R u1 Z17 1)⟩,⟨Z907,Z5008,Z907,Z907⟩,⟨Z1762,Z5738,Z1762,Z1762⟩,⟨Z2732,Z6440,Z2732,Z2732⟩⟩,⟨⟨Z286,Z3881,(R Z7783 u108 108),Z286⟩,⟨(R u7 Z1135 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5864,Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,Z4663,Z460,Z460⟩,⟨(R Z1336 u94 94),(R (R Z5417 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2232 107),(R Z6082 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,(R Z6834 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z4847,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1580,(R (R Z5580 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R Z6280 u108 108),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3517,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z7597,(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5045,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,Z5772,Z1819,Z1819⟩,⟨(R u126 Z2807 126),(R Z6484 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4059,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5345,Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5958 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R (R Z6676 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,Z4711,Z546,Z546⟩,⟨Z1379,Z5454,Z1379,Z1379⟩,⟨Z2259,(R Z6136 u74 74),Z2259,Z2259⟩,⟨Z3359,(R Z6858 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4885,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6324 u80 80),Z2560,Z2560⟩,⟨Z3551,(R Z7195 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,Z7697,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5207 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R Z2849 u63 63),Z6532,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u84 Z1220 84),Z5367,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2048,(R Z5992 u28 28),Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z6759 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4772,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1429 84),Z5495,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,Z6184,Z2332,Z2332⟩,⟨Z3417,(R (R Z6889 u74 74) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z783,Z4931,Z783,Z783⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6366,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,(R Z7322 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z185,Z3858,(R (R Z7743 u28 28) u104 104),Z185⟩,⟨Z1079,Z5264,Z1079,Z1079⟩,⟨(R Z1919 u69 69),(R (R Z5846 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6568 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4511 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1256,(R (R Z5396 u63 63) u127 127),Z1256,Z1256⟩,⟨(R u121 Z2128 121),(R Z6032 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z6786 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z641,Z4815,Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),Z5532,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z6236 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,(R Z6939 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z885 u20 20),Z4968,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨(R u116 Z2697 116),(R Z6404 u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3651,(R (R Z7444 u28 28) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7548 u108 108),(R u65 Z22 65)⟩,⟨Z917,Z5014,Z917,Z917⟩,⟨Z1771,(R (R Z5742 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6454 u28 28) u85 85),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z3947,(R Z7791 u108 108),Z290⟩,⟨(R u7 Z1143 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R (R Z5868 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6634 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R (R Z4671 u63 63) u127 127),Z493,Z493⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6104 u74 74),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3326,(R Z6841 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z705,Z4856,Z705,Z705⟩,⟨Z1591,(R (R Z5586 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R Z6294 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R (R (R Z7077 u74 74) u80 80) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7613 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5052,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,Z5776,Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z6496 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4221,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5352,Z1202,Z1202⟩,⟨(R u71 Z2021 71),Z5968,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6690 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4727 u63 63) u127 127),Z551,Z551⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨(R Z2264 u43 43),(R (R Z6150 u74 74) u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3376,(R Z6865 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),Z4892,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5637 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z6332 u80 80) u104 104),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3566,(R Z7250 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3820,Z7705,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z5829,Z1893,Z1893⟩,⟨Z2854,(R Z6542 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4419 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R (R Z5372 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2055,Z6004,Z2055,Z2055⟩,⟨Z3071,Z6765,Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4783 u63 63) u127 127),Z609,Z609⟩,⟨(R u84 Z1434 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2344 u110 110),(R Z6196 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3428,(R Z6893 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4936 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5668,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),Z6374,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3618,(R Z7353 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5271,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1923 u69 69),(R (R Z5851 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2905 116),(R Z6584 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4563,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z6044 u80 80),Z2151,Z2151⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6797,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4824,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5549,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2451 u127 127),(R Z6248 u85 85),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,(R Z6982 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z890 u20 20),Z4983,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1744,Z5705,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6412 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3665,(R (R Z7456 u80 80) u104 104),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R (R Z7464 u80 80) u108 108),(R u1 Z7 1)⟩,⟨Z897,Z4992,Z897,Z897⟩,⟨Z1755,Z5713,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6422,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z259,Z3873,Z7770,Z259⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5291 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z1937,(R (R Z5856 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z2928 u104 104),Z6604,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z436 u74 74),Z4623,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1280 121),(R (R Z5407 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6060,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3305 126),(R Z6813 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,Z4835,Z654,Z654⟩,⟨Z1555,(R (R Z5565 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2472,Z6262,Z2472,Z2472⟩,⟨Z3495,(R Z7005 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7589 u28 28),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5020 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1791 u43 43),Z5750,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2767 u85 85),(R Z6464 u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R Z295 u69 69),Z4002,(R (R Z7808 u104 104) u108 108),(R Z295 u69 69)⟩,⟨(R u71 Z1161 71),Z5316,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6652,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4691 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1361,(R (R Z5442 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u107 Z2241 107),(R Z6118 u74 74),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,Z6848,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),Z4864,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z5606,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),(R Z6308 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R Z7652 u85 85),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5195,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,Z5781,Z1836,Z1836⟩,⟨Z2826,Z6510,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),Z4263,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z5359,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2036,Z5978,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6740 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z561,Z4744,Z561,Z561⟩,⟨Z1421,(R (R Z5472 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2306,(R Z6166 u74 74),Z2306,Z2306⟩,⟨Z3385,(R Z6880 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z774,(R (R Z4900 u63 63) u127 127),Z774,Z774⟩,⟨Z1659,(R (R Z5646 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2613,(R Z6348 u80 80),Z2613,Z2613⟩,⟨Z3591,Z7272,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R (R Z7723 u104 104) u108 108),(R Z162 u20 20)⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨Z1899,(R (R Z5836 u63 63) u127 127),Z1899,Z1899⟩,⟨(R Z2873 u127 127),(R (R Z6550 u28 28) u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4466 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,Z5379,Z1232,Z1232⟩,⟨(R u121 Z2115 121),(R Z6014 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3102 116),(R Z6775 u108 108),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z623,Z4796,Z623,Z623⟩,⟨Z1439,Z5509,Z1439,Z1439⟩,⟨Z2403,(R Z6216 u104 104),Z2403,Z2403⟩,⟨Z3446,(R Z6898 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z4948,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R (R Z5686 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2651,(R Z6384 u104 104),Z2651,Z2651⟩,⟨Z3635,(R Z7378 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R (R (R Z7479 u80 80) u104 104) u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R (R Z5001 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,Z5732,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6432 u104 104),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z269,Z3877,(R Z7777 u104 104),Z269⟩,⟨(R Z1128 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5861 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6614 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,Z4651,Z453,Z453⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5414 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6076,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4839,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R (R Z5576 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),Z6272,(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3503,(R Z7046 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z7593 u28 28) u108 108),Z35⟩,⟨(R u84 Z948 84),(R (R Z5041 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1805 107),Z5768,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2800 126),(R (R Z6476 u85 85) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4042,(R Z7819 u108 108),(R u7 Z303 7)⟩,⟨(R u71 Z1174 71),Z5323,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5930,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4706 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1373,Z5450,Z1373,Z1373⟩,⟨Z2256,(R Z6128 u74 74),Z2256,Z2256⟩,⟨Z3353,Z6853,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4882 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6318 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R (R Z7164 u74 74) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R (R Z7669 u85 85) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z5202,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1854 116),Z5786,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2832,(R Z6518 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4311 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5363,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z6754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z594 u74 74) u80 80) u108 108),Z4749,(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z594 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1425 84),Z5490,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6176 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R (R Z6886 u74 74) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z780,Z4921,Z780,Z780⟩,⟨(R u1 Z1672 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,Z6360,Z2631,Z2631⟩,⟨Z3609,(R Z7298 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3832,(R Z7738 u28 28),(R Z166 u20 20)⟩,⟨Z1049,Z5254,Z1049,Z1049⟩,⟨Z1905,(R (R Z5842 u63 63) u127 127),Z1905,Z1905⟩,⟨(R Z2877 u127 127),(R Z6558 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5392,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6028,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,Z4803,Z631,Z631⟩,⟨Z1461,Z5524,Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z6230,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,Z6925,Z3454,Z3454⟩⟩,⟨⟨Z873,Z4955,Z873,Z873⟩,⟨Z1726,Z5696,Z1726,Z1726⟩,⟨(R u116 Z2693 116),Z6398,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3645,(R (R Z7418 u80 80) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7535 u108 108),(R u1 Z18 1)⟩,⟨Z909,Z5009,Z909,Z909⟩,⟨Z1763,Z5739,Z1763,Z1763⟩,⟨Z2735,Z6446,Z2735,Z2735⟩⟩,⟨⟨Z287,Z3895,(R (R Z7787 u104 104) u108 108),Z287⟩,⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5865 u63 63) u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6628,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z461,Z4665,Z461,Z461⟩,⟨(R (R Z1337 u74 74) u94 94),Z5418,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6086 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,(R Z6835 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4848 u63 63) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1581,Z5581,Z1581,Z1581⟩,⟨Z2507,Z6282,Z2507,Z2507⟩,⟨Z3519,(R (R Z7073 u74 74) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7601 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R (R Z5046 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1820,(R (R Z5773 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R Z6490 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5348,Z1191,Z1191⟩,⟨(R u71 Z2016 71),(R Z5960 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),(R Z6678 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z547,(R (R Z4719 u63 63) u127 127),Z547,Z547⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2260,(R Z6141 u74 74),Z2260,Z2260⟩,⟨Z3372,(R Z6859 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4886,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R (R Z5631 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6326 u80 80),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3559,(R Z7217 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,Z7698,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5211,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1879,(R (R Z5822 u63 63) u127 127),Z1879,Z1879⟩,⟨(R Z2850 u63 63),(R Z6534 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5369,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2052,Z5996,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z598 u74 74) u80 80) u108 108),Z4774,(R (R (R Z598 u74 74) u80 80) u108 108),(R (R (R Z598 u74 74) u80 80) u108 108)⟩,⟨Z1430,Z5496,Z1430,Z1430⟩,⟨Z2336,(R Z6188 u85 85),Z2336,Z2336⟩,⟨Z3422,(R Z6890 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z784,Z4932,Z784,Z784⟩,⟨(R u65 Z1694 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),Z6368,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3859,(R (R Z7744 u28 28) u108 108),(R u84 Z186 84)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R Z1920 u69 69),Z5848,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6572,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4525,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5397,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R (R Z6788 u80 80) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,Z4818,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z5534,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6238,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,(R (R Z6942 u80 80) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z886 u20 20),Z4971,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1738,(R (R Z5701 u63 63) u127 127),Z1738,Z1738⟩,⟨(R u116 Z2698 116),Z6408,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3658,(R (R Z7446 u28 28) u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R (R Z7568 u28 28) u85 85),(R u65 Z23 65)⟩,⟨Z935,Z5015,Z935,Z935⟩,⟨(R Z1787 u43 43),Z5745,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6456 u28 28) u85 85),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R (R Z3971 u63 63) u127 127),(R Z7793 u108 108),Z291⟩,⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5869,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6636 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z505,Z4679,Z505,Z505⟩,⟨Z1352,(R (R Z5430 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6110 u74 74) u80 80),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3328,(R Z6842 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4858 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1600,Z5588,Z1600,Z1600⟩,⟨(R u57 Z2516 57),(R Z6296 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3527,(R (R (R Z7078 u74 74) u80 80) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7614 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R (R Z5053 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6500,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5353,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5970 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6692 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,(R (R Z4729 u63 63) u127 127),Z553,Z553⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨(R Z2266 u43 43),(R (R Z6152 u74 74) u104 104),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3378,(R Z6870 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z761,(R (R Z4893 u63 63) u127 127),Z761,Z761⟩,⟨(R Z1654 u94 94),Z5641,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2589 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3568,(R (R Z7252 u28 28) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R Z7707 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5222,Z1025,Z1025⟩,⟨Z1894,(R (R Z5831 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2855,(R Z6544 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),Z4421,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),Z5375,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),Z6766,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4787,Z615,Z615⟩,⟨(R u84 Z1435 84),(R (R Z5505 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2345 u110 110),Z6200,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3430,(R Z6894 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z819 1),Z4941,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z5669,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z6376,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,(R Z7355 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5273,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R (R Z5852 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2908,(R Z6588 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),Z4575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5401,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u46 46),Z6048,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3301 126),Z6799,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4825 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5550 u63 63) u127 127),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2454,Z6250,Z2454,Z2454⟩,⟨Z3475,Z6985,Z3475,Z3475⟩⟩,⟨⟨(R u84 Z891 84),Z4985,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R (R Z5706 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2703 116),Z6414,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3670,(R (R Z7457 u80 80) u108 108),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35865 ok35865)
