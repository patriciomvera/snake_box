import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32357 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084387488397454164012) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 1130494776270176282) (lf 123708011454617) (lf 123708011454617)) (lf 125908377182403) (lf 131957436039342)) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 138000521101360) (lf 1400875) (lf 1400875)) (lf 14966972615) (lf 2056379)) (node (node (lf 7822230218758660702340) (lf 126458467762266) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494649641645491191824) (lf 101164465848332) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16711885013) (lf 3326251)) (node (node (lf 981886983952621714) (lf 1130488177992351752) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293658) (lf 972886383511928902) (lf 34088820293658) (lf 34088820293658)) (lf 1876069) (lf 136349643374616))) (node (node (node (lf 1409359877) (lf 8265096202707324796972) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 1130500274231050272) (lf 12013838499) (lf 12013838499)) (lf 13893165251) (lf 140753663541424)) (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 1130525565012131902) (lf 24741897609229) (lf 24741897609229)) (lf 14295916691) (lf 3195139)) (node (node (lf 48930482233365) (lf 136355548954736) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607889) (lf 828753600967917590) (lf 132504104607889) (lf 132504104607889)) (lf 51683154083866) (lf 3293511)) (node (node (lf 87971467575444) (lf 1130485979237498892) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691405487) (lf 118754235842640) (lf 106115691405487) (lf 106115691405487)) (lf 61029808365607) (lf 8264916049926136627228))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 1130514568150859812) (lf 125906229436579) (lf 125906229436579)) (lf 113263389532354) (lf 2023603)) (node (node (lf 12013707411) (lf 125357211287616) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907596) (lf 1130534361910591562) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 117112149942421) (lf 3244301)) (node (node (lf 119309428007061) (lf 8855446078252865290324) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140413874196) (lf 855771895499833376) (lf 29140413874196) (lf 29140413874196)) (lf 15101321435) (lf 3277151)) (node (node (lf 10805829783) (lf 1130488178797658132) (lf 10805829783) (lf 10805829783)) (lf 106115691389089) (lf 9076870067985174806694) (lf 105563585773596))) (node (node (node (lf 9887797121271134814221) (lf 9150503893848021368884) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11879637157) (lf 1130534359494672422) (lf 11879637157) (lf 11879637157)) (lf 129756131049612) (lf 16712130791)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 7969714090555602108424) (lf 12819243183) (lf 12819243183)) (lf 14966907031) (lf 3277083)) (node (node (lf 10404368998033204142098) (lf 9150612004428334268512) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 1071957877524906022) (lf 12953526453) (lf 12953526453)) (lf 141302345441441) (lf 9150359763266782461976)) (node (node (lf 87045020344130017658339344) (lf 1130493676490096662) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13356277955) (lf 15906676909) (lf 9150593952646429409308)))) (node (node (node (node (lf 548883) (lf 102266124582956) (lf 548883) (lf 548883)) (node (lf 8265006124671624773784) (lf 1130507970409906202) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 125908377182341) (lf 62129856913489)) (node (node (lf 1695889) (lf 8855301948771138011194) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 138001461477438) (lf 96218878664867) (lf 96218878664867)) (lf 62128917192781) (lf 2105581)) (node (node (lf 1252017190694215698) (lf 125359358771296) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12953460911) (lf 7010456383720266088468) (lf 12953460911) (lf 12953460911)) (lf 16711884953) (lf 3309873)) (node (node (lf 15944730714125) (lf 1130496974085505032) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 118759604551760) (lf 105015911211163) (lf 105015911211163)) (lf 55531914428452) (lf 8412697165899917639704))) (node (node (node (lf 2483134469) (lf 119858310889516) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 1130512368859136032) (lf 15235080355) (lf 15235080355)) (lf 1663051) (lf 974899)) (node (node (lf 9731940489) (lf 9150593969139103825978) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 138001863278660) (lf 24741830492172) (lf 24741830492172)) (lf 14698569923) (lf 3285391)) (node (node (lf 84122774184073) (lf 9150566957436944203852) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 101165136936982) (lf 3959857203) (lf 3959857203)) (lf 120410684874907) (lf 3342667)) (node (node (lf 1302559) (lf 1130494775330652172) (lf 1302559) (lf 1302559)) (lf 105565935583390) (lf 4353927054535982596134) (lf 94568469331996))) (node (node (node (lf 1188963496839159812) (lf 105565196386356) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12148056197) (lf 1130534359360454692) (lf 12148056197) (lf 12148056197)) (lf 1679437) (lf 1859795)) (node (node (lf 12013756563) (lf 1572928) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1130534362850115672) (lf 3288719403) (lf 3288719403)) (lf 9002984002601856041108) (lf 3162383)) (node (node (lf 119309428007049) (lf 125358553464916) (lf 119309428007049) (lf 119309428007049)) (node (lf 1098979476296319140) (lf 8781505950983259668512) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101321375) (lf 3285391)) (node (node (lf 12819095707) (lf 1130496974890811412) (lf 12819095707) (lf 12819095707)) (lf 106115288670369) (lf 66528037642341) (lf 126454307012636))) (node (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637129) (lf 1130511270018580522) (lf 11879637129) (lf 11879637129)) (lf 5436465223) (lf 66528440295513)) (node (node (lf 99516339658901) (lf 126457528238156) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 972878683709308936) (lf 16040452267) (lf 16040452267)) (lf 999917878626533526) (lf 3211553)) (node (node (lf 102815008792731) (lf 136354475212896) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 855785096081817648) (lf 16711622837) (lf 16711622837)) (lf 140752589668512) (lf 102264782405656)) (node (node (lf 88521357631641) (lf 138001058545686) (lf 88521357631641) (lf 88521357631641)) (lf 13624729795) (lf 7584211047) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 137999044706330) (lf 1335331) (lf 1335331)) (lf 1026937276495052932) (lf 62129789796400)) (node (node (lf 113261375897744) (lf 125356808634426) (lf 113261375897744) (lf 113261375897744)) (node (lf 837765199746654370) (lf 138003206307928) (lf 837765199746654370) (lf 837765199746654370)) (lf 12396716473473078771728) (lf 17249018081)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 7969714097152671875092) (lf 11879686289) (lf 11879686289)) (lf 136904298930329) (lf 3178821)) (node (node (lf 17594132414476) (lf 1130512367248523272) (lf 17594132414476) (lf 17594132414476)) (node (lf 1126004372998013082) (lf 118759604682840) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1099004218327990436) (lf 123155503644696))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 137999447556128) (lf 1351717) (lf 1351717)) (lf 6107553867) (lf 64877763379250)) (node (node (lf 11879456905) (lf 125356808634426) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577771) (lf 138001997496390) (lf 130304007577771) (lf 130304007577771)) (lf 46734814781461) (lf 3178761)) (node (node (lf 119307817394327) (lf 123158993305676) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 972878684917268506) (lf 12148170899) (lf 12148170899)) (lf 1126020317460381850) (lf 3260753)) (node (node (lf 6375612447) (lf 1130507969470382092) (lf 6375612447) (lf 6375612447)) (lf 1581121) (lf 135805726941383) (lf 8486313007608072929308))) (node (node (node (lf 9731907717) (lf 123157382692916) (lf 9731907717) (lf 9731907717)) (node (lf 125906229502117) (lf 138001058676774) (lf 125906229502117) (lf 125906229502117)) (lf 43985633099844) (lf 2040053)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 828743704423596040) (lf 3154468903) (lf 3154468903)) (lf 14564352199) (lf 3293455)) (node (node (lf 7969822190145161576584) (lf 9150593986731289870426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1098979476296204436) (lf 855785095410728998) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1843297) (lf 3187075)) (node (node (lf 14966841503) (lf 1130511268542185492) (lf 14966841503) (lf 14966841503)) (lf 1153027620231119008) (lf 7382777930) (lf 8412634117704157593628))) (node (node (node (lf 774704907479523460) (lf 8412724202890844700724) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416491657) (lf 1130522265135022122) (lf 12416491657) (lf 12416491657)) (lf 6375989323) (lf 8121024600)) (node (node (lf 117110136316053) (lf 119860995244116) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 7010429357724455305228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1108007568218308758) (lf 3227941)) (node (node (lf 120409073885339) (lf 131956697071716) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 8781623053369664536624) (lf 136902151184537) (lf 136902151184537)) (lf 827491) (lf 8412580072309605793816)) (node (node (lf 123708011454623) (lf 1130514567211335702) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 62129856897071) (lf 136349911810076)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 1130534358689366042) (lf 3422871587) (lf 3422871587)) (lf 1468229558850871362) (lf 140753663541484)) (node (node (lf 3288473613) (lf 1523770) (lf 3288473613) (lf 3288473613)) (node (lf 102266259726498) (lf 1130512370872401982) (lf 102266259726498) (lf 102266259726498)) (lf 6107586579) (lf 17248821441)) (node (node (lf 18143619768329) (lf 1867876) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 972878684514615316) (lf 132503030833297) (lf 132503030833297)) (lf 52232909905947) (lf 3162439)) (node (node (lf 88521223397517) (lf 1130525561388253192) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 999903577189777470) (lf 4362592315) (lf 4362592315)) (lf 61029942616135) (lf 136349643374616))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 1130500274499485732) (lf 11611185315) (lf 11611185315)) (lf 120410416455883) (lf 2007219)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 138002265931850) (lf 130304007577741) (lf 130304007577741)) (lf 46734747664404) (lf 3293449)) (node (node (lf 88520954912905) (lf 131955086458956) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 855785095008075808) (lf 1482805) (lf 1482805)) (lf 12913153249393756454942) (lf 3277145)) (node (node (lf 4228112407) (lf 137998105182220) (lf 4228112407) (lf 4228112407)) (lf 4362584096) (lf 1108016365720846502) (lf 102265050841116))) (node (node (node (lf 42334217805837) (lf 136351522422836) (lf 42334217805837) (lf 42334217805837)) (node (lf 1324114368627269666) (lf 137999850012710) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 130305886871693) (lf 2023543)) (node (node (lf 46732801187861) (lf 9150593972437638709312) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 675614716265152520) (lf 7449468967) (lf 7449468967)) (lf 14564253847) (lf 3277079)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986470951) (lf 101166210482214) (lf 7986470951) (lf 7986470951)) (lf 53332287299617) (lf 9150287705672744402968)) (node (node (lf 53328528777241) (lf 1130525562193559572) (lf 53328528777241) (lf 53328528777241)) (lf 4765294659) (lf 16175177957) (lf 116558702215196))) (node (node (node (lf 918828892453707908) (lf 9150611980239078457396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96768164659336) (lf 138001058758704) (lf 96768164659336) (lf 96768164659336)) (lf 7449862223) (lf 9445854497302812229816)) (node (node (lf 117110136283269) (lf 131955623329876) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416605713) (lf 792710507210866700) (lf 35737416605713) (lf 35737416605713)) (lf 66526426865689) (lf 3309863)) (node (node (lf 837756402579759250) (lf 136355548954736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115739) (lf 1071961177267748926) (lf 34638576115739) (lf 34638576115739)) (lf 15369789603) (lf 123155503644696)) (node (node (lf 106113677893777) (lf 137998776467478) (lf 106113677893777) (lf 106113677893777)) (lf 11953940565910645915652) (lf 132507192058063) (lf 8264952087519248678956))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1130496975293464602) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 1080995317645164718)) (node (node (lf 1216014783430770704) (lf 136351522422836) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3959791659) (lf 1130525564072607792) (lf 3959791659) (lf 3959791659)) (lf 16040714439) (lf 2105595)) (node (node (lf 7822230220957683957892) (lf 131956025983066) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333678096) (lf 828744804740546580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14564368537) (lf 3178801)) (node (node (lf 1286173) (lf 1130491476527284232) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 1071965575314260038) (lf 32438948806682) (lf 32438948806682)) (lf 57731139018789) (lf 1245208))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 138001058627616) (lf 15235063971) (lf 15235063971)) (lf 15503777987) (lf 140753663525040)) (node (node (lf 3288604689) (lf 8265123232001670463546) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 138001460822078) (lf 26941055082509) (lf 26941055082509)) (lf 1794259) (lf 3219847)) (node (node (lf 48929945329673) (lf 1966192) (lf 48929945329673) (lf 48929945329673)) (node (lf 8855301943827497320592) (lf 855785094336987158) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033282596890) (lf 3342663)) (node (node (lf 87971467575436) (lf 1130488178260787212) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405471) (lf 1071975465952673872) (lf 106115691405471) (lf 106115691405471)) (lf 65428391780423) (lf 8412490002516081475612))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 137999715794980) (lf 12148121765) (lf 12148121765)) (lf 119860593524939) (lf 2056419)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (node (lf 1062944631225090188) (lf 138003608223824) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311307415701) (lf 3260685)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557064724) (lf 7969849211738563002400) (lf 3557064724) (lf 3557064724)) (lf 123710025195727) (lf 3318163)) (node (node (lf 12819112095) (lf 1130491477332590612) (lf 12819112095) (lf 12819112095)) (lf 106115691323553) (lf 62129454243941) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 112162266251316) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508069) (lf 1130500274902138922) (lf 12416508069) (lf 12416508069)) (lf 129756131000460) (lf 2040055)) (node (node (lf 117108525670547) (lf 131954281152576) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 828753600028393480) (lf 16040468655) (lf 16040468655)) (lf 16577716375) (lf 3293467)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115288703129) (lf 855785095679164458) (lf 106115288703129) (lf 106115288703129)) (lf 140752589668568) (lf 94568200896536)) (node (node (lf 87046200935750735069642768) (lf 1130494776001740822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13624713411) (lf 15906480301) (lf 123155772080156)))) (node (node (node (node (lf 548899) (lf 105564659515436) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 1130511268944838682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1026937276964839618) (lf 62129856913457)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 138001998348358) (lf 102816082665643) (lf 102816082665643)) (lf 12396644407632502292496) (lf 2007277)) (node (node (lf 10268893331) (lf 126458870415456) (lf 10268893331) (lf 10268893331)) (node (lf 16174686383) (lf 828750302298767380) (lf 16174686383) (lf 16174686383)) (lf 136904298930389) (lf 3244351)) (node (node (lf 18143888187405) (lf 1130500272620437512) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 12348883024) (lf 102816351084699) (lf 102816351084699)) (lf 125909316706469) (lf 119856968712216))) (node (node (node (lf 4630618117) (lf 8412724198492798189612) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 1130514567882424352) (lf 12013887651) (lf 12013887651)) (lf 50032947060803) (lf 811091)) (node (node (lf 10805715085) (lf 123157785346106) (lf 10805715085) (lf 10805715085)) (node (lf 26391299260428) (lf 1130525565414785092) (lf 26391299260428) (lf 26391299260428)) (lf 14698569875) (lf 3293443)) (node (node (lf 101715094462613) (lf 119860458373196) (lf 101715094462613) (lf 101715094462613)) (node (lf 483379) (lf 1071957876451164182) (lf 483379) (lf 483379)) (lf 1126021967331868874) (lf 3178833)) (node (node (lf 2214846491) (lf 1130496974353940492) (lf 2214846491) (lf 2214846491)) (lf 864796144299262110) (lf 131407143526599) (lf 98966515908636))) (node (node (node (lf 1188963496839159812) (lf 112162266251316) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15369412773) (lf 1130496976098770982) (lf 15369412773) (lf 15369412773)) (lf 44535388921925) (lf 1859763)) (node (node (lf 14161240211) (lf 8265060184905422045248) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 138003608305758) (lf 3288719399) (lf 3288719399)) (lf 1098995421161226388) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319124) (lf 828753601907441700) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14967070927) (lf 3309935)) (node (node (lf 14966579355) (lf 1130500273425743892) (lf 14966579355) (lf 14966579355)) (lf 141300197630113) (lf 7449894955) (lf 131951865233436))) (node (node (node (lf 112710479093893) (lf 8265123228703135580212) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508041) (lf 1130512369530224682) (lf 12416508041) (lf 12416508041)) (lf 6376005711) (lf 66528373178456)) (node (node (lf 117108525703317) (lf 131955086458956) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 101164197412872) (lf 12819226791) (lf 12819226791)) (lf 1108007568621060246) (lf 3244321)) (node (node (lf 120407194837147) (lf 8855473108646722584676) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 101166881767472) (lf 136901614280857) (lf 136901614280857)) (lf 140752589619360) (lf 9150422813661565763608)) (node (node (lf 106113677910173) (lf 1130507970141470742) (lf 106113677910173) (lf 106113677910173)) (lf 14161633475) (lf 7584211023) (lf 8855473069064303984668)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 1130522264061280282) (lf 2617548835) (lf 2617548835)) (lf 1026937276964839556) (lf 62129789599792)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 138003608961118) (lf 95669055742114) (lf 95669055742114)) (lf 12396716473473078755344) (lf 17249018049)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 828753600833699860) (lf 16174686381) (lf 16174686381)) (lf 1117015867454554264) (lf 3195205)) (node (node (lf 15944663597068) (lf 1130514566271811592) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126002723126591642) (lf 1071975470918910040) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9003074083391570215076) (lf 125354526933016))) (node (node (node (lf 9463472261) (lf 8855473077860397006892) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 1130534359092019232) (lf 55528894341157) (lf 55528894341157)) (lf 6107521091) (lf 2023669)) (node (node (lf 11879587985) (lf 8855473085556978401338) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1130525565549002822) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 3211529)) (node (node (lf 101715094462601) (lf 125358016593996) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 828753601639006240) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 3342673)) (node (node (lf 2080595991) (lf 1130511268005314572) (lf 2080595991) (lf 2080595991)) (lf 35738356162593) (lf 135805726941351) (lf 98966515908636))) (node (node (node (lf 83572548509828) (lf 125356405981236) (lf 83572548509828) (lf 83572548509828)) (node (lf 125905692565637) (lf 1130507971215212582) (lf 125905692565637) (lf 125905692565637)) (lf 43985633099788) (lf 2007269)) (node (node (lf 29139004497941) (lf 8265123235300205346880) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 666607517010395144) (lf 4228243499) (lf 4228243499)) (lf 14967054535) (lf 3326223)) (node (node (lf 7969822190145161560200) (lf 123159932829786) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228276263) (lf 882806693175001126) (lf 4228276263) (lf 4228276263)) (lf 53332690018385) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 1130512368053829652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231053472) (lf 7382777898) (lf 8486421093999130017820))) (node (node (node (lf 918820095555379332) (lf 9150593965840568942644) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589961) (lf 1130525563669954602) (lf 12416589961) (lf 12416589961)) (lf 7449731147) (lf 141303956299993)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 7010456379322219577356) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3162407)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622809) (lf 909831590682116158) (lf 16711622809) (lf 16711622809)) (lf 843875) (lf 9150449835259330035736)) (node (node (lf 88521223381137) (lf 137998776270870) (lf 88521223381137) (lf 88521223381137)) (lf 55531042086981) (lf 7449927759) (lf 7084360466799689891884)))) (node (node (node (node (lf 106663500726404) (lf 136350985551916) (lf 106663500726404) (lf 106663500726404)) (node (lf 6644097059) (lf 1130493677161185312) (lf 6644097059) (lf 6644097059)) (lf 179227241013314) (lf 1153054011731837104)) (node (node (lf 5435957261) (lf 8043699252721969889338) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1130514569895690302) (lf 1417261) (lf 1417261)) (lf 1745107) (lf 1157561459784024256)) (node (node (lf 48930482233367) (lf 131956831289446) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953460881) (lf 828750302432985110) (lf 12953460881) (lf 12953460881)) (lf 52232909840411) (lf 3211591)) (node (node (lf 86322065875085) (lf 137997836943368) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592303) (lf 8191327250706466537534) (lf 4362592303) (lf 4362592303)) (lf 61029942616103) (lf 6641602571436743295004))) (node (node (node (lf 10000375941) (lf 7084387492795500675124) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 138001058660388) (lf 12148056227) (lf 12148056227)) (lf 120410282221763) (lf 2056439)) (node (node (lf 1812127763) (lf 112163071557696) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 1130522267282505802) (lf 130303739076749) (lf 130303739076749)) (lf 48384216432660) (lf 3326217)) (node (node (lf 101715631349909) (lf 136353133035596) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 972878685319921696) (lf 29140480991253) (lf 29140480991253)) (lf 12913153249393756454942) (lf 3162463)) (node (node (lf 6375596055) (lf 1130525561656688652) (lf 6375596055) (lf 6375596055)) (lf 35738289045536) (lf 1071983720075411622) (lf 105563585773596))) (node (node (node (lf 9887652997286160605188) (lf 1474612) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15503515811) (lf 1130522264866586662) (lf 15503515811) (lf 15503515811)) (lf 130305886822541) (lf 8121147495)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 7969669054559328321544) (lf 7449600047) (lf 7449600047)) (lf 14967005383) (lf 3162395)) (node (node (lf 50031738740763) (lf 131956025983066) (lf 50031738740763) (lf 50031738740763)) (node (lf 7986470935) (lf 972878685722574886) (lf 7986470935) (lf 7986470935)) (lf 53332220182560) (lf 85772107743256)) (node (node (lf 53330676293661) (lf 1130534358286712852) (lf 53330676293661) (lf 53330676293661)) (lf 5033730115) (lf 16175177933) (lf 119857237147676))) (node (node (node (lf 253969) (lf 125356405981236) (lf 253969) (lf 253969)) (node (lf 101166211170440) (lf 1130507971886301232) (lf 101166211170440) (lf 101166211170440)) (lf 13893198023) (lf 1121531563521802424)) (node (node (lf 6641530511650192507012) (lf 136353669906516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 855785093665898508) (lf 62126769446957) (lf 62126769446957)) (lf 66526963769369) (lf 3195179)) (node (node (lf 981871590655615122) (lf 1130480481410842632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 107764488208452) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 125354526933016)) (node (node (lf 123705863938193) (lf 1130534358420930582) (lf 123705863938193) (lf 123705863938193)) (lf 11953940565911115702276) (lf 132507192058031) (lf 8412526040109193527340))))) (node (node (node (node (node (lf 548869) (lf 7527109346167288709164) (lf 548869) (lf 548869)) (node (lf 7084274890716363292816) (lf 1130500273828397082) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747289221) (lf 131407076245678)) (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (node (lf 3959808043) (lf 138000521297968) (lf 3959808043) (lf 3959808043)) (lf 16040845519) (lf 2056429)) (node (node (lf 7822230220957885309060) (lf 136354072559706) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 675621313334919188) (lf 11879702701) (lf 11879702701)) (lf 16711950553) (lf 3244337)) (node (node (lf 18143888236565) (lf 1130493675550572552) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 111063023091786) (lf 105015911276715) (lf 105015911276715)) (lf 57181383442500) (lf 8855355973274968883224))) (node (node (node (lf 4630585349) (lf 8412697176895033917484) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1130507970812559392) (lf 11476983971) (lf 11476983971)) (lf 15503843527) (lf 974947)) (node (node (lf 5436088337) (lf 9150566947541339553850) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309604) (lf 1130534361105285182) (lf 26391299309604) (lf 26391299309604)) (lf 1728707) (lf 3227907)) (node (node (lf 48930482233353) (lf 2031736) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466419) (lf 101165136740374) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3162443)) (node (node (lf 86321998758028) (lf 1130491476795719692) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299262110) (lf 1071975465952804952) (lf 864796144299262110) (lf 864796144299262110)) (lf 65428391780391) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 7527136372163099492404) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 1130525563267301412) (lf 11611185285) (lf 11611185285)) (lf 119860459299010) (lf 2056403)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 16845176912) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1098997070630109380) (lf 3293453)) (node (node (lf 119307817394313) (lf 8486529211176512684116) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 8191210140623480274976) (lf 99517816152213) (lf 99517816152213)) (lf 123710025195679) (lf 3342687)) (node (node (lf 14966595743) (lf 1130493676355878932) (lf 14966595743) (lf 14966595743)) (lf 141300197744817) (lf 66527500755045) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 8265096207105371308084) (lf 112710479126669) (lf 112710479126669)) (node (lf 11208532105) (lf 138001058709546) (lf 11208532105) (lf 11208532105)) (lf 1695823) (lf 2023655)) (node (node (lf 117110136283283) (lf 136352327729216) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 855785093397463048) (lf 11745452199) (lf 11745452199)) (lf 16577519767) (lf 3326235)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 136902151184565) (lf 101166478917674) (lf 136902151184565) (lf 136902151184565)) (lf 123709958062240) (lf 98966247473176)) (node (node (lf 87046201075363972919820304) (lf 1130496975025029142) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14161584323) (lf 1080994217999302828) (lf 8486529180390187106332)))) (node (node (node (node (lf 1161964990027153412) (lf 8043645201829859950636) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8265006124671624741008) (lf 1130512368456482842) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 954875284410613892) (lf 62129856716849)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 138002266783818) (lf 102815948431523) (lf 102815948431523)) (lf 12396716465226540220432) (lf 140754267570412)) (node (node (lf 10671562903) (lf 131956428636256) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 7010483405318030360596) (lf 132504104607919) (lf 132504104607919)) (lf 123709622493337) (lf 3277119)) (node (node (lf 144131132739452940) (lf 138001058430984) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1126004372998078634) (lf 130854232637520) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1099008066820260036) (lf 8412724187497681911832))) (node (node (node (lf 2483200005) (lf 9150593961442522431532) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 137999447359520) (lf 15235113123) (lf 15235113123)) (lf 6107537483) (lf 811059)) (node (node (lf 11879456909) (lf 8486529196882861523002) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1130534361507938372) (lf 97318390292645) (lf 97318390292645)) (lf 1744981) (lf 3318163)) (node (node (lf 119307280507029) (lf 8412724216084984234060) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 7010483408616565243930) (lf 12550840499) (lf 12550840499)) (lf 1126021967331868826) (lf 3211601)) (node (node (lf 2214846487) (lf 1130500272888872972) (lf 2214846487) (lf 2214846487)) (lf 105565935485086) (lf 131407143526567) (lf 8264952078723155656732))) (node (node (node (lf 145136608681988) (lf 116560312827956) (lf 145136608681988) (lf 145136608681988)) (node (lf 15369281669) (lf 1130500274633703462) (lf 15369281669) (lf 15369281669)) (lf 44535388921869) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 9150503900445091135552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1130534363252768862) (lf 4228259887) (lf 4228259887)) (lf 1098997070629994644) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 131955623329876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9002839869819446395028) (lf 828755801064947750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967070879) (lf 3342703)) (node (node (lf 12819095703) (lf 138001058529300) (lf 12819095703) (lf 12819095703)) (lf 869299194036617376) (lf 7449698347) (lf 1277980))) (node (node (node (lf 112711552835717) (lf 9150566944242804670516) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589989) (lf 1130514568553513002) (lf 12416589989) (lf 12416589989)) (lf 7449747535) (lf 8121139304)) (node (node (lf 99516071190661) (lf 136353133035596) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 1071957875511640072) (lf 16040452263) (lf 16040452263)) (lf 1108004269683425430) (lf 3277089)) (node (node (lf 102814874558611) (lf 9150621013826612281444) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 972874282441506864) (lf 12953526425) (lf 12953526425)) (lf 1859683) (lf 102264782405656)) (node (node (lf 123705863954589) (lf 1130511268676403222) (lf 123705863954589) (lf 123705863954589)) (lf 15235375299) (lf 7584210991) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1130525562596212762) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 132507192107185)) (node (node (lf 1140957193) (lf 131953878499386) (lf 1140957193) (lf 1140957193)) (node (lf 102266259734699) (lf 138004682702958) (lf 102266259734699) (lf 102266259734699)) (lf 1728595) (lf 17248952545)) (node (node (lf 13745439023113) (lf 131956697071716) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766673) (lf 855785094202769428) (lf 106114751766673) (lf 106114751766673)) (lf 1794139) (lf 3227973)) (node (node (lf 17594132365324) (lf 137997836746760) (lf 17594132365324) (lf 17594132365324)) (node (lf 9224227823600260169882) (lf 130854232637544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1099008066820014244) (lf 8855473066865280729112))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 1130494776941264932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12175256455500821782594) (lf 2056437)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (node (lf 130303739125901) (lf 138001997692998) (lf 130303739125901) (lf 130303739125901)) (lf 48384216547396) (lf 3227913)) (node (node (lf 119307280507017) (lf 8855473095452583051340) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 747685504442744864) (lf 12550824083) (lf 12550824083)) (lf 53332690034767) (lf 3178841)) (node (node (lf 4228112411) (lf 1130512367516958732) (lf 4228112411) (lf 4228112411)) (lf 35738289045536) (lf 131407143297191) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (node (lf 125906229436549) (lf 1130512369261789222) (lf 125906229436549) (lf 125906229436549)) (lf 42336164282380) (lf 2007253)) (node (node (lf 46731190542357) (lf 119859653066816) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 7969660047360073564168) (lf 7449468971) (lf 7449468971)) (lf 16577716441) (lf 3162391)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 4228276247) (lf 891813892429758502) (lf 4228276247) (lf 4228276247)) (lf 53332690018337) (lf 85772107743256)) (node (node (lf 1318945) (lf 1130514567077117972) (lf 1318945) (lf 1318945)) (lf 1153027619828400288) (lf 7382581290) (lf 9150503880653881835548))) (node (node (node (lf 918828891648401540) (lf 123157382692916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 828759099600830600) (lf 138000118644778) (lf 828759099600830600) (lf 828759099600830600)) (lf 6375989319) (lf 1153058410315284696)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622125) (lf 7010483400919983849484) (lf 35737416622125) (lf 35737416622125)) (lf 66526963769429) (lf 3227943)) (node (node (lf 120409073901723) (lf 131956831289446) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120764056) (lf 972881985465417790) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15504023779) (lf 105563317338136)) (node (node (lf 106113677893785) (lf 1130522263792844822) (lf 106113677893785) (lf 106113677893785)) (lf 11953868503918561476612) (lf 7449927727) (lf 98967589650476)))) (node (node (node (node (lf 1089541) (lf 1409068) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 1130494776672829472) (lf 11208532131) (lf 11208532131)) (lf 179227241070663) (lf 132507124990128)) (node (node (lf 2214731785) (lf 112162668904506) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 138001460625470) (lf 26941055131685) (lf 26941055131685)) (lf 14698586323) (lf 3162371)) (node (node (lf 48929945346057) (lf 136354877866086) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174817457) (lf 720658409120333846) (lf 16174817457) (lf 16174817457)) (lf 50033349713947) (lf 3227975)) (node (node (lf 88521223348365) (lf 1130534357481406472) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 972885277557784644) (lf 4228341807) (lf 4228341807)) (lf 57731273252903) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 102266661453876) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 1130507971080994852) (lf 15369281699) (lf 15369281699)) (lf 981897982156300482) (lf 2023651)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 1130525565817438282) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311307530437) (lf 3178765)) (node (node (lf 119307817394325) (lf 119860995244116) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557179428) (lf 101165808025632) (lf 3557179428) (lf 3557179428)) (lf 1576312652513787934) (lf 3211615)) (node (node (lf 6375858207) (lf 1130534357749841932) (lf 6375858207) (lf 6375858207)) (lf 4362469408) (lf 1108012517094375590) (lf 8043645193033766928412))) (node (node (node (lf 9887797112474236461060) (lf 8265060178308352278580) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15503581351) (lf 1130525563401519142) (lf 15503581351) (lf 15503581351)) (lf 129756131049668) (lf 991351)) (node (node (lf 99516071190675) (lf 9150611986836148224064) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 828750301493461000) (lf 11879702699) (lf 11879702699)) (lf 14967005335) (lf 3195163)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (node (lf 64875347197990) (lf 999900283486847014) (lf 64875347197990) (lf 64875347197990)) (lf 123710025179297) (lf 94568200896536)) (node (node (lf 53330676293657) (lf 1130488178931875862) (lf 53330676293657) (lf 53330676293657)) (lf 5570601027) (lf 16175177901) (lf 8412724189696705167388))) (node (node (node (lf 385055) (lf 8855473082258443518004) (lf 385055) (lf 385055)) (node (lf 101166882275464) (lf 1130512369932877872) (lf 101166882275464) (lf 101166882275464)) (lf 14966972619) (lf 1153058410180837560)) (node (node (lf 7822122132367603810436) (lf 1736788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215908654132681342992) (lf 101164465651724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1549291054346960920) (lf 3244331)) (node (node (lf 981886983952629915) (lf 1130484879457419272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 972885284000301124) (lf 32439015923739) (lf 32439015923739)) (lf 15504007331) (lf 126454038577176)) (node (node (lf 123708011454621) (lf 1130491477735243802) (lf 123708011454621) (lf 123708011454621)) (lf 117111747289283) (lf 131957436235982) (lf 9150395803058917769260))))) (node (node (node (node (node (lf 286739) (lf 8043618180232095678508) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 138001058578458) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125907840311429) (lf 1974385)) (node (node (lf 1433745) (lf 8043645209526441345082) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 1130534360165761072) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1071978770998051014) (lf 2105589)) (node (node (lf 1237015) (lf 1785946) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 7969669061156398088212) (lf 132503030849709) (lf 132503030849709)) (lf 15101272217) (lf 3260721)) (node (node (lf 18143888236557) (lf 1130494775062216712) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 972888582535184458) (lf 105015911276699) (lf 105015911276699)) (lf 57181383442468) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 9150566939844758159404) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1130511269347491872) (lf 12013854883) (lf 12013854883)) (lf 126457663250626) (lf 974931)) (node (node (lf 5436219409) (lf 119859250413626) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309580) (lf 1130512371275055172) (lf 26391299309580) (lf 26391299309580)) (lf 1728659) (lf 3252619)) (node (node (lf 88520954929301) (lf 116561923440716) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 972878684648833046) (lf 434227) (lf 434227)) (lf 122610245001371) (lf 3195211)) (node (node (lf 87971467526284) (lf 1130493675819008012) (lf 87971467526284) (lf 87971467526284)) (lf 105565935583406) (lf 61029808136231) (lf 9150359765465805717532))) (node (node (node (lf 1122313) (lf 9150449850652492824628) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 137999715991588) (lf 15369347237) (lf 15369347237)) (lf 119860593516738) (lf 2056371)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 138004682096720) (lf 1433647) (lf 1433647)) (lf 1098997070630109332) (lf 3326221)) (node (node (lf 119309428072601) (lf 9150611997831264501844) (lf 119309428072601) (lf 119309428072601)) (node (lf 101716973625493) (lf 855771897110446112) (lf 101716973625493) (lf 101716973625493)) (lf 15101321423) (lf 3211631)) (node (node (lf 10671579287) (lf 1130494775867523092) (lf 10671579287) (lf 10671579287)) (lf 141300197744801) (lf 66528037642343) (lf 125354795368476))) (node (node (node (lf 112711552868493) (lf 9150539922645040398388) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589991) (lf 1130507971483648042) (lf 12416589991) (lf 12416589991)) (lf 5436465227) (lf 2039929)) (node (node (lf 86321931657349) (lf 123158993305676) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 101164197216264) (lf 12819226795) (lf 12819226795)) (lf 1108007568621060294) (lf 3178785)) (node (node (lf 87421711769747) (lf 131956428636256) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 972878685991010346) (lf 12416622745) (lf 12416622745)) (lf 1153045214564909216) (lf 98966247473176)) (node (node (lf 87046201075363972919787536) (lf 1130500273559961622) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 15235326147) (lf 1957999) (lf 9150611967044938924060)))) (node (node (node (node (lf 1204357) (lf 9150449846254446313516) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 1130514567479771162) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1026932878448541828) (lf 62129454063665)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 16845832272) (lf 102816082649251) (lf 102816082649251)) (lf 101553901350691461298487312) (lf 17249018097)) (node (node (lf 86871620378770) (lf 136354475212896) (lf 86871620378770) (lf 86871620378770)) (node (lf 12953460909) (lf 720657309608706068) (lf 12953460909) (lf 12953460909)) (lf 136903762026649) (lf 3350935)) (node (node (lf 17594132414484) (lf 1130507969201946632) (lf 17594132414484) (lf 17594132414484)) (node (lf 1126004372998078618) (lf 999917876880851032) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1099008066820260004) (lf 9150593950447406153752))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1130525562998865952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214723) (lf 679987)) (node (node (lf 10805715081) (lf 8855464078357723643962) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1130514570432561222) (lf 97318390292621) (lf 97318390292621)) (lf 48933972369429) (lf 3350935)) (node (node (lf 88520954929289) (lf 9150593979034708475980) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170915) (lf 828753601236353050) (lf 12148170915) (lf 12148170915)) (lf 1126021967331803290) (lf 3244369)) (node (node (lf 4228128799) (lf 138001058463756) (lf 4228128799) (lf 4228128799)) (lf 105015844126878) (lf 127008828350631) (lf 8412526031313100505116))) (node (node (node (lf 145137145610249) (lf 119858847760436) (lf 145137145610249) (lf 145137145610249)) (node (lf 99517413499013) (lf 134702523793446) (lf 99517413499013) (lf 99517413499013)) (lf 44535388872717) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 112163071557696) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 138004682096744) (lf 7449485359) (lf 7449485359)) (lf 14967054547) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 136353669906516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1098977826827436180) (lf 828759099599880230) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1008928926708908190) (lf 3252619)) (node (node (lf 14966579351) (lf 1130507970007253012) (lf 14966579351) (lf 14966579351)) (lf 1153027620231119024) (lf 6644391979) (lf 8265060165114212745244))) (node (node (node (lf 112711552966797) (lf 119858847760436) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 138000118448170) (lf 11879620745) (lf 11879620745)) (lf 5302214727) (lf 8121139288)) (node (node (lf 117108257235077) (lf 1671244) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 6124985642184786214924) (lf 16040583343) (lf 16040583343)) (lf 1108007568620961942) (lf 3326241)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 972874283515314224) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 105563317338136)) (node (node (lf 106113677910169) (lf 1130512368188047382) (lf 106113677910169) (lf 106113677910169)) (lf 8338874188302428700867) (lf 62129856897103) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 137999044902938) (lf 2886000675) (lf 2886000675)) (lf 179225630400578) (lf 141303419363505)) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 102266125508770) (lf 1130511271360757822) (lf 102266125508770) (lf 102266125508770)) (lf 6107603027) (lf 17248952513)) (node (node (lf 48929945346069) (lf 136354743648356) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607917) (lf 101165002522644) (lf 132504104607917) (lf 132504104607917)) (lf 52232909905995) (lf 3342661)) (node (node (lf 88521223397525) (lf 1130522262853320712) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 972881979022901310) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 131951596797976))) (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1130496975964553252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 113813212455107) (lf 2007251)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 1130534361642156102) (lf 97318390243469) (lf 97318390243469)) (lf 48384216547348) (lf 3260681)) (node (node (lf 119309428007063) (lf 126457528238156) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 7010555469509138186272) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332690034719) (lf 3227993)) (node (node (lf 6375596059) (lf 1130514566540247052) (lf 6375596059) (lf 6375596059)) (lf 4362584112) (lf 1108016365720846534) (lf 8043618171436002656284))) (node (node (node (lf 42333143932933) (lf 131953475846196) (lf 42333143932933) (lf 42333143932933)) (node (lf 8412526040113556504708) (lf 1130514568285077542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713566560397) (lf 2007221)) (node (node (lf 46732801155093) (lf 8412724209487914467392) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 828744803935240200) (lf 4228243495) (lf 4228243495)) (lf 14967054487) (lf 3227927)) (node (node (lf 50029725442067) (lf 8855473103149164445786) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228177943) (lf 909828290939273254) (lf 4228177943) (lf 4228177943)) (lf 53332689952801) (lf 8412417942723020161048)) (node (node (lf 35736342732825) (lf 137998642053140) (lf 35736342732825) (lf 35736342732825)) (lf 1597507) (lf 6577274922) (lf 112160655638556))) (node (node (node (lf 918828892453732493) (lf 8486529193584326639668) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882275492) (lf 1130534359763107882) (lf 101166882275492) (lf 101166882275492)) (lf 7449731143) (lf 1153058410315284664)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 828753600296828940) (lf 62126769446959) (lf 62126769446959)) (lf 53332287332377) (lf 3260711)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 104465953521726) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 116558433779736)) (node (node (lf 123705863938201) (lf 1130525562327777302) (lf 123705863938201) (lf 123705863938201)) (lf 11953940561512599404548) (lf 13503521126143398363182) (lf 7527082324569524437036)))) (node (node (node (node (lf 872488965) (lf 112161729380396) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 1130496975696117792) (lf 11476967587) (lf 11476967587)) (lf 1468229558850871362) (lf 1153054011731837104)) (node (node (lf 3288473609) (lf 9150539925943575281722) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 1130522266477199422) (lf 26941055131661) (lf 26941055131661)) (lf 14295916739) (lf 3187075)) (node (node (lf 18143619751945) (lf 1884262) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686353) (lf 7969714098252183502870) (lf 16174686353) (lf 16174686353)) (lf 51683154083914) (lf 3260743)) (node (node (lf 720662262378037388) (lf 1130484879725854732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893935505438) (lf 8781623064364780814404) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 61029808365639) (lf 7527046286976412385308))) (node (node (node (lf 13221601413) (lf 8412553066105004310580) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 1130512369127571492) (lf 125905692565667) (lf 125905692565667)) (lf 981897982156300482) (lf 2023635)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907620) (lf 138002266128458) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 119311307530389) (lf 3195149)) (node (node (lf 119307280490633) (lf 8412724220483030745172) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557179412) (lf 1071957877122252832) (lf 3557179412) (lf 3557179412)) (lf 1576312102422429726) (lf 3244383)) (node (node (lf 10805829787) (lf 1130485979774369812) (lf 10805829787) (lf 10805829787)) (lf 106115691389105) (lf 1108016365720617126) (lf 8412580074508629049372))) (node (node (node (lf 9887797121270329483268) (lf 8412634130898297126964) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 126455515504802) (lf 137999850209318) (lf 126455515504802) (lf 126455515504802)) (lf 112713499443340) (lf 974951)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 720650712538939400) (lf 11879702695) (lf 11879702695)) (lf 16577716423) (lf 3244315)) (node (node (lf 10404224882845128286226) (lf 8486529217773582450784) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 64875347197974) (lf 101166210678822) (lf 64875347197974) (lf 64875347197974)) (lf 141302345490593) (lf 8412490000317058220056)) (node (node (lf 53330676293649) (lf 1130491477466808342) (lf 53330676293649) (lf 53330676293649)) (lf 5033746499) (lf 15906676941) (lf 8486511165991677591580))) (node (node (node (lf 647199) (lf 126455917625396) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 1130514568956166192) (lf 101166882259080) (lf 101166882259080)) (lf 16040714443) (lf 2056411)) (node (node (lf 7822230220957885309074) (lf 123159932829786) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124826914795126800) (lf 972878683977744396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101272277) (lf 3309867)) (node (node (lf 981886983818403986) (lf 1130485978969063432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820293674) (lf 107764488405060) (lf 34088820293674) (lf 34088820293674)) (lf 1035953273856082082) (lf 131951596797976)) (node (node (lf 106113677861009) (lf 1130493676758532122) (lf 106113677861009) (lf 106113677861009)) (lf 125907840311491) (lf 131957436235950) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p32357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60c0c2807100762712656c023013a0464642c049189f020c622cc450d611b6e14282eb0db6313c65581c303a206a4340867f0c8618ec1d3825f076216dc6018c849957070c0e881a914c629cc50f82cf08f2028c04186c90d3e1c0c1678681074e0ec41818ca98c1629d2370c7490dc1313e00a8c630032004434282eb0db60afc14286810cfe0e9c61b83af076201c404681a903a207340e18183088e32146274ca78b9a27c2642c5cd18d5313e62789e498d70b5453f8a4114562af414e80a308f2312a627ca1f14c6280c5398a6d01460b3c05d84790a36321236dc681194d0a163428681050a1b6c62782eb18d60afc653c2250531328e2cb841e98f31a0463c4c4f8db60a143428681194606a46278a3318fe0afc652c2e7075d328e6518a8718d71a0463583a699471b6c530828505361a1417982bf05ce328c65080a3146631dc54a4ca385ce30dc2328c3b012207445664ca185961a0464fcc4b193b0ec41d34c9b85d60eba36dca950db6314c51946db8db60a1415b8a87056629dc164829b0d02313c1d383b118d132660cc8c548db726f41428c9518fe28cc04b86850db629dc1618c9903a207340e48acd13f6286464e81191935327661d8c4f18de020c168826114c132661428c9505c21a0464c4c9b84de267264ccc6b0755325e3a986dc8db726f41428c9518fe28cc04b8c4f05c20a6c340867f055a0a645248015003200a46318a19030e016c35e869f0db6325c1d5808d03a207342238acd13f62b0405d851b02c1325e1428c6b192b1a1434082c1058a0b9c6484c93858a324610f829897ab112433f8c0308ae2adc5568ac708d20f646468acd08fa153c2a88bd4991f1d4438c4c8d88d206dc645c0830d9a3226353871d082d321e36e87530d9532160b08c838dba1a8c640c6cb010531fe0e1868105c20f0c1d54285850a2a5263ec6e703c531be05d8c6e98f731143734c558d0219fc0be42858d02315463b8285150e31e61df83a698ef1a040e183c107550a1662b8a77050a0a745248c55146609c44ce80a3189e0b2463381d1039a072456689fb143230ec63ac11918e702ec638c08318df1b34636c6a70dae0422631c1c9186131561428c5714ee1a04043808b05c22a1c14e829f149226f401e807103060e9c1d883c114663154138899c98ab3154088811f0232276c4fd8c61817a043a62ac0a3189e07843758c418d4e1ad402746a98db21d2437b42858d021aa414283a68d5319fc62a8c5714ee191431d808503a207340e481c3159a27ec50c80bb18823182142c681075e0ec462b8a770cfe1a046318807050a3154043808f05c22a1c3548a3307822a52635c3bf1529318e62d83b118c6315434083af058e0b845438c6998862b1a633c681075d31962b885d098c719fc322863b03a207340e48acd1432146c630cac118bf300c2784c5d8df2020c35686d098b71a041d34c598d0219fc6264c578d020b9c14a4c55989e28cc54a8c538d0231461e083a6989f06a4340867f035606b44fd8a19189b03140c04c4b85fa31260418c478e0631163a886c8988719fc05382fd0e061a7c364808308ce11a461c46a98d0219fc05182fd0e061c1c34f86a90d921bb40418c3b159a153c2a881e5030630fc0be8a18988328645198c3f18761a0433f851b100e0a140b086dd0d461b2c04180a5158d30fe0c18185030e276c4de8c3d807601c261dc67f08ea11c461ccab718062b0261bc681186b021404383ae9867092c6004c318d0219fc0c04c2f8c8a18ec213848109d50ea6321863b0b710e9e1d4808b074d30b634082ef0c0a02341d542298caa140433c4227844e08a43274c2b86360f52614c159031d309e328868f0ced3096328868f0ce9308e111801a983f194424d8501183d308624b8520983b03a460e4c1f81ee131a60ec651065a0dac1a54c1b8caa126c28180eb098d30660ed83b8982f0d9c32a832d01e20d2a60ac6510ce9304e0fe856a86431a041c7839106660a4a186c321061a02422bfc015002e15fa608c06503f6068a2d4c22d05d20a4a24cc1f900ca068a1eec51f0b0a161c31383dd006216a41098498981f0b941494c0d8bbe100c22e4499892e12641fa800d0e221d4434e4c0b8ca61312604c00f002e1032603c38f0726087c602c2e705252f361f48bcc980711ec1f484469803195c1b0834897ff049c05e80fa8cfb1a4433e4bfd85fe2fee37987510e050e4e340839297f30224046820697ef19942134bf5815e04e40294bf382122fc638f8bef8e921b625f6c32d06912fae0e2854e84470884111864e89d31994274847b084d2fa623e844697cf198c33a4be5815e0704097820497c7186431182e3090a02425f0c63d0c9213aa5efc6930cf92f76330867a891f119c2474bdb815e07040978206828b02bc0a2805297b304f4289473b8ea21cea107c0bd01f90826107808504112f5e328867c97ab105c5e9c48b17a31c645e7c7510e552f3623d843e89df13bc31f84e89797264c28d89989793195c1258594978f081410386990d192f161f0842697871294253864d0c6e0d245e0c255177f090400d4bbd8cba13ec3374bbb85d20a525dcc5e30d192ede2168522976b032c0bd4bb38cba19ba5d8c49f0942006a5d7c66f0c520cf25d6c5eb0bda020a5d5c32b07320dfa5d4c22505ca097a5d3c2fb0549) (ReplayFast.packedGroup 6 0x20c36686a70dea314c4c4827114ea28dc2cd821304b1314e0d680830d9a1a9c37a86c90d3e1ac408c8049000629d42cd825892af314c689493598ae024c051809f0132287c4c489ab0286341a3f5cd191a260a1423986a310660b3c342829b192a1fac15f827114ea2624305809f189206a40d68cb71932287a3f5cc9505363464628828508e620cc36d86850d061a0433f86430c760b9c14c8ccb002a318c68d8ca1014627f430d85b91462182c2cd89570fd610b403789349a3706b40d989fc9a33314414284730d4620cc34085cd13ca0b9c14a829919960a6c00a89df18c6028c4ee81ab1941345e0c181609a270a146628ccb05ce34462e68a649a1f0a744d34bf5806a2fd2628c6db18a2294267bc0210091337e33f81b30376280452e8cdf18a9314636d868119ee314450e4cf7850a1b6c41986a313c611cc1678681014606b404186c90d3e1c0c52f860b1a1d332e3408cca8d4733dc3514c9f94ae169c55746a38d461b6c64f8d111a26295a68ac7530d7d312662482fe9a271b6c142867f180629542cc8a5e9a230a143518c9f0cfe166c6888c03157d34461428ab58b4e166c55a4d0f993a0c0a686c67f1402283c2d38c031419342e0538a5897b7340c5ed4c9f850a173464f4d09956213845614ceb936a13844dd4c9f839a3164351828510660b3c36d86810cfe292c50185a714d6300c2708d0914da29cc23981b701061b2434f8703074e0ec42f483028fcb00f403846a3839a31641428833059e1b6c33f87e5180613846758cf7149629cc5018a6d08f234242708a730d0206dc3518c9e9a13024c051809f0132287c4c48d0913551a8e0e684e114e6146c0db8c5905361a8c0418093013e02644c489ab186f340c3d846a385361b2c36686a30d4e1b7439386f504b2001c0058c3702c210d40c1844900b201dc4d54ceb839a1f9414288330db633aa684c12f1a0f00cc0294ced83fa0f52675c5cd09c219fc6018c59059e283c52b8abd19aa11e40db86f50d4e1b3404180a715711f9636d86430c7617043f28ceb0506341266bc68119ad33ae3f286db0c76190c2e081cd18b20a1441982cf0d0a1a0c6768a0119aa1bcc34f87030c3e2844053860d19d533b634287e51a0e33b436d863b0c86170414288330d06187c2e68d0918d619fc3f5806f0886023c6774d098d0219fc55c872314ae029c3068ca112ae056c4594bfd94ae264c66a809f17f9341e36d863b0c86170441a4ced906633b40538099137133b63f286db039a31644198ced050933fe36487510d79329601f80748fcb07343408ca519fd1ec601980708f4b1e943d882330fc9341634088b48fd71a0433f8957116605643f54d039a02014c0978129034134060198035034933fe14286db0c76190c2e088330d0a1a0c30f8a6f19fb183448d4cfb803e33ec02682590d62002c34f871908311c8e2398477155d1abe39180830d5e1b4a67dc6f30df21a7c35686b10e4232fa67cc6cd010533de0e68ce299eb32ec16786810cfe280c5358a6f131211dc30689571166056c679c0830d921b3434f86a70d621c7465fccbf009933c63a7871c99df07346334ced8c76190c2e086850d06187c6744ceb8d0222cc14182fe99d30b3c340867f19d211b4306895711660a0c17f87030d3e1b24379808319aa056c5004ce994b22ac466a84770df21ab4390841c99cf0964672c2110531336e5178c531525335610b8258999f138453e8cb98b4e3332419ccb91066262c04e8cd5144120ce36d8285199e338c53c8a4d14c61a1434186810c8618ec138861b0b722a1415f859b150218244198cd7850622ca667ccb9038628840528a80998b1a0c3408cc4999b0f7c20f4cb9850a334436d8a4d05b21a0465c808b0352020c36686a70dea2a142cd82590422085c14c8a629973333c36d8a4d050a338c5318ccd1972335a666c21705b2336c62c8a0519a20b6437a86f90d4e1ab43668721010606dc5418ccd1501338e3408ca499c3169c20c4cdd802a0a6266bccd105b21a0404186cd0d4e1bd41d782e714c6085c66d4cd58d0233541d34cb999c232e4669cc991441333e1428cd10db6293416c86810cfe32544d68c5714c60e9c66b8cdd19a6020c1d7808f19c2288466789e7197206ec62a8a8319bf07f42a74ccf842e0b6462c8cdf140a29f40db85a7150609646678a8099c306ac0d68a0518b2279a66fcc59140a06dc2708a8299bb085c16c86cd0d4e1bd466dc25919b3166c5424cd78d020e9c4d68097144233561e08a7899a706a40e18083012e2882668c67f08e611dc53f8c0314f9333e37c86ad0e42333623684e114fa32ae2d3841c8db71a0417586db03520eba635c60d0c162b1236dc28519561b6c175868118d6332e0e183ae98d71a0c3408cc505aa0bac340826304d60e9c1d783b103a207346358ccb199226944d089a7195a25ea665ca211472262c65689e699930a7c04c8cbc98d719fc239847908ee31ac663cc03156532ae36d8c9518ae0bac142868119560eba660c46d14dd0c0618080828db71b6c13186830d0233040e18cc587aa0e9a661c74f0dad33061758c6686031b4418086ad0e1132fe0028418997b0b3c6254cbb814e027c4ca46db85d61a0436d83ae997328140d989e6996f280c0d989e4996732cc51d4cb5833a30f2659c29d14c932c63a886d4995f)) (q (ReplayFast.packedGroup 6 0x368e1d983029b3b072c62c867f0c76191462f4d95811a022c33f8d951b3a368410e826304be2a342cb8c03088e2a2c1eb84189b43023433f8a411806111c6cd8a3e9b3f357c5328263146d36760e48d951946357c046867f1b3a29b443e8d9b088d328e046808b0cfe2a6c601844719462a626cecd95197e06fc0d4808d0cfe0b4c6568a2b1806111c5148d9b87ae105a6cacd5f197e06fc0e481a91b2a17345338a1f05b629941318d97995a28da6cacd951b2e165c6668d990b6a28fc1318a8a9b3329241318a949b2f0234045825f0c0a08745244d959abe32fc0df81c9035202340458d970c0a357c2cb8ccd0b6a2a645148d9514d5365e5528a3314ee36561698cac997f35740df81cb039231640d489e313be27ac4fb8d5f013a361c4f282d301061b2436687510e9e1ac438e8d9313e2173465f89fa9b270234045867f1806111c4f78ca380320f5c651825e997f023404586050b6a165c65f89ee9b23155c2484ce599ca287a6c7cce514e5363623c8c3a9b0328ac6018a289abb36046ae4c7b810631ec0f34d5d98b2072c4fb8d87039227ac16b81bf13be02740d4808d0cfe1a0404186c90ea21af46c689a1003e363c6ae89bf017e05fc0c1805d0892110c4f8844d13e5363e62c8d8d1342007c0e589f71b0e07244f582d7037e277c04e81a91909363662c81cb13ee361c0e489eb05ae06fc4ef809d0352020c36487510d6234b44df80211b17047c0244d89855e26826c3c67f08e211d44f88c0313dd36060df81c9011619fc34083571a5e289404e811900921ac435987510ea61b2435f8d8105960b4453d8a671a660abc14c829b1362005402d818302fd361605b81089b0711c40414d81839206fc512809d03962a840d480831aff11c423584751a7135f653d835713cd35ee34082e11a6932463408a391922298a6bccd79143135ae10f8d6a9af30dec53b4d77888e29fa38ac74f0e2935d610f82c09ae702f452342af8d020abc14a4d7199fe020a643c37b0106321c0af4d6f810612445e786c89adb0b8c30c4d31813a025450e8d31135135ae34082ad052d357608a8d5c9a7b190c31d8d3c93970dec0af49c5812a35aa4cfc01f004227144cf8d59139535ae02d804b1ad31a9c3604d559aaa020a6b3c6830d0a18626b2c123023a26fa6b1c1bf034d358616e82989abf1a041724d238cfe1a040be8c31017e069c02a8c591a4626fc6aec11f13bd356e399870f0d8d356605682b70fc90b9611282e505311aae3a186aa9aaf13c409884e6988b31140254d558e921b3a6a9c6830256049c1e84d51892e13e425b4d4f8da2020a6a6ca0918b227aa194c329067d352e2238a9a9a93120c2784d478d061a146624d45954a183454e4d438532299a6a0c329070534fe34083a7077e281a69ec5b90b7a120c3004d3b9512098c1338a3d053a29ea69ccc53153534de54d8473154934ce3408d329a6b07241d74d33852e0a5400a808b186134c60df8c9898b3071c62c4d2d8cfe1a046964d2f8cfe1a0400f80211362273c696c0bf033605fa695c47508e211ac6298a0e9a530bbc693c2e10781349617783ae996b02ac65a4d23823204544e18c99133d348650185cd141d2f2e5e589809a3f1a0c342848519893476321863b1a3716f43024d0f87be003266fc2f30d061a141e082ef18ce335e0468cc58c46180234fc47508e21a7a65ec0a90f6132de05f8c62987b021461e4c7798ee32dc4cf8185134532de0c58187138131de4e189fd031226925fec9c502262782523c1cd021d25ae0d48a1f035606b45018c5913c91e563ca8d0f135522ce08c804890fb19fc5368c0314d520ce1d883028fd7027c04c897a8f2b0a8c14f8a368d5b1bac353c74f0d691a8e2e68a568d3f295c6018a5487831a041d386a70db61fac52b828510661a8c34f8cb7149619fc6018a5508ee18ec32185c11a16278c34286830d020ec41e08a1d035a32f430d8a5f0506182c2cc88b28d3f19fc6018a5508ee278c68582cf0d0233141d381c319960ec40478cdf01061b2452c869f0c1a1c0c18146a78d460a1441982cf0cfe1e546628ccb011e0b9c43e8c03088e005c1eb8c630d4e27bc4f284770b4e335437c86ad0e421062353c67f18060b3c5328a8b140e085c23b85a70366096437a86a70d9a2a3c49ac0a7010521f63ca87eb15191e563f586a3050a20cc16786db0d0a1a0c321863b126a25ac138861b0b7221f44f88993157e182c2cd8795023228ac63b82e714da335c5fe487d84621a0433f8c03156a291c41a824318d622cc43e8c9586520cf2523c67f18062ad465b89750c1634141418a7492d71fac41986db050a1a1434186430c76186c2dc896b1482291c65b860b0b360afc51b8cd7106925ae32186350d0a163c13c8935192a346c65b82bf12d6182c2f48a75053a20d24b5c837053a0a8c53589ab14ea169c054803312d601d42c1845714d132de340867f196d346e10982cf0d0a327c55f8d1b04b220d430586f3057e1a7c173870319960bfc0518a2a992b19fc6018abf1a36182c41b8c951a0f02a46834d1b85360a7462b8a6c9a330f8c2314d13811a111a65bc2e7053200642238ca1811a0eba629c67f18a3300c55849578146027c4c147eb850a17343f549358d020db41d347eb9a32344c628828508e620cc16787eb18ae24d44ab8a1f035a) (ReplayFast.packedGroup 6 0xc046a181070116371c6e283b515121f9462d8aa5101a35f404f8bfa901b023404586010c0a19fc321863b0d0216f46018a9b0a36221c1898295101a0a0c5334c5b9a86041c0d4808b05b211e462b8d7d1b96096437c87430da21c840418dcf012a2a6c4d882af0b9a299a62bc2d9013e020c36486cd0ea21d3c38186f5060617a412c47e59a8606a4042808b0d0207ac1e48d7d013e0b2c5fd8aa508f2312c14d829514ce332414e89b10fca28f25fdc2cb011a022c30286010b2e181c12c8bfb06051c1604585ef076a0c040468ccb18b61c1416582d105b2288450f8a3318ae0c5c3004705811a022c3408a23077e288404f89c11466181430085970c0e0c0c382874f0dea096466a8ce49b9b0a6450f49c18bce0f021dac5ef13820ed46e3c1c503a228921dac08b020e17bc4e08dc507620c04046868118b60ed416582d105b2371c6be43b59a86373412c86f90e861c846e78a9b08e20ed26e7c08d0cfe300c2238a9907ae11d420f4dcd811a022c2cb8605154a372e2cd8aa2876b06a43688083013e0ed26e3ca67154a0a5418986009b8b2a846658a2e93830d5c180483b85360a1a180c5ef020e106c045867f0c7619145008a1d199607145298a5d060220ec37bc67f0d020e6445343018bde28740e28a5d0d3e022c6658a53083628040d4808d0cfe1a0437b8a610c02181c4e08a4b05320a5400c829b088e295c28d8db3062e293404f82cd060136ce33f88d4938317bc50e81c514ba022c0838ccb14a6106c500867f0c761a04322837b138220ec44349c1811617bc50e8ccb14a60b4c04686f714c2180430381c514ba1a7c0f589c1149a31b61e48a50938306a4042809f06020a6c14f829d13521f9451a46f78bde28740e28a5d0116041c6658a530c76106c500867f0d02191437b8a4b06f6229c41dc51b18be295a37bc5ef143a071452e808b1996294c16d869f083628040d4808d0cfe1a0414c829500320a6c2238a570a36235452883c9149a027c62545ef9b6620ec2f786f718f2294237bc83b011a022c3418685198a0f022f7c119013a17bc375874f0d6a1b5c02481190352000408445ef98da074408c809d0352079c0f0818313821b5436c87510e921ac438186cf0dee012400e8003003e17bc5418557150117be0d4808d010a022c16582fd0606020c12c829b0c0e17bc0388601137927060d4809d023207840c181e71b8e1a0c34083a703aa31b41ea81d1083637144ff8a150aaa284c08480b5016e27040208347028203ea6e3c68118da046404e841b011636c435886b50ea21d3c36a87051b8a281416582fd05360a7414a8a029b8b06a46ddc0bb021131be14d8c3c98db074408c809d083606a463c8a07152602ec6368a3b1b7e36c2636c41b140e046404e81a91ad6299463782d1010611ac238847518a62a3241dc1d5083636cc08c809d0352022c6dd8a0114a602ec1aa8dc51352371c0c18185138e30f414d8dcb14960b4c1bd883b1ab228d410a828718da1bf241dc41b1402294c525837b138e294434186850d020f4c15f8347067e20ea6e5c29b055e0acc5268a35059a008c17e80491b931a9c3824dc79b8a26a420d8a011b66046404e81a901161a040f08dc30dda0e741bd874914961c1c14a82af05360bf45264dc5883628046d98119013a06a40458681030e07846e186ed06f61d2452586c3052a0a6c00f805a9b8702ec6db4dbb8836046404e81a906ae282405d8dbb1b7b060c6de81e09b770d5c04e81070352021454e8dc1003a007c0118025136228f454b807100e6356414d84571afa2a6c1658467189536ce1d88dbb1b65313e627804e9b83106c50480bb023202740d4804b1b7f1ac43a886d50211350e04586810422085c6a14dbd98da1baa6ddc41b0d020e9c1ab8a09017604640d481090daa1d4435881191b7302740274db387621a041d38119083606a45008a5301760e64528876d1b66060c6dbc15f1b6b31b436f4db3883628040ea86830d021ee40c281db138e22ac0a0856a9b63008c0244dad803e36b26d7c5970c0936b60c3805a9b5729dc6b58a489b5318145434da798be29b26aec2d3059229ea65fc09d0dd30284516441b997e35740df81cb039206a4046808b0cfe1ba452e8aa1145e357c04e811914e62a4c1698263148a008c65680490d621d4438c8da5157a300c2238ab300320f5c12f859708353696046808b08de11cc5598acd1a6316d430248b38b9a2af2374ccbf1aba06fc0e481a9011619fc34088b31a62294c50e81190d3e36746d28a4b1a660a6414d801502fe060c37487530d7e016c4d482af149a0ecc1668c4a8dd31b2c3748083073607826d2cd5d1b3a1a7c65f81bf143a04640e48a531a6206a41698c849b3b007c01089a91a5a271a6ccc02500951a7e33f869e9167023404588b308f211ac23a8c3b1b2b18142da8ab0916732fc0df81c91b2a1c643a886b11b32008c6ce88b3144936766cc80231b2a1c643a886b11abe32fc0df8d9d143e22ce04e88b29b3f0b6c53b4d9d9b2a1c743a786cd037e06a402382d31b4e020c04e895704ce28826cccd950e3a1d3c36681bf039206a46cc82631b3e28f450d82d31b4936666ca871d0e9e1b346af81bf039206a45328d991b4e28f26cccd5f14ca023404586830d0a09846ce8a8d0b9a33146cc4da785a6288c6d2c09d0105))) (q (q (ReplayFast.packedGroup 6 0x20c366874f0e3a328a634c107011a022c34f86010db634e463483b31a8931a634f8107011a022c30086db0d0607541e98d391952357c1da81a918d206a42f58c4a9953023404586011a8a0bec340888b011a022c300841b020e357c6bc8283195134e634181d5020e0234045869f0c021b6c1e98d3911c6357c1d98d3b14cd34e60838d5f011a022c34f86010db60ed434181d507a6238c1d98aa51b0211b423984771a7136060d48c488e471c8c55b846f1581350e55081cf13d5332e14e8a6698bb1b24041480180060132374c3b306f6200234fc6830a7f1a1431143b59aba0b345334107820e07043748a1d013a31740d483b514ba1a7c04186c90ea21cac046808b0a7e18043038d9114b11ba662e808d011614fc3028597020e07041da86e9145e02746658ce5811a022c302867f0c8618ec2de8ac31806119c55e4ccb8352020c366874f0dea022c340870b19aa363a374cc5d011a022c29f86050b2e041c0e0841b03521a0437489fd013a34ac664829904221c2a664ca03198f085c38546e998ba0234045853f0c0a165c08381c1035219fc6638cc90dd21c2c23884751b01332604586810422085c6e64cc798ba0234045853f0c0a165c0d4867f0c8618ec340809d0b7a10546018cc70422001c0018217053221f4238851b01061b2436586cf0ea21d4c3a486b10dba1d04024816103b214ea663c70b08d611c455c4c9181060ecc623cc4706053176046808b0a7e180408381cd0d02317416b82cb05a2299c4068a7a98bb0234045853f0c02041c0e6868114a60b4c1668a4b149a203618982948a7f041c0e6853f0bdf17bc16c82db14a517be53082d7154914fe2f78107038207341da81a901161a0429f8a6114662a945668c3b01061b243a886b1101a29dc14c821f18af2924011804c901b106c50c81a91876020c36587530df61b74042867f06f6085c143829b187e057c0b180090a362b046018ab7191a2b1a29fc5ef076a19fc29f8a5d101a11cc23b89ed998e2af2406c80d14e606a4046867f01061b343a7871d0b9a2af4601844715660f5c670480d83520234045867f0d020a6400c8211088e2af4239870b0b2e169c2138ab28a7f17bc08381c1039a06a433f868308f214fc1e9880d18ba020c366874f0e3a27b462b8a1d14a6295c6648a4c98af315c34181cd03820f4c045867f0d0208441098d430532324450f8a6d19930ecc28d88d498af11e40d480830d9e1d243a08683039a07041e98ccb1992315c515851b0ded332e23c81a918b62a6a664cc570766332437b4c5788f219fc46a8c571993146c53f4c5d820e07340e08479083606a40458681140228244fe8a0514060ecc14c821118ad203608381cd038214fc23c841b035220345008a0913fa281410b83b318ad14fe23c85ef083606a4046867f0a7e280462e8a031a42020c2e68c03088e1b346868a0d07ae1d3c38e841898bb106c0d4808d01161a0414c801904221c2c2cb85a7084e283229fc4790bde041c0e081a901061b34367874f0e921c743a0880d13da14fc62d8a2a8a7f11e42f781a901061b343a7871d101a27b436787490e821b243a886bd01161a0429f851b14da0a54157829b1b5a26da29fc1a90a7d316e28d853e93db0234045867f0d0210a4223801907ae0a645258ce110f920362f78107039a19fc321863b101a300c2e089ec97f7169c66a49ed811a19fc08381cd038211e40d48083101a111c1eb8c030d9a1d3c38e89ed143a338451449ed876a041c0e086830ad219fc04681cd08f206a4041880d0886112436487510e561a044f6837b116a22ac2ab8c53175b169c52c49ed953a155c245480d8e221f962e68a9a8e2319fc340837b114e146c28c85cb14ae1b161ac85f386a618c22f7c107038232fa09dc5cd1455041e1da81070352022c4f189f70d8a361c09d89e50be627ec16c85ef0e16027c04a8d8913cd17ce08383b513ee0234340808b027627944f182951b0e1b140d486050c02165c2f9870b05960c4c4f3470b98ba096209dc107076a27dc6c389e30d8a06a4046808b05a204ec4fd86050b2e096437c87430da2020c2f9c0a113e504ee08389e305a20ed44fb8d87194e1b1420d89dd0352023433f8c030886111c4f78449002e004c1eb83e30b4e27b401284190e321c6c38e87510ea61d3c38886a10d9a0fd40068083095a02e404e8095137e277c4d089e90276067407e43b5820e073c4f186c503a227ac16b81c513be027431d81a9011a022c33f8643076a1bdc2f989fb0c0a165c12c85bd13e61be4601874313e21b4423380828be71b1416b809d035217cc37c87430da2020c218846d08ee314c4f845f385ae09642f7c59b13f10ed608381cf13c61b140e889eb05ae07144ef809d03520234045867f0bde09642cb85f30c0a279c4fd85a713de300c4f8847301061b243a886bd076a1c162e689e48be71b144ef809d03522fec4fd85f318ad1b1604586810422085c14c89e48bdf041c0e781d113d6278c0e289df013a0b5c0d4808d01161be437987430ea21b4438185ef1afa0c0c3038bad0c0227ea2f7c1cf020e106c4ee89e303a227ac16b81a90df21d0c37a874f0e161b141da89e506f60e7a1dac41b039e27740e289df013a022c3408295055e0a6c6d689a0860319fc23984771b01041e180835708361c1450485ef144a) (ReplayFast.packedGroup 6 0x23433f8d89088e34fc1f18a0a8b97041c6af8d1703520e746bb80830d9e1d243a086c90ea21b9c2e589b314de287c4e88d7914e628de2ab853a9367172c0838d5f1a2e06a41ce8d7701061b2c3a986fb0dba0dec4d9815e93a3172c0838d5f1a2e06a41ce8d7701061b243a8872b0dce023433f8a6f143e35e4539851b0aae29b4245899f8892110a2e5c41b020e357c68b81a9073a35dc04186cb0ea61bec36e80850306172c4cf8c7713860dec6b78165000e02e414389d10536286e01f80709387287c0c289c8933f172c0838d5f1a2e06a41ce8d7701061b2c3a986fb0dba267c1bd81651367001c143829b195d267e0c181071abe345c0d4839d1aee020c36487510e561ac41ad808514de287c0c389ab1ab200ec0398a370892008c24581d90095172e0c181071abe345c0d4839d1aee020c36587530df60d6c17981591b1e364c2e580030046267c51b89a718de0a1a2e5c1071abe345c0d4839d1aee020c36487510d621a0c4d98569039e172c50d89df1386369e08a804a9437055c0838d5f1a2e06a41ce8d7701061b343a786d71b4d172e34189b30ad2073c0838d5f073a35dc68b81a901061b2c3a986fb02b20d6c366874f1b1e364c0ab81830dae286a1aac5cb06a926ce0838d5f073a35dc68b81a901061b2c3a986fb02b20d6c366874f1b1e364c0ab81830dae26cc0e78a1b1b4e277c4e18dad822a04226d3c1851b3626fa50dc1071abe06a46d48d9b134a287c6d38a1a9b5327944d089e11b4f30f441dc2151075366e08c81089b27061c50f8a1b144f0854150828693670d6c1ce8d170836041c6af81a91aee020c0ac8d8f02ae060c36587530df61a841cb808d0c6a19fc342864503a6289c0c281871b4e02f44d98d9b1b2636a426283fd088e006c2308211187a003414d83df050e29b26d4c0bd0c6a191c07e810302560d226d3c68113ae27646cfc5571155366e1ad81070c6a191c05e812d136603ec13383489b270234042867f088601cc4db851b137526ce0838d5f073a35dc68b81a9008600ec6b789b2944f041c6af839d1aee345c0d4808d0cfe28cc50f8d6f0276289c1f184469b1f09840834caf820e357c68b81a9073a35dc04186cb0ea61b7436487510d620d6c0428261009a000400f802302be286c65789a69b13041c6af841b1b0f348450c4d798836041c6af8a03035235e26c0c1071abe287c20d8a03035226ac0d181870fb629cc6bcc1cf13ca04646e1839903c11f6e33f851b0fb535de1698d9e9adf34fc0414d4b882a351631d864509e134fe36487510d6234ee012804c9a2f0e745f8c47708d22b1a521c1191b850e761ad81071abe106c0d4808d0c6a19fc32186850d020e7423a846f08d22b0c5378a11158a2ae40e281d1039e110c2238a2d153a27cc1f1837b0232163455484631b8622440c185831ab2290a1cecbf1011a022c30086070c0a165c20d81071abe06a468b8d3b083a06a4046867f0d021c743a786cd01060b4c5018a6f091a11242218a6d073a146c4534d3b811a06a40838d5f011618142cb8bf11a7e071469d8a729a7f34fc04681a9020e357c04586050b2e2fc469d8a1e9a7f02340d481071abe106c04586050b2e2fc469f841d0e3a1c7c3a787490d9a1b6404182d3140629cc0e789e5023236ea69fc08d0352041c6af808b0c0a165c5f88d170c02181c6c88a6f1a770b4c6794d178cfe1cbc399874f0e1e1c74369841901060f5c1ef82d3088e29b25f9c5571add2fc61ad841b17e234fc5044bf186b6023404586010c0e18142cb81a90cfe2fc45f98d3b144a2a740e089eb0176107438c871b0e3e1d443a987490e561b7436c848d0922042422485510222110c5448a9b0792146c68b82089a770d6c63c81c314452fce6e38aa1038628ba5f8c08d011618142cb81a917e214cc0e88d43023202ec69d8bf3083134ee0028dc097e30d6c5f88aa11a7331e45494bf1811a022c30086070c0a165c0d48d3b039a34e405d8bf09a77023433f8a9d0aae1244397874f0e3a10641eb83df1a9534e60ea835b0836074c63c89e898d31a9c3974bf182322fc21adc107083606a4046808b06b628146348a7b038607340e886db1442279c54186051a62046405d859714fa11d45f8c10917e21072634c35b011a022c341868518d233446628a8698d3041c6af835b14c60234045867f18d229f46018a7f1a6233062e68a8699470dec004843302c931a60838d5f06b6298c16981a901061b343a7871d011a19fc5428c6908320f5c1ef8d7698d3023404585970b3236a21adc08d01161a0c3428cc506b5317e357841c987711cc62f435b820e357c36d83b518d2106c0d4808d0cfe328c1ad8a19146635e40e081c513f62b3405d8c3b01061b2c36687530e9e1b7438e81650a362b0460184471b362ada1adc41b020e31a436d8d5f076a328c0d4808d0cfe33042e685cb18be020c366874f0e3a0d6c5078c03088e366c5064c5f8cfe0c0423c8d3886b70dec340867f114e31a408381a90c76191404186cd0e9e1c7469d81c1038a0d6c1aa851918be2af269dcd5f0d0a1a04511826314360afc14e880886b7041c6c989f086ab0d6c1aa8630998306a433f863b0c8a287c5018cc1038207140418a730d9e1d243a08c5b1b4d34e623b81c513d932a66018abc9947357c6e38aa514ce2a842e681a91afe)) (q (ReplayFast.packedGroup 6 0xd560508c8c82cb1a0416382cd01220a640568a6282771a045158a6d013a357c174812d8532295c10f82d71482041e041802313a1001e20d800701422844083867f120d041e09680070142314c55c81070a36001c05081c5158504b66578107997e001e083841b011a022c33f839d000e28346018d311b11001e1ce81071abe06a4046808b025a001c0e081c3038a32741cf80830d961b3c3a987490dba1d040b28d310cfe05946018355107627ec09d8aa486ab21f462d8a7282cb27bc5358a99027702ec1bd8164800f04b41ce810703520234045867f0d020d540e881cf193a04ec00389cb1806159c38686dd0ea61b2c65380828e1b05840b180bb06f627aa2b3c08b011a041c1ce81d1193a357c0d488b31882020a003c13b06aa0744096839d0cfe1a040c18567000e1c346018ca7938634da386cab70e460d6e2368c52800f060c2b3813b01160234083839d06aa074464e81cf025a0d6c0d480850cfe020c36587530dba1bec003870d180620ee65380bb02ca0dec3f2470d95320dec41d45678276022c0468107073a0d540e88c9d039e357c459870c8277022c0468107073a0d540e88c9d039e357c6988a6b13962a641bd813a86ab041c6af856706aa022c046839d193a0a1416a835b195331e4532456786aa041c1ad839d073e04b420d8d5f0352020c2b38c79039a0a1433f8ca9195a300c6c980bb194d32b61ce8a8a9953041c6af8a648acf1b3c3a487410d961d4c37d86dd035219fc0e9856702c632b41bd8a9919522a92656c6cf0e921d0450f8a730a76155c53745678352021433f8567000e290c54c8ca998061f92521c67f0d02270e1bd88a6800f28cc5528c3f06f60a6c0b28007050d159e33f8a1f138629cc29d81db03b223546a9878a86ab041c1ce839f035202340458d170ace1ccc0e6870f193a04de3698082825b0e741ad81071abe19fc09681c10386071454b85cb026e290c6018c3b18ea173455e851906a931d64fb851b13e130ee566851b1871290e1338a8a826f041c045808d073a04b40e18c9d035207141cf80830d921d44395867f0c0234c43038ab31562146c246899f155d04b61ce810703520234045867f025a07440e78137193a31d465489cb180634c469b837b195a290c61d4cad93f611cc4f849cb839e07441ce81071abe06a451489ef139602ec08c8db49953357c5358d311165327664e82d305aa2a646988aa4993b357c5338a6b1a6235da63ac137025a073c0e8839d020e357c0d4808d011619fc04186cb0ea61b744e58c031a62310463a815f0176329c4fd4c75825a04dc62086cd0e9e1b5c0e88533035205741bd8d3f1449310636487510dce07440838d5f14ce35e450f49cb93de29ac54c80bb139504de09681cf02b204dc040813b188230ee61d8a329883041c6af839d116602040ab815903060d6c0d48185030e3104236847318a627c44ea89b71ab230f4520829b042a0a1c37e874f0dae366a620cc391367119c56346a58e9e1a92459c87d08e629da09dc39d06b6041c6af808d011634c451489ef14d6046441d8c410df904de09681cf03a2041c6af8137027622ae6bb8d42827704b40e881cf026e05640c1839d06b606a433f80830d961b343a9874f0df61b5c386883b180622ac09d8a329157055c0ac8183039e0d6c0838d5f035206140c38d9b137e26846ac8da89077060c5148185030e274c4da8d59187a20ec51f470d820e357c0d480830d921d44373839d06b6299c43e8a1f13ca36046ac8d96826f060c1ce835b020e357c0d4808d011634c451489ef14d62a640c382d3136a35646568a3e825b0e7420d81071abe06a434085cb073e04b40e98567050a0b5404186c90ea21b9c09b870d13ee3274517470d820e357c1ce85cb083604b40e98567050a0b541cf81a90cfe146c3868c03145631d44f8470d873a06a45148c7513dd04de20d81071abe0e742e5812d03a6159c142867f0e1a04dc559470d82b2060c20d81071abe0d6c1ce839f0352172c09681d30ace0a1416a80830d9a1d3c36b871d0d961d4c37d867f0a361c346018a2b030a061c4ea89b71ab226cc61e470d82ae06a45148d9b13dd159e1ad81070836074c63c839d011a022c6988a8a825b041c1ce839f1abe172c0d481cd152e0dec1698083025a1b2c3a986dd02be00040d48c6e873f0234045867f073e36345598da519510e7e6988ab308d62ac2096c1071abe0e742e581cd152e0b4c0d4867f01061b2436787510e921cac3868d17025a2acc5668137980622ca096ca9705a60dec33f851b18720e7c0968a29180604ea096c6830d0206140ed81d711561db42b38137025a273261cc67f1871345e1ce8107011a022c3008d310c0e2acc5148d9115612a5e33f8a991542300c28d8a9a8b9721f428d8a72873b172c1ce81071abe345c0e88a969a2f345c6a54d4394ce0b545524d3f9b36350a64ec119193a078268bc5cb073a041c6af81cd152f299c55287e5020e357c68b81a90b960e745528a6705aa020c046867f088e34fc1f18a969b2706a404186cd0e9e1b5c5118d9b13d126ce14d89b29b1f0234042867f0d0a01c403b8013007e111c22e4caf838207146a549b3850e085452485cd1b41172e0838415073a357c68b81a91aee020c4d985cb038207146a24c6f8106274636487510d6201324d9c39d0836) (ReplayFast.packedGroup 6 0x1fbe530863b0cfe300c32185c10cfe300c55b868106b322d42ce8ace86ab001c340835906aa357c64d8a6686ab041c1ac8a691b1a06dc1aa87ef058e0b9c16e8a9714a629ec2d3809f19e51fbe1aa810706b229a409d80070d022f543f785ef059e0b641d58a4d154b0efc52847ef8cfe1a0414c8019088a112414a829b0c76300c32185c11b1a06dc04186c90ea21af465f8ca708ae0abc3f74a69850a2a921aac35914ce316c0838a7714960b642e5813b0cfe023c22383d706a90d6609d81071b1a06dc33f8359011e0b1c22383e3195e357c16f8a6914c6009404f8c6e995f04ec33f8359011e111c00c82c70d0232bc16e829719de343e04f80a1150133be083863b0cfe04ec60186430b82111c1f184431b1a06dc04186c90ea21ac455687ef8d061a1434084630c3e01bc3f78159116a17a445b4aad9a762ab2657c13b0cfe0d64047844707ae0b1c2e5835586aa29ba1acc10717aa0d646af8caf0b95331e33f8c030d061a1430c8710995f357c6c681b71aee020c366874f0e3a29dc20e859914e92f5604f8095014229bc54082af13710d6608383970bde18ec33f813b1806190c2e08d8d036e1a0c342868101061b243a886bd06b22f5414a8299053600642228449195e056445a85e9116e187c1578ca7197f007c02f4caf88920a6c04186c90ea21af431d86430b821a0c3428061194e0abc037861f0fdf1fbc2f487ec994f26a44da85a719e52f560838d8d036e0e5c2f780830d9a1d3c38e85cb1956292a1acc0070cfe1a0453b829505320a6c00c821f088a29242248bd50046017c4de421b8e16086c1ac8630991b0f245464aab8b322afa388c6810c8618ec45b85e90d8b16dc45a43799582190c31d86810d8904ee083851b0a3204ec1bc8a6d0e2234a454d47118a362ae456086830d0a1a041bd871105be2aaa388c51b0e222b02362c5c1193e22d21bccd8d036e2ae405082c701061b443a1874b15821a0c342868105ce357c16e8a9b14ae187c53f860d116e17dc1bc85a50b4218c209dc51b157202840838ac11b1a06dc003868102761b14536883b15722b0434186850d020dec04889cb01662aae30f8a7f0c1a22da4e5cab90d061a042b48d9f14551b163408d5f0532295c00c821105b21c2c2cb8427193d04ee28d8ab90142041c0038681090e105409d8a6d0d8a0ebc54b46c58a362b0455c86830d0a0dec30c8681116e182455f413b820e146c5608d8d036e001c3408d5f0532295c00a821f05b2290404180230d921d4435880490222043c1d78c7506ae2a6a083c67f0276041c601847f0886111c559844907ae0f8c55580251586028423486c5058e0bbc55081b518dd1b1623480a10c0218143038597091a2f4420c410782762af428e810705da0bbc1748a5d154229cc2e786c4820f04ec56180070d02041c6468a73194e06d44e54ca782762af40038681194e272a656c4671999329e302859708ce028416980830d961b343a9874f0dba1c7437a8ca308322acc6988cd514b9323630080070d061a14340829501220c64311410782762af4561810718b62a82633c3bf1525316e0038c66820f04ec2418ab307be119c05081b5020e29cc16980830d921b343a8874f0e561c7420c85970bfe181c34fc42d0919041e3408d5f0532297410f82d7020e291220dc09f012a26b20aec09f08ea1674679413b82ba0bbc163808f0a3619fc09d8a9715362a7422383d706a904ee0ae82ed05c60b1c04785190a3606dc33f813b0836300c221844708920f5c1f1869f0b2e17f43038c5b15022ac4554809f08ea35ba62dc1b7014211ac620c08311671b243a8870d8e56123234fc1b70d3e2a04558809f08ea33ca34fc1b7014211ac1aa8cc714a9106e55c8a57014211ac10b870b0ae61b1209dc15d05d2146c0db813a82bb001c33f8685083622cc20d860102ba146c003868115360eac186869e8837057428d863b0c8a120c23f841b09e11ba61ab8a5682cb0a7c374415d82ba001c33f868502ca0b4c386847f1167110c223809107c622cc231470d8a3606dc55c80a108d6020c366874f0e3a1bd438686050b2e20045578d3119aa295a400c46b08391c3628d8ab9014206dc23580830d9a1d3c38e86cb0ea61bec36e86c90ea21ac40448483155e2004143870d02be274600484168e1b060c342829b0e1a01c403b803f08b91c36342868108c226dc02c889c82cb146c0db81650ace04ee09d887c82cb2ae4235812c82bb056c0ae816513a20bbc3868aa093a3001c340870d13970ebc550483b875e2a6a0b2c1650cfe20ec23f844707ae272c16382ef153a0d5454b49cb8d0a20ec33f847f0886111c1f18463000e0244459c0ad1a8d20ee0b2851b000e1a046928a9a8e1b1a041bd8a731abe0ba42b3829914ba2af4108821f05ae29140118ac30142119c38580830b2e1b2c302875309061a846878ab288372a6c1778cee82cb146c0ad868106f605942e58d5f05d20a64108841b0acf1a041748299003219fc23f844688372abc55c8a570906028423582d70c0a0e7e2cb870a82cb0dec0ad813b827611d428d80070cfe1a14096847f0886111c00c83d707c6118c0b280ab06aa02441748a6e825b1a045368ab91abe0ba4050812c827711d428d80070cfe1a14340813b08fe110c223801907ae0f8c231816506aa29bc1cec2e90531)))) (q (q (q (ReplayFast.packedGroup 6 0x153c3038ab917ab15442484aad882a041c321863b147e2b042428a7185c6346a51fc12d05a606d404186cd0e9e1c7436587530dba328c20b4219890a2b1a096c1b5020e04b42148219147e159c5f8835b86b630e251fc42910fa11a453742198cfe11f422383e307ae006460183970d0208646af8567053217bc16e80830d921b343a8874f0d621c745568417147e295210cc67f000e11f42a78551088e0f5c2218449085221f420b87190ea21cac2458a6e825b04b410c846d08e62ae210cc12d05b606d408380830d9a1d3c38e86d70432357c536859f14d613844f280bb09a6042408e8a70843304b416d81b501061b343a786d7020e2f540ab8cc70436086466dcaaf09c230be1ab89f08433041c0da82db01061b343a786d70436147410c421b94aa13844f180bb09a6042408e8a5a84330b6c04186c90ea21c0c1cb8681147e13842698d7d185e0a5c14d82ff0bd21c2c10c821a985f1b343a786f50032084412c8597185d28fe36487510e061ac4003868114fa336c14d8297002a087c51f83571b6227bc670c111021d336e16d82ff0c1a2ac2663c2db036a020c366874f0dea1c7420a8a4114ae327c12c800b083d290604189b58d9a269e3a782f18e3a167a0abc083020e001c34082dd1ad60abc14a8299053608440ab813b05e22aba09dc67f0d06120409d854e85e31b2c3a986a10d921d4435e8a3f136a008c178415781061b2c3a986a10d921d4435e89a700461c4452b89a907be055a4d3c6cb0ea61a8436487510d7a29044d383df003e055e0ab805a97ab0b6c0da80830d9a1d3c38e8a6d149632e453584e10be504b6083812d158226cc53b8d5f14c20e5c2f781b501061b343a7871d0b3e168655b84e106ab0d5c4fd412d836a001c33f84850a9e15441aa8d5f05da34c43008a6b194e181c09687190ea21cac2488a6e86ab001c242835518ae16845ea8ca798ce2abc2338ab098cf11bc2348ab898af0b3416b8a4c8b43001c1aa8485036a020c366874f0e3a1bd40968bfb14d616841748dae97f712145eac4e10b4a2b3e52585f386ae27922d2c6830d0a0ba466245a18d02295453582e919cd04b6096859f87be105a1aac67f090a153c321863b0d060b8c30285bd0277134c2b580b30121041e33f810702760d546018ab30b3e16842f98aa10b4a06ac66d45a5959a169416a8477116f085c388c5a70e1517ce1bd85f28d8b1a0c34286810c1a187c45b45f3998e2b322cfc10702762b3433f835518062acc23b8a731abe297416c85a70d8a167c55081b50be51b1609d8a73013e2f5416e8a828be719fc6018cf315650d5609d83550b43028456142af85ba0aba1aac13b157a0d542d08aa08b4b297469c86da8b43041c09d83c1000e1a041708c670755167e0038ce286ab041c09d8acd06aa357c2cf4355820e04ec56683550b3f17345394355827629740838acd08e606d416d80830a3a0d54541837d86fa182c565442b8e9e1c7465c437d85b61a04624829b052e084438585a50b4217ca1aac6cb0ea61a8436487510d7a04ec34082dd055e0a5414c89bb0536084400f82f1997e016c215815782ae003209dc10702760d5417886c506fa02740508a9d19561b6a1bec355020e04ec17886c514d20b546c681b701061b2436687510e9e1cac38e837d0db62a5c28c8a9c86fb041c6c681b706aa04ec17886c514d20b5404186cd0e9e1c7436487510e560df42d1867f18061a0c3408d530a3319fc20e85e90e210df60db82d50a3205641be859f0b472a7463c8a8e8b3f0b7c04186c90ea21b9c33f8c03000e329c67985a30b3e18c2388c48d0892105c1eb84448d8b06dc1bd86c505be343c36282df05a636340418acf0d9a1d3c38e8bfa8d8b19fc601871101422b1c36280a10cfe300c558859915891b16321863b0d021b12388c2d30e212fee5fd86830d0a1a0430f8a8118d622da5fdc6810cfe300c6c686830d0a187c45b85e90c1a107453e4acf8d061a143408a87158e187c45b87ef8c1e2b3a388cd8d01061b443a1874b0cfe300c34186850d021fbc38885e90c3222da388c5f70c0e1c423f7cd8d01061b243a886b10cfe300c55b8cf30b2e097c10e8c5685e30d5409d81070fde0bc45fd809f01422a741708a8097f7041c09d83550fde0bc433f808f088e0f5c1638d8d036e020c366874f0e3a349c0838a69152e338452942f18cfe023c22383d7058e18ec60186430b820a046c681b70d020e5c1bd82f117f6020c0508c53158e22d65d688b497f718ec32185c10d022fec45a85e9061622da5fdc6cd0e9e1c746c68417156d1fbe3f78bfb1a2f027404f80a1153a2a04655cc7f14592fee1aa81070fde19fc09d8c031956345c6c681b714d20b5404186cd0e9e1bd45fd83c114a5345e1e08a989957041c6c681b706aa1fbc53482d501061b243a8872b0c7619fc09d8c030c86170434186811a2e32ac45a85e91a86354e54c8c7f145215a46cf4d438b4e36445298c7f143932ae0db82d5010605646558aa49a7f2a641d58d3b877e2a2a655c6c90ea21b9c0038cab194f2a646538c7f0aae28a2552c0070d02294c55283aa99571b343a7871d1955345e0038681075e2a72653c68115320eac63f83b103ca28a23f7c10702760d541bd8ca70fdd33be1f18caf815a118a653c6810c7619fc60186430b8222d42f48d67116d) (ReplayFast.packedGroup 6 0x26d46018d3682af04b40838a6905de316a083c12d153a086c0ab812d020e2a7c534846d154e1b6c53d82cf0b452a9e00381070d020b7c1d7812d02ae086c0838a9f14d211b464e85a2953f001c34186850d020bb4663860115320eac69d8622820f001c096810714d211b44da896b078126d62f785a292d71a0421ec2e1075d041e0ab81070d061a1421e896b058e33124b5c107025a055c21e821b0cfe25ac54c85a31806119c54d496b8d061a141778cc48b47086c083812d1532138426989eb153e06cc08e8c4e887b001c556421b82ae04b410d843d0b461b4c36d8a9c913b020c36486cd0ea21d3c358871d1077012c3f2c005082d1b4e34186851945168e21e821b025a168c1e08a9c8d8b105468e45a3887a10540ab812d1a3a0bbc54e443d843619fc083800702ae153c2a8812d08d210f46af82d914d21b6c5338a7b05aa183424887330e1e1b4c041815b0d890b6617682d8887b11a410d867f020e001c0ab854f0aa204b42d18a69113a1f940ad8083136a10f23f2c63b082a190c2e08aa68b4711a416c82c705de0ba45338a53042e0efc20b83d707be2a9454d43bf8e321c843a887430e561be424882590c0e165c2fe421b825a168c10d82df000e055c55d812d0d0220ec0ab81070cfe001c2a7855108d20efa16cc4690c021814303859712d5086e20a8157025a0d6c534847704360b643f2871d0e9e1b3404181ab155232ac5124aa998fe2a723f2c477082a1f941eb83df154a327c20e4aa58cfe111a16cc2d914b11f9623b8bad083d086e096841502ae0d6c53484770cfe041c003854f0aa21f9421e821b0b4e2a9452982d518fe020c0d58a1c8437055c083867f000e153c2a8812d082a0d6c53487e5087a11dc31d86430b82086c6824aa5882a19fc3408c9f0b4e111c52580191ac125ae20e8bd1092110f623b84150cfe1b2436687510e9e1cac38e848b082e107422483d7087a327a3f2c12d082a055c1ad8a6908ee19fc08380070a9e15441dfc3df082e1c643a8872b085a122a10dc15b01060b1c16c8aa482af04b40838481090a055c54c83c1000e023c340812d020e120469f8157825a041c2428157153a0f04003808f0d0204b40ab8a9d07560efc5474157825a041c2428a6908fa055c10d896b0db61f924b5c107090a1a0c342821b0c3e04b4534815708fa12040aa86430c7617042e68a7f193e33a210dc12d020e11f410d8a9b18f22a3210dc12d020e121453485cd02af041c242812d02ae086c6af86db14cd086e08384850d061a140ab861f025a29a423e848108ca023c0aa86430c761a042e0821b052a0a6c4b5815b154f34142d386c5149925ae44e8a4114fe22d63068c48913b0b3c16c8a4c8437011c5318a4b0b4e33d20abc12d02ae357c6548a6682af04b4083848514d211f424084650c8618ec2e0821b116a22740ab82af14ce292c63f82d9197225ac3574157825a26c40ab8c7f0356269244ec68500aa1134230889c916b327c682489d8d02227210dc12d08ca023c003868102b6056445a821b02ae0abc53383ab077e29920abc12d020e1214534847d08ca26ac0ab89a8916b04b4083848514d211f42328a6d14ae055e16c81568437007c1ef844d00ba3224360412d820e001c0968093013e0284540821b116a29c42998bf106ae296245ac4811561086e09680950142027c540869d06f6024c00386430c761a0420a821b14e20d6c56385c1116929c616f80908437041c23e821a8d6b2ae42e68ac68d3b26e41578a6e892729dc15789bc86b7190c31d8a70843704b40508095013e041c10c8ab9150226e415785cd14dd04b60838007025a0b4c10d842908fa319c34e835b1576314c1eec6830d0a11b46518c3886b719fc083847d088e0f8c6018aa7000e153c2a883d708861124214853314aa0d6c2f38c53042e009402686b10d661ad43a887530e9e1bcc389872f04b20fdc24985730b860f721adc42906b51a766338107000e086c23e812d0d061a1423b8469158e1a741768abb19891a7633f847d088e0f8c1eb8017000e29645548217004a013435887510d3a003405c80bb13ae27cc087812b151d319e33f8107000e086c23e854f0aa2111c1eb8443089204b416981b501061b2436687510e9e1cac38e84170916314a55dc67f088e0f8c221868505be32bc048421b820e086c2328c6715762abc2708ac9198e2b042368ab8998f0bb46984ac98dd227c255dc43104352ab6321863b05c6181409d85bc947f013c356c6ad03cd086e09682d3036a041c04186cd0e9e1b5c51f821b0b9a2abc27089f10176134c084811d1575086e51f812d05a606d404186cd0e9e1b5c36487510e56041c5558aad1592086c6638cda959319fc003854f0aa20bb46718d1e955b2adc55684d30176042408e8ac899c70b7c6ca86010c0e1242663c67f020e001c555854f0aa204b416981b501061b343a786d70d921d4439585330436085c2168357155a0e7c2fe8607091e2fc668489f2955b2adc27089fa955712042428ab6947f04b41698a3f0b9a06d404186cd0e9e1c7436487510d622ab45558418955b00140264a3f820e1a0c3428aad17e228fc560848519470bb46624bf1825a0b4c0da80830d9a1d3c37a8a3f14ae33542ce8abe955b04b416981b501061b243a8872b020e001c33f8aad05be28fc56084850c02)) (q (ReplayFast.packedGroup 6 0x1c8c0838a191402283c34e85a707be35ac20f89ff0e42084c3a186f904b1086e16c85ef06aa041c003867f13ee086c2148447002e0f5c6188a191a1a11dc20c871d0e9e1b346848082843718ec20a8645043620044cf421b85b21054391810713ee17bc1aa80a104351a7e33f86810d3d1a760838d8686ab19fc1aa869d1abe29d46298a6f0b9a2ac253ac08f05b2267c33f8681000e060400a825f0c8618ec20a85b6933f041c508469d820e0d544cf808f05b2001c33f86810d3a284462c8181002a0a646288c5e933f023c08380070cfe1a0410c847d14222ae40c085cd002a0a64537469d8c7610541aa81070c8a267a1aac08f05b2041c003867f0c8618ec3408355155627dc6568d5f1aee1a7462c8181002a02fc12f8a75180616da53ac5971abe35dc08389f70142119453a80830d921b443a887430d621d2c66885cd157e18242fb4cd1814227ec663cce313b529d634186850c3229dc53a8609124532b60838355155627dc16c85ef19592aae0478007155604ec23e8ce90b9a2aba656c08f000e19fc340869d18b2060400a829918be300c52a8c8b86ae27ba62fcacf13a62aee2e68ac893a727ec386c35714c11a760508465011e041c33f8681141a28646018d21141e35ac157829513fe268c14d80830046113467f805e86ab18ec16c869d06aa19fc3408007030200543218415011e16dc12f43558d02023c33f80070302005414c8c5910fa11f41aa86a3837227ec38289f086ab35dc4e9870d0d46169c1aa49d3814211946688ac890fb31646a5470d94ee169c525469d814211940838a1905b61a746af8d2108fa27dc04186c90d9a1d443a7872b0e3a146234ec10714320b6c05084651402169c3868d2108fa1a72386c107055e33ec4d1469d820e286450085a705b6028423289f718bd0b6608380070cfe1a041718d0905b2282462a8181017e1a740838d4d141219fc3408007030202fc4e781151a5e119423f848315362a641ef8ce685b30b8c386860105b2001c1868caa8e1b041c31d8645090a120c43e870d133f2004508487d820e12144fb848308ca34241718ce905a6020c36487510d62274a386c107090a120c23f863b0c8a1c34507880198b213c2386c8011abe041c24289f708ca342417180070cfe1a043868c590302005405a80bf04be165c6568cd10e3e0b4c3a489e513921b646d6470d9002357c083848513ee11940448d0905c6280c169870d19a21124225844d0b2e282c4d185ff007e0c4c03a4801820e11fc4008a5710fa283a400c107090a27dc23282e3000e19fc34088010302005414c899f05a62ab616b8a4a933f0f7c6848c8a9003041c24289f708ca342450082d719a210ce2ce8a1685b334241718107000e19fc34082d9141231540c080bf0d3a041c6a68a090cfe1a040038181017e273c08a8d2f08ca11fc2418a9b08662a6216ccd0905c6041c003867f0d022aec16c8a110d3f31540c080bf0d3b33cc04842d99a122aec08380070cfe1a0416c869d198e283462a818114e202fc679469d8cfe342455d835b18060b6417186010c0a165c34e82d3020e001c55689f71382020c36487510e561a7c4da8a568d3f181c684869e85b30b8c6848abb0c02181c30285970d3a0b4c083867f082a11a41ad82d913ee020c66d86c90d9a1d443a7872b0e3a2004246899f157934260838007013a02540508a2d137232645084abb820e12144fb848308fe119434e82d305c6001c33f868101061b2436687510e9e1ac436b89d31576284462c818113e602d405f8cf59b5a275a4e9c107000e19fc3408a0d18b206044f780bf13a6338e0108da69577041c003867f0d02336c5078c59030227c405a80bf1b5a275243ecc59185d1a761718107000e19fc340869d10fa357c5378a03157631540c080bf19c629c4679c0ad0166069a671c107140631644f2867f0d02001c0c080bf13920454010847f0906338c67484338866339e61c804a99bb323c3584ac5820e001c33f868114123374533487d8d3a0b8c0838007158a0d6c3028601082a165c4b5887d14de292c23382d7027627dc4da4ac58d3a0b8c083847f090a120c6738ce919c627dc16b8ac48d3b0254050869c958b119417180830d9a1d3c38e8cdb158a3332674c107000e19fc3408a0d19ba29aa673c107000e19fc3408a0119ba292a671c107000e19fc3408a0f14da337666e818099b710b438649f7837206f44fb8c5914291c3666880830b2e1b242ff87510c0e1c32668c6af195932be1d9888699571bdc6d949ed8cfe27b2654c3b31b652ac65588c031571328e6688a86993b11942d24c9b8c16256a351c6a314c132262dc895898ff1834633c67f12b5316e0268c398d621d4438c841695771194234846d08ce30e46638abb155d314e56384831561313e2428ac285b3001c33f854f0aa20b625f8c1b5036e2a825d6c5a712b11f6e0c387da958b16745624aa98e362a9e3a98726953f0b7404849c18cfe11ac23389ec936b020c36487510d620134001870a92d71a0414a83198632024236dc0b3040d041e33f8107120d086e04186cd0e9e1c7410d45a394960abc4d4421b882a105c20e83d707be2a9464f8ac082af1674551412d93620abc5334107825a345c003868102ae326c083415782ae086c4e0821b000e25aa10dc1570bce086c096867f1532) (ReplayFast.packedGroup 6 0x32ac5e58273151a106e28d8a9287bb297410dc51b19550426171831d1a7a17fa083c6cf0e921d042328a6d140629bc5398a1f0a3628da00ec48506b5001e00e8d290d02001c1d7801d820e001c33f8681043600745048a7b1a9a31640c0841b002a005c05a80bf02122a6c2238445011e119423f847d08920a644558a69154206ec2b3808286ab12143694109820e00746a68a090cfe1a040038181017e273c08a8c550306086c20d8d2f19ee1acc3a986bf021206b45128a9d193226c40aec44d00b9042610d801d020e3534504867f0d02001c0c080bf139e045420d8cf70d621d4436a80b50211007610d81070cfe0074601815d1abe0ed420f835500f601fc4fb847d154a110c4eb83d7089231645028a0d1432105c5088719179e14621aac67f1806041c003863b0d0219141aa83dd14190d5633f8c03000e18ec34086450a2e0d5421945678d921b343a8874f0e561b5c28c8cf513e51466306848c8867041c2194517820e3164219ca051432027c23b80830d921b343a8874f0e561c740838a1908ee281404f85191421107e23f86d282bb19fc00e8c03020e057403d807f13ee11f455289d707ae0f8c62c8a0b141a009462d415d8cfe0074601810702ba283452a8c591915057610d801d0cfe300c003863b0d0219140ae83dd98b20d560c0801705b3111c23e84f082bb315c0ae8429020e28645028a011a1a11dc04f89b482bb19fc6018107000e11fc2b38aa5002e0f8c6188a0b140a28345008a03004a027c02686b10ea21bcc2198cd4803b057400e8d5f0d3a3164351815d003a357c34e867f0d02001c0c080bf0436106c62c8d7705b20d544f889d500420454622808308ca0f7455c435582ba00746af869d0cfe1a040038181017e086c20d8c591aee0d5428b808286ab357c1cf86c90ea21ac41aa85cd19c627221aac6c90ea21ac4663401d85b2057410d8107000e19fc34186850d0217bc00e8c5918aa060405f8355037206bc4fb89e713f627bc4f889df0902153c64c84d303ee187c4f98461134227d4306844d1aca1e121aac21b02ba0b642f7801d18b22b240ae85ef04360b6400e8355083e145e23989b2883f34cc33f8681000e060405f841b18b2020c36487510d62274c20f85171b3a278c6d389c68a2f020c36487510e061af414d82ff189617a437b870b085a000c109835700be278415989a0883f279c1ab8a4c86ab316439089d2803b041c50c869d140a283c5068a0108e600740dc89f709c2277200ec09f020e020c36487510d621c0c34f809f020e1a0400e8015052e0a6c17f860d1421007608383551b6201244ff801d004a087c00d83e114150d560038ce085b3057410d82d91abe1a7462c841b0d4635dc34e867f0d02001c0c080bf016a316420a872306aa020c366874f0dae0e7c20f85cd1b5a276a20fcdad13910e7e38289fa86ab27c44ea811518e10d4e53f8cc114c50b6610d815d05b219fc34080070302005431d8c59082a19141a98355133e153a1aac15d043621f416c43538d02023c14c8c5e85b3105431d86430b82041c34186851432281450085a70c3e33f4508415d84360b64369815d05b2086c08380070cfe1a041a98c5918aa06040c180bf1a8e0ba41aa81b9035e27dc4eb89e7137e27944ef84d3004232644fa89a11aca0a7c4e2435584360b640ae835318b2001c20d867f0d02060405f80b518ae0e7c4f189c714ae045408486d50db21d443a486b10d9e0d54041439f85b219fc003821b02ba0d4c62c86810302005c1cf842719150e7e16c867f000e086c0ae835318b2106c3408181017e351c1748c570b2e17cc66a82170df20e7c3a186b9185e0d56233835486a7315c0838a0f141a28041a984e10d3d0d4e08385a51406085c2e78a05013e19fc34089f7142a34ac385839f0bfa181c62482830cbe0d4c45385170c61057616c821b0da60b6420a815d18b2275c10d841b0d8a0ba420f8ac893af041c003867f0c7619140dc81af13ee277c2a788018aba13b220dc007013a027c669841a883f0f7c2378c570cfe1a040038181017e02d462c80830d921b2c36687510ea61d3c35886a10dae107c40089e31b5a271a400c67f0d02001c0c080bf016a316410b800d00420d5c4df441f8cfe1a040038181017e31644e48ce313c9057616c821b020e283c36983df08de086c0838a05059a027c50086c505d2280c10b841f02b91a7e1ab89dc883f19fc003854f0aa2041c20b83bf142105760838a01059a27dc50a815d142d0ed66ae83b514c50d5668489f319c6275a16cc21b090a0b6462c863b0c8a352216cc107090a27dc684848308ca28145078a0d059a290210dc107000e19fc34082d9043628246a68a69030234bc00b80bf139e04541aa82d50b9a2a6c223846508fa342455081bb19090d5610d8ac505ba299a10dc2d9000e19fc34283550436357c16f869f0d3a110c2238cef14e1086e1aa8107000e19fc340821b083e300c2238a0d002e060220fc2d906aa001c20f8c590d3e0b744e98abb14da1c8662c85cd159d107e00386810d3a0b7414a83110121086e16c85ef06aa041c003867f0d02086c21484470032005c1eb8c31143228046868477083e1c843a186f91ac2041c66a8a0284370d5433f80070436153c20a82d90bde18ec322880118b2267e27685070aba348c3c14801882a))) (q (q (ReplayFast.packedGroup 6 0x55c4d441d38d02277c4f981571341041e31d839f003a001c32281d3020e0ea46558bcb0066051427543a9811a022c30081eb062e363a083c6d90d7a0d5c083439f803a023404586010d02203400e81cf038204b420a8109073e0dec09d841f14ba085c1d4441f83821a0c28d8cab04e60f421d4c1cf0382022c04686050b2e06a46728a2f0d3e2b0a1cfc6830ad219fc5378a1f0b9629cc1bcc55712a50d6e34089bb145e2b0c0abc187089a1ed209dc6830ad2001c33f8681179626644ca89830aae228a096c12d026b001c243412d803a04b452b8c2f011a0d6c5608c9f0c76190c2e0867f03820de44ac837b02b229b43f682af034504b600e808d06b617bc39181a901161a040968135038a274c09d82811ad60abc14a8299053608440ab8a5513c628742d18a3507be02ec0c38029012e0034352805a82af0d5c4f789df1342169c04b870a82770e7c2e68a4a826b3514096c01d011a0d6c34181c1039e055c13983d1083632aa083cc6d1955007600e80070865007600e810705ba1a0c342813514d204b420a813b152e2a7430c8aa30c12319a096c107050204d40968d6b147a00a4529801d1a6e29a454d868105ba0a641088a9907be169c1d489eb0176003435087530e3633321d4ca53003a29a454c85a70c76190c2e08007131e041c140812d15361a0416e8299002a0abc342810f08c22a74094812f089a069463b87d2826b0074340810705ba0a5414d82af1ad61a0c34281b5026a04ec249841f075218642f98abf14ae2b0455c86d58c121ae62cd89748be71a0c34286190db21c3435e835718ce29643048a5e8927001c2498992883f041c34082dd053204d409d80150d0609cc087812f07a2107a249c007133a11cc2f94135836a0074083813515920abc6b582dd0d020a5414d8299036a1ae431d86430b82084414084930daa09cc52846d58d0a11841ab89f3134227bc22685a7126d124e4fd8ac7092636ac55b80bb0de51ae639186d4826b18ec00e86430b821c8c340810705ba0a6400a829505360abc6b582810d0a1ae423086d5016209cc048810f025204d40978547034a31dc54a86f70b46296c52c8a1d0ab21f3c2268a8c8def2a2c5118a8f1522169c2ac87de8d730074340810705ba0a6435c81578c76190c2e080070cfe261c4ce899117962eb200ec681020e0b7414c80070c7619140ab84850906007437b8980803b041c0ab8483090a1a0416e8299000e18ec322801d131e1bde35c84f082af0b744b58600803b055c08382dd0d020a5414d8299055e35ac00e8ca70daa1ae4564801d055e1a0416e829904220a5414d8d6b0db202ec37b851b061e32aa37bcac3156629144dd86f387be00a4226809b00be0034352c6a50d811b6634284610cfe31d44f989a10daf113449546d5800e17cc4c946b9802a18ec322810f026a139a2f9c007130e26544c2897b05ae00a4226809b06b335c402f4107820e055c6c381b515361ae4533415786b228240dc89f702ae27721acc1b503662fc44f5815789c20072083c007020e055c1ac8487159216942f983570da709cc4f446bd8a3631d41ab8a5c890f121c4c7439f86ae0e7a2f9c5cd14c1169600389870a2f0d5c4bf4359820e2b3c5334157820e055c24182e30d3a0d62243c27315110d66003898712fe0d5c4c741578c76191400e84f0820f145c0838d870b4a121c05885f30a2e041c6c3848706b2169435e84e1082a361c1bd81570b9a272c4f6415786f6138420a80b10cfe1a045198c3b0122340c0ab87b7030e26f22f9c5f301620c24048435986b21af635c8a9a86b318ec32185c106f60d6452b8aaf1582169c682435986f6173431d86430b821a045308359156d121e04481070a2e1a0c2d286bd090e120426c856317b5121e2d2812f0112121c2a3820d07922a34362c5cd15291af628b810708ca042435e84e10d8a295c55785cf116e2b02362c1070a2e169408486b90d6a0dec2e68465011229845198217014a020c36587530dba1bec143829b187e057c05a80b913b604a408746bd8d7a2a6c55e837b13951af635e85cd15991af628d8a430d73173453445a5800e264c2e6899c820f0b8c08380b30122041c05982e3000e190c31d84830b4a260435c85f28b4b121408380b3000e1af42d289990be60f2454946bd8166001c4c98c8d0be7340c5f245a58906119408380b305c6145c321863b0a3616943a9871b0e7a17cc09785390aa2083435cc31d0d4716f42ff45f389061194003859f1321169628d8483090a119405986830e4e16940978567153a2a641ef8435089211344d8803300ea051418785630419169628d80070cfe1a044e1898e820f0b8c08480070b4a260450889fd0162029408380908b4b0b8c28b81090b4a0d6c30284e10b2e17cc52e8abd145e2b0c10b84670d3f029438545f389c20b8c00385f30d3a2f2a2f9c68309c215a417180070be60dec4c7869d816202422f9c2e3000e19fc34088a30122136405889970aa626522d2c5170212121408385a50b9e159c51780a5189d173e55c80a51455169654e80a51449159e28d8a428a2f001c4c4827314c9055e0588d03060a1ec2084c10905a60b445294109955a299a083c48508ca001c04181070212055c219c98104e6281a0abc4650906020c366874f0dea121420f8a531532055c66a441f800e) (ReplayFast.packedGroup 6 0x19fc0d18353011e153c2a88287143a28cc18089a50132020c1ab86cd13be1d3c270871d197228a2143c1b50766028c1be89a9030e0a1a1bec1b5050e061c4de847306ae020c4d086cd085633aa143c67f050d0de6341801d07a6041c1be837907b90df6341867f0d0a28cc517851b0c36326c51843798d060f4c33f83b306f22354051868307a6086c28e8473036a0df21bccacd0a3632a2157c68307a6315c0da80070cfe262c5268a2119462a1c10d8a8306f200cc05482af14421a04047848105322a0453e8211014a1c421bcc1b5135a025c04186cd0e9e1c741ab8ccf13cd0d4e342868119260a520e9c683003a0f4c083868506a6187c0e9837b0d6a1a042e68a3307661fbc44441d394ee287c53783b3027718344714135830e1f02097c99d025b17344c44109803a1a0c1e98135025e042462b813b0ace2972083c01d0d0a1a0408382e9052a0a6410f82c5025a02ac0e98685003a041c174868319ad074e04884830c8618ec34186850c461a8a096c1070d020ba414a829b003a315c0da812d14fe28ac1d980a3193a312a096c683003a1a1408382e919ae1a141748681052a0a6410f82c504220a6c62b81b5000e32740968485012202a41cf898a825b1a0c1e9867f06f215a40e98a59143a04b452e41d3836a315c0e986cd0e9e1bd4341868504b2165c29fc6230bfd0e7e003898312ae0ecc62543798cfe1a0c5108a830a3615a41bc8a80820f041c046808b0c021a0c00e853e826b1a0c00e83d30269041e00e810714da0dec1ad839f000e264c019841f0927050c546441f815e014a1d4c0a708d6020a1cfca6d14fe1a1434082c1136e0a7c401435b94da0dec53f86830d020f4c51583b311150bc60998052850f07943de86ed0862355210bc6cf0105059610d8a82825f1a1434082c1034604bc1bd8217050e146c517816513750a1e33f8681110e201c1d9829f1349085e33f8681144226b454181870a361eda097c67f14c626ac50f8a73030e0ecc28d87bc8213001c33f86811312262c4c18bcb06f632ba083c01d0cfe1a14083812f14960dec0848217090a153c14385a3057e09c45284287949a292c52c86850d020b0423089a9089a0a7c4024217883e2972084c12f14960dec00e8a4d020e19fc341868107a6042450e80a900660ecc443851b06b62972097c01d020e315c0da867f0d0a0e7c1d484850a9e04bc178837b042e168c14d82bf09260a1c13886ff0e861b4454785cf88ce24d22d1c033015e1ec40fb805289271a1415f827114f10bc662b81b514c629bc0538492825f19fc2998c570d0a1a0416084610b460dec0978a8113720a7c403842d100904be0da8467025e26b4053808306ae1b344d0874f05e233aa097c37b015e1a042268357100a0a7c15089e7147204bc2e5c03700a5168e62b81b514c626ac53780990927119c0418bfb0d9a269c53543a998ae06d41d4849306f6085c20f8ac308ce168a20fc3a9006602bc20f45a3815e2a0c05380830d961d4c36e86fb050e0a6c3d88cb50306276405c815e892700cc0578a73083f146c219814300a50ea633f86850d020b0423083a906f6124c20f8a8115860a7c28d880689271a14160867f0d0226b44dd851b100e1e5413884338d060f3c655441f8cfe1a04226880511360a7c28d8a82875319fc4d58a7314de146c36b439f803a041c62b867f0d060f4c08480a9006604ec1adc485055f153c2b581638a0e014a09dc0a9036a04d41bd821703a61b2c3a986dd0df60a1c14d87b10276060c0b1815f017631d20e9c157150228b456180a31b05055e2338083014e0294510413b815230da09ac6830ad219fc5318a1f14e629bc096c3b30a36155c46941098d0600741e9867f0d0a11840d18109090a153c2b584d702ad042634282c10cfe1a0c340856902120dec1ad851b0f6e226c4518887100e01640ed89a482131a0c2b48a631356287c5398a6f089a0ecc2ab88ca820f315c0da8007130e26544c4898b014e119c1bd821701061b2c3a986dd0df60a1c14d829f053a25ec4c2803d020e32d4055897d00e202e40c1815e820f0dec003867f0d0604ec242854f0ad60d5c26b897e803b1a0400e808b0352041c5048a0f14020b5c0848d87143235ac157829508e627fc4d1829b005204b41ac809b142104b62268a108213280416b8a0f0352023404586810c0a28442cb8467025a0abc14c89a304220422096ca0f1422119c045808d0c0a165c5008007130206a40428135013602944d189fd0066074c096413585ae3322083c1070269074e0f48052825b023404583a90c01042604d870a820f041c003899304e62a32083c681003a022c0848299003218ec083812d011a190c2dc842682130424083810d959e17344e94109820e04b420a801d010a022c34081c1039e0424681810d002200cc14c81d2821b0214086805283a7074c52185cd1875074e4d58a1f0fb629ca084c007179626644c18a4313120abc0d187db12f5041e096801d011a022c3008607020e295c16b8c2f157210540d481c1039e28ac2e78abd13822fca083c01d011a022c3008681101a0e7c00e808b011a18040d48109020e07140ab8acf06f6074c4f18a59143a02ec23380a501061b2c3a986dd02be060c1d4c3131b1d074e00383570da625fa0abc6850d0211840d18acf06f6074c1ab8a59143a)) (q (ReplayFast.packedGroup 6 0x9ac13282bf151a04bc1aa86c4825f0dec33f868114f22a4c28d8807053a28ea086c15b06f604b400e8d5f000e04bc0e9810d04c62632086c007131619fc3428681130a0afc08641d3800e0d545e5412f800e04bc4c9415b803a357c003898904d62992096c01d04d204b209dc1c1012104b60038267131904264c7826b1511041e0518097135900763418685003a041c5078a05025a0424508813b1432187c3068a191402190c31d85b90d72285a09dca011412315c09d81c5000e26041578a06827719fc0e284850a9e15445028a11014e119c0038981015e282434183b1079e07f413889ff042604ec0dc89dd09c20844506413b800e2604625813b05361ec44d14109825a041c00e8a0918ae27dc50a81091432283c502800713021a0c342861f142231fc05383a90c1a10b436489390ea211843958033028a123c2a98a12821328546958a0913ee280462b8a05000e260434186851422029c0848a07028609c44ff862304261c2c0e98597011617fa084ca0913ee281450a83a90d921d4438180a707620424181412d820e283c00e8a0918ae281434183d313fa28240968135886232a2096c12d02122842096c0a3035e3242084c60f142d041e00e86830d0a041c54d8a5314f604240968a691a6e04d454e861f014e056c10c8a8882b729a452986430c7606cc4f584e10b822a6463f85a702b6341210cc007131e09c451e82130596372c3854135826a04b65298a7b000e263c09681c5153a086451e82711511086633f84850a9e154405384670596084c0b181b313d6138454c821187be0efc20b41638426029c23382cb0b9e1c2c36485970ea217f430287030c0e0ba466582fe825b294c5f88aa108e22a2453d8007131e09c451e821305961a0c3428a9d014e1c2c2cb812d05d214fa096ca7b014e28f4533829d025a3122084c107003a2a6c0848a6914f6294c321863b0d061a1430d85b905e22a8a09acaa10a3629a453d86830d0a186c551860b18cd042652981350211055e1748604826b121453d8a25014606ac3418a5305961a1454e846702ae1b243a8872b025a04d40458cc4826b2a7433f8bd50a9d04b63078aa2821328940d58a7b01460b2c550847101061b3c3a487410a3628dc54e4107803a001c0da8c57020e042409a81c5025a264c53f8ac1157211b4053860d01061b243a8870302c6124c0e9c0af0431058e4198a7e825b041c00e8109026a071462b81b502c60c0423981d3025a10cc547842d014e183445985ce825b00740838109026a07140b18007025a0abc4c3412d836a007462b8107021204d434186850c3e058c0e2830108e604b40e9835b0c6a191c31d8379015e050c1388205041a31ac2ae8675042206741a78374842306d43428681058a0a5c41b821105f21c2c1ab859b04362ad21bcc473000e32ec04186cd0e9e1c7428b800708e610aa1adcc6b11c504b600e8107021204d40e28163060234440e28301055e04b2180ca95000e2674157c0af028608661028d0100a5058e34186850c3e315c0da86430c760ec41e7816308e6074c10c85b918d60abc6858a5906061c243a186d10b9d0abe321863504e21a142c7836f12f225c44ba85c5156a0d5c10dc4e113f108660038cbb132a020c3068c4683a71a0c342861f0c8618ec5268a810b721b54542412d800e04b20b1c3b10cfe0714003899d150e2b1c057827108ce029c5248163189626f414d829d0f6229dc0fe82190a9d04d6083801d026a2b0453f8a570c8618ec341868506b504d60e98107003a086c09a82af14ba190c31d86830d0a186c2dc8300855f190c31d86830d0a0aba10dc21b1599074e083801d0c8618ec341868503a6295c53f8ac106b7186c2dc82f1157d074e341801d079e042408386430c761a140e9835b14ba0abe30d85b9055d0d6e0e981350c8618ec34186850c3616e4157830195960bc630586b8855f19fc28d828798ce17a44ac41d3826a0ec462b81b5000e2674566814304e236340b189bd0066001c20f899c82c7292409dc0990546312a09aca830a362a1c526867f0c8618ec66c8c88821b0a744034109820e007462b868307a604d40848a5714fe28ac1d980a302c62af40e78c2e821304d40458683003a0f4c08386810212073c086829502760a6c6558c57036a05941d980a30862312a0b2cd7d149904ee1788a1c82131a0c00e83d302120de40b241358d0600741e9810718ae06d4003867f0276264c53f8ac114560ecc051835b02c62af409a81d30a9e0e7c37687490d9e1c1c04185eb1b45074e2328566826b28ac4db81a30269058e0038993145606d433f86811b1a020c46a888b0d9205643a887c10dce34040d181e101520df209dc683003a0f4c0838c57036a19fc0e982af06f20a1c09d8a1d1466288c180854f02c61384178c35713bd058e0038983015200cc0b1863b0c8a0bc4276430186021a040478295145a0a6c05388b48277315c1d983dd14c21a0c342861f027629621eec0a3076606d433f83dd08e6020c36487510dce14742b3839f0a9d159e340808f052a0a6c625451d836a028c23980830d9a1d3c38e800706ae25fc215c4e1197226421eec0a3076606d4003867f133a08642a7839f0dda1d24367808308de16821cfc551015200cc0f3837d8222014a10cc681011e086414a829b18850a1e2998c57036a) (q (ReplayFast.packedGroup 6 0xe2439148a38572226e0568074911701bc0d3488986d20be2443c0e905f121f612182ae906703c41b182f8901b1a4c3464105817e05e207fc105001e03fa1b5c64106d60be2403c2e70759201624e8302900714043da47ef87d2109a3f5c67f0d191f6e347868c88271764311440b8816004c20947d3807e115c3e7c3e308191ef6193833c8f6f192c1a847b5893a0e523d8c49d06011e56128834e8f0b01bc231475382e206923a8c40306011d3e34b831d0c351d3627a866e8e97092c178474989f219ba3a2c6950d191d0e324839f06b601141f2840c8e83126c1ca473d88060d4239cc69903fa0f4239bc57706b51cce0b883908e530c9419f47278af2006a392c697063a0f52391c2e707551c8634b868c8e3b12dc313866e8e3303d4180452d8af214b238bc1710e27128c1c84319860e0c62388c6330d191c3e27f85628e1b07ec0f680908e13143405982048e0b13cc337470381ee0d3a37fc2fb054d1bf606c81928df7092c15746f98caa1a3237bc21f05251bd618783ce8de7076c0c846f18ae2175a376c0f707291ba624b85228dbb0b9c1c48d348db302ac04846d78886346422346d59a2a1c6a20cc4190da7337402646d1806601ca367c54b09460de2366c1c7018a05e2292c52517691b2e04480870c011b26064832d02f1095e327822304ad1b16251854106f1054e08784d702a51afe04d802b089e017a35ec06f034516c62d585b10c9d0f261e48cb5033a00ec15c82b70cea195435546b985a6321a35ac58d08191aae1e5868c8d4b126c181467d833a19f2351c46b09251a860e7810e8d3f32c463e467d824e081233dc30f1979012604a801f009119e61bd81b502bd19de1d180908ceb03f408280c1055d19162ac848a8c6b0f6420b45f38b1a10422f7c44f00b917ae2ac81e285770aec34645cf8032103a1c0c32b0701169e6df804e8b4b0ddc0af45a38d4e01322d0c483178916561ec84188b2706cc6dd45918e56122a2c7c3e1082116361f383e50c9d159e01e82bb08b601d229fc1b7092514c617783ac8a5f1a3c5eb4235846a131437e425784ae14b62bb801a8a5700d402944e989d213aa28ec0a10915145e2358d90899b19445f344cb8d02301a264c1ad1b3511462448450898f1d3c39b44c58e9e1bc2249c75118b9123e3a88724890f1c3c3a644338e1e1d12218c70f0e6510be387871688571d0c3a5441f8e921ce220dc7490dd900363a9800c87bb1d4c389400d8d4200320adc1ab02b508a63318228877f194433e43b58ca22f721d4c65117bd0e7e329858e869b195c1a6434f8cae0d3a1c7c681071d0e5632a84c6872319fc296438d8cfe14ba1bec67f0a610de633f852a86b7194c2c643558ca616521a9c6530b210d4632985928697195426643498caa1322181c65509890c0632a84ca85f3195c1a542f18cae0d42157c65706910a1e3288676850b194433d42738ca219e2135c6810729099e340839084c71a041c6402d885200b212cc6611849086e32b8bec828b00e40a24007800e265a10cc00713250846003898a83c3001c4c741d3800e266a0b2c12503c5058e0e0812718c1056e05c818502bd050e2ac8a3e826b081c1028699177104362f1845c821304446834107838a157410340b78a9e128c298402d803a35ec00e8c79140e00741708681075e02341d3867f0c8618ec05b831d0c0200b205bc01d05c21a041d781d118f2106a041c70f0e5100b62dc8287050900760418a8d003a020c544401d820e00740df8c55032e326462c80830d0604241e7815b195610c421680b71abe0ed44f481b9021a09943ca8a3b139a26bc016809906b10436084808314f1041e0418a89003a0424041812f0d060f3c6558431016e357c13283b5026a0ed453c8a230372028c1d98cb3189502de00e8c59021a020e084801d18b2001c0418993153627c413586e8810719fc34080b704d609c404181bf015e050c0c0800f00a5020e0aa80831a9a294c5128a7b154628f40d682cb0146084c0838c31011602340e58aa11afe1c2c2cb859b0c0a29a2083c213059602d405f89cf005a041c3858259085e0842083c59b0b3a29a454c848302c62a72041c68307a602dc62b8cab086210b409a81e10116021410c81b918ae31640838d2d02ca028c1d9808318961b2414d87511a661ec4373818303a5041e083835304360ecc3ca8c4a843726b451c8a63054200a41ac41e198ae04d40f0821986ae2872108c00d0d561be20f0c67f0d02060405f8c55030606e462b8c5902ca028c1d9808318961b2414d87511a661b9c0e9c1e102262ff414e89c8826b31644ef89e713c206bc05183b318960a6c14e8d3313c902de62c80070d06263c4c5897f02b60b340dc83d312ae260c05b83b31a660a6c09a8c4a82b706fc62a81970306326462c8007131625fc3f5897b12fa0b340dc802702b6016c35f87530d96173c4ca415b800e0a6c14f8d33131102de62c80071316255c4bf898303720ecc0ad897d016e044c0e981cb133211c463841d3800e31644bf8dbd18a9056e003898913161a14696897b05820a7c4084109800e04241338269131904be003898c8213001c0848486825b02fc00d4109803a0424139801d18b204364f4835714a1042662c85a4803b001c00e8109130209ac5034109803a001c084801d1abe1a14096815b021a) (ReplayFast.packedGroup 6 0x2b265d48276855b09f4156827a958f19842db4ac581b2035c3ad4ac387d6005c3318ac1821e13c255fc3130c3d2af600d83351577129c3274ab988fe0c4c30e4ab789e2139c0858512956b029c62047db8ca21f6a51ac6950ad10e0e23f8a34848b09141c149e385ce278a457c21f04a6006a456c6f10baa22bc2f488ac862313d425d4245887610e40378717048a06940d1839109560c441628ab3843e010400d431185ba02cc14c8a9f002207a40804245887210ec0b7816b00de09141628311153d091610f824495630a64048821f062b0c541624245848a006a406c65110192abe045820c955b087c18c82c487070e0c3894aab843e0d42551c6f110f52a86378897294f303644d448a192e61ee64c9896287070a04214815514f20e0c4508aa10f710e0e2148281070529e61468177087210ec53c4aa181b22a762eb862d067d29e6145801b00ce29e2420c6f11a8222c21c1c5d70c5a0e0c4204a9b862e28d254cc40708c52a5e3788962927f1bc42eb893f0fba18b44d74a9581b20d0a549c65b0cdd2a3e3788948951b13d448b4a8b848e0e7a543c24705891dc60ec8770950b0ba430e4a8383b6063a540c2e90c3529fe008800f0532022c0bc4a7d810e021414c801502f129ee05f8102841706fc1054a7988c6011418882c4914335044504a778c5e0cfa3dccd410f710a2e1458175012120fe2eb862d0ae20e0c41f4a758cc61a6a42ccbb31105168e27a8858839f02842d14153839e054a35cc1b50d71050e050814292ff17144bf471f81421c7a0b2c09d02c928760148a1c9237171448d45ef813617ba45bc2e1116d22d605d88b48a2f029428b43db88ce0f6a3c2c1cb0f0929ce0e58a30944b009c51245b585da16d2538c1d10a611d2e1b0874a94df025465f4a5f8cfe1a040bf801702fa023422381c9003926ee196826286e31a444dd427386e209ca292c1cb0a4901e62ee85db14be01e4044807700ea298c009844480f317742ed8a5f08861104531801300f1297e52f8a6900e929b62218441093a29ae1f1830094d300440098a678526023c2204a658c56148a1c6c1710719298e0b88a61872219341c94a5f810e022414980190881297624282e90121296e2b985d694b307f42b44a5782e228f252ac5c90ce1276633089d894a70cb41c74a4d890a07442a74a4b87e625ea524c0b30ac929162f4891e94871e042e3877c9483214c47a80d90f8d24762e185c91239245648b89151225271600f89c48da302a43684a3f806a02f409480fc947b12741c84a3b839604121acc09b08da0d6251cc64f0b1a28de2be801a946b1a5c30f43db87b6112c21a4225844a303a33ec1c1015619f2018c0310b060fda3c2c47d0f09283e34a8a0e8bff19942db421d843a097a2fec5fd011e17fa1fac44f0056026c23483d90c6a1c6c67883dd0e5e0fd427b848a94670c9c3184a318a4e05ea517c50d040928b60d68d8494570bec1de4a2984da0e7a512c18b012e0172511c35b144319241804a1f940e144a50ec2a300bd28662ec8584826f04dc2198538942f0a0c5d54a158c9a284e32084f0942308cc1a142d185a23352507c5dd0d19283608d81ad03cd282e0168218941318a419f4a0789360c02502c575073d280e324863d09d916fe34b89de8b7716fc31e85ba8ea3126c3a847858a4e153a385c5e30f09084e109870a87bf0f7c21a41b3836631ca20cc4970969000e00580030831280619389c88dab1b5402e49ff8bc21a324fec66313b10bfe6e482fe93f72ba408d8ad693f3044c56b49f793ee046408f8b0293ef2c2c08a8b1a93eb2b640898ad293e7046408f8b0493e3178412887b78f6e0aba41dc5750b791c7e35b871f10751c2e165870a93df032406081a08b47122c2d1872e93db0224043860493d70f8c21f49e9815606640384621894a0fb4327461d8c3a1a2431046cf88721b3a4f3c64f13cb11fc1f6844093c71c342b449e180b206524efc6810d1919ae32d866a93bb127c20749db8c5a0d02471c1c311c527661b789be93af068c0d0803b00e916162ba835a8adf15bc2c247cf873e0d6c02287ce93ab0cc4072834e93a717a42b985d0939f178c03782c0939b033c1a049cb84860bc24e4c65f0ae618c24e3c0cf096d270e34989c18cc60a1a4dfc693050d26f617982aa937714145eb49b984020f524dbc3f3096926d62ec868c93670c7431149b181ae0cfa4d7c0d9067d26b632e866c93570c9c069833e93530c9c19f49a789fe1d024d2c5f70856353a4d1c5710b0d268627a871c933f13dc455499d892e13dc06b84b693230cac4c7418593220614586818915e926464c88b2c933709bc1ea49998cae1a324cbc01f009635a465f499587320ee24c9c4f5176509ce33185090d2609ca4c8cb0903162bca0c2c185030e2bc24c7c28306fd2636115822d0c9d262e343868306662626327822d0725261e3898446930b11c424948b7816622da4c1c0b313030714048491b8b92246a4bfc65b0cd924562e385c5122925f627f86ed89361bb24bdc5710b1122ae24b84b68e03198c455415d803e0572243c4870e0125ae02081008b6b16d412f4957810e0832455c505115524d6634848c91c70b9c04848d3870e0e9a465c0c90301003600686b2916f070c04848b5836636da459c045003522ae3488c148fdf11ec3f748a78392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab2183c6810fb60c1a1dcc32717bd0c1e4568637060e1f64183862b112221a44688ab10d2a2a2c31c8263072e0ee40ea8568981f0bcc30d4ab195620c9419e8231057e0bcc1de81db12852ac63ea894291bb0bcc15f47ad89ea2a4a335c5c50cd50c1e45686370c56224418387ad1516298431c817515391eb631588910a621eb2183c087011e0c1c22082c1002601ca298c3130a611f560ed839304c605541cb86f30776015417982c08f5b18ac4568aa30c6e10a43ea87ac8fbf0fcc53b47ad8f5a2584607892e8f5b23743ee87ad184a13cc4bf8ab10fbd237646e80d906860cfc118832505860e4c02a81550df923764388c0f10b91f5631588ad0c6e10a44c988dd0fce303c3ea48dd985e237460788cc985f076c61b80d9150606540aa805504ce0b041cb8c2e986f21e44308c0f87e61154607897a985f0bcc1dd4c258cde189c3388baf096a160c3f44c0f846201541614c0787da1f3a5f3c47f0c312f9606c89a097bf08c419e4bd58aea0e7c1ad8253178b0f8c00d4a8b8d2a277a315ca8b0c552eb623f861e95170a0421485d70ada2a2a596c4ab02ee0e42582c4290de12b3634b86229563128c5d649478d021f6a43bca5b10ed18ae14088ad154610a4251862b0de2296c4a285d70baa19942b686250bce139c56384f30cde251a315c28108521bc43154a7781b2257e53b84b88c57128c5588281115a2a8c31b84290c5613cc27386330cc619944ef8695159a296c06c896d1342257a315c5d70c56290425b4acd95b21f72558c429115a0a045518aad8baa175c37885e70ada15cc2ff887695470fa423d84408e431bc443c46378d0205c41c88a610c6e12ac1f5828d0e42277c22086950112023400d8069034a068c073820c942711fc3024531848e0afa1c1cbb312b907364568383011a111c1f58245180614c40e481cd14260e4a298c08d088e0fac601826304ce19040e384f08707091445683831546099c29883ad060e1872551c245115a0e0c0bd8017066a111c131808f07590e0e3408697062e0afc16083830576111c31c80170726098c18cc1c902f501b618c806d047e0afa54ec3ad04c5265618982c0915b091421c8a6102ea05dc21d823880db0c6400d806d058108e618c82bf058201b411c801a91231a5c41fc3170c45200e042880285130a24159883f152e216424d8503115e03ec10f8a0708ae2f6a3c6c1db03ae1e3241fc289056621646018655050210a424d874109ce13bc31d866517fe1594448883f115a1bc459681590f8d224614087210de2237c44887c71212076c4ca42b390b20a34159806f150a29f43854a8597620c0c1ca83e314ff038c00d4a7d87c6130c00d8a6b82da0692159c28d05122b3442c8bb108060c041818c030a0622bc05e84f10c7a0aca524cbbd0ecd22be00d80fb14d51dc63b887be8ef713ec3bd4859880a01b42314841811a0eb2159c3510566118a096c303072a0f8c096480382f6022400b84468517344c0bd42898caa0a04214867f093a10ec21c839102aa0a2c401806f02de05ac3468719003608b410f8289131a2ab41628091156202cc445870b0986292434d86610e7a20fe54e8aa28e33101438c4803893a0e44145843b14fe200c2018301017e006c457822d06a1200e401849d07220a2c0aa828108522102401c49d07220a2c21d880314fe10a441f801b017e0e542798858907f0a04116821f0e7a2a8a401c49d072229fc21d8663093a0e4433f8655131a006c05f880282e712741c8828b087229f441f801502e60a6454f8a84907f12741c8828b14fe055421d82810852006c116821f0e7a2104214883e95eb19543f54a9d9a8222b2145c4390876019e0bb828d0516006c033840508c52036046810e848b09146018af500de20345328a97030206940d18a9d024e04f42774a9d92d6040416280111ac12a5e00a801705322a3e047844694cb022c0468b04938f07241d5480d95ea091447e89c7101a216c1468281085229945e28bd5151e2f9c3c14a8f8bae1e2c312874894cb10a459686f10bae18945f389930cde1e4c54b84f303ee15924e3c80d10b601bc1408429138e2a1c1408a8e938f2f5c6078429165a1bc44b184f517ce271c0fa8792901b0a042148a65101a2a3c603894e901b1a04406894e94cb216c146828108522f945328bc5180e2f543cc80d71539299642d806f050210a459685d70c5a29940aa8bde97cb01bc1408a8717c9271e24b89c711152f96340880d17c9303e0378a8697ab07dc44580e701b62f5400d4bc5851a01bc5e24c078d020a340378bc517fb1944348868c97f7129400d4bf185021bc25f6c4e70c9217fa5f3c0d71aa12f962148aa097bf0694067833e97bb05543744bdb86260b125ebc1fd0d3215a25eac3e30e152f3e0f9810097971a04329868d00de1c8434a8bc58e160ffc203844700360224046816d034a068c06d820c976b1a5430c4bad8cca139a596c6f112a92c362828b0b8cc6139a532ca650bad2bc61f68af095030b745404b09845a087c1cf4b05853200642234af595ea23f2581c50709cd2bd642d82810852175c31689af0f99243627a890c95e713cc25b4af187c60d6a574c47f0c012b6637885d70fce18943a64ad782aa2a0a569c575158d2b36140842915992b3e0ed8194959b1bc448c4acb892e12e2543c30f150d) (ReplayFast.packedGroup 6 0x15e032815f00ae176c2ee85d9088a0fb4221847f18062b1c046808f0852034425c87af054d0346214895508560a9a02bc06502be17742ec85db0c0e10a4390805706ee228425c851f01a21e8a28fc82f062224c225cc829062224aa02bc37714f2218c02b887a885709cc56141cd8af22aaa0afc947039a057c34a8065146a10ac23f8bb48857111c36b80130156277c4f480710c720e4c4f1838e839b057c34a806508562afc23f86d700de0732215c69508860c4c5d642a78c660a043748155054d057e032842b02be2bc4223847f0e9e2bc4223808d011e10a425c87d712b912e65d9824589ea24420afc42b00ca057c603844482bf07340328bcb048a01bc11f82c281a313d424b8c650de20b5433584b70a3e1ba406885350a6e17dc0af8c970e8d10ae3cf871100ca10a431587df085625cc3d088388857125c30383770f72319437884b905aa034428f86e908f206dc0af86e3085625fc2fb47df92a625744aa882909ea08cc5d747d989ea23fa3ebc6e902aa1f461d683208f4725cc41c831112751c8639087fe8f3f01943cf8ab908851e7e0e682450f370c4c4e7471194f2216a37ec0ab00e118ce3788a5b12dd035606a87668ba3085450944538c82192c2db42a982f60a9e1d6826684270aac31985d080cb0a9c03282130bb225243d085dd10450a9e426821388521e7c388831100ca176438b87e90e221e6c3cf80650bba176c38b807900b2036459684290dfa05542298195072229840d580a507d60a041128a690882296c15382a9020611941098aee8e23019438b87110bb61f5a388c79b0f3e01942ed85d901b21c423cfc0650bba1c5c3d487a30f3e1f7c3cd479f80ca17742ed87170f3629e43cf47a380ca177438b879b0bb229e43d147af863a18723cdc0650f3610a43d783110f591ebe2ed88628f5b176443d479b8e2e01942ee842906ee17642ed879b0ff6015c3fb472190c60c4443d462986aa0e7c203872680cb019447e4529863a0f3a183c1db077908566b6862280cb0c1c10a862900ca14a43e6466d89ea1f12032cb2d087205c453183910c921934265838f06a2115c20381a300ca238a294c529146a1a542b186290ca616fc0c1866d0e26141c0ba82048cdb02cc311462f84620e7a266c509099914a653c86810a521f6c44145298c52194c2df852901b218bc4d088be8c5f0c1c214852901b22f9440a87290c5d18a63148307085219b439087b30f421ea211ac42904691c865f88a628cdb1c5c3f4406580ca068c5e781a48c5f03641a1833f0c5a175c14082a1053a1bf41db8155072e09aa314ca790e4112e61a1833f0c5e18a425c85830cd91e9e0ea83bc8e4310a4390823510f51c8634a868f0c57220c294c99310e908562948a63042a1f6410a8529060e1c845788441124e208c02c847f0e9e2f9c468869514c218ac4a14721842a0c1c214884d124e208c4a4863780b208cc63282ab0c67179c2eac2f30c3908562948a63042a2a8c3198af1088211fc2dd85d50fe22f9c34a87ed0f5a1f8a319c3070a52298c10a87b3085218cc31b84290e421f5a31bc4290f461e9c34782348c67298c31b86328f4308cc3de46378c6e1c8618887e88c6f1f441198a11184a12cc4bd463394c61e8c61284f5046a1a543d0431187e61bc422a82a1149508562948307042a0c44578844108fe1754319893b0e4220e2319c6370c661c8602c86fd02aa29822ddca050b76098430e463397ce1a54319471d8462281231bcbe70d2a2f944174311842a14a418383110c6e036421487210e22016411a86fd08a606540aa81d5072215a424a83eb096e11042ac871d12c11c8606c86950d2e1a3c53081550dfa01644668a83125d18de06c8637085208d441846378d2a1a5c3478a61105a2b5c407431188520c44214863701b21c4402c8455032a0fcc0ea856917ca258a388ca11126518de34a8a6102aa1bf402c80d917ca0d0c119892c8c672f94498431181b220c440f83f3046a1a54188882e842b14a4183821515e2110431986530b7e2f9c38e869510c21ff44238a6110e6016431546338c66194c34084290d1a1a5431b805908aa0fc41ad835513ca08c44de861c8c6f264c42e46338ca61a04346869513261fe211acc650bce186210ac215060e1a04214823518ca179c43183f308aa01643fe85d58d1e186211ac7db10f1015e02b86f0842b2a8c18383770852175443d886300af0fcc63282d508aa292c02c8057042a08d4513462b82aa1bca2eac62b0de2175442f87fb10e2179c02c8695181e0a9a294c529060e22b431b822505022a8c21486f114b617544a285e70b7514a618388ad0c6e08941408aa308521c8431985290de2175c2ea87e70ada15cc2f381710e2225b2294c633060e22b431b822505021ebc38b842905021c8456c852918491ebe55184290baa175c37885e70ada1ebc43b81710e23170431f83908c670c1c31988ad0c6e0a04551842914f21c42390c68f0e3a110400c8a8105251c763478be68e231c8437885d50bae21dc2f3856d158d18ce214830715460a0445686370c56060c38880d90e3a14a6279828115461a0421487130a5224fc34a868d0c66139a388c42915460a0431582250d021bc42ea85d710e221dc2f3856d0d2a1c442e048ad802a005c533489180b2115231bca6915e22c2400d462b97ca)) (q (ReplayFast.packedGroup 6 0x110c23f81cd097202342228017011e17741f183ed07d6015c214835104620c0406789db0515073603381750472015c22283eb0c560a2203cc23300f105d611c888302ea073403785db00ae216418c870a839b05d402b823900ce126c0e6828992e615c4193807904d708cc41c41cd8c6e0ccc2ed8403039a0c04231819b072505d602b862f0bb608e4033817508560acc13582890602118c06780550ebd10ae31784290de20a04215849f09421c44223442b885218bc37882810f4610141f18447011e0234243842a8f4718bc2ed830108c600ec61e8071010e200c3e8479b807602b4038417580ce015c2ed8175056609ac144806d80da0c023afc7f112d22b3c472417580ae18bc11c806702ea25ca3a3c5dd06b51c46046808f055108e611c885a8e13014c13f46f38e32006c1f1846303360c02335c393180a0e3a31bc62f0bb6100c57881cd08c6111c035842a8c671a5c52c8a35040222ba317c6550bb616fa2ddc301032e1a342ee87d0863316ec146879a84d71934250826b06320e4a312c5db0caa2a2a2eac0eb1445119624d8464839b2bc454781cc8b7729f4542448786662a72145c2a90502175a135c64d093e1284145826a88cb0c0c18084f30683033c2dd42898bb6115c4ca423980ae084e24d872082eb176c2018af108c6111c0478089011a0734038800f055104b6119874680f30d04319858880cf015c52b812d0f6604b40338057093a0e4432a85bf0bb6176403c85dd02aa10a40ba85710bb6177443187ff00b208e422a8583042508e62b885d713460a7418e8af882eb0a243d1885e825b015c0968a570f9904b60338057093a0e4432a85bf0bb617642ee8155085204b421488ef0c6e2072096c9330f4e20c2036c0cf1351019e02b849d072205d40aa8b2d14ae04b403680670f7208e43f8896908ca239211cc93b12d220e447282390fe1019e02b849d072210e421d806d025a2cb40338a5711ca1fc42ec8403093a0c0424380cf072205545418968832715e40b9c23d073d01b60968057032605cc2018a19093a19ac18140678bb205d4033806c82e7015c24e84030602033c18184f302e616ee504866e82e7015c201849d0602033c52b83910bb205540b9848710a22a0c3d54487946a32d4231417380ae127452b8391087210ec2ec8175165a05cc0364193825a064c02b849d14ae2cb455185d9090e2bc4220847f0b7618bc337865b0fd9121e02b8a570f65064e02b849d14ae2cb41c881750f722a8c09685d902aa189424385d515e2110423f85bb0cd61ed40678193119e016440845d58bb212742ea866b06061ed420483e3019e064c00d8055047e1bca335c8e10cb61c12243caa30bb21274578844108fe16ec243866b0c5f13cc18187b50812033c00d83430af218ba379c28d058519ae337865b12c918b632d89368c4b015c24e8a57165a0e440ba87b9025a055431288488bab17642ea4625885218943d786f310c601643ff462588ca21d22eaca05047e2f52232c5d91506033c180840907c6006c16ac579047e0e7a096c12d124908e602c86f283231994327412d8472015c16a84650322015c52b849d072210a43e385d50de225fc279828106060fc4202897b025a08c43d2833304b615f41174191919212741c881550852064415084f306061ed41f880cf12f62a0c0c7823303aa159440a42a1975e08cc40e4191893a0e440aa82a10d2a28d42b181d509e614340c8818f077a2ebc06982a30ebd0a8624e839102aa0a84067839509e61892150c19315060d0c19f882b0c5a0a842eb46258cde20c44b1862503b61bcc2eb829f0779119602b8a5704720b5423287e90baa13cc33545d5975e08cc3d4446584720b5402b849d0722295c59681750f72232402b842908ca31942f384870cd613cc2ea466b893a0c0c3da83e30bef010c20745d5975e08cc417448783b617541de4465893a0e440aa842908ca24b43d3882a88cb12741c8815503b61bcc54183bd019e0e542798baf054620c216ac05714ae1ecc11c805714ae12741c88175165a0ddc16a88490bb612741c8817514ae10a4232848718ca179c43a86950c3e28d43848562890f21c434a870e88cb12741c881550e222a0a16ac1550c0e10a43dc87af0faa1bcc5418289019e31943788395060229b416a84f307e21194335897b0bee121c51347d5908a1e9c3f947b98f72110400c8013115e143409647b98d2a022451a8a2f0ac51ebe3fc885d0f4f01643d1c455032618ce1f880cf06010a2642f80590ff508e631985dd00ae12741c88175165a295c14484390876177411c46338c6624923a3c97b07e20c0419389cc8c671d1c319479f88fe1872394c0cf0e511d1e02b849d0e4326a4388cbb3019e13cc1ca463380ae295c32a85dd151618ca371c04500820c02319caa30bba10a444188490f6621ec43a8c650de2179c14087d50c82192c2db897f10fd18ae2ec8af0839b0734149451f8d2e26ca25cc5dd1535015e02b88fc8857023c046843700360eb419a8262854f199433784f317d9057e17987a680cb176c3ed405780ca300c0af85db088a0fac02b8b0d00ca057c34485dd00f217642ed80570ac613cc21482a70ac613cc21584b9092e147c1198baf0f45147e4db881e8857255424b84b70dd2033c06c8155034a1fa2153c86310f621bc068c3f30831) (ReplayFast.packedGroup 6 0x19c46f88310f4a1e4a3c4c79700ce01ac60e8c1f11be1e244a48c1d065a200c3c94789904a1e943c447978d02019403582ab0f17256c41b878b0f4222023c5c32d183a307c3cb880312990aae33188470f15015621482fb055601544bd83f108bd201e3d088688f1720743c588c90f4a1e843b3478b80d623243c58c1f103a0cb451581d503ba1e1c24b8807184205541c981a30502015437f48078aaa201a3c5c8290f4a1e2a423c50906e60a12401c803133d1fa611887e8908b03ac2878394864306842d4808b03860c82035c65102e201ac3318717094615342a5837d105a2a8c220832d066a004c1f187d10fda0a2c043810100ea14240d18835824e13b2035c1710ca2198c38b84a30a9a0df421d882d0c4a01ac3e880e712ae068a416c681131219aa073c0e700d60692415c71907fa1892407c5710ba5201e25b8803819e22223fbc23306791fce06b89a88fd30da410d47df819e2bca3dcc4eb09da12042a747ab8342068c01d81008a1b1a0428647a989f22eca3d2c2fb0ff11d7e1b388868c6f0cb4619445186c6221a0b9c47d088501b61f8824b06a5019e3fb806d0f6a019c1ff845102e6216a228c5df0ebe0cb41c9816d177e18a2036c45102e601b4431445182e6112442d806d865a0cfc03687f302da1eac228840d17820d4a228c4a50ca61a0433187ab0c9d0cfe0798255069d0ce61b48286851304043f6417386721fdc4fe817284831fb411cc03f034905ce3fb806d02e605c438b87a9054e1ee42dd864d0c820cd41be847d05121104344880f00260f8c1438c15028e09043f6417384721fdc03687df0c6e15d4330817308a224f419387bd067e08c406b839f0f161a241b9828688a315d449188ef085a11441f883b906a518de3ef823900da1e9431b8803092e28044ba8937106a23843f482fb07db05541f648039256256c4ac882911aa12242f4831880cf1ed42ef80668fbf1f7c3fb41738aea177c3da81728fbf1a042ff4637924e24f44a5894d085a274a2ddc393100e0e3a120c96b06a508e63fb89fd0472236c417824112ce0bec1f642898f52200a120c7a90bb21f7c1cf832517bd08e63fb806d02e208e434985bb12860554120423982e2055403682391286090649887e912a508e63fb86810bbe1f6c120896702e21ed40aa88db105e08e44a9417382e6161211cc4970f560bec29184290bbe11841cf80550471090614487b50bbe05b422e83ff048218da40fc68907a9203e15389d7010e1f42406c47d0881200e3e7874306f91ffe12d85bc8ffb176450247fb8bb20d523fcc1dd07791fde03688fd1222264c49247f38f52132c3358011003210341a947ed8342069405580748fd3125c5db47e78022006420646278cde189c25a47df8f52132c1cf47d7849a0d520b9c3ff02e618da3d7c7af0f011cde27a84f90ef1019e03387370c6d1f5624b89c88f731ed43d485df06b60e7c1ff862509951e962ef87b50f560e7c1ad83ff0f491ed62ef806b15311ebe27b890e85131e1414447ab8af215dc31b47a98c9615e433547a78ca61a04312864e8f4b08f431b47a38bbe18a22d1c8510b4621323afcb090c6d1c9e3128262851f08bc1478090848308f4314406d8e4e01b420084090936198c1c1863680db1c9c204840100da0cb407b834f048218da38ec4fb0ec901b60368c1b0e391d1e2b985e90ba51ca62de85b704ba1802393c28b00da126c60d830101ee1c764418a4910e91c462d4838f0de7070c0d046f18c4a0e3a31bc625003618ce0b6866a8c5f18bc5cc8559168918be2aa8553168118b65a18b970aae2e6a312c333066a006a309cc030886203427845a983420694055820c8a1b098c2d4864e80db01b424e817106fa295c23e850d06020c0c26a83830e5219aa286c40308cb0f8c22043838ca61a0419985790c9d01b6488838300da1434492406d893601b21c1c46507e2100c22a8383120e100c1f888ef085a1144491445589f6306c3c143838cce0d043098383085a115402a81a502aa19bc31385228c271764309871d175d184e316866e8bff17643ed45d78aee29fc180450d881210043298681093614043a080e30e4e198c00d83330c9d0a2e24d828a854f022c0e8832085131c5c14480570852300c153894d13a614344a542a780ae0a246018429129a253c4e9894b0aea199432e8487054d16ee32985df13bd0a2652b8289088a0fac1f1806c8a1b15d43308ad3090f16f423f82ed0c010eee1cb81d5077510ae28483b487db0c9c19f83bd019e07540d0430785f60c1a18cc2fb0c250ace2ba835285531a0400d833314710a2e28083028513177c201849b06b6100c18085df0c9615e41f6866b088e02fc04686f302f509662ef835a847308c415541cd8bba277a0bac6050c39019e2bc835a80af073402b8067047211141f58c0302e908e634786550bb6277a0e6c05700ce07342808258839b015c033849d0fde05d62808b0a80cf015c32a868100ce05d434a8a350ac614343128443088a023c0468019002e004c1f583e30c6616ec45741758472220c033823902ea11141f183ed07d6110c23f8c0300ae10a40e6828909720c043a3828b050217fc37885d70ae625b2145c5dd0626023404783ad0582066c133428980ce05d4221847f039a12e42228017011a023c11c842905520a04550806702ea))) (q (q (ReplayFast.packedGroup 6 0x4c62dc80e302da03340d081310e211eae44f8c9510cd1e965e0871d01c20be23cbcb9316ce17345c34793923e2a4c492478b87c21c720a5c15302951e26043808507551e1e14188b88ef7133c26a82228eef0e7c32582ae8ecb0e7c32585770ebb15e41a7873381c2006a392c81509ea204a38ec32f0662006a374c4010dd10dee1bd88b48e2f152451a47058d2a1d1430d8c2d00391bfe39b877709f623ca374c0f70ce119de3d788fa8ce327541a7832f0035184e07b82f08bdb17641748b09053116e65d8801b01c60e522a2c925048b091447e454391723504441453380de1182291c0e905e1148646388bd09ea22fa282c3990ed912de06080c30c9d12d6044808d04190e36255839086830e8433b42a78cca16e2035c4ff0ad50156033805500d613fc033826b8d32304a035c26b00aa19341c6839501ea03ac18183350c8201ac207828f87c209ce27686a109cd09ae1c6805500ce09ac34a82a7134d09ae1358055071a09cc1a0874084e709ac139828e877b05c41be42a7877615aa135c273054e0e341358054877707b40cb85ba84d7126c181888307e209ac4bd42a7871a019c34882a70c823052153c0670d220e3402a82a7134e065c2b5438d80aa13fc0334321810e02141d642a780ce16ec153831983da15a2186c1f70ad50aae13e85cb04ed09ce02a897d00cd099e0fe823586c21c9202acbb300a9089625982ae81cf129431083ee81a30fcc476405580aa249403386910c8208d202ac05504e6039c0338079044a03444764225904e24a4525823304ce21b2073c27311f501e62a0871680ab09cc03c8055129e019c34c822503fa0c6452c856b0a66141c3d581551842241203cc055129e089432b8905092e019c34c81fd14b215ac29984cf09aa20b40aa852080ab17b44a7805500ce1a54482849701cd015640d85ed129e0154155849700f10aae2f687a110d9015641c88c712ba125c25b80cf069e08c426581550dd2015449042738e02019a11ac5051829039e2ed84b507e208d203cc83911ca25e417d80e712ba12dc067807902aa148c02a823104660d3c44140e780ce05c41c7839305020b9c0738545160a0e32073c06702e2304404884390a860e3203cc38f07760682035c64d1055019e035806712120ef4035806700f2306c3bd867080f30ef4035806713262522035c06b0f4201e4417406b80f201ac196887480f301ac192864d077a039c03c80e7077a19c427a87a11045039e1de806b065a0c8413980e7077a01ac196830d03ea0aac147430d877a01ac1968a4882e705cc309407980f2306c382412d8d2e0c341ea40e7877a01ac32680e718361bfc0968705976613ec3ae46ff865a2ecc139cc1b0e39039e03580e7077a0c8437f882904e6208a37fc32100d60c943fb432180d60cb41de8bb309ea21a2073c32d0642039a319c1f505550cce21185b680f315c403c432198360cd4199864d14ae05c41be854d06421f4407a80870036083421d8075034514de332864f054315ec51b406b854201ac29b41df8466077a29bc7a1105d0d0e2be87fe854319c403582a110ea13cc37642a18ce20ef4035894310ea13e43af8790845b0ff4180406b877a0a8427d806b045a0d0c60d8762868713cc119834312f6033c31942a180d60a841de406b877a19c427d853700d6306c3b2406b8ce214dc03585a28ce32ecc1de45298d2e14a22f6c1710bda1c5a319c3f1069517b62a685ba8a6f14dc11645558e0a0e5229bc57101ee0d3c11883190b120fc4180849f096708ec124801a89331e8442d422d845a0ef2147ca55110108b64c98823100e2ef43af8786844b05c41c984cb0cd608940b88393045a00641c783a30e2e128c2a5837d051e126422042ab86da1c92073c1710c9a190419a873306fa152c2a687d1010e0aac07384411546004c3f68075034604f441a43ed894a15ec0c843bd80d624921b2cd5b091509ce27a8baf0832160c338426787e60ef211ac23508b9077e4bd84b30685056e1f988e680d701ac0ad806712c501ae1b281df00d6056c133882f05160fc4139897a84cf20bc13383ed149614d4119886a87db1e8442e426784ce21921b2c1df00d6056c60f881512a6250c29a88e683bf056c41781df02b609cc3de887483bf01ac0ad81df105e307c196868100ca198c4a983651282125c1b482f90fbe0a121b2c953183e1fa419688bf00aa2e9c140839317ba250a18cc0150c6509ce119887484cf1e84410406b8ca21a040b886630e2e128c416854b0a9a02dc196833500d61a4c139826681cf05c421d80e70c490aae10687aa82b727f40ad42898a021d02133c10f0512126404883a104ce2a7c1b783ce8513198c551844109da004c280828883bf198c1b289be82b7019c48c881d03be056c155806b11de10b4188878b0d1e0ddc47e41df80d6077c18c43778cc6140460a41df8556056c1f68663183a0ddc3c18c1f03be307c47e8535885a0c421bbc377127113de07b82f887db01ac48343bd8976292c0678231069d0dde3478338863320a43d0886e83bf208c27b80d082b7019c34080650f2e25c43cb8067089201ac3c4879311be255460d8377106221ec4a482fb02b60fb4610415b892e0bec29b8535063217b41de81df0aaa320425b8c971a2a056c51286e90b9a1bfa18cc2fb0632155c1de47938f2e) (ReplayFast.packedGroup 6 0x10320b3c33105f10536171898280c7018c18a41478116023430040cb8bb2032c125839f0c9615dc19f875c819717640ba80cb00de091c5ed40cb8bb205d406586950c460c7c10a86190ca609b4203819303d2051c2fc8167029907a62ec86950c460c7c28386950ac615ac0f68be282cf1a54311831f042a18640a3847f0479051e38687170121032e0ba84070bb2064c06584030bad032e0a3817500ce09b420384490bb2064c0c18581019628641ad8577052e059c2898a03003602f406280b506ea0e9c2a28b7d16ce2e045988b1916ea0f6433c802f07ee10bc37241678fde1172065c14702ea09b420385d90326032c2ba858b029b0dd40a6808706161c220a6c37504be21ac18f8276819717640c98067028e032c14b81750bb2064c203826d07fe006c255816f06fa1f4c1c681830ca605340b7838d0cfe19942a684b70b51053605a87e90a260dd41d3854517122cc45b38aff17022dd423481b50cf20b4c04d8c82819717641cf8231028e019c20c80670bb2064c14b80cb073e05d4203826d028e0ffc00d85130306194c0a684a70cca07a4063837502cd07a625381e909d61ee41d58085038a00742e584b7100e0dd45988b67164e0dec5ba414d80ce17640c98297019605d4203826d028e0ffc00d80b50a2611240c18653094e12f405e80c7029a0dd41d3801d170e2cc45b38b750c9e19e427184e50dca2e3c5c0808308e2146c1ef44bd8bb20e7c2ec8193052e0dd41d38b2716ea0d5c5ad826104be18ac1768796819717641cf8231028e019c06584198b4619dc16ccc951029032e03385d9032605d4203814707fe032c00d41679522193a065c0cb018a059c0aa8513097a1ee20a3c1750bb2051c20185d4828f05d420385d90326051c1ad86490c9615dc20c85d9028e0d6c2bb864b0c92064c0ba84070036036c42485d906b603142bb863d0c9217640f4845c828f05d420385d903260ffc0a386490c960b6420cc01b01b605bc42442d9828e162c0ba83ff0bb218a416c80db0c7a192c32484f302161ee40b380cc85b30fc45d9882883d3300c16c414782ea101c2ec819307fe006c06d8147095605bc1be814d8fa606920a3c175080e17640c983ff00360e7c033826d0ca6147c00d814708c2053408584a701b60fc40cc81e9019a19043dc84f304622ecc3d584190fed05361d3801d0216129c06d81a113de16e40a7414784e211840a6810b094e036c0cc81e9028e033432087b8829b0e9c00e810b094e036c0d089ef029a16e60aa864f09e612f228fc10b094e036c0ba83ff00ce1f4c6018be9034a2adc3e88155097b19643378792880f176420387d684db176428f41758bb2064c3298175048e0c4c2988355073e0b14321864b0c7a15dc01f8acd0e8a1ad409885ed0c39095e0548074849b15dc200835a847b1c143a2826f04c2282a0bac5d902ea1d9c50c8401049a064c2dc886302ea095c2fc882b0bf628643b384c3097a176411e8acd080209340c985750ca61fb44e3801d003603240c84257847a18720bac23d0bb2217c2ec81930ca617643b3823d0c461a0c1268bb102ea0d541ad83010c9618f4071825682eb1d9c12684010b7208f43b385d9159a09342618c1b0f3e069c0ba808710dd09362ec84090fad08f62ec823d140a09bc136812f04c215d4329868d0c2e0a9a11ec86d04de09b409785d90ca61d14436823d049a1d9c2ec87630baf0d6c32485d68ec721b418e826d04de08f4126886306160c7c3b3840110ce29fc03a8763096a2192437c0750fda069c0df820c90db0c2c18f831d0ece17641aa839f081215e412f886710d70dd4029827a90cf306c3b3479f8f3e01d242fc6950c451d8e0cf88250ec51d9e2ec876706aa0d6c32182310ca61d1442f88668f271e1c2a147678f261a542ec87670c451f3e2d9864e8edb07f40d347678f261764329886b0b1609bc13087cf14161d123b1c19f106e05543b6876310421d9a435c7930bb2194c1cf86430e89219e5d9892490cb02446b181a48f271e4c433823110be17643c9886310ce162c3e787430ca62b341d3801d181208f419b88650c9d219e32985d9140a0e7c321864b0c7a15e435a803904f2097c176861c8f27302443186530f2608c4126823d04de09b442f840d066e04bc2c688658cb221923c9c5d9140a15143c948658cde2492431c5d90ca62186545806682631894098485f8f7a168a374c4090dd104c65d88131003521760438aae90b306fc0c04175896a05d2428c04302011f7e3ef88e4909b12941f74849821603323d2c9c515c90d66015835884ab09543d24847838616ea41cc5410e2520de4fb8add13f22b42108ccdf042120d6200849f060120c63328aba8f13070c3c4820c905f17641cf479f93da1872315c62b0f3e111a416c0e904190e360b7838c905718ac2204829929e10644ae45ef805617ba413c32d05f120960e380c5021d208e0e4818090430a0c6a0481b865a1142401c1a3034e200c05f8cb700862f1400e4815911e13d44464807900e2c4456a8119160d201e4038adb023e2c7a403c113022a2b82401c019002a19fc0c08c63011a1ffe552801c8fef21b464a88a48fd3120421347878f0e20e23efc39911711f4627984ee875707442a7808f07551ebe21d845c8e2312ac0b78711101a0df2388c39102de006a0b5c16b0721)) (q (ReplayFast.packedGroup 6 0x22d60e4838710e90bf617e8be08fa300d43e8489f88da227a305cba30c162db20bfc17f03961c72455c021013a362a389c2c919f10c36344830c8e0f0f7c55484188c471a543118461015a118450d845c8d9b035c45546a9931a0af217ec7e91405028e05182fd0e0e079a16bc39907010b4e16b82d3169918e626b86cd0e250dfe32086390c8e193404f42d187020dfc2c986a905a105fe064817e81df037c077801a90a706ac4294873814a22d2401c65510e5072e21d81ca88e311b42384711802a1c42237c681100501562c0805487bf11bc1ef49278d2e249a4abc37308550cce3328332922b04fc295480f86ce203a3a7c01f0e9d16fe33285be80e70674039473d832e24520e3c1c7189916f631d86430bfa16f4241867f18061cf400e4711801e1c420a1c125028514c62f0853090f721ec13e49558082308a429c09710a50f161e2868c85d30ba437b4229837a2692095c501025608a24a9c5dd0df1253e32989b4907715d441d85b705da24ca4a6c50b0729252e2f186f88a2314441b983be9293194c4ff48798d2e21e24a3c9371752098a06cc0d9031d25164bb85e912f1218e4318ae490932cfc595811915d905ae2a6816a8acb010c42444e9893a269c27f85410d8a0f8c27481630ac9250e059820c928313b405e8272927f33c431a493d96662c8408c8ae2927309d449bc2eb04bd1d060e483ac8b67075c614412b89361d041818043081e005c1f084e7025613b22d6c4690919089e2d985ad044e0cda499c4850c0117262e48924801311a40044617835a078a30ac6170c2a1a32498c0f301c20a82497c0430be501de0558076925b0e644644881910211a461c492b81862fea494c5470ac9249e2ee8af4923b14b412886e4923702fc0bd4915817e06fc0bd4073815600ec03946298c52082459d47ff8cae1c743ff864e920b0d9c29148ff8a5a0d4a3a2c5db0e89239e07988be907f1a5c2ee883e91cb0d4c325834e880b101418043338af60cca471c5e3058923862ee862291bf11f44c048db8d120f3a46acb25162e04545734791837e1e4243cc317079d1c7e38f8878919f140c3a046e58bc20d42127c24f01f20d3a299c01b176208b221ac68908b9020e2f18532800b11ac04d844d0a36058437286e101061b0c21a800500b91a8e05286a2919b245448d891d1241231e01f8bc4917f0cb41a7453d8aae14f245cc025110122d623481ad02361aba2cac4690b2922ce0d8898485bf0b7c12f48b1876229c23e7c391088d16b62d687ce911f06c444748af891611245e688ad8a2a14e2452c09d024a012a04fc98d0531013e04f804e91430284637413b816604ea44fc60d156910762cb841c911f11ac5f9488d85a633e2444c58d1165220e01188818142013243fc0a70c1e1242400c47708391bfe40084f08cef1bfc33b481193221daa3fbc5dd06261fda404c8df073222c23bac81107322022282c5050ee921ee10e827e90f32cec56e811d163521de04a89968f6702842488c6900951abe63886af13a10e4e1c981c904c5035656280d50f6521d6064817890e7126c0c8487197be2812437c399131d21b612587fc90d7178454348678d120b0a432c68f1381218e59c81191645217e08a8b1490a7061c0f1484989861042415c663050920a632082ae901f090c29147db8bba1f6a406c40314420b52254c2c3153e0b120e5c01709520df40e58378900f15e411f82d48fef090c15f468b815e172a343c6870d16188a3f6c6530cae214c2e288548dab026c20c844d0da91f8e0dc8d848faf02846cc456b889a073a2b1c8f50b8a23da10ac563042a15ac3118547130514a65af8b2906ae2dda292c3610a5114361c585250a191bd61b786f4876f0e645d583b7050223723e9c399076d0eae17983aa8fa312dc00d47c186fa28ec1bc45cf851a0e4a008c0110b9d1eae2f0825114091e7e2f082c48f2f091c3c9c5e1073d1e460578206829b12140a641e58aae07923b3c09f0592085a393c01900221c9a12bc03304ad1d8e3ff83e3003907a62f081e88ebb177c1aa475b817e030c1c843438cca0d0c2df801a8e9f025402646918d22142c60a4347868e0f5239ec2ef0c011c1e20d87068e3f27ec0928119164d1c5e0ea8717134d04ae09586a08e2f1a64261856a8e1b2634148470988fa149c4f547059b920bf235ac2cd18f519e635b841f09f9072e0e581788cb3006400b83370b190a76164829d189518be2f0835a8c5b1a442b545eb814a17aa315c62f0c5916a62d481c1034118a631488db0eea07643e046298c521f8c0eb87908c5307740ed875a8bdb0f8c40645d78bb21d3a17fc09f05fe0132143c36904960abc320864b050e1a241cf434d86ce0d322eac71d0036037417c45bf8af6108c2de434d8bb2092c0c98bc9073e0d341f3804301ba006a2dcc67f0fb5167e23e843e8b0f193432084ea8a3f00e40294519814e11ac62543ab8ae20eac2c344e58cfe266225ec0451789129e2ee85be88e3029c28c442f88d218d220cc46f0b3d0f1e1e3868c880f2d6c1ab8b7487ef08c413d400d801a01321aec32b07320d721d5c80f04620a0415f437b88d21c7a18fc11314590c562ec87d685ab177c39e40998132287214bc5e105a9002608c871f17de1324004800119cd09b601b8c22847b0c4c121827e83d3091c50241758086) (ReplayFast.packedGroup 6 0x1c3a0fec655132103be07788ce838f126c1bc837d0d9a153443a4159838e07a40ac88fc832319dc3374159838e0904125815903fa09040e385750ca6165c1598a0507e21a142ef81910c4e13e4482876905a21dba0c8c7e7117e0cb4473819082b309040e3824b0482071c1598a0507e2177c3f38c0902b2089c31384f906ce1e0a113c1c70566089c15782f11052193402186750f1620ec58141598cce0fc40ac862706ce19da0fec241038e092c1dc8241038e0acc50283f10bbe30240fe83610a460bc439b87c2877309040e3824b0482089c1b081c7056628142ef87e718120ee40acc3f104360abc178864d019e010c5e287c109762b2c0ac42d99122189c214842d121a1b1448141fd85b2004c1f1836103fa1ce4348821b1146068c362882287730acc2ba821b055e0bc4414804301fa1e2c4bd880f0b6e0c24186c147075d091612589608483216c5d984f909e6071c12082450b2e0ee43de8231140a0c343c143b98cce148403382d110290b664b18175007e1db2120cbb309e6071c33382d9048209ac2d1424187720acc50286890bbe0fc4279895f019e09040aa8c130e4a199c033882110290b660e3824590b60ee415983f114ee1f32113c1c70ffa092c33282d909e6071c3fe8a19008a17643298245042a1034604874307c20ccc2df854509ce17ec1308d1f044d0b660e387fd0496071c3fe82d904621e8a16cc1c710da071c3fe82310cce032c16c85f90ebe151634a85448ebf199c1338a950b4515162ec81930d021ff450c80450aea194c3328abd0b7e098420942d9838e1ff411885450d2a0b642fcc1c714320fc43134545838e15141d38a190aea19942fc8763129d0b6633382d90b45151634b831d0826071a0a5c3670cae1d7c07486470295071e4098667176615142e881c69027204c47e87a90f052066043825d0555204e409866701b20d9c32b8681065a086c413823b049203741508190902723f442d81df976624640ef881c8f3b1e844098a790f3904b61b183a3068207fc0964141827a05041e847d98b8e20623bfca430efd0b8e171827c84b30ffc12c463d896e03f2311c5df0c4515e642b85c710a91156125835311ca0d6e2bb857907010936126865306b61924321863d08a91e8e5d788688a5b242c3e488f717ca21521aac355073e1024296462386aa0ffc3d142fd8aee0bf22e8c6950a6b0c4c4704311862214d421486c5120113ee34a84fb0bb6174431147c3819e12ea38bc49b09e105ae251816a8c371a5c46d861a893b12743e045f98bf210942db46cd8caa19fc24e864e8cdb19242bd8619872a0e0607c838089f71a542ed8618842b1a542ed821488ab2554180438181ca006a12bc361104e0cb4600823b0492095c32b86811256064429b893101ca03741c04191925606421cbc4a50a6d080e1018c2a87030cb46008361065709242658827065302fc07e42d780d2103a12bc32d06c221f20fbc0d91249052e198814a82b31f6447840d98cba184412b806b1132246406c8159122219bc27d878301e2216c41f818f8f4220720acc7cd113213fc4d381590d4a033c38b818e81b319740fb88fd06561f3406c84f90f060b5c1cb897b135e216a06cc7cd11fa0ca41cb831d07021e0c292885b0d9a241c0ac80d903aa150451a438184022652194c7cd05af05641c0425780d624b444c87cd1192095c60c891084af232412b87cc84cf19b43e1425785ae05660aa81591072241a035c06b08aa01ac32e81f78a8a19ba035c3290c2207dc0fe869700d507de1948611113223f431987830656099c4d8885a829707dc0d38a0f0e8a095c0a58a34865325fc1948455922211545d94329913225f44d3832910b525fe44c891911fa25fc464480f8d3226e2194c0cf0651184649285c9838e26b2031c361101e272c121830f0c2203cc13f868900c6014a0e3c9190b92248a0a7c1f70342071c0a7492d912e24b44424897873222621a5c655112e13cc1a5495392a6019a4c8c49b0a6d0336066840500351c1e28d87068c7f26440d243d390460f4a1a5c0f70c7e0d2c1ca804513b9268613d8277133f02c402945a9904a16a234ec2770d3a09ea379c1c90de5265e4848a41134123ee25d88fb0b11225e507805482bf1ef44d48231019e238c0af888a81a3248447680d1112e243a4bfc97f05a1245e48b8bb2912f12245ce4815902a225a48bca8d121118461b0830f0486245a1d5c65717710d7e2f1806f05850d761d5861085a30cac1cc865d06ba2ecc1af84f905a1245e4e5827f17ea0f5247dc231019e22fa068c8fb01a2245a07dc335065a03ea45ec3f3117926561b683cc932321640d34989837e065c102498587fa0c0a0bec38902f91cce07987329303005414688588eef09442f0877692f70d8c34c820107a11c0e34b84128d231a64676463f81ee0dfc381450b8d22142c31f8394882f11a420b49758bc21be24b7c0d712bd238e03788e2880f101c593496d81ee0c044b5c64d05f120ce12582748473010c11c470d8c9e0e2c38640f18a0603c4419837f8c9a0e52173c2e706fd259e2268a6e92cb18243078b7092c7104420689618bbe2812459c55711650fe65d8830087bb1c6c1ee83f892bb060c539495b88da1834248495981660f0c19145a7823a169a42fc85f15c9110623f84409167119c05288b30b21)))) (q (q (q (ReplayFast.packedGroup 6 0x25c63d436b86c60ea44df813f06d5110e23184428943005c00980fc893f19d41784499810e022c10344798bbe0ffc3db430d85de0c3222aca45124510f613e8937079d10de04e81e68327064c2b4442d92720f3a202c211079d0ff62e5805301f20bc2101c69904050e0e261826387fa0e0a114cb8d170a17345b2422584520c0c1ca83fd01ca098c1124215842a2e945b7860d17410e6632b832d104e0e641fcc64b0af615f41d1c38105f107663cc896903b21fc21cfc08f1941083e15782f90082083a09cc1391335093e4f884c3049d0e6625f864e85a30b4417843398cc20ce201ec80d0806177c41a8463007a0fe440380710112111c60641058d920412128c4030f61093e128824f0f2a20d4204871c872709645e086228707098c17c436787fe1eba1adc423069f144c139434d92da100406c434b8e162f1404141e983d2091c2f08ac9057d0cfe166851885ab0b541ad880c849f275448e86e50c96093a0eec1dd0f1a1dc446b42638c9a098a19dc6670b910b663408952814f029c4ad425588d60b620f2c0a504a9072605281e480130274004417d839205f219ac2e112b10cae34986f48623005c38842598aee0962173c38505cd08b624f822c806734040078a5f0d0219fc01980350c7d0c161c4850c8257198c09542fd859e227a175c1b10d450b660d8853c800b06dc002425588d219120f2c1b103c9036612a80d883bb1efc3ab81dd0fb9073634a81cc85a3010c33a427584ba0c1413a42b787262a72149c6650c960a4c38e42a7858a0b0c18282988527108c2e042838492010c1784277870212cc1784133802e108c09942678846042a131c32f0702101438e425b8656086a0ebc3670e3a075a126c011135908be21b872884530d8432684a1044f127c112421d8d362bd210ac9650c15084e12e81df828e24cc56041d78baa005411241958af621320c9c1d10879064615b889a82d7246c2654159863a09fc13e821d05da0bac30d4105820a0be203cc0d9049208ec03c414982d6128c1c68ac082671294139410b8c9a0cc413940d9855e0bc4079871c80f31ccc38e82f880db11e4114406b865a086c02c874109950166196821b0dee098a02ac08b05260e8c4dd40118cce056403c8011119a01542f082970eee1e5c5e483670c9615dc1f8877f0f2a033c1c0822f09f212ea02ac159002201e433388cd00aa0df43bf83b90f5208ba02ac01102b20cec09985c70fb200440ac807900aa23ac02c8667119a092c03588c5142e099c10d88bf06ce033c3bf81d7032901ae03c81590cce00444668c3305a2192c117806d05b1015632e8667119a092c2ef875d0c46100c1cf822f17661d24085401180f2195c0ac8667042600440a4806b019603640a581df0d02199c06589130efa0d2c02a84f911ed01ae008815900f2084c3338067042a01aa0a4c6670bb62184065806a8023056403c8149002217640c9824b105e19242bb864b069a064432d8bc9044e0e042aa42278aee192c0ba834e83231df45d984f909e6186447b414982b201e410984fb00f200440c881590cce089c32d824b105e192c0a44227849a242a008c15900f2084c12d82770d2a077c33380d9065a244c40b88e9062223dc5d984f30d4a269c11384e90022246c33542778cce03640ef8913121623a42b88bbd0efa305c47b83f309ea23ea12dc0790cce03640ac821309f6077c4858bbd0efa305c126c99311ed08562ec824b0eca20bc325833e842717743fb824306262ea4162827904ee0d9c68341918bb6100c3a887fb01ca09320a4c34d0321042e3bf84f3021501e642d807902b20c9c0a4891e83bf171448c414993921254390407980f204cc2e389228267056448f410b82160bf203cc07902b2199c09981df029223dc2e280cb11e9077e2ee86670196036454583130d0d052633380cb02b2199c32e81490b8a245a0a4c74d121504ce47e80790ba201e40ac86670a5a171418989970f2e091c2988ba904ee09e43818375029204cc17e407982b2084c10a806700f21fb42bc8855151617143d6407984260854033815903be08bc193891f0b8e01e43ea890283bf084c10a80670d02056434a894f0ac6084c340821500ce1a544a781de842b216c0ac8215045e29e419d4215976619a447e82a70f3a29e43e3421382b2084c5d984f304b615e442a87f5107a0854141884b14b610a421686c5109d096e2798159066a099c193822f135e0cec13583830b8e1f6412d88c48707205c12d88c286771f242e387ca866b19a433380d911fa0a9e3de82310ff620bc1f8856d12be12bc19d863084cf22542e388928427056433380d917661c942d188150cee084c12d85210c6608bc48684f50b8e242a12dc32710dd084e14186670b460c9c133852d131e26bc2e38573073223e42e982130a4108be47b85c711f1084e2f385d682b3084c11781590cce1eac06c832d049e1a0412189d503f908be109865d0cde13cc333825b0b92056411786810aea199424d880318160e0c19a84090802006a109c85b0426056212dc25b0ffa092c12d87fd04621ef442d425b8cce03643408159176613cc48c825b065a200c2be866c84b7126440e422f8aea092c22a8409080219c438e838104b608bc5dd82a68773092c374845486fb092c48242d188aa1d2c619824188020cbc1c042278a92) (ReplayFast.packedGroup 6 0x2dd20adc8c1117622f42c4415981160214191414182f616ea09ec8251ae60e3a09cc1850ea904b659b8b490c1a2d0208ccb370c1e2d02078c4fb1341036649583430cca084c19940638fe207644f0893a805b2bac59e81191651001e031802d000e0d84101809f01e2203c283820104de09a4184826b05e20abc51f85871252152434e409f8b96014c01a82f080c7191c341800706c2300417c826f17ea0d1a016c3610059016604f82bc805b0164016800700c6206c1b580b786fa07da031c0790026001c1b18053010e021418d83cd06320ebc121806680b308d40038bf506c604e4178402d805a001c32b8c3304961d2c5e186410c960cbc3e88059027e04a4276812d06a501665fa80350c7a014c200831b103e0d42016c9c30c21001e016800706c21ce434c81d1005a0d8400386910e720b8410180910a8e2f5a003c361005a0164323845105f203dc4e18513000d016602c80630059016602c863700b20a1c016836100b203641a6813d03d607d40b38513049630cc3a584790c82161c085819709022a8c05b413d805a0d8402c80d90026005c5e1813d079a0f543448141034e1bcc0d083af1046021c1b38074828300641a680e901da24dc419413d805a0d8402c80d90026005c5e18393027a03a42918191034d04f60168361069a03b4184824b028103b600b866506b50166016806706c2270c0fb405590be2c8a020c15b11e500b61b080410c8e0abc125836100aa1a640208647055e1014016804106c201541b880590cfe300c321863b06122ba40e985b711990106076824301da015434c836102b2203c1ea81f102ce010417c864d0c820cc419786ff0d320d8425984230879010602a815901da01041b0880f0d320f540f88167047624ac21e8665027905660ac836100aa0be4101830901da0cc425981cb0786209c34c819283971904326869912f60f440f8809102ce108437f415980aa03b40ac83c3047614b402a836101da092c0e3c37103ed0566184805506c2080c12580410d320dc44bd83d103e202442a3870f01fa02fc52981f681db01541b080ed055e190432682f10d320f542168163027b04f437f40ed86c2015407683c306121a642b48549063103b6184836105e20abc02a82030c82193434c83d102c607c437f8091084a050202ac361025e0152068c67f0d0a00743b1844280b30c741088524805b007410c821104c200b202ac361138601540fe80d100b203b43f78361038e092c11d82490b1e10d421e413d8cae09fc0208345047614c42d7827c80b30154068836100b20bc417c8d59066204b422f83e90965016606881fd00aa03b43f7830f0f36089412582490b1e117a02ac0d103fa015434b85db09ca0d8411a831d0a4a070c09e882705f219343208331069e01640ac413d8bb604f4526861e80b30e7c2a7405583fa03b40688361048a0be41578c33008208ec466825703ae015413e887b128e24dc04781cb079a2fac0ac405586c2091415782f9186608ec43e8309063607dc02c80550d9e0d0212bc5130cee2e42122c32d02ea08961b081c7061205020fec0d101e20d841128383143e039407681fd0496090c11d84b3097e356422f843b00aa07da0fec36104360b540fb40ed81a2091412b81f681a30d844e180d081bb1fa4213852109d5034606e80d1061203b41b081410496233419d84f9171505ae19681f682830abc13d832f04bd03761b082570282108c0b580dd02eb092c0fb40dd84ae0d84178817501b905ae1fc880306620cbc13b414184ae03b41b0816b03ee092c12b866505e20abc326833108a60d3c502883b0d120c340a084e682d703441b083f910060cc41978277002605ac130834282d70d841fc88030cca03c4085825705e2130c06ec2b303ed03461b080d102d6209c06e416b86c2071c1a2824b047609f44a381f681a305ac076825701a203763a581f681a3195c0e38041068a092c11d892b0a6e0374289867701a1071e1b0827e82d703b41b080f102d60bc4413823b03fa071c25f41fd97f20e7c1e641c785e2092417c871d0476071c12e86010665071e17c83310c96190441382f101e20a4c50384bd038e07f41e684990c0107f638e8331148e14620b5c16b06c20d1413f416b81ca03e40788361055e07f411d84be81db27f418e80ec82b304f417c864d0c82355a09ec16317b213ba096c2830f1503b61b0815901da1a5c1ea83cf03860ebc177861f0bb207da076c69707aa0f3c0e1832d025a209c10d80ed027a058c0b5842103ad05ae27784850a9612e40b54445804a22020acc69706c20f3c1ea81c3093205641d7416782c6059c087415986c2095c0ac40078dda19dc003417382e6005c22240d188160342298c831072e006a296c69900aa15042b44521811a318228cc6410526108c526871686c71a2c1b1431984360eba0e8c1d10631143622a884884c703dc13144fb85be09fa068c33b01a113e649088ed0912243a02ac32d0cd6015448d44f591ca03e447f44e985060f8c1d144bf84fa10f443d89370d3212641e643a38e3a0e8a1a4c96b069104765ad811d164102564508c6f012a2bf225dc33b0f01128e251859b0b3a2e0a251cb550b322d82208cb8b16fe113c580436397ea0bc20f7c043082104e61b1869704de04e41ea83cf104e07bc692861c885b0abc197842c8753)) (q (ReplayFast.packedGroup 6 0x734035832d04360c2c043823b0296027c045405980c60dc40ba804100c600b434a82af0c8e253c32086570e8a19340a580e702e60abc326832f0c960bc4079861308160164078842300f101c65c88b3d02362ca2016c0d900e20cb410d88270082221c09e800700c60eec125887d00d6021c04f8371119a00b425d407180c60dc406c85fd000e09341d3807080b301644d081a1013d0366020865701b21a04196821b104e01e412480e1072d036602080e5055e221c17c823b0492038403c842301b1039633280630082193407380e5008201e4332864d06620ccc21185bf05da077a073c6c50a8201e41f48b03029103960748507029d018e031832d008221f4033408f811e2102031c04100f2010403180e5184e039c32084f681cf14bc61380ed02f5018e03180e701f2115400383a716f103e6031833281db190444340e7800e24b205bc5c306b9018e02080790082018c24180190b6a02dc072852f184e190433082f913da181448a82e281cb032c0fb40b780c6108c2fe4063800e0e9c02080b700c60074072806500f209640fb40e5808201e405b806301ca17f433083390d12117400b83e507ce1ca4047895703bd039600383a700c6007402080b70d3626642fe80e508b6039c44380e90c9a190432583310c7e0de4242872881cf010405b826300f20f9407640e58082065403c4063816e018c07280650c76309a072c041000e02dc03c824d00320e7403187f70fbe0e9c3c38b6280c7010400380790876005c23f86010bfa1b2c0a382ed01ca039c330806281cf001c34d85bd133103960c08459034620b431f40b781ca21940728287016e01040738079032a17f2073cc1f0815039602080e506fa221c05b80e70c961934078c3ef00f1039e60d840a81cb001c02080e50dda19dc07840e58082144c1dc81f6816f010407288870c8202dc61380e7076a17f2073c0e50a1202de02080b701cb195c4f2804100f2039c157824b03ee0fac1f180e50cc619fc0b940e78c82039c08540f1874e059a073c9e5008201e41f1896d02f617f4320848681cb198c073404180a2010441540638af6300c117405984fe0b7c13d404180a214240204051849a2492020c0070082018c04f808500a20164078849f04960efc07240f18082018c1b1809f00b2001c028808501f208ec12583a31762005c1ca8303068a13a431680f103ed03e615789d50c9a19040eb830281cb07dc1968827065216ea031c04106e2018c10d823b065a21f400380e500d60c2c04540f18d8a0502072c0630436092c308405980c60cb4413821b049221f402c80fd017e132a045c27d1032251a031c04106e2018c0ba82f080c7018c1b8804080c7018c00383a703ee092c33a82d1062a0acc2fe824d00e31f7c4a28b7880c70164031837f05f1018e02c804101ca018c18181c704821bea031c64d044d016627f8041800e010443e864100c6022c02089cb0486018c33a803b10fa191c326832d0c82016411e80070a2601c42fe83a7025901c643e832d065e090c13a83390532219a031c04110fa191c121864d065a190402c832f139603e41c08063065e03c4320826680c70104127850102d621f2020c06300820cb412d404180c6010403882f90c82001c045c285011501c600383a700e2027c01a8a3f016219d413281050a5e19dc2034105849a1b2c4158677042a25e2038c00700e214bc045c6770c5101c600383a7049a082432b81930e3e141403881e1050e0ed4045824901fa15fc33184b681170abc33a864d0c820cc4009819080e320443b0404180c6001c02082f105f201c404f8d07010a04141d38209125a06143e6407184921c74198864b0c9a05ec003811902fe022c0388d59010e1b2c0ad408b841204e4045883682730e9c10485050271022e0bd810f0116051c0ac815b866621ea096c455125a2de208cc513050e001c20581d10cc6072a020c06302f6144c14380070cc60e9c104865703a6027c683803501620224365867501a208c41a2863d125e27042b6868908c6046449689230f9a04b40ad858903b6010208cc3a7041207744b8880902322d1a0e9c063000e05ec0c981d1874e082449688630f05064e003820f18c20d140ac827e80c7001c126820903a2018c196821b104e132c03580cf027a055404383fd032614bc38f87590f1e2a0c3b94193800e0cb4035821b010e0ff4185823b03a6251c13e40638326018c17882f90692092432686410662075e147871c80c707440c9852f02ea03e40e88193055e018c38e809f010a039408786410c9a042c3dc83e90939018e07c80e5019e001c1d3824d04120abc32683250c821c74613898503ae018c38f88250d4228f431588a912a223642d987e083af09342828761131e1daa0c9c19303a20bc415784c30c821fec61381f683a3001c32b81d10d020cb410d882700d608ec125824901ca0e04043808b176201c40a081d7130a20142f2888914ea2bd20ebc4c303ae188421d85e515ea19cc34d41d788be1794280821c83a71a04332839883a3074412581d3105607da0e9c1d10327092c0c941d1855e27543268641065e09dc0e8828f0605018e031877483a30bc426189d509ea064a0e5c63909b205cc1f741a1810e097a0c9c50103ed064613987e90b0d016632b809f1a0e02c4043805882f721942894167925a) (ReplayFast.packedGroup 6 0x1740eb8183030e14540b0c91b165d04c60578b3301522bdc5ac844f02c20792066cb59012606ec5aa81d115ee04c40588b4f019a2d4c2278b5f0c1e05842d641678c3a248a0b0cbd1085d033609880af166602c45a781d115ee2d640dd8b55008a024c0448039019a11242268b5707c6064c2068b2f098606ac589816102ce2d82066c13101622d3c0e88af716b206ec5aa8469012603345a580990d8e10c409b848c819b04c40228089010a293c528803909aa135c267877b0b1a09b4327858b0be6103c2b284ff019a0a242a7817703ed04c60e88af716b206ec5aa8469008a02240438ae303b62ccc4c18b4f03be04c20f6cb4f1696013c6b4809883bf112402281d115ee2d640eec44d16ae113c2f68b5283b72b8c0e68b5883b31c245ab41d781260214512805d07be072a0e8cb59008a06ec5aa80a915c602ac59981cd89ae002459041bb89a60112098cb5901262d7c3a7860f1269011602280a596b22d742ab8b33015e02cc13e404596ba01145aa813115ee029459980af02fb029c0e68b56814f02bc571801f16b211ac0e78b5901121124227846516a502965ac846b012606c405380a519f203c457180b1169e04de3078b5e814f029c5ac846b026e2b8c0588b4f059a0b245a88b4d02761cbc3968cf11a2a05f420c8b5682fb2d64049808702ce02645a5821f0dee0e7414d838902fa01820b3c449089e11041f18b52826f06c45ac846b01260224078872f0e7e122c224844d089e2d5c5a988ad13d503c602381d5010a1a9c02480c5822203c2053cb5908d6024c5b080a7169e02cc59980c516ae113424588b30e5e17d409b40c596c2029c5a780b316662d6406281670a2e1cac39d825482cf029c5a780b3166606c45ac846b012602242f8816716a604dc397873f091614ec224851513d504de6788800818b2ccc5b08b59014a18245af40a796b211ac0498085059e183405380a50e5e1cac59986a7092614fc05781bb165e2b8c5908049018a3382098c0ad015209f2027cae311062d2a022cb5916ba11ac09b804516ae0fa40278af7015202b45718b4f059e04ec5b0872f08821a9c22b81d0809f2d745ac846b009e1b0436386a7086204ec5a780b3016204c2027cb5d026e01145ab83e9009e2b8c05880af169e2ccc16782c916c22d342208449180602645128b4b16261d6c559404f96b211ac0eb8b4f0166013a0ebc13b0e5e0696353874e809f01145ab807d16b211ac049804f0d621aec39d8431115d05f60c38b2e809f2ccc00f8047009d01165ac846b034a1cbc39686a7154e34540228b4f015a02cc0588af702632ccc571801f009f012445281d6808b2d645278a51059a0b3c1648b5116c22d340278af7089a02645a5821f02fa2d4c022874f15c602bc0ec8131166505f61ed85ef0a2a146c0c1817d165d076604483e10036109c5fb85ab096d013e05480ab15c62ccc02788ab022224f46b98b1283a322e45a941a596b2024c245844d15ee02b40e88b4e826f2d645ae846b026e2bdc05680ab169e074459981a516b1075e49e81d389b22d6a0d2c2eb0e5504ee0e88b58826f2d645ae846b012604ec59081bb026d04ee5ac8b5d08d6024c0448087034a2ccc057813b15c62d3c00f804d0d7610c40e8c87f16bd0736571801f16b211ac2b541a596ba06c45ac846b012604de24981370e5614542458449089a06920e5cb13038f05d45ab41a5979a2d5a0d1c18b0d3e0c7a0d0c4e116a905d60c18187165e02fc518414985d22d320a0c4d7127904c65128b1281e32ccc571893d023e3184589408b93b220fc19585fd0115036e06d86bd111602fc123862281b703c40a0806f0bc2091c14b8131054e036c535414187fe15dc31740f181e2006400b8013069503c6016824701e2005403785e10f6a0504153862502da0522078c06f0bc211840ba87b5034210e43858403030a006c078835f130206920d0c1fb03da178432986d70fd6157c1c68185095105d60ba8141096a020c32981a10d362ee412c8aa48343020c12c8131028212d42238aa5028201bc329816f09560e340d281c50182198c38589430c9e162c4714175819605d43ed41958d02299461841938a4e167a0b0c189004e02e423b82cf042e32043708d1502c2017428a8449087d04fe09f81918986214206ec49b0a02198c1458395080203744a040f986e603e20c2c253047e006a0c0c64f0446032425e417f817a16344aa417b80ce0a520bac6430f2d02de2f480b682e7126c20084090f4d05ae26f84db0445059e2278bd30b29056e233844b0a39053e1c388ca8097009402587d7013a2cd20a5c91901b223ba096c1a7025a06920a4c847071d051e5878adf022a2c720a0c30f048e238a09ecb5508ea2d7209cc4a5109a13c423e854e82630a5c00d82530c4504b60df894281471a4c051411981ea08e4180410b8e3204c2082c81d0466216a07cc50f076903ce146872681470c3c05140f190a2118a051c36d014503b63d0880a81d3123c2c840e7805a216a020c3730081033611680cc81cb34cc386406d85b601b2052c0a5111d038634b82d881b30fcc47e40a383ea0f5204fc5310036193421184f081170c3c1e0407981620b12035c2cd0766028a01ec2510079018e4f989f480b30f64222402d805a0da402840418a1e14ba016c0070cae0104031802d00b2))) (q (q (ReplayFast.packedGroup 6 0x1fc57180af1666155c04083b30316079c5898111006a03ea03fcb5900022d74235801f1141016602c80010149016603f8b33015e016457b800102fa2d72053c0a716ad01fe02c8af716b200045ae846b0046024c04281d50aae06c403f8b2101822d4c29c873f0866330c377831f03c62c4c49e811b026e2d6a060c44f06ca17ba040c00116ba06c45ac855708d61b9c39d853a80b32d640008b5d08d6008c049808501562ccc2ab805900ff031c0d8810f0a72044421986ef03c501665ac800116ba02ac59985570152024c590893d0c2e1bac35380cc8097008c32586410c9a021c527829b053e0392000c02316b2012c5a9805900fe2b8c3eb86b10d6e1aec6478cb1091e106c218842f16aa134c2708b5b164200042c98b51165e1f8c0dc80c916260204599873d0a2a149c1ed8b56810315640b2815b030629cc5ab407f80b2012c5a9802316b2024c04280b1015202bc03f8b4f15ee2ccc5aa844f09a613845ad8b210ab206b40d182fd16262d8401a80810d821b0c66184c70836164c27e8617165e12b40c186c914f50206011864116b2293c2f786bf0306061c14d829f165e2d341828a3a80b301640578b3300fe2d5426984e116b6046c590407f80962d4c0548af700562d64227842f0e362a9c68a817680b3012c5a98b5915c601fc02c8b5480ff134c270811c80972d64025808100fe11a42338b5516ae134c2708b5b164203040808ae3023a03a2080cb5107c2008c05880af00720f34312892c81d32d7c011864b0c8219345ac8093011202140438a4f15c603a459986d913062bdc5a7801f0c1e169c17f80bb05360a7c59780e581ca2d32074cae316b2156406686b10d6e32c420d84c90b26059405a895d165d03366dc8ae281832d64025846916aa138459084d316b611b45b0809302622b8c08e80e900022ccc66185590dd622c4506404b80462d64066810316b6134c26b8b55164203040808ae300960dec5998bef0aba164c59788b5070e07cc0fc8788820303045aa8023012602240428087016202bc5a78b33035a1abc16782c916c22d34115838505221c8c41f86008183008c06080af02762cca060c111004602140438ae30282045458980c10086130c07e810103f20cb41d24103819a13cc0988ae30206049408e81231666058c589413189e6008c320864d007204fc27683e1026104fe0578b3301522bdc01c80230c8219345ac80c709c209cc5aa81291626062c01386d516ae0f8c098c6251869040e066802316b22b8c0748b330ab204c459080c709c2054c5aa804306f6106c20f84fd095a040c0d58b2f070e30d2081c5eb030600b4081413181d22ccc0008bef008b1adc6dc400181d22ccc0d6802316b2024c264859300022cbc46983b1008903a60118089010a021c36c8af700921ac465880e91642164c59788b5070e07e44e340e98046031c35081ff06410336011864b0c8219345ac8089010e293c5288b51019a2bdc0748b33015e260c5718b4f059a04c40da81b9165e2c842708b55027e01243588c8f082e10641eb8b570326060422481ec827f0444412413195c6007c0498c6e81d32d440118093035e03a457180b1169e0b340988b5b09a6135c5aa8b210d5e04ee0898b13026f00b4060813e826303a457180b1169e0ecc16681af019a2bdc5ac80850ab20ea4088812102362c4c6308b2081d306bc0668af716b2024c00f804b16b6011445286b10736124a066cb59015202b40558ae3169e2ccc1d981af0096050c5ad404b89a607345aa40458ab2049435688a480472d64022813115ee012c5a98023149e2944236846908ce2d845aa8b5709b6137c22b89e6804704c457b80cd16b603a457180ab166604945ac8559015a2d3c01181370f65008e0258b5302622bdc0558b3301d22b8c0228b59149e2944000802100462c4c5a5813b16aa002459084e309ba05fa09dc13115ee02ac59980e915c603345ad80450126138459081ad0b4d012e0668b5b01d22b8c0988af701562ccc0928b590ab202b45a7804b0d6e1aec20d8431027601fc21b83b107660c845a8413181d22b8c0668b5b008a2d640ba8b53026204741fa81a08263059c0448045010e04c45998983169e03a40dd8ae282eb059c0448045010e04c45998983169e03a45718175037721dc14d82a3053e2d2c37b8b4c82eb059c0448045010e04c4599898301d22b8c0668b5b16b2293c528811d02462c4c05e84e309ba16344aa81ec82cf01145ac844903b904c60748ae3003e03345ad804516b2156445281250d661adc35d8d15083610c44298b2f02622d4c0b38449089a07620b3cb5901260214512805d09162c4c23381c6826303a457180cd16b6007c45286bb08621acc68a8b590ab20114042844f0bde056c51281ca81d303345ad804516b2024c04280a9015e2bdc599855902ce2d4c22781310306062c0c38b13165e05d448d8b570a2a119c07483da826302a457b8b5902ce2d4c227813116aa03345ad80af1666156402280930bde1b0c363841b0862122c03f85eb02361384590416782622d540588b4f008a2d645278a5107c21fa426d8b5f0b62183c0b3413181522bdc0668b5b008a2d640988b530376112422685ed16ad06ee5ac8469015e2ccc0668b5b008a0794397872d19e22a9c68a87e502ef02a457b80af166628945898093010a) (ReplayFast.packedGroup 6 0x41038209035207140e183b116ba2d440078cbd0cf60a6c19f8b4e801f002c5aa8023166600040888003040e070459081c316a206a45fc8209093211a40028a5115c6028408a8b1300e632d41e4844910f22d3c17e82cd16c233e43018cf10839000e0058b5508d200140118b33022200040ce819916262cbc0078ae3022a048c0108b2116b60704001820d003e00545a983d90042220200fc1b709ae2d7200ac3b115c602845278a51002a0f1c3558b51169e0b344504015807e00042b3845b1696329445182b5001b2d3c14e8b4c800700140118b33033a2c4c0078ae302462d6c0508199165e002c5aa84690002293c528855d0ac22d7434681b700062d4c01f856708b6228c03a804f169e0ad435387131699000e002802316660664597819d1626003c571812316b615745ae81b70aa2045459081c10042002c05c8b5507b20284234804d18de073c00686bb058e112c00184310db22d5c248847f0be22d82007c1090009002e00281111a0e00140118b33022200045278a5115c6002c0078b1300e6067465a85e3003e0474083801507d211ec5e381bf130d007e01d819d0cfa001c5ff4015996a0434039400f801e2b8a005c00500462ccc0008a4f14a2002c589800f822a048c0e98b2080170f840888073033a32d422d8bc70382047426181ef0eee03fa002c023166604445278a5100162d4c0078b21000a02340e1802515c6047408a8b130086130c00a83e103de2fdc21384d10aea1ffc25b8190802b2bdc0118b33000a06fc59781c516ba2d54012800f1642007c5ab800b16a62b8c08e81151626130c02180bb03862d440158029011a026c0888a4f14a22d7c00a8027030607ac35c861502b20ab45a6402781fa128406187ce804b002c5a981110002147a00fc44d0e0d00160078b2100462ccc0028b5b023a045c5718bf5162500565b084a30c1201b2002c00b16a600ac0078b2115ee026c0118b33022200045278a51008e2b8c08a8b13008600545a8801f040a250c4c481830aba1584597868d16ba02ec23580050d722d5c5a683e305ba0ac43788294803f000408880231666002c5a9802b001e2c840238ae3022a2c4c00a84c3003e1ce4012401f8056008c59983cb001e2c8452780010222002c5a9804715c60454589801516a206e457b809b14a2081c0c181970d1a2cbc05d801f16ba11ac35c8b4d05ba0ac40bd401f813600042698b5508d21ae45a682dd14ba237c5b08b5705b635c40ae401585c20f0c1d6400f95ee008c599802b0052026c0118b33038204446308b13004e20945978189021e02d400b800f002a00bc5a881b50d722d3416e86f1003d00be1e1808f116d00ae08880010555002e57b800b005e0bcc571844f0056026c0118b33022200a445c81cf0d661aec35385511a2a10c42f78a6f091a060c14d86070db60cd40d48b51111a0fdc152402f80162b8c5a78af7034a113c360872f14de0264238829b053e2d2c0a48b6080172bdc0178037006a2d2c5898b5f0b06113c01580231666044400082ab0052012c26287150062002c1fd404b889e026c0118b3302221b0439785ef0916060c0c485510f222cba017c1110002014a014c46d08d62d840a68b5c8017002c06b8236804700a459081131626008c5718001023624545ad4029822220940118ae3022200a4589812116b62c4c000804703aa172c683802d033e2d7c5a584d716a6160c01784d916aa04f41ec863501aa0f72023c039134209bc15540298222008c57180010a55008e0ea8047024a24f45ad84d90045009601680fe8047011c0ea812516b6050409e8b55023e2c4c49e80bd013a0444016819116a600943698634803f0a441ce829b16c2016c16d8d7080030214025801f15ee02a4062801f15ee02a457180ad169e00045ae804b166606c45ac855700b211ac0118093010a01745a68029053636e403586b10d6e1aec5a8841b0862053c0f38517165e0bdc29f405d836211ac38986a71b7100a600f8af7015a2d3c0008b5d00962ccc0d88b590aae11ac0118093010e08ac148838516a20ecc35a401f80022d740258b3316b2155c235809302ce122c396872b0e62345420d805f03920174014801f05d62d2c571826f169e0bd4030405f80be2c4c0258b3300b202140c1818702c1017e5ac800116ba012c599855708d6024c013818b01822d4c02f836500b9017e02c8b590112112422689eb16ad012e0008b5d0046022404280870db202cc57b8b4f00fe2c4c04086df00be0a6c14f804b169a2cbc0db822b0522062405c85a480bf02043608085010e022436c8af7015e2b8c00f805916b2024c35f896700be2d4c5ab844913d5020603f8b13010a021c04486d915ee02bc571800116ba33c43538049022a048c5908b5b09b22d540528419014d01fe02c800116ba1cf459781b70046021404380890db22bdc0578ae3003e02cc5a78b5900022d742358095059a0b245a882e71699016600080230c9a14541c8805903062d640008b5d08d6008c04280c9116a05e45a8838b037a2d3403f8af7015202b40558ae3169e2ccc3b385570766106c062843680ff008c02c8183116a2d44064808502f20e2c5a6800116ba06f45ac846b012601fc5a780b301622ccc57180f1111901fe0118059030603240428179071622d45a882d300022d740de8b590126)) (q (ReplayFast.packedGroup 6 0x3c48c85ff12461a244a4881d00261f340088a171131004e02883071356244428887828023003c48c80510d121a144a480670a221e0c02889a90fe6033c28588fc801f063c2c085e311de1a24028812b099a1e0c006c8fd01b225ba005c05106de1a244e08050800b27f402840038bb2000c34789c11452190c2ff40038d1e104a000c05100021a0c1bb40018516306c144849b0cc614044a083e101c6307c00081190caa006c0178955131a0d7c002800f01b9000660d849b0caa209400680f501c6066c0cb80010a02198c14584ed08de0f8401d801b12aa1a240054001801a03dc0cd80e301ea306c24d86550022000433282a10006267c0978803002a0cdc110898d058617840fb4003801a066c0cb801101ea038c00082a10006093400980170d021f7c5444017801a03d407182a10cca03dc0cd849b0caa200c00a833704421aa200ac0f501c60a843328c1b104a05c40b486250266108c27f84c30271004e65b83a7070e200a001c3cd103e000a000c011000200340cb819b01ea306c412829b0bfa004c00a899f03d223345ca8b2916022dac59e8b7f08222e2c0d682cf06b100560088001001a065c60d88250bfa14343c14013802200040068197183620942618013119a01c43c14013801a038c2f08401030a0d52008c00d183600540cd886b0c220006189800d01c6004c2ee80f70336055416088a700221a5434780010f0a015c00b4001801a17740cd80e3006a0b0400988a700220a6c60d868f002a1a5434188a701ea038c00d80f7032e066c41281550caa005c1c583ed128e000400c89ed0555006600a8607003200741ab8b2a803b09344bb859b002a14a200ccb2315f62dcc5b48b3916f206b404b82cb08e6312200bc24d0502150a008c6f900220072009c655124e1a5c18b84a7006100364d3800d0026005c00c89270d2e0c5c07080308033126c180801308020a243084013801a126c1808289134e306c00c830f0026103c06582470bc220943cf824d0052066427c879900c6051a009c00d00260c3c24d830100d21b8c01c802480330034187849b0e3201bc2f18013006a006c0b789cf152e020a009c00d09361954340816d0026178c38c806f111614cc3558034802705b4340800d134e126c32a801300d200ac00d85e1030a0a3401383c5057d004e0d381d50512269c00680e109360e542798bb312d213e42ad400d89360c0414489a71836209400a824d001a004c3408019003e103c01586e3025a069c16285dd09f200dc3cc401f934e306c24d85e300de042c0968034802709341448c1b002a269c1d387df1512006400985e300de222c096885d1926273a00cc289134e25d4065869a80270e9c1448c1b002a126c18081830536103c015803915f601543d2400d8512126c180840103ee306c41289a70512126c18083f1002a0934200803f034e06fc42e83ad096a034400983e707c2005c00c865502e2153c50a800d056e251c0ab89770946007a01fc1991a0e20dc3c1403b929625240954037872a16a40a288d4806b35d4162403190b20f4a017c01b0c4a173a015c2d7060100a6683807900a5009e0798066804b0af4172827880471a3c29a4021805a210a00fc56f12e500560168374802319fc0ca400f8aea1e4a006c665013d002e4c682c280131a045fe8066800b19642fb40038dba0b02000c0cf000612b40028b5b00162c840068ae300021de407581510f8a075427e8735083e32c435b859300920632000c00916aa003c1f084c116b2003457180a1000a2d6c0058b21000600045278a510ab2154c5998b5d090207143f48bf700222cbc2c98bef0d6e01246d88af7169606740b580ef040d00460218197017e0aa451d400f801a2b8c5ac800516b6002c59084ad00062d4c40287d70d6232c40088559001d004600186790fad0036002800117ea00d402980df00222d6c5ac8b330ab22d7c00a826f169e183c491852f001900565af8b53169623fc2c1890880232d640028b5b00122d545fa8b330ab200d4000805316be00545b08609124614bc008890e802b1684215800d849a243a005c00516b62d640048b5509c22d742a980030ef204a4571800516b62d640048b55095a000c2708b5d0aa61de427e8127083e01145994009800a2d6c5ac800b001a00145ad8b59164200245718bf516661564488400980060dec0048bef001f2ccc2c9873d165d00360028b5b16b211a420a80030002003459084ef0a9a152c04882c710e62ccc5fa8ae3014222740d981b9165e2d440cb8a3b0742082a006c00516b62d64005c00b0ab2058c599400b800a2d6c5ac84ad00061de427e8129083e0dec57140058a061e0c001cb590006002c5aa8469000a008c59981110002003c2a88021040a003403d801f0222000400180231666003c0108205001a01ec03e8699076229445278005002a0a6c5e382bb05722d3c382804e804300140888d0700462ccc0e08b21000600140888a5115c6047408a8561162601cc65a83ab09fe03fa006c00f0aa2000c0058b5508d200140118b33022200045278a5103e2005457180a1001a007e03b86fd089200fc2458b53127e1cba006ca51149e0004088802316660014001800f03e2005457180a10d320ec40058b5508d20aec5e38b4b056a0ae400640158da204d465e400f800600140118b330222) (q (ReplayFast.packedGroup 4 0x8c082400790b60c9c19e800510b6001c3e6800d001224640af8104801b216c0028911000e1f340048919064e01444778489067a0414000814b001a102c5bd83730f0500261938005001621c2003c32700a226bc4d488fd01a603e43c14005923e00140288009001e004c3c1808b00a2194400586930fd6241c003885b17fa1be400889108027028c028400f800a197c00485730b2e0144464802d10b6004c00a801701b6019448c800f1245005e193800b00a219444d48a33067a033c24a8231108a0edc47e8899092e12c425789070b72277c0b88753077a0c4433185090bfa11544c588c7173d005646480510d020e9c44b83731511004e46480050012002c3c180130d020e9c44b8a8903c209c4019802880270014016885b064e2324005805117fa2444009868f12461d1c19e8281046223743fc401380a2002c5fe89110ca21fac37c89070023267447e40098f9a002448c800f12460144016885b135629e43c1804111f9003e002800b016d002607380510006248c2cb84550bfa197c3e68573064e26a42e98631135e033c0698281092a23f43c189d3007a253421488ef12220dcc2448228800b014400780031246001440e82fb001600b442d80130f9a00243e98898801f24640c780e6800b0014464400b81ce002c46480510d0a) (ReplayFast.packedGroup 2 0x10e020142000c051000a2764002805112ae000c00087bb0f0626ac0104001800600140288661001600b4421800711a2000448c8585140a15d41188c9502e62212000c003000e23440168843000203b2003c003005a210c00280510fe6255c3c14003805a014400389230006246442d8327067a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32357 : (runProg 6 (evenMask 217) (s32357,get4 s32357 0) p32357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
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
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u27 := (R (R (R (R (R Z5453 u36 36) u63 63) u91 91) u100 100) u127 127)
  have u53 := (R (R (R (R (R Z5704 u36 36) u63 63) u100 100) u117 117) u127 127)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32357 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5222,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,Z6244,Z803,Z803⟩,Z1746,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u7 Z316 7),(R (R Z5416 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R Z6516 u104 104),Z1023,Z1023⟩,(R u71 Z2021 71),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z490,(R (R Z5682 u36 36) u100 100),Z490,Z490⟩,⟨Z1206,(R (R Z6999 u28 28) u116 116),Z1206,Z1206⟩,(R u107 Z2271 107),Z3525⟩,⟨⟨(R Z651 u69 69),Z5968,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7750 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2560,(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z6308,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u107 Z1802 107),(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u7 Z341 7),(R (R Z5550 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z6592,Z1082,Z1082⟩,(R u121 Z2119 121),Z3319⟩,⟨⟨Z559,(R (R Z5705 u36 36) u100 100),Z559,Z559⟩,⟨Z1228,(R Z7217 u28 28),Z1228,Z1228⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6036,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1581,(R (R Z7844 u104 104) u116 116),Z1581,Z1581⟩,Z2626,Z4930⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5339 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,Z6380,Z899,Z899⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5592 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u94 94),Z6672,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2171,Z3375⟩,⟨⟨Z588,Z5771,Z588,Z588⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7456 u104 104),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u107 Z2428 107),Z3754⟩,⟨⟨(R u71 Z736 71),Z6108,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1638,Z2665,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5371,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u84 Z997 84),Z6448,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z1974 u104 104) u110 110),(R u121 Z3046 121)⟩,⟨⟨Z472,(R (R Z5646 u63 63) u127 127),Z472,Z472⟩,⟨(R u71 Z1163 71),Z6789,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2233 107),Z3446⟩,⟨⟨(R Z621 u5 5),Z5841,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u84 Z1431 84),(R Z7596 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2499,Z4782⟩,⟨⟨Z779,Z6180,Z779,Z779⟩,(R u65 Z1689 65),(R u126 Z2816 126),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5234 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z807,Z6260,Z807,Z807⟩,Z1758,Z2884⟩,⟨⟨(R u71 Z322 71),Z5518,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1050,(R Z6536 u28 28),Z1050,Z1050⟩,Z2044,(R u126 Z3201 126)⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z5687 u36 36) u100 100),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u84 Z1213 84),Z7059,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2278 107),Z3550⟩,⟨⟨Z657,Z5984,Z657,Z657⟩,⟨Z1487,(R (R Z7759 u28 28) u104 104),Z1487,Z1487⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5291 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z6324,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1871,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z5570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6612 u104 104),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2126 121),Z3324⟩,⟨⟨Z574,Z5730,Z574,Z574⟩,⟨(R u57 Z1242 57),(R (R Z7255 u28 28) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2339,Z3670⟩,⟨⟨Z705,Z6052,Z705,Z705⟩,(R (R Z1602 u91 91) u127 127),(R Z2635 u179 179),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5351 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z904 84),Z6400,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1924,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z6700,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2186,Z3382⟩,⟨⟨Z592,(R (R Z5778 u63 63) u127 127),Z592,Z592⟩,⟨(R Z1336 u94 94),Z7460,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u107 Z2434 107),Z3823⟩,⟨⟨(R u71 Z745 71),Z6124,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1649,Z2677,(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R Z5381 u63 63) u127 127),Z290,Z290⟩,⟨(R u84 Z1002 84),Z6464,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1984 7),Z3079⟩,⟨⟨Z478,(R (R Z5658 u36 36) u100 100),Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z6844 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2237 107),Z3470⟩,⟨⟨Z628,(R (R Z5852 u63 63) u127 127),Z628,Z628⟩,⟨(R u84 Z1435 84),(R Z7688 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2504 u104 104) u110 110),(R (R Z4814 u36 36) u100 100)⟩,⟨⟨Z785,(R Z6196 u28 28),Z785,Z785⟩,(R u65 Z1698 65),(R u53 Z2826 53),(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5246 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z6276 u104 104),Z811,Z811⟩,(R Z1762 u100 100),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5526 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1070 u69 69),(R Z6556 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2055 u36 36),(R u126 Z3302 126)⟩,⟨⟨Z546,(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),Z546,Z546⟩,⟨(R u84 Z1220 84),Z7078,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2287,Z3632⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6004,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),(R (R Z7764 u28 28) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2610 u116 116),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5302 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z6344 u116 116),Z864,Z864⟩,(R u53 Z1885 53),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z366 71),(R (R Z5576 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1106,(R Z6636 u104 104),Z1106,Z1106⟩,Z2145,Z3351⟩,⟨⟨Z579,(R (R Z5737 u63 63) u127 127),Z579,Z579⟩,⟨(R u121 Z1271 121),(R Z7358 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2346 u110 110),Z3692⟩,⟨⟨(R u7 Z714 7),Z6068,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1606,Z2656,Z4947⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5356 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z908,(R Z6412 u28 28),Z908,Z908⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z450,(R (R Z5616 u63 63) u127 127),Z450,Z450⟩,⟨(R u7 Z1141 7),(R Z6738 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2217 107),Z3388⟩,⟨⟨Z597,Z5821,Z597,Z597⟩,⟨(R Z1340 u94 94),(R Z7588 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2454,Z3866⟩,⟨⟨(R u71 Z751 71),Z6140,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1655 u94 94),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z5006⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5397,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1010 84),Z6480,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1992 7),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z482,(R (R Z5664 u36 36) u100 100),Z482,Z482⟩,⟨Z1177,Z6892,Z1177,Z1177⟩,(R u107 Z2241 107),Z3491⟩,⟨⟨Z635,(R (R Z5861 u63 63) u127 127),Z635,Z635⟩,⟨Z1439,Z7729,Z1439,Z1439⟩,(R u57 (R u53 Z2512 53) 57),Z4832⟩,⟨⟨Z794,Z6212,Z794,Z794⟩,Z1712,Z2832,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5255 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z6292,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z1788 u3 3) u36 36),(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6576,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u57 Z2102 57),(R u126 Z3306 126)⟩,⟨⟨Z551,(R (R (R (R Z5697 u36 36) u63 63) u100 100) u127 127),Z551,Z551⟩,⟨Z1224,(R Z7133 u28 28),Z1224,Z1224⟩,Z2308,Z3642⟩,⟨⟨Z680,Z6020,Z680,Z680⟩,⟨(R u27 Z1554 27),(R Z7788 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2619,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5312 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z6360,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1899,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5586 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z6656 u104 104),Z1118,Z1118⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨Z583,(R (R Z5751 u63 63) u127 127),Z583,Z583⟩,⟨Z1288,(R Z7444 u28 28),Z1288,Z1288⟩,(R Z2423 u43 43),Z3729⟩,⟨⟨(R u7 Z722 7),(R Z6084 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2661 u116 116),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5361 u36 36) u100 100),Z267,Z267⟩,⟨(R (R Z940 u3 3) u20 20),(R Z6432 u104 104),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1960,Z3018⟩,⟨⟨Z459,Z5636,Z459,Z459⟩,⟨(R u7 Z1148 7),(R Z6759 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2224 107),Z3427⟩,⟨⟨Z609,(R (R Z5831 u63 63) u127 127),Z609,Z609⟩,⟨(R u27 Z1359 27),(R (R Z7592 u28 28) u104 104),(R u27 Z1359 27),(R u27 Z1359 27)⟩,Z2472,Z4749⟩,⟨⟨Z771,Z6160,Z771,Z771⟩,(R u1 Z1663 1),(R u126 Z2809 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5406,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6496 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1997 7),Z3120⟩,⟨⟨Z486,(R (R Z5669 u36 36) u100 100),Z486,Z486⟩,⟨Z1196,(R Z6990 u116 116),Z1196,Z1196⟩,Z2258,Z3505⟩,⟨⟨(R Z646 u69 69),(R (R Z5872 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1459,(R Z7740 u28 28),Z1459,Z1459⟩,(R u121 Z2542 121),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z798,(R Z6228 u116 116),Z798,Z798⟩,(R Z1736 u36 36),Z2857,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5223 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z6248,Z804,Z804⟩,Z1755,(R Z2876 u127 127)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5417 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u53 Z1032 53),Z6524,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2022 71),(R u126 Z3195 126)⟩,⟨⟨Z491,(R (R Z5684 u36 36) u100 100),Z491,Z491⟩,⟨(R Z1207 u20 20),(R Z7043 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u107 Z2272 107),Z3545⟩,⟨⟨Z652,Z5972,Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7753 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2576,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5276 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z6312 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u107 Z1805 107),(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u7 Z342 7),Z5559,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R Z6596 u116 116),Z1088,Z1088⟩,(R u121 (R u107 Z2121 107) 121),Z3320⟩,⟨⟨Z561,(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),Z561,Z561⟩,⟨Z1232,(R Z7248 u28 28),Z1232,Z1232⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3651⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6040,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1582,(R Z7845 u104 104),Z1582,Z1582⟩,Z2630,Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5340 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R Z6384 u104 104),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1921 u69 69) u117 117),(R u121 Z2958 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5593 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u94 94),(R Z6680 u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2177,Z3376⟩,⟨⟨Z589,(R (R Z5773 u63 63) u127 127),Z589,Z589⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7457,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2429,Z3756⟩,⟨⟨(R u71 Z739 71),Z6112,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1640,Z2667,(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z5372 u63 63) u127 127),Z287,Z287⟩,⟨(R u84 Z998 84),Z6452,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1976 u104 104) u110 110),(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z473,(R (R Z5651 u63 63) u127 127),Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z6808 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2234 107),Z3447⟩,⟨⟨(R Z623 u5 5),(R (R Z5842 u63 63) u127 127),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1432,(R Z7643 u28 28),Z1432,Z1432⟩,(R (R Z2501 u104 104) u110 110),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z780,Z6184,Z780,Z780⟩,(R u65 Z1692 65),(R u126 Z2818 126),(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5235 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,Z6264,Z808,Z808⟩,(R Z1759 u100 100),Z2885⟩,⟨⟨(R u71 Z330 71),(R (R Z5520 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1051,(R Z6544 u28 28),Z1051,Z1051⟩,(R Z2052 u36 36),(R u126 Z3204 126)⟩,⟨⟨(R u107 Z523 107),(R (R Z5688 u36 36) u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1215 84),(R Z7072 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2280,Z3609⟩,⟨⟨Z663,Z5988,Z663,Z663⟩,⟨Z1490,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1490,Z1490⟩,Z2596,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5292,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z6328,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1876,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z5571 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6620,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 Z2128 121),Z3325⟩,⟨⟨Z575,(R (R Z5731 u63 63) u127 127),Z575,Z575⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7256 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2342 u110 110),Z3689⟩,⟨⟨(R u7 Z707 7),Z6056,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1603 u127 127),Z2651,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5352 u36 36) u100 100),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u84 Z905 84),Z6404,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1925,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),Z5601,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z6704 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2187 u110 110),Z3384⟩,⟨⟨Z593,(R (R Z5782 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1337 u94 94),(R Z7491 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u107 Z2438 107),Z3824⟩,⟨⟨(R u71 Z746 71),Z6128,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1652,(R u53 Z2732 53),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨Z291,Z5390,Z291,Z291⟩,⟨(R u84 Z1004 84),Z6468,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1986 7),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z479,(R (R Z5660 u36 36) u100 100),Z479,Z479⟩,⟨(R u71 Z1172 71),(R (R Z6846 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2238 107),Z3471⟩,⟨⟨Z629,Z5854,Z629,Z629⟩,⟨Z1436,(R (R Z7695 u28 28) u116 116),Z1436,Z1436⟩,(R (R Z2506 u104 104) u110 110),Z4824⟩,⟨⟨Z787,Z6200,Z787,Z787⟩,(R u65 Z1703 65),(R u53 Z2828 53),Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5248 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z6280,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1764 u100 100),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z334,(R (R Z5527 u36 36) u100 100),Z334,Z334⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6560 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2056 u36 36),(R u126 Z3303 126)⟩,⟨⟨Z547,(R (R Z5693 u36 36) u100 100),Z547,Z547⟩,⟨(R u84 Z1221 84),(R Z7097 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2294 u100 100),Z3633⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6008,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),(R Z7765 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2611,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5304,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z6348,Z882,Z882⟩,(R u53 Z1888 53),(R u121 Z2949 121)⟩,⟨⟨(R u71 Z368 71),Z5578,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z6644,Z1108,Z1108⟩,Z2151,Z3352⟩,⟨⟨Z580,(R (R Z5742 u63 63) u127 127),Z580,Z580⟩,⟨(R u121 Z1279 121),(R Z7413 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,Z3696⟩,⟨⟨(R u7 Z716 7),Z6072,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1614,Z2657,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5357 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z909,Z6416,Z909,Z909⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z452,Z5625,Z452,Z452⟩,⟨(R u7 Z1143 7),(R Z6743 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2220 107),Z3390⟩,⟨⟨Z598,(R (R Z5822 u63 63) u127 127),Z598,Z598⟩,⟨(R u27 Z1352 27),(R Z7589 u28 28),(R u27 Z1352 27),(R u27 Z1352 27)⟩,Z2459,Z3868⟩,⟨⟨Z754,Z6144,Z754,Z754⟩,(R Z1656 u94 94),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z5007⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5401,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1013 84),Z6484,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1993 7),Z3103⟩,⟨⟨Z483,(R (R Z5665 u36 36) u100 100),Z483,Z483⟩,⟨Z1182,Z6923,Z1182,Z1182⟩,Z2242,Z3498⟩,⟨⟨Z638,(R (R Z5862 u63 63) u127 127),Z638,Z638⟩,⟨(R u84 Z1440 84),(R Z7735 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u57 (R u53 Z2518 53) 57),Z4836⟩,⟨⟨Z795,(R Z6216 u104 104),Z795,Z795⟩,Z1729,(R u53 Z2837 53),Z5195⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5256 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z827 1),Z6296,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z1789 u3 3) u36 36) u43 43),(R Z2926 u116 116)⟩,⟨⟨(R u7 Z338 7),Z5534,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,Z6580,Z1076,Z1076⟩,(R u121 (R u107 Z2112 107) 121),(R Z3315 u127 127)⟩,⟨⟨Z553,(R (R Z5699 u36 36) u100 100),Z553,Z553⟩,⟨(R u84 Z1225 84),(R Z7192 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2310,Z3644⟩,⟨⟨Z683,(R Z6024 u116 116),Z683,Z683⟩,⟨(R u27 Z1558 27),Z7791,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2620,Z4921⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z6364 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1902,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5587 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1121,Z6660,Z1121,Z1121⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3359⟩,⟨⟨Z584,(R (R Z5752 u63 63) u127 127),Z584,Z584⟩,⟨Z1296,(R Z7449 u28 28),Z1296,Z1296⟩,(R Z2425 u63 63),Z3750⟩,⟨⟨(R u7 Z723 7),Z6092,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2662 u116 116),(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z947 84),Z6436,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1969,(R u57 Z3020 57)⟩,⟨⟨Z467,(R (R Z5637 u63 63) u127 127),Z467,Z467⟩,⟨(R u7 Z1149 7),Z6760,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2226 107),Z3441⟩,⟨⟨Z615,(R (R Z5836 u63 63) u127 127),Z615,Z615⟩,⟨(R u27 Z1360 27),(R Z7593 u28 28),(R u27 Z1360 27),(R u27 Z1360 27)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z774,Z6168,Z774,Z774⟩,(R u1 Z1666 1),(R u126 Z2812 126),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5407 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6500,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2016 71),(R Z3121 u116 116)⟩,⟨⟨Z487,(R (R Z5670 u36 36) u100 100),Z487,Z487⟩,⟨Z1197,(R Z6992 u28 28),Z1197,Z1197⟩,Z2261,Z3519⟩,⟨⟨(R Z647 u69 69),Z5956,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,(R (R Z7743 u28 28) u104 104),Z1461,Z1461⟩,(R u121 Z2547 121),(R (R Z4843 u36 36) u100 100)⟩,⟨⟨Z799,Z6232,Z799,Z799⟩,(R Z1738 u36 36),Z2858,Z5202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5224,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z805,Z6252,Z805,Z805⟩,Z1756,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5509 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u53 Z1038 53),(R Z6528 u116 116),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u71 Z2023 71),(R u126 Z3197 126)⟩,⟨⟨Z492,(R (R Z5685 u36 36) u100 100),Z492,Z492⟩,⟨(R u84 Z1209 84),(R Z7048 u104 104),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u107 Z2274 107),Z3547⟩,⟨⟨Z653,Z5976,Z653,Z653⟩,⟨Z1484,(R (R Z7754 u28 28) u104 104),Z1484,Z1484⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4856⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5286,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z6316,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 Z1808 107),(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z5564,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6600,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2123 107) 121),Z3321⟩,⟨⟨Z564,(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),Z564,Z564⟩,⟨Z1235,(R (R Z7252 u28 28) u104 104),Z1235,Z1235⟩,Z2334,Z3661⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6044,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1600 u91 91),(R Z7851 u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2631,Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5341,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z6392,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1922 u69 69) u117 117),(R u121 Z2959 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5595 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u94 94),(R (R Z6684 u104 104) u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2183 u110 110),Z3378⟩,⟨⟨Z590,Z5774,Z590,Z590⟩,⟨Z1322,Z7458,Z1322,Z1322⟩,Z2431,Z3757⟩,⟨⟨(R u71 Z740 71),Z6116,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1641,Z2668,(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,Z5375,Z288,Z288⟩,⟨(R u84 Z999 84),(R Z6456 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1977,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z476,(R (R Z5652 u63 63) u127 127),Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z6839 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2235 107),Z3449⟩,⟨⟨(R Z625 u5 5),(R (R Z5846 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1433,(R (R Z7647 u28 28) u104 104),Z1433,Z1433⟩,(R (R Z2502 u104 104) u110 110),(R (R Z4787 u36 36) u100 100)⟩,⟨⟨Z782,Z6188,Z782,Z782⟩,(R u65 Z1694 65),(R Z2821 u117 117),Z5042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5239,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z809,Z6268,Z809,Z809⟩,(R Z1760 u100 100),Z2888⟩,⟨⟨(R u71 Z331 71),(R (R Z5522 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R Z6548 u28 28),Z1054,Z1054⟩,(R Z2053 u36 36),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z526 107),(R (R Z5690 u36 36) u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1217,Z7073,Z1217,Z1217⟩,Z2281,Z3610⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5992 u28 28),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1495 u94 94),(R (R Z7762 u28 28) u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R Z2607 u116 116),Z4883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5296,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z6332 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u53 Z1879 53),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z5572,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z6628,Z1103,Z1103⟩,Z2136,Z3326⟩,⟨⟨Z576,Z5732,Z576,Z576⟩,⟨(R u121 Z1268 121),Z7298,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2344 u110 110),Z3690⟩,⟨⟨(R u7 Z710 7),Z6060,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1604 u91 91) u127 127),Z2652,Z4945⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5353 u36 36) u100 100),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z6408,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1928,(R u121 Z2963 121)⟩,⟨⟨Z436,Z5606,Z436,Z436⟩,⟨(R u7 Z1137 7),Z6708,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2188 u110 110),Z3385⟩,⟨⟨Z594,(R (R Z5787 u63 63) u127 127),Z594,Z594⟩,⟨Z1338,(R Z7568 u28 28),Z1338,Z1338⟩,(R u107 Z2440 107),Z3825⟩,⟨⟨(R u71 Z748 71),(R Z6132 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1653 u94 94),(R u53 Z2735 53),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z292,Z5395,Z292,Z292⟩,⟨(R u84 Z1007 84),Z6472,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1987 7),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z480,(R (R Z5661 u36 36) u100 100),Z480,Z480⟩,⟨(R u71 Z1174 71),(R Z6847 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2239 107),Z3472⟩,⟨⟨Z631,Z5855,Z631,Z631⟩,⟨(R u84 Z1437 84),(R Z7723 u104 104),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2507,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z788,Z6204,Z788,Z788⟩,(R u65 Z1704 65),(R u53 Z2829 53),(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5251 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z6284,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,Z2908⟩,⟨⟨(R u7 Z335 7),(R (R Z5529 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6568 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2083,(R u126 Z3304 126)⟩,⟨⟨Z548,(R (R Z5695 u36 36) u100 100),Z548,Z548⟩,⟨Z1222,(R Z7128 u28 28),Z1222,Z1222⟩,Z2295,Z3635⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z6012 u104 104),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1499,(R (R Z7768 u28 28) u116 116),Z1499,Z1499⟩,(R Z2612 u116 116),Z4895⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5306 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),Z6352,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1893 u5 5),(R u121 Z2950 121)⟩,⟨⟨Z387,(R (R Z5580 u63 63) u127 127),Z387,Z387⟩,⟨Z1112,(R Z6648 u116 116),Z1112,Z1112⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3353⟩,⟨⟨Z581,Z5744,Z581,Z581⟩,⟨(R u121 Z1280 121),(R Z7418 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2403,Z3725⟩,⟨⟨(R u7 Z719 7),Z6076,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2658,Z4968⟩⟩,⟨⟨⟨Z247,(R (R Z5358 u36 36) u100 100),Z247,Z247⟩,⟨Z910,Z6424,Z910,Z910⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z453,(R (R Z5631 u63 63) u127 127),Z453,Z453⟩,⟨(R u7 Z1145 7),Z6744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2221 107),Z3422⟩,⟨⟨Z599,(R (R Z5827 u63 63) u127 127),Z599,Z599⟩,⟨(R u27 Z1353 27),(R Z7590 u28 28),(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2461,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z758,Z6148,Z758,Z758⟩,(R Z1658 u94 94),(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),Z5010⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5402 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1017 84),(R Z6488 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1995 7),(R Z3118 u116 116)⟩,⟨⟨Z484,(R (R Z5666 u36 36) u100 100),Z484,Z484⟩,⟨Z1184,Z6937,Z1184,Z1184⟩,Z2254,Z3501⟩,⟨⟨Z641,(R (R Z5867 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1443 u91 91),(R Z7737 u28 28),(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u121 Z2535 121),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z796,Z6220,Z796,Z796⟩,(R Z1734 u36 36),(R u53 Z2838 53),(R (R Z5196 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),Z35,Z35⟩,⟨(R u65 Z840 65),Z6300,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u7 Z339 7),(R (R Z5541 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R Z6584 u104 104),Z1077,Z1077⟩,(R u121 Z2115 121),Z3317⟩,⟨⟨Z555,(R (R Z5700 u36 36) u100 100),Z555,Z555⟩,⟨(R u84 Z1226 84),(R Z7197 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2313,Z3645⟩,⟨⟨Z689,Z6028,Z689,Z689⟩,⟨(R u27 Z1564 27),(R Z7808 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2623,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5328 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z6368,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1918 u117 117),(R u121 Z2955 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5588 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1123 u94 94),Z6664,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2164,Z3372⟩,⟨⟨Z585,(R (R Z5767 u63 63) u127 127),Z585,Z585⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2426 u43 43) u63 63),Z3752⟩,⟨⟨(R u7 Z725 7),Z6100,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2663 u116 116),Z4983⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5366,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z950 84),Z6440,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z1971 u104 104) u110 110),(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨Z469,Z5641,Z469,Z469⟩,⟨(R u71 Z1158 71),(R Z6783 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2228 107),Z3443⟩,⟨⟨Z618,(R (R Z5837 u63 63) u127 127),Z618,Z618⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z7594 u28 28),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,Z2487,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z777,Z6172,Z777,Z777⟩,(R u1 Z1668 1),(R u126 Z2813 126),Z5036⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5409,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6508,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2018 71),(R Z3123 u116 116)⟩,⟨⟨Z488,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),Z488,Z488⟩,⟨(R Z1203 u20 20),(R (R Z6996 u28 28) u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2264 u36 36) u43 43),Z3521⟩,⟨⟨(R Z649 u69 69),Z5960,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1464,(R Z7744 u28 28),Z1464,Z1464⟩,(R u121 Z2548 121),(R (R Z4844 u36 36) u100 100)⟩,⟨⟨Z800,Z6236,Z800,Z800⟩,Z1743,(R (R Z2872 u117 117) u127 127),Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,(R Z6256 u28 28),Z806,Z806⟩,Z1757,Z2878⟩,⟨⟨(R u71 Z321 71),Z5513,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1044 u5 5),Z6532,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2024 u104 104),(R u126 Z3200 126)⟩,⟨⟨Z493,(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),Z493,Z493⟩,⟨Z1212,Z7049,Z1212,Z1212⟩,(R u107 Z2275 107),Z3548⟩,⟨⟨Z654,Z5980,Z654,Z654⟩,⟨Z1485,(R Z7755 u28 28),Z1485,Z1485⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5290,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z6320,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z5565 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6604,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2125 107) 121),Z3322⟩,⟨⟨Z573,(R (R Z5716 u63 63) u127 127),Z573,Z573⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7253 u28 28),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2336,Z3663⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6048,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1601 u91 91) u127 127),Z2632,Z4935⟩⟩,⟨⟨⟨Z141,Z5350,Z141,Z141⟩,⟨(R u84 Z903 84),(R Z6396 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1923 u69 69) u117 117),(R u121 Z2960 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5596 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R Z6688 u104 104),Z1129,Z1129⟩,(R Z2185 u110 110),Z3380⟩,⟨⟨Z591,Z5777,Z591,Z591⟩,⟨Z1328,(R Z7459 u116 116),Z1328,Z1328⟩,(R u107 Z2432 107),Z3820⟩,⟨⟨(R u71 Z742 71),Z6120,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1642,Z2671,(R (R Z4996 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,Z5380,Z289,Z289⟩,⟨(R u84 Z1001 84),Z6460,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1981 7),Z3071⟩,⟨⟨Z477,(R (R Z5656 u36 36) u100 100),Z477,Z477⟩,⟨(R u71 Z1169 71),(R (R Z6843 u28 28) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2236 107),Z3469⟩,⟨⟨Z626,(R (R Z5851 u63 63) u127 127),Z626,Z626⟩,⟨(R u84 Z1434 84),(R Z7648 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2503 u110 110),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z783,Z6192,Z783,Z783⟩,(R u65 Z1695 65),Z2825,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5245,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,Z6272,Z810,Z810⟩,(R Z1761 u100 100),Z2897⟩,⟨⟨(R u71 Z332 71),(R (R Z5525 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,(R (R Z6552 u28 28) u104 104),Z1060,Z1060⟩,Z2054,(R u126 Z3301 126)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5691 u36 36) u100 100),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u84 Z1219 84),(R Z7077 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2284,Z3613⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5996,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),(R Z7763 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2608 u116 116),Z4887⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5297 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z6340,Z859,Z859⟩,(R u53 Z1883 53),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z365 71),Z5574,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z6632,Z1105,Z1105⟩,Z2140,Z3328⟩,⟨⟨Z577,Z5736,Z577,Z577⟩,⟨(R u121 Z1270 121),(R Z7322 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2345 u110 110),Z3691⟩,⟨⟨(R u7 Z713 7),(R Z6064 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1605 u91 91) u127 127),Z2655,Z4946⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z5355 u36 36) u100 100),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨Z907,(R Z6410 u28 28),Z907,Z907⟩,Z1937,(R u121 Z2964 121)⟩,⟨⟨Z440,(R (R Z5607 u63 63) u127 127),Z440,Z440⟩,⟨(R u7 Z1139 7),(R Z6712 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2216 107),Z3386⟩,⟨⟨Z595,(R (R Z5788 u63 63) u127 127),Z595,Z595⟩,⟨(R Z1339 u94 94),(R Z7578 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2451 u127 127),Z3854⟩,⟨⟨(R u71 Z749 71),Z6136,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1654 u94 94),(R u53 Z2738 53),Z5005⟩⟩,⟨⟨⟨Z293,(R (R Z5396 u63 63) u127 127),Z293,Z293⟩,⟨(R u84 Z1008 84),(R Z6476 u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1990 7),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z481,(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),Z481,Z481⟩,⟨(R u71 Z1175 71),Z6888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2240 107),Z3475⟩,⟨⟨Z632,(R (R Z5856 u63 63) u127 127),Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z7728 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2509 57),(R (R Z4826 u36 36) u100 100)⟩,⟨⟨Z790,Z6208,Z790,Z790⟩,Z1706,Z2831,(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5253 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z6288 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1787 u3 3) u36 36) u43 43),Z2913⟩,⟨⟨(R u7 Z336 7),(R (R Z5530 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6572,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u57 Z2089 57),(R u126 Z3305 126)⟩,⟨⟨Z550,(R (R Z5696 u36 36) u100 100),Z550,Z550⟩,⟨Z1223,(R (R Z7132 u28 28) u104 104),Z1223,Z1223⟩,Z2306,Z3641⟩,⟨⟨Z679,Z6016,Z679,Z679⟩,⟨Z1553,(R Z7787 u104 104),Z1553,Z1553⟩,Z2613,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5311 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z6356,(R Z888 u20 20),(R Z888 u20 20)⟩,Z1898,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5585 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z6652,Z1114,Z1114⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3355⟩,⟨⟨Z582,(R (R Z5746 u63 63) u127 127),Z582,Z582⟩,⟨(R Z1282 u91 91),Z7435,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2405,Z3727⟩,⟨⟨(R u7 Z720 7),Z6080,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2660 u116 116),Z4971⟩⟩,⟨⟨⟨Z265,(R (R Z5360 u36 36) u100 100),Z265,Z265⟩,⟨Z915,Z6428,Z915,Z915⟩,Z1957,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z456,Z5632,Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z6754 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2222 107),Z3425⟩,⟨⟨Z606,Z5829,Z606,Z606⟩,⟨(R u27 Z1358 27),(R Z7591 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2463,Z4745⟩,⟨⟨Z770,(R Z6152 u104 104),Z770,Z770⟩,Z1659,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5403,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6492,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u7 Z1996 7),(R Z3119 u116 116)⟩,⟨⟨Z485,(R (R Z5667 u36 36) u100 100),Z485,Z485⟩,⟨Z1191,(R Z6961 u28 28),Z1191,Z1191⟩,Z2255,Z3503⟩,⟨⟨Z644,(R (R Z5868 u63 63) u127 127),Z644,Z644⟩,⟨Z1447,(R (R Z7739 u28 28) u116 116),Z1447,Z1447⟩,(R u121 Z2541 121),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z797,Z6224,Z797,Z797⟩,(R Z1735 u36 36),(R Z2850 u63 63),Z5197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5267 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z6304,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1791 u3 3) u43 43),(R Z2928 u104 104)⟩,⟨⟨(R u7 Z340 7),Z5549,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z6588,Z1079,Z1079⟩,(R u121 Z2117 121),Z3318⟩,⟨⟨Z557,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z557,Z557⟩,⟨(R u84 Z1227 84),Z7198,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3647⟩,⟨⟨(R Z699 u94 94),Z6032,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1577 u63 63),Z7814,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2625,Z4926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,Z6376,Z897,Z897⟩,(R Z1919 u69 69),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5591 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1124 u94 94),(R Z6668 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2166,Z3373⟩,⟨⟨Z587,Z5768,Z587,Z587⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7452 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2427 u43 43) u63 63),Z3753⟩,⟨⟨(R u71 Z733 71),Z6104,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1637,(R Z2664 u116 116),Z4985⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5367,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z6444 u116 116),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R (R Z1972 u104 104) u110 110),(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨Z470,(R (R Z5642 u63 63) u127 127),Z470,Z470⟩,⟨(R u71 Z1161 71),(R Z6788 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2232 107),Z3445⟩,⟨⟨(R Z620 u5 5),Z5838,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R Z7595 u28 28) u116 116),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,Z2490,Z4778⟩,⟨⟨Z778,Z6176,Z778,Z778⟩,(R u1 Z1672 1),(R u126 Z2815 126),Z5037⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5411 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6512,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2019 71),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z489,(R (R Z5680 u36 36) u100 100),Z489,Z489⟩,⟨(R Z1205 u20 20),(R Z6997 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2269 107),Z3524⟩,⟨⟨(R Z650 u69 69),Z5964,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7746 u28 28) u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2556 u117 117),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z801,Z6240,Z801,Z801⟩,Z1744,(R (R Z2873 u117 117) u127 127),(R (R Z5207 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32357 ok32357)
