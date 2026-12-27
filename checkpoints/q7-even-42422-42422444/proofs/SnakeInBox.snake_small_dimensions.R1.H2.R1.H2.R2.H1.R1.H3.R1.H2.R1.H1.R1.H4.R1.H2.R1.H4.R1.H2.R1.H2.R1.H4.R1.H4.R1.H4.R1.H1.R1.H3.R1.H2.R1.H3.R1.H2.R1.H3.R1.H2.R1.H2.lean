import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s30567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733704162213916) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 128649974775848) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9150620998433449492552) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 855774093314916374) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 954873081225707592) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 94566456492076) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 7969759139746015428640) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283269) (lf 8633886960198017777692) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454263) (lf 1116991672091082804) (lf 16577454263) (lf 16577454263)) (node (lf 5973401685) (lf 6125012663782550487052) (lf 5973401685) (lf 5973401685)) (node (lf 3408169) (lf 7674728331454972461094) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 963869282075574312) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1053944575842664506) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 7674566191972782178324) (lf 6510338129) (lf 6510338129)) (lf 3490133))) (node (node (node (lf 1335431) (lf 105562176487464) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 9150395803058917769260) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 981896877409255500) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 891809487940616214) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 116557561462868) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681343016) (lf 837768495193604148) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586627) (lf 9150639022727563657306) (lf 6107586627) (lf 6107586627)) (node (lf 3293443) (lf 7231871364596804927524) (lf 3293443) (lf 3293443))) (node (node (lf 270357) (lf 8043681221830785957916) (lf 270357) (lf 270357)) (node (lf 1414164371814629418) (lf 7896161326730020814902) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048137830297584173128) (lf 6125057699778824273932) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3375413) (lf 7453367408067613327408) (lf 3375413) (lf 3375413))) (node (node (lf 6510092321) (lf 1116992771199516712) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 8634040102376557953088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007363) (lf 7674593213570546450452) (lf 15504007363) (lf 15504007363)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 94567328907308) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 864785694911365164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920055308) (lf 963886874932985940) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 972888576092618774) (lf 974899) (lf 974899))) (node (node (lf 663569) (lf 9329164384) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 8486421107193269551156) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 1053967665586847844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 8781505953182282924068) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 8043744272225569259548) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 9150611981338590085174) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070875) (lf 7969930265536739541004) (lf 14967070875) (lf 14967070875)) (node (lf 3326271) (lf 7674737355146901635140) (lf 3326271) (lf 3326271))) (node (node (lf 11476967587) (lf 954873077803057192) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 9150639008433912496192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 7674728321559367811092) (lf 56631493189671) (lf 56631493189671)) (lf 3441003))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1035944470984310868) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 85770363011100) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 8412697181293080428596) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511405016791359471638) (lf 7453151215494289850380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326235) (lf 8781650068370359042084) (lf 3326235) (lf 3326235))) (node (node (lf 1279039888305586188) (lf 819749693805658152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 860289795624386718) (lf 9150503897146556252218) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 5903651739295679725588) (lf 53332690034775) (lf 53332690034775)) (lf 3293515)) (node (node (lf 88253503491431971867082756) (lf 116554675683368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 8486466154184659615816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 765696601867108374) (lf 135805726941383) (lf 135805726941383)) (lf 3539315)))) (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 125352782102568) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 1117002667207360584) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164155175485482) (lf 999889283538255894) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 981894679258415176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 1117010363788755030) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523604031) (lf 7674728328156437577760) (lf 8523604031) (lf 8523604031))) (node (node (lf 954862087049461892) (lf 7822239228152575868956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 9150422830154240180278) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 7305604284502109274124) (lf 5973401673) (lf 5973401673)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 1035926877187244072) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8043681241621995257920) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 6272631656766815633428) (lf 53332287299617) (lf 53332287299617)) (lf 3424599))) (node (node (node (lf 1597579) (lf 116553870016523) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7379517379178834346028) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1117004865827766348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 972881979022753814) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 11215908654132547092496) (lf 7527172400960118521908) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14295916739) (lf 1053967664244621408) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 8191102056431446442020) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 900805695837372444) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 954863185017077814) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 8191093036038052151308) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506485) (lf 7674737344151785357360) (lf 3506485) (lf 3506485))) (node (node (lf 88521290514576) (lf 102261024309288) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182403) (lf 8634058116775067467840) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 7231889370199221420052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 900818890849321012) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 8043681230626878980140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980293) (lf 981901273442500692) (lf 13758980293) (lf 13758980293)) (node (lf 1666396739890462770) (lf 6051252716781923729434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 136348771008632) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8043735278220454035508) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 1117019159881777254) (lf 14295916693) (lf 14295916693)) (node (lf 3162391) (lf 7969876235535350530084) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 1026906483659112476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 9150639002936354357302) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 738671705165316116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227973) (lf 8191291225207982391364) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 1053952271081603112) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 8486421118188385828936) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 7674737328758622568468) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162479))) (node (node (node (lf 1269899) (lf 100064618610742) (lf 1269899) (lf 1269899)) (node (lf 95119165653132) (lf 963864884700430380) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 981902372954128470) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 8191327230915257237530) (lf 7986798679) (lf 7986798679))) (node (node (lf 945853788618653843) (lf 774704904257503260) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12148056213) (lf 1035926877187604532) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415303) (lf 8781316788803793485836) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490077) (lf 7305676356389798494246) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 954857684640038952) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575585) (lf 954865384040333370) (lf 12953575585) (lf 12953575585)) (node (lf 69825364451415) (lf 7010456383720266088468) (lf 69825364451415) (lf 69825364451415)) (lf 3457357)) (node (node (lf 125905692565667) (lf 116556688949288) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 981894676372734024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 738678302235164694) (lf 1892581) (lf 1892581)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 94567328481320) (lf 548899) (lf 548899)) (node (lf 10847144912193109426215) (lf 128651317035048) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14564335817) (lf 954875279644983372) (lf 14564335817) (lf 14564335817)) (node (lf 129207851638955) (lf 891803990382395414) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 1053952273296474184) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1116987274044571692) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1117012562409160794) (lf 14027432137) (lf 14027432137)) (node (lf 1040449) (lf 7969885240535582031904) (lf 1040449) (lf 1040449))) (node (node (lf 5838725143) (lf 837755301054070812) (lf 5838725143) (lf 5838725143)) (node (lf 16711688373) (lf 7527172402059630149686) (lf 16711688373) (lf 16711688373)) (node (lf 6510288981) (lf 6051252709085342334988) (lf 6510288981) (lf 6510288981)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 900819985864507432) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 900825487046672448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 7453223277486374420500) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 9060483112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 819749698637578284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 936856480001851414) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 125353386082400) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8412616116499787612212) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1117019159478976608) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 7896161312436369653788) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 981884780768084022) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117012018962530504) (lf 8191102043237306908684) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522871) (lf 8781623053369664536624) (lf 3522871) (lf 3522871))) (node (node (lf 105563922071696) (lf 102263037575208) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377247941) (lf 1053947873035288640) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 7305703368091958116372) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301))) (node (node (node (lf 335877) (lf 981883684142137396) (lf 335877) (lf 335877)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1035944469373648980) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 837755296490520604) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 8634031088580233429044) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 5903624713299868942348) (lf 14295802005) (lf 14295802005)) (node (lf 3293463) (lf 7969885242734605287460) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 85770363469852) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 7896071256936496496698) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794261) (lf 855765297221779476) (lf 1794261) (lf 1794261)) (node (lf 3260743) (lf 8191327255104513048646) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 963882476215304232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511682) (lf 7896161336625625464904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577847527) (lf 7969903248337021779988) (lf 16577847527) (lf 16577847527)) (lf 3309935))) (node (node (node (lf 42334217805837) (lf 900822189384204346) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 981879283209945132) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1026938369496318038) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 7010501426313609642016) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704491029) (lf 9150359765465805717532) (lf 5704491029) (lf 5704491029)) (node (lf 11437260579116744491030) (lf 8486529193584326639668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568621101266) (lf 792710503452557324) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195173) (lf 8781415882289246978086) (lf 3195173) (lf 3195173))) (node (node (lf 10805813397) (lf 1026915279751708712) (lf 10805813397) (lf 10805813397)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 122610177982670) (lf 7969687075554907602964) (lf 122610177982670) (lf 122610177982670)) (lf 3211601)) (node (node (lf 125905692565637) (lf 1035945568885194792) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 1026930672914923592) (lf 4899528773) (lf 4899528773)) (node (lf 16711999689) (lf 882793492458504214) (lf 16711999689) (lf 16711999689)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 100064618266664) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 7379508371979579588652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 963882478899740748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 891806189405683734) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187979) (lf 963886877550231636) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8486322028001467220020) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1026940570264436826) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 8191327234213792120864) (lf 3162371) (lf 3162371))) (node (node (lf 188437) (lf 9150449837458353291292) (lf 188437) (lf 188437)) (node (lf 16644571318) (lf 900819989488533558) (lf 16644571318) (lf 16644571318)) (node (lf 66526963769417) (lf 7231844329804901122060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7969903260431649685546) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 981884780365135912) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 954868680561950784) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 8781388850795878055956) (lf 15772459235) (lf 15772459235)) (lf 3490139))) (node (node (node (lf 303109) (lf 136348502523944) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 837764095133827116) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 9150639015030982262860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1712305) (lf 936857579513495574) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 136347495694347) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 900818889976905780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 136347898544224) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 8486457122796149047324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1035927976699232310) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 8191147079233580695564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162431) (lf 8191264200311683235902) (lf 3162431) (lf 3162431))) (node (node (lf 2886000675) (lf 1053947873035026472) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8634103152771341254720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789605) (lf 7231979442191768993812) (lf 15369789605) (lf 15369789605)) (lf 3457383))) (node (node (node (lf 598057) (lf 1053941278180196404) (lf 598057) (lf 598057)) (node (lf 1351106279510409228) (lf 918828890439909420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8191075029336124031002) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 981870486713860124) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 963869282746941492) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 6493920523659648335884) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327662) (lf 900822186498523194) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1745053) (lf 936830091722407956) (lf 1745053) (lf 1745053)) (node (lf 3490121) (lf 8781623067663315697738) (lf 3490121) (lf 3490121))) (node (node (lf 55528357437477) (lf 1117004865827602472) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 954873080621727816) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 8781623037976501747732) (lf 16577781927) (lf 16577781927)) (lf 3391859))) (node (node (node (lf 95117487743109) (lf 1053944576715079738) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 1026915279752134700) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 117656200675414) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 8781388857392947822624) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 8043591149838238384156) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 8634112153373526245428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 936825693675896844) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 94566456066088) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 102263037886522) (lf 5033746499) (lf 5033746499)) (node (lf 122609909481630) (lf 6493974571253223391252) (lf 122609909481630) (lf 122609909481630)) (lf 3375445)) (node (node (lf 1026915284114751620) (lf 1117012562409111592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 109959619280968) (lf 5436416069) (lf 5436416069)) (node (lf 2040009) (lf 999887084514967574) (lf 2040009) (lf 2040009)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 136347495694376) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125765) (lf 1035937873914544200) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098538) (lf 882795691481792534) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 954873081494143048) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1035945570495938646) (lf 1712209) (lf 1712209)) (node (lf 2040025) (lf 7969786161343779700768) (lf 2040025) (lf 2040025))) (node (node (lf 810733704834072708) (lf 9150395794262824747036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16577388711) (lf 7379535399074901999670) (lf 16577388711) (lf 16577388711)) (node (lf 53332287348809) (lf 6272586616372495335436) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457321) (lf 7969876236634862157862) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 981883680853491752) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1116994970625966138) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 7969714097152671875092) (lf 53332689952801) (lf 53332689952801)) (lf 3539285))) (node (node (node (lf 1597575) (lf 109960223064104) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 810742499382820908) (lf 3288670247) (lf 3288670247)) (node (lf 129207314800843) (lf 1026932871938179148) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 936845484885409814) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 1035944471588290644) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 8043645206227906461748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 1053962168028708954) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 729109) (lf 900805693824106524) (lf 729109) (lf 729109)) (node (lf 1414164371814629402) (lf 8043735279319965663286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 119311441764553) (lf 6272631652368769122316) (lf 119311441764553) (lf 119311441764553)) (node (lf 3391797) (lf 7674728336952530599984) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 100064014286888) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 963875881829974080) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 7969741118750436147220) (lf 15504007331) (lf 15504007331)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 94567329153068) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 7527172396562072010796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8486466160781729382484) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 972891874627551254) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 8633995059783214399540) (lf 12282405043) (lf 12282405043)) (node (lf 14564368595) (lf 1117018060370149476) (lf 14564368595) (lf 14564368595)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 9150548916650155622428) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 1026920779055136822) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14698569931) (lf 8191327223218675843084) (lf 14698569931) (lf 14698569931)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 963880277192015912) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1053947874377547840) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7969876226739257507860) (lf 61029808136231) (lf 61029808136231)) (lf 3457387))) (node (node (node (lf 352267) (lf 954863185889493046) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 8486457131592242069548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 6494019610548032061466) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 12148170917) (lf 8486484157588052852788) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748167) (lf 7674512144379207122956) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375389) (lf 6494019617145101828134) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 837764092583575592) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 918836587021303866) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 6051225691885624573972) (lf 69825498701915) (lf 69825498701915)) (lf 3342667)) (node (node (lf 88255274414891845003001860) (lf 1026937269984591912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 8634040106774604464200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 855768595756695574) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 963856091493089308) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1117019159478976552) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 954875277631717452) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962059) (lf 1071946878649925654) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 109960223260744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1035922480751755308) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 1026940568519573594) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 7969876233336327274528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957683957892) (lf 819740900531290140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953510069) (lf 7379562420672666271798) (lf 12953510069) (lf 12953510069)) (node (lf 8120901719) (lf 7674539165976971395084) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1116991671687872552) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 900825485033406528) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 6493992585651732906004) (lf 6510223393) (lf 6510223393)) (lf 3490135))) (node (node (node (lf 1335443) (lf 116557561364520) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 819749696624312364) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 112158642536524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 999903577189629974) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 1035945571099918422) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 7822320306140008218676) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1117018059967332448) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 8781397866791225835556) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 918820092333621276) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454634) (lf 8486466144289054965814) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117012018962530504) (lf 8781388846397831544844) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522869) (lf 7969885249331675054128) (lf 3522869) (lf 3522869))) (node (node (lf 105563922088092) (lf 1035930175722176552) (lf 105563922088092) (lf 105563922088092)) (node (lf 112713432342661) (lf 981890280339488832) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7674611227969055965204) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 882795696851353733) (lf 918833289358835764) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1417261) (lf 8412616112101741101100) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 774704900767809564) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 954862083492184116) (lf 12550856883) (lf 12550856883)) (node (lf 14564368581) (lf 1117021358905032810) (lf 14564368581) (lf 14564368581)) (node (lf 3211543) (lf 8191237164420267802660) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539944263818) (lf 1035913683048071196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 1053942376819408950) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 747678904554274836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 8781623064364780814404) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 1117002666804314152) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512367419458) (lf 8633995070778330677320) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16040911075) (lf 7969885233938512265236) (lf 16040911075) (lf 16040911075)) (lf 3244399))) (node (node (node (lf 1400971) (lf 100064887046198) (lf 1400971) (lf 1400971)) (node (lf 96768634421388) (lf 8634040091381441675308) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731143) (lf 8412697199984778100822) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 6125057710773940551712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 1053941275965521972) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631495) (lf 738667307118805004) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 7453250308979743342630) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 963864884028997672) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 963872581281824826) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 7231817312605183361044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490125)) (node (node (lf 125906229436579) (lf 981902372551442472) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8634058121173113978952) (lf 1646665) (lf 1646665)) (node (lf 16711999717) (lf 747685501624123414) (lf 16711999717) (lf 16711999717)) (lf 3449251)))) (node (node (node (node (lf 9518817198302440800260) (lf 98965106622504) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 136347898544168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 972891882211819716) (lf 963882476886474828) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857656139978) (lf 972868784883023894) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 7822239241346715402292) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 119855223930970) (lf 14027432081) (lf 14027432081)) (node (lf 991329) (lf 7969903254934091546656) (lf 991329) (lf 991329))) (node (node (lf 5838921751) (lf 7527136358968959959068) (lf 5838921751) (lf 5838921751)) (node (lf 12886393012) (lf 7896107283534492270646) (lf 12886393012) (lf 12886393012)) (node (lf 66526426865737) (lf 6125039685380314759180) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 7453340383171314171946) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 918834384642424872) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 918839883542921280) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 7674584206371291693076) (lf 7181475939) (lf 7181475939)) (lf 3391835))) (node (node (node (lf 1089541) (lf 9328918568) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 7084387488397454164012) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1026932873683042380) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 972885277557686294) (lf 1958097) (lf 1958097))) (node (node (lf 1695919) (lf 126452897726560) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8486403092794760036404) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 126452293746784) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7010555471708161441828) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 8043735265026314502172) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354006221000) (lf 7453250294686092181516) (lf 136354006221000) (lf 136354006221000)) (node (lf 3359035) (lf 7305793463174249873470) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 900825483422728232) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1116998268757999680) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 7674638249566820237332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079))) (node (node (node (lf 598021) (lf 98965106982964) (lf 598021) (lf 598021)) (node (lf 26941055082509) (lf 900814491930394668) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 1053958868151566420) (lf 14027432077) (lf 14027432077)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 936845490254913676) (lf 864776894657396764) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 6051198665889813790732) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326231) (lf 8191246171619522560036) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 9150611967044938924060) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 864793389479493690) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794253) (lf 882786895388655636) (lf 1794253) (lf 1794253)) (node (lf 3293511) (lf 8781623065464292442182) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 112156629106728) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 954873078608461896) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911047) (lf 8191264177221939052564) (lf 16040911047) (lf 16040911047)) (lf 3342703))) (node (node (node (lf 80999653353768227677749252) (lf 954865384912748602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1035945568885276758) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 7231862355198526914592) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941829) (lf 774704906270769180) (lf 3556941829) (lf 3556941829)) (node (lf 11437512784544503578662) (lf 8634103146174271488052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270019068102) (lf 882782497342144524) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227941) (lf 7231916401692590342182) (lf 3227941) (lf 3227941))) (node (node (lf 10805813389) (lf 1035922479140667432) (lf 10805813389) (lf 10805813389)) (node (lf 4765294659) (lf 981886981804605498) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 6051252713483388846100) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244369)) (node (node (lf 125906229436549) (lf 1117010363385823272) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 1035937872303882312) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 891800691847462934) (lf 2040037) (lf 2040037)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 100059182333963) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 7822230229749414133804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 981896875395989580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 909820588183601174) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 963886877818667092) (lf 1187975) (lf 1187975)) (node (lf 26941189365801) (lf 819754096684089396) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 8634112174264247173210) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 8781623044573571514400) (lf 3187075) (lf 3187075))) (node (node (lf 5972877333) (lf 864776898818342940) (lf 5972877333) (lf 5972877333)) (node (lf 16644571316) (lf 918834385984782390) (lf 16644571316) (lf 16644571316)) (node (lf 6510288969) (lf 7305631306099873546252) (lf 6510288969) (lf 6510288969)) (node (lf 3211569) (lf 8191327239711350259754) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 100062001020968) (lf 1318945) (lf 1318945)) (node (lf 55530236715013) (lf 9150539929242110165056) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789635) (lf 6494001592850987663380) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 565253) (lf 810742500255236140) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 9150422824656682041388) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 1053954471447314508) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15973613744) (lf 972886377069330454) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 136348770959456) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 9150621013826612281444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 8191147092427720228900) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 8634031075386093895708) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 1053942375477149750) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275530) (lf 7969849200743446724620) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 7969930293024530235454) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 1116998268757737512) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 9150611986836148224064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 7969849205141493235732) (lf 15369543845) (lf 15369543845)) (lf 3539303))) (node (node (node (lf 1188989886728896516) (lf 837769595577647158) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 97318390292645) (lf 7896161321232462676012) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 6272631660065350516762) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 85768349745180) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 8486466143189543338036) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 8191291207615796346916) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 1053928083168247836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299327646) (lf 8486403096093294919738) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1679517) (lf 972858889278242836) (lf 1679517) (lf 1679517)) (node (lf 3162443) (lf 8191327260602071187536) (lf 3162443) (lf 3162443))) (node (node (lf 55528894308389) (lf 112158642372648) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 8043744296414825070664) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 720660604922314774) (lf 15503777959) (lf 15503777959)) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 102263910547514) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1035922479141093420) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8486529212276024311894) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 6272640670563140157472) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525670547) (lf 810733701276532764) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292339) (lf 1035926878798266420) (lf 12819292339) (lf 12819292339)) (node (lf 53332287348821) (lf 972854491231731724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 7231979452087373643814) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 819754091852234792) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 9150611983537613340730) (lf 6644359235) (lf 6644359235)) (node (lf 1004422578034032798) (lf 7010483405318030360596) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391829)) (node (node (lf 1026919682161262724) (lf 119855223881768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286981) (lf 8634103157169387765832) (lf 5973286981) (lf 5973286981)) (node (lf 136354878750920) (lf 747687700647411734) (lf 136354878750920) (lf 136354878750920)) (lf 9060024331))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 8456503336) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 9150639012831959007304) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545428901930) (lf 891802890870751254) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 9150639020528540401750) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735135) (lf 7969849211738563002400) (lf 8523735135) (lf 8523735135))) (node (node (lf 954848892909928580) (lf 810733703289798684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 7896044233139708969014) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288983) (lf 7010456379322219577356) (lf 6510288983) (lf 6510288983)) (node (lf 3522857) (lf 8191237165519779430438) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 98962489376808) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 7527172407557188288576) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 8191075026037589147668) (lf 6510338081) (lf 6510338081)) (lf 3359063))) (node (node (node (lf 1204363) (lf 112159514787880) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 6863008545114027376684) (lf 3288670245) (lf 3288670245)) (node (lf 129207314768067) (lf 1035940071327137868) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584176538181550126) (lf 972874282441244694) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 116557561708628) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 864790090944610356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 1117012562812010586) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 729121) (lf 8486403079600620503068) (lf 729121) (lf 729121)) (node (lf 1414162721943142426) (lf 954863183003811894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043093) (lf 7674584201973245181964) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424565) (lf 7969876242132420296752) (lf 3424565) (lf 3424565))) (node (node (lf 106113677893777) (lf 900822184887795752) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 981890278326222912) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 8191102047635353419796) (lf 15772442819) (lf 15772442819)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 819754097556504628) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 7822320301741961707564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432139) (lf 9150548947436481200212) (lf 14027432139) (lf 14027432139)) (node (lf 811059) (lf 999917870841004054) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 136348502573176) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 9150503893848021368884) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 9150639029324633423974) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 7453367401470543560740) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 963856090620674076) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608856825886) (lf 9150620988537844842550) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14698504347) (lf 693635708220522516) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 109957605818408) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 1116998269160849472) (lf 43435608825923) (lf 43435608825923)) (node (lf 13208400242012121219142) (lf 8191237155624174780436) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506539))) (node (node (node (lf 614411) (lf 963870384875814966) (lf 614411) (lf 614411)) (node (lf 96768634470564) (lf 9150539918246993887276) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 1053958869493825620) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 7010528444612839030810) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 6715389547731715719196) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 981883683269722164) (lf 12148170901) (lf 12148170901)) (node (lf 122610110881991) (lf 7969660049559096819724) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440925) (lf 7010528451209908797478) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 900814488306286632) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 954865382027067450) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701911) (lf 6125012668180596998164) (lf 69825498701911) (lf 69825498701911)) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 1035944469373550632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 9150548940839411433544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 891797393312530454) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 286739) (lf 286739)) (node (lf 10846928735012546469922) (lf 126452293746728) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027399365) (lf 8486457149184428113996) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 765703198936973334) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 109960491696200) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 9150638997438796218412) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 1035947767908532314) (lf 14027448525) (lf 14027448525)) (node (lf 1040505) (lf 8191237162221244547104) (lf 1040505) (lf 1040505))) (node (node (lf 954862087519248516) (lf 819740902544556060) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711606453) (lf 7896071254737473241142) (lf 16711606453) (lf 16711606453)) (node (lf 53332287332425) (lf 7969687071156861091852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326251) (lf 8191327237512327004198) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 98964502642728) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8486403099391829803072) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 7010501419716539875348) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3539287))) (node (node (node (lf 1597587) (lf 117656804573224) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 8486529206778466173004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 891820483057057814) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 117656804900950) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 7896107282434980642868) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 125352782102624) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 6494019616045590200356) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 9150503880653881835548) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466155454618) (lf 9150548930943806783542) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311374647496) (lf 6272640659568023879692) (lf 119311374647496) (lf 119311374647496)) (node (lf 3359031) (lf 7969930285327948841008) (lf 3359031) (lf 3359031))) (node (node (lf 864779649745649808) (lf 1053944574500093992) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 1026926274868412480) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542276) (lf 7969759133148945661972) (lf 195719848542276) (lf 195719848542276)) (lf 3457381))) (node (node (node (lf 1368199) (lf 954862086377865268) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 8486403088396713525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 981901275455766612) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 810733698323644444) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8412670159695316156468) (lf 12282388643) (lf 12282388643)) (node (lf 14564368533) (lf 666609712141336588) (lf 14564368533) (lf 14564368533)) (node (lf 3227927) (lf 8781532974780047196196) (lf 3227927) (lf 3227927))) (node (node (lf 8043618171440365453450) (lf 1053928081825988636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 1116992771602710582) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 765693303332192276) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211591) (lf 8781560015069509140550) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 109959619084328) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347394) (lf 9150503904843137646664) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504007367) (lf 8191246162823429537812) (lf 15504007367) (lf 15504007367)) (lf 3260783))) (node (node (node (lf 1663115) (lf 1035927978913873974) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 6272631663363885400096) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941843) (lf 8486276978811053899804) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 1116991671688233012) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 747674506507763724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359011) (lf 7674611237864660615206) (lf 3359011) (lf 3359011))) (node (node (lf 10537361549) (lf 981879282806915112) (lf 10537361549) (lf 10537361549)) (node (lf 12953460897) (lf 9150548933142830039098) (lf 12953460897) (lf 12953460897)) (node (lf 122610245099727) (lf 7305604288900155785236) (lf 122610245099727) (lf 122610245099727)) (lf 3539277)) (node (node (lf 99517413499013) (lf 117654187327528) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 9150566955237920948296) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 792721498568917014) (lf 2040039) (lf 2040039)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 98959536488459) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 6715425585324827770924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 999890383049900054) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647215) (lf 109960223506504) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 819754094670823476) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 8634103167064992415834) (lf 14027399313) (lf 14027399313)) (node (lf 991297) (lf 8191264183819008819232) (lf 991297) (lf 991297))) (node (node (lf 10256777044239291965458) (lf 864776896805077020) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 136352328237236) (lf 900819987475267638) (lf 136352328237236) (lf 136352328237236)) (node (lf 5973385289) (lf 6272613637970259607564) (lf 5973385289) (lf 5973385289)) (node (lf 3506477) (lf 8781505956480817807402) (lf 3506477) (lf 3506477))) (node (node (lf 12819095707) (lf 954863182198259752) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 9150503900445091135552) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 7969732111551181389844) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 106501) (lf 126453166161960) (lf 106501) (lf 106501)) (node (lf 129204361732267) (lf 7379535393577343860780) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958065) (lf 999906875724562454) (lf 1958065) (lf 1958065))) (node (node (lf 7600842271574581133446) (lf 128652189450336) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 8633977045384704884788) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1117021358502264928) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 954848889352650780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 981884782781349942) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 7969759128750899150860) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391803) (lf 7969876249829001691198) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 981890277923356712) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 105561572769856) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 7969786154746709934100) (lf 195719848296484) (lf 195719848296484)) (lf 3408231))) (node (node (node (lf 335889) (lf 1026919680415924276) (lf 335889) (lf 335889)) (node (lf 1351106279510458404) (lf 918828888426643500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 1117009263874277460) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 7674566195271317061658) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 954848888546983964) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 954862085505450036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 6124985642184786214924) (lf 1761367) (lf 1761367)) (node (lf 3408153) (lf 7969903257133114802212) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236557) (lf 1026906485403975708) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 7527172404258653405242) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794205) (lf 891794094777614356) (lf 1794205) (lf 1794205)) (node (lf 3342663) (lf 8781650087062056714310) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 1026932871938015272) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 8486457146985404858440) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 7969930269934786052116) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 81000833945388945089052676) (lf 963872584167505978) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1053959967663194198) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 7969732118148251156512) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704687637) (lf 6715425576528734748700) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503578646) (lf 9150611980239078457396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621101254) (lf 891789696731103244) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3162407) (lf 7305703377987562766374) (lf 3162407) (lf 3162407))) (node (node (lf 10537312397) (lf 1053936877918584872) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 1026922976333529146) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982622) (lf 6125039689778361270292) (lf 122610177982622) (lf 122610177982622)) (lf 3293521)) (node (node (lf 810742502000967812) (lf 119853210615848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416071) (lf 1053952271081799752) (lf 5436416071) (lf 5436416071)) (node (lf 1876169) (lf 936836688792256534) (lf 1876169) (lf 1876169)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 100064886702120) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 810742497369554988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8634058123372137234508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 936842186350477334) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 981901276328181844) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8486340042399976734772) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 9150621008329054142554) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6272640672762163413028) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 7527172387765978988572) (lf 270359) (lf 270359)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 7674566187574735667212) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 7969849220534656024624) (lf 3244337) (lf 3244337))) (node (node (lf 4362346525) (lf 1026920777309929512) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 954868682575216704) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7231871355800711905300) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 954857688331354156) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 837764097147093036) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104460) (lf 1117004866230616140) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 999907975236206614) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 9060728928) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 918833286473154612) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 1035953267077333092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162383) (lf 7969849213937586257956) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 9150539909450900865052) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 1116992771199860790) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275482) (lf 7969876222341210996748) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 8191327250706466537534) (lf 3277119) (lf 3277119))) (node (node (lf 87650737709102135901454371) (lf 105561572507688) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670170696942895236) (lf 1026926276613275712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 7305793440084505690132) (lf 125909249589412) (lf 125909249589412)) (lf 3359083))) (node (node (node (lf 1138699) (lf 900819990092513334) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 8043735273822407524396) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1026937271729553492) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 6493992588950267789338) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1026906483658653724) (lf 5570224147) (lf 5570224147)) (node (lf 1387137825643986964) (lf 963869284760207412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 1116978477951549468) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144299262110) (lf 9150485882748046737466) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 119860996178076) (lf 999880487445118996) (lf 119860996178076) (lf 119860996178076)) (node (lf 3195211) (lf 8781650092559614853200) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 963886874261880872) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 963880277863219272) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 738675003700232214) (lf 131407143526599) (lf 131407143526599)) (lf 3473779))) (node (node (node (lf 112711552868493) (lf 105559559241739) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1053936877919010860) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 9150611998930776129622) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388647) (lf 9150639001836842729524) (lf 12282388647) (lf 12282388647)) (node (lf 48934106603593) (lf 999876089398607884) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309863) (lf 7969849215037097885734) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 918833285130780712) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 9150620990736868098106) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018385) (lf 7231844334202947633172) (lf 53332690018385) (lf 53332690018385)) (lf 3424597)) (node (node (lf 8412526040113556504708) (lf 125351037239336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 9150611991234194735176) (lf 5973352521) (lf 5973352521)) (node (lf 1925227) (lf 765702099425329174) (lf 1925227) (lf 1925227)) (lf 85764591550475))))) (node (node (node (node (node (lf 155659) (lf 900805696709787676) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 1053952272424058952) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630361895557480490) (lf 972867685371379734) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 963880280748900424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1026915281496997932) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1053959969005453398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735103) (lf 7305793446681575456800) (lf 8523735103) (lf 8523735103))) (node (node (lf 954862087519248530) (lf 7379517370382741323804) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322663) (lf 837769592691966006) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 7231817308207136849932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1026919677798285352) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 7896107289032050409536) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 6125057704176870785044) (lf 6510288977) (lf 6510288977)) (lf 3408215))) (node (node (node (lf 1335435) (lf 116557292929064) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 7084369473998944649260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 1053954470105055308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361574202983892762670) (lf 891817184522125334) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 117656804655190) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 864790092957876276) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698586323) (lf 1035953265466703968) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 7969741127546529169444) (lf 3449251) (lf 3449251))) (node (node (lf 1261056276323024916) (lf 9150485866255372320796) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015911276715) (lf 9150539923744552026166) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043081) (lf 7969732107153134878732) (lf 136903762043081) (lf 136903762043081)) (node (lf 3473717) (lf 8191237171017337569328) (lf 3473717) (lf 3473717))) (node (node (lf 864779649745649808) (lf 954865381221548072) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 8412697187890150195264) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 6494019607249497178132) (lf 15772442787) (lf 15772442787)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 837768496066019380) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 7896107278036934131756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 963886876946251860) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 1071975465952673814) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 136347898544139) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 918833288486420532) (lf 12148170915) (lf 12148170915)) (node (lf 14295916741) (lf 1053968765098475622) (lf 14295916741) (lf 14295916741)) (node (lf 3326223) (lf 7674728330355460833316) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 981870489130188828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608588390430) (lf 1035927978309894198) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 720657306387398676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178821) (lf 7969930296323065118788) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 918844281589432392) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 8781532965983954173972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539307))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 954857687458938924) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 1117009264277127252) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 8191210137324945391642) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 1026919677798645812) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 8191020978444014092300) (lf 135804653084887) (lf 135804653084887)) (node (lf 3473693) (lf 7231889380094826070054) (lf 3473693) (lf 3473693))) (node (node (lf 10805813403) (lf 918828887084204072) (lf 10805813403) (lf 10805813403)) (node (lf 12953575601) (lf 9150539925943575281722) (lf 12953575601) (lf 12953575601)) (node (lf 53332690001951) (lf 6272586620770541846548) (lf 53332690001951) (lf 53332690001951)) (lf 3440973)) (node (node (lf 99517413499043) (lf 1117009263874179112) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 963880279876485192) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 999883785980035094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 85771235885084) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 1117021358502264872) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14564270277) (lf 9150539935839179931724) (lf 14564270277) (lf 14564270277)) (node (lf 131407411765419) (lf 792724797103849494) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 1035937874518523976) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1053936879261270060) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 1053962166686449754) (lf 14027448521) (lf 14027448521)) (node (lf 1040481) (lf 7674737335355692335136) (lf 1040481) (lf 1040481))) (node (node (lf 3691241495) (lf 9150422815860589019164) (lf 3691241495) (lf 3691241495)) (node (lf 16711688375) (lf 864791190456238134) (lf 16711688375) (lf 16711688375)) (node (lf 66526963769429) (lf 8191048000041778364428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 7453277332776530870314) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 837769590141796392) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8633977051981774651456) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7231862348601457147924) (lf 1859683) (lf 1859683)) (lf 3178841))) (node (node (node (lf 1597603) (lf 119856096297000) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8634103159368411021388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 909834881834975254) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 119856096346202) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 900818887963639860) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 1053968763756265568) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 32437539397651) (lf 918820094346887196) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 963870384271835190) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354006221012) (lf 7969741114352389636108) (lf 136354006221012) (lf 136354006221012)) (node (lf 3408183) (lf 8191327243009885143088) (lf 3408183) (lf 3408183))) (node (node (lf 105563922088080) (lf 1116994970222805032) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111478853765) (lf 1035933474257371200) (lf 117111478853765) (lf 117111478853765)) (node (lf 195719848542244) (lf 7231916391796985692180) (lf 195719848542244) (lf 195719848542244)) (lf 3506533))) (node (node (node (lf 1630343) (lf 963869285364187188) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 8633977040986658373676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432133) (lf 1026937269984690260) (lf 14027432133) (lf 14027432133)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 819740897712603164) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 8486457135990288580660) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1116978477548699676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 7379562422871689527354) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 792714901499068436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227975) (lf 7969930297422576746566) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 954875276826345512) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854519879) (lf 918844283602698312) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15504007335) (lf 7674755343157132083220) (lf 15504007335) (lf 15504007335)) (lf 3285391))) (node (node (node (lf 1155085) (lf 100064887291958) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 963864886713696300) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 981902374967394390) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 6493992592248802672672) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557007381) (lf 8633850931400998748188) (lf 3557007381) (lf 3557007381)) (node (lf 34638307581975) (lf 98964503003188) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176198) (lf 765688905285681164) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178789) (lf 7969759143044550311974) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 94564442800168) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 963872583295090746) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 7674539170375017906196) (lf 122610245099679) (lf 122610245099679)) (lf 3178833)) (node (node (lf 125906229502117) (lf 1026938369496236072) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 981894678385999944) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892553) (lf 855771894291628054) (lf 1892553) (lf 1892553)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 98965375057960) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 6862999537914772619308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 9150548943038434689100) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 792726996127137814) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9961593105864873607178) (lf 112159514951756) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8781505959783715651750) (lf 8412535051706494795828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 9150612001129799385178) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 794689) (lf 7969930276531855818784) (lf 794689) (lf 794689))) (node (node (lf 2214780949) (lf 8412580074508629049372) (lf 2214780949) (lf 2214780949)) (node (lf 16644489396) (lf 9150485880549023481910) (lf 16644489396) (lf 16644489396)) (node (lf 8120901717) (lf 7010483400919983849484) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 7969876238833885413418) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 963870381587218472) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 918839885556187200) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 8191093040436098662420) (lf 15504023779) (lf 15504023779)) (lf 3473755))) (node (node (node (lf 172037) (lf 128652189450280) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 7822257251347178405932) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1035940072937799756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 909835981346619414) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187857) (lf 136348502524000) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 9150485879449511854132) (lf 12953460881) (lf 12953460881)) (node (lf 8043744303020015894674) (lf 128651317035104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195149) (lf 7453277329477995986980) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 8412670146501176623132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1026920777310273590) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7969885257028256448574) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 105559559241768) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 8486529200181396406336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789637) (lf 8191147083631627206676) (lf 15369789637) (lf 15369789637)) (lf 3424615))) (node (node (node (lf 598033) (lf 1035926879670681652) (lf 598033) (lf 598033)) (node (lf 1351104630041640972) (lf 9150503889449974857772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 116556689047636) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 7969714100451206758426) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 963856087935942684) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8043744285419708792884) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 6272559594774731063308) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522841) (lf 8781559996377811468324) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 1035913684658733084) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 7896107285733515526202) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1745101) (lf 909808493555531796) (lf 1745101) (lf 1745101)) (node (lf 3457353) (lf 8191327257303536304202) (lf 3457353) (lf 3457353))) (node (node (lf 24741763391493) (lf 1035940071326973992) (lf 24741763391493) (lf 24741763391493)) (node (lf 127007486189767) (lf 9150539933640156676168) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 8191327227616722354196) (lf 16577781959) (lf 16577781959)) (lf 3359091))) (node (node (node (lf 81000834017446539126980612) (lf 102263910301754) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 981879285223211052) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1117010363385905238) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 8191093047033168429088) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 7379508363183486566428) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 1026919679543509044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951430) (lf 909804095509020684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211559) (lf 7453277330577507614758) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 1116987273641295912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570601027) (lf 1116994970223116346) (lf 5570601027) (lf 5570601027)) (node (lf 122610177917086) (lf 6272613642368306118676) (lf 122610177917086) (lf 122610177917086)) (lf 3342673)) (node (node (lf 1026919682631049378) (lf 1026940568519524392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973286983) (lf 1117002666804510792) (lf 5973286983) (lf 5973286983)) (node (lf 16711983305) (lf 972865486348091414) (lf 16711983305) (lf 16711983305)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 102263909990440) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 8486313016404165951532) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 972870983906312214) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 116557293027412) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 9150422829054728552500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 1035947769519194202) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7010510435711887654948) (lf 3227907) (lf 3227907))) (node (node (lf 729111) (lf 7822320292945868685340) (lf 729111) (lf 729111)) (node (lf 34638576050203) (lf 918834387998048310) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 7969714092754625363980) (lf 8120901705) (lf 8120901705)) (node (lf 3309873) (lf 7305793455477668479024) (lf 3309873) (lf 3309873))) (node (node (lf 6509830173) (lf 1035927976698888232) (lf 6509830173) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 963875879816708160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 7305658332095684329492) (lf 15772475619) (lf 15772475619)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 864785692898099244) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 8043744303011894837332) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 936859778536783894) (lf 974931) (lf 974931))) (node (node (lf 401425) (lf 8456503307) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 8412634130898297126964) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 9150639028225121796196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 8191210142822503530532) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 954848891365916700) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148511) (lf 100064014630966) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558295504352788506) (lf 7969885229540465754124) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 8781623061066245931070) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 918844280247222312) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8634112159970596012096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7453367392674450538516) (lf 1892455) (lf 1892455)) (lf 3391851))) (node (node (node (lf 106507) (lf 900819990360948790) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 954857685445673004) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7969732114849716273178) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1116978477548240924) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 981883681256456244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 7305577262904345001996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 8781623046772594769956) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 810742494416699432) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 900822188511789114) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1071938082556788756) (lf 1826911) (lf 1826911)) (node (lf 3244363) (lf 8781650096957661364312) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275589) (lf 981901273039798312) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 8412679177889687191624) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 747682203089190934) (lf 127008828350631) (lf 127008828350631)) (lf 3506547))) (node (node (node (lf 95118293049477) (lf 105561572507659) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1116987273641721900) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1026938371241181270) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 7969741125347505913888) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292327) (lf 1053941277307781172) (lf 12819292327) (lf 12819292327)) (node (lf 66526426882133) (lf 6051225687487578062860) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 954862082686615592) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 9150639005135377612858) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 7305631310497920057364) (lf 6510338137) (lf 6510338137)) (lf 3473749)) (node (node (lf 1026919682631049348) (lf 126450683084840) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039095364) (lf 1026930674659786824) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076604459) (lf 792723697592205334) (lf 61030076604459) (lf 61030076604459)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p30567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a640095089863e061413c8342a0530134814474780d61d1a7d1c06b1f453e6e0228f9a884f01b4213408b80ce022a043c067010d08560268214885301b4214442d80da10b210ec04d043908660268218842f013410b421b809a086a124c06b049109060358240848701ac121424580d60912123c06b048d0f8e02783e2810b019c042408380ce020a044c06701113da60348f68829301a40a4414780d2051a0a6c06902990f9602783e487cf013c1f343e1809e0f827c0c3871f013d960268f64a10f169401847138faa1c4a36ec063030a0c7c36e8134a10b048c720508384e60a921f4c04f07d11b7636e82308e131a0c29946dd8e121b7239fc79d0e7d1be637c87e30e751d8e3a18762a10301a40cb9076a0ff06fc83ec29320e70134839507b99261a445d246c387b213ca05ec28f0c61025e361809680eb10d405e8074a0f3034423880b4a0ef034483ac473016941ce2ea8216a0e30d8c0d7506f80c63fea7f5c74b0d591af604b8feb0d791a8e03286a320a141b636c874ca0d713542bd50698fb21ed2822c3792089419e1b681ae8d4b1a9404b4fe184ee3f82832c0d120c1418e3a6875d8fea1d72830c06b050602d2215c06d0855417e04b86bd0fe61ab402d8003207d417615a80b4885f01b4217505b809a0a1405a505987f2121a82bc18500c2036c82ac2ef1ff5414e241863aa09b41342174f9184463e42828c45b06f2413e1fa83cc9f233e447f046c18d82025a826c0230169412e065826a8d831b04824c6af00b51b1e3638096a08f1a2c1a444cf899e14d2822c5ff0839410e35e8096a083092c151503f9fc6083a7c8cf91054d1f663fb87d90c9140f6159836e9fa70d9415347cf815e02a47e946a58d4a08421a3c68b068d1cf63e7873ca077092c15c46fb8026025c37d869c8e171e743854fed80d63fb27bbc17f0b063dda3a4c7e30e9140e60fd90378382099a3aac7430ea940d6020825f206707040fa46bf8d7e025a7bbc45f012e122c7bb86bca0630bfc1b7502f837e3fca116c31f045940b63498bf8a057127c2b0853ca04f15846564ad1809a409a39ac7f70e691c263e78708927717a40fd46fd80ce032413086fc920324ec56880f1120124ee07780f5127540a614282148e071f543815017a02e332a813c2851fa540963478aea8f271fdc3c950238d2e32da3f4c7eb0fd11b1636280968ef71fdc3bd50218d1e280280fc2bf05b5407615f8322a0370afc16c5019832a0d8280bc693196d405634a8cca9fb7031c7ed501388ea02d2808c4810aed403e17481f4a01b06e42e18212a0171f8c37c46af8fc61aba804c363054d3fee04b8ffb02291cce3fc87329ff3033c0d74ff581620d825e0cbc10d1a2f0a35bc7f50d6d3f9e7ee82a28e0f19247f387a68dfb010404146f58fea1c1a352cff90df101d60bd8155012e01d435e87f30d691a8e3aa80970d4a1b1a34dc6f50dfa1a6c35186ad0ea63fd2803c6c1012d3fd67fa805a8e9f1f8c3a750058372083a801c37909b60f42800c073053e1adc3fa871a9fff01b47fec46f01691b363f186cc9ff71b347fcc7e30d813fde04b86c5054a1c7e351871e9feb00141e64fdb80ce05bc7ed46c98fe61b227f9c291009a0bfc10a4ff18f9e1b727f4cfe90de93fbe3f986f48db31fd436c4fed838209227f5c69b0ede12223a5c7f30e951bee3fa86be829701a40a546cf8d9e1f3c37d4fe98fe61ab27f3c7f90fad07fe03581fe9fcb1a8c37e47bf8fee1efa7f1c6fd012e1a8c36241ff851a09120fbc1f7003607fa7f0c1b904193f7e14f8fdd812e1c643f986bc9fb700fc0414fd992ee1a344bc4fd7813a027c1b04fd5809a0a447e9c1bf04291cc63468a5286b7007401781f4829f01a40a7435986b602bc1ac46a98d521cc27e4cfc90e653f460e481cb0cad3f3e08982071c253f36098815a8e471fdc39144dd8cd20f1c26e4fcb9f0600c2396c7f90e593f263fc87209f8f127425e4fc582260bd27e1c20705e51f6e3ed86489f83124c31d47918dca1df63f5877c8dc71e443fc86e28d571aac3c8853a9f7f01140fc47378f321e9439b4fbd8ef23eee3fc87908d4f1e2429d86a70f293ee63bc87858ff21e127dbc0ef05b53ed6196832f05a2090a7d9c6e50e4b1fac3924fb186de3ebe15b82af01693eb624f853c9f5718d41b74fa9805600b42d44fa78cda14147d2c11309bd3e8e14682408e8f0a2c121439f893a128c1cf80130e8e1fcc34c4fa1803200b41dc4f9f9a7a094c79241c3838607041984f9d865a0cc403581c1051a090a7cdc2e701c2040a27ac38709e93e660368477070e10ba7cbc5cd0cad3e56081802b03f53e4e1518f918dea1fcc38c4f8f813a02842bb47398fe61ce27c6c0a1016206a23a8c7511f171f3c3674f89809e11dc7c3c3e30b9a175c32b4f85814e02b40184f838386071432b4f81809e11dc1f04f7f8d0614d27bec48101693dee325865109e13de623981b09b9b375c6ae84d91b9906c60c98572835706c404e81aa9eef1fcc3b744f580da11dc21344ef89ea19342774f75832606a27b7c06d07023dba2bac471009e10041bf83e28ae315d405885709ee7064c7b8c4730aed3dbe221846f084d3db63f387a98fee1ea27b5c4170a7d3da607381489ecf12a425580309ecb071c145821c9ec7158424f853a9ec3140c24283c707fd) (ReplayFast.packedGroup 6 0x67c3418d82a34b19b4089850101e2137c7dc84bc9e27009400b81049c3708ac20b8f131c360bbc77551a38b2608ac20b8606a343127428880f5233f12f48cec2db23371cac3c1500380ce009400b8069200605da72ec06700d601a467f8e5b049e39728ccc2e9062d465e033806b04d146561108e60a327127c7b548bb91761a3c46451918b96195a726c1d92261359e033806b00d2340c72681591acd463e2c985aea31b019c03582b304cd345e34988b49a0b019c0348d05231a35ec0ab8d169a0b34147274d698ac614f2685c15902a6342a682cd6902b234128c6c15302aa336a8c5c1571a3d462614581c7042d461e142917ea30b010c04349c193c6273c1cb89c086431ccc19041cd839a073c32b51838cae073c198518180c609bc362517f837e085a8bec46306f20f44831d06308391a660da8698a19b0dfc866517b819a0db415c517988ce0de42e183d0a2ef170c1e751758852154c217517380ca11943d2517184fa0634803516f844206d40f0516d832a0ca40a3516b819a064405a5169819a064c05a516788fe0f9a8b2c2830c26090a8b1c28304b645860e08240a2bf164c2d9515d886a10cc66e4d5f9aae357c08c81231c8e17fc70f4d5fa2ba047c6a685ff1abd45766d685ff1bb1456e672811f1999456608c81231c49455e02784ee85f3033c0638ce285e30bc432082f8a2ab0da41768359058a0c4a8a9c3fd07f238ca8a8c0450211453e2f1821ca29b17fc311514b80d60a3405a51498c2a3e628a3c0d701b6333a8a2c0490061450e33b8656a2830ac403e8266a27f09bc0db824d045d44f623e83e6a25311dc8944d5d9ab635742728d54a2770654194828d06ad44e61948fa2a26f0324043513582e6099a899c34b05960caa898c5910b5d44be24d84fb097944b63d987a6821b1ea42d74107821a0064083512b851a0d7a894c38707c50f063d587c0876f0edc00e83c0a24f032c04351258086112c1c083b8a2471cac16c51218ca616f288fc769087d44761628330a2371dec3d485ad0c8612ea88cc1ef05d5445e16282eaa22b19e427b5113894a134a1d8c3b10b79444611d8330a21f1664309510d893a1e543be84bca2170a341ae51098b3a166c018505d855a4172883c23b0c29441611d832aa2071da43cb5101856618ea87fc2bf064943f60e08242a1f71fa43e050f98b26181a87bc49d0a7d1b9e21e87690dcd43d63a9874f1fca401c004820ea1e7019423387a4a1e3019c06380b4a1df00640fa50ed86fe100c1f05069a0d2171a875c04301090d2618f8348a1d30ba402281fa9c5743a40c18e2aa1d343a46f1818b1ccd43a60c48185031a379a715c187030a38aa7f5c3cd1fd6016a83ac193019e41d23a8c4db0fba1d4408a50e78b3e184a1b2c27306ca4396362873f0685438e8718f2b07f63c7a871c3f107ee3c92870c5491ed1437e2dd8551077d421e2d39086a1bb00b407080e307d217742f08656a1b714dc2bd50858b52195a6abcd57023242126abcd57023e37421c4c38b0712195a7f4cfe9041d436622981730109435e23883e2a1ab1f243ca853aa1a7127429d50d19fd20832867c6350c2d433620283e2a19700ac08150c9a1860d7284bc2770372018c80386c520161c2c84b50c78166125a862c31f030a04d2855c03f2155430e1af82cb066143061a780b4a0ef0a1c0cc90769efb06647be50bf86e60f2a85ec62b016942ee80286ff21731d0c31050b7870a0ef27bec2951ef942d62cc8618a1670afc19050b18d060c62857c47107c142b62388496a157032c0ba8453010942a62f981f6a14f1e5c7b1431585da0c52852c02f0775427e3d286c70d5a1d5484f50a38d0642862ab8534a13f016c84ec0050795426e26d8114a1330dfc1f45097841a08c41769095863a0d5a849c09d06c1424623f837f07c5423e0c8908d86d206ba845c373079941e61bf8405077941662dd83bc8f171e2c3eb5057880a1fda827c6a90c9141160658451010d410e06781a8870b0e141c18656a01f1cb439050038ab20422250c0bb007a094c2505001819e125a7e9c49d072a12ea7cac40b07cd3e460848f898ab2040a7c3c0870ab6020a3fcc1510355128602f9000873f12841cf47f7809e3e1a351c4630d451fd61388f908fe70e1c7c446dd84f21b72116c06304591fae06090588fc709cc7e947e180ca41123efc27d20ad1f7623290028fb701147ca47d5809e41e23e9c45d209d1f46022900e826b018409a407780be01da117c063045d04de03081368273018409c407380be01ca20cc0650831106e032841a8463018c118441d80ca10723e4c7eb0fb51ede3f587b68f131fac3c447ab8fd61eaa3b2c7f70ec91c3e3fb870e8d3f1f8c34f46f38fc61bca3d2c7f320851a663f986988eb71fcc3e447458fe61d6a395c7450e551c5e3a287168e0b1d1438246eb8e8a1baa36bc7450dad1e663d287988f171e943c547818f4a1e023b5c7a50ed51d663d287588dd31e9437447c38faa1f0a3dcc7d50f711da63ea87688eaf1f543ab47ad8faa1eb2350c7f90d4106f63fc81bc8f7b1fe43de47b38ff21eca3a1c7430fa51e7e3a1879e8eef1d0c3bb479d8f3a1f4234ec7f50d391bc63fa86f08c931f8432447d78fbe1922376c7dd0c911a863eb8648837b1bb40de40138d42004a34fc69f00251a7634e80128d33)) (q (ReplayFast.packedGroup 6 0x13408f8e1511560c3c2f688ad8a0a21a44598207106122ae341804f09de22b2432c8ab10ca081c4164eaf84261b3c08a4ead815a026c2a98496904320c40d088209d3f076c76548ad915a1a3c4534d59823a04846ac4e9d8ab606a273dc25b057139b607a901f0e521e048d4488f905a044c40c485d90ba081c447478b8cd21e2c26e4e6590621a5c4104e638be607ea730c49b1cc23ee47d34e6181ea44ba72ec545084d396e138903e8d371a6c1074de18ca219540e84d7b849235de165832c9acf06d46b0c27f041d121e2438d4da0921dca6a4c01d004600a40178f6709a535167c283e29a6711fc1f14d2d8bb645fa691c0b1014206ba68bc0a1013e18c268ac44b1a0b0e0421345498a92053a681cfd104291d8620c86210f3a1d8249bc539027122ee0c68281208d22d60c180db022922be0c586c4914b0da419548a1895e22761c78656913709dc109489783120452386c22f21721c320ebc1d70c41182e23d860b071e10a2441c7c30f2d21ee39587f10cfd21de43b80ef01ea24da43bc8fd01e22b3243ac04d042e009c05a484980e22122439c4a510df19e432b486b873213043bf87830f5a1cac2d9864505b9219e1cc88638b2616b242dc63f0c82467a42cc3970b59215e2c885ad087621563b587ae90a30b2407e82ea909b158c29d484b8b261e9c3de860081030204133484982c21e4425f48478086022a422c593108716bc420d1230f6120fe033806b03de09a241ecfe900b520ee07891a8905f07642da482b840e41a221ac43519f210cc6794435886a10dc718482586f21bea40fc0270429207624283951e91203e1ce87d78fae20163c084ba85eb1e043eb405d85ea22ec02e918d0d1a210a401c5af10031eb439347ff857a3eda3f7c2bd05b5017617a88bb00ba1fba361c6750d851fbe346887a83af1e7436240759ae60554669405d85ea22ec033806b00d21fbc40e805d0ffe01d44028f130aa2155c4178825026201c468140758ffe0db41b488030262207c417405d804e092c051809900ba1f440d488050d26203a02ec05d014a009c10a824b00d63a7403a82231d5901d6034806b1cb60294013821506ce45ec400405d814a009c10a824b00da019c02e806b03ae20ac1108eeb1a5a0894771863506ce45ec31c8ef11dca39ec7768467050201d2415c06b00d2465240fc0a30132154478981a91009207617a88bb00da01ac115881d219e345a40ec2f511761fbc05280a31a0a205e1b0836e90070294013821500d601a46f08e611cc6399417782231039200640f8801100520160358d67100a05540ab8d76900b359c033806b19ae054c68a480180ce01ac69181551cd91fbe3f7855b10011fbe18b80a5004e0854125806700d215642aa88050fde05dc1b488170d2601b4035886b115e386c45a481780da005c0358027216a18640fc865305d51fbe075869310d622bc28b8661093a12f43c087ef0cfd201634988a090031a4c44b42f5814a01b4033801700d6009c18882151002400c1b68369100a0bd44238817107a07d441d882b03b2215485a88590456156c2aa884b10a2105c69982531e1d20ae035882a907b0db4035913485eb0c44801836906da156417a4833882e1802415ce5d103e0c7c74f82231d65207e7578dfd05de3a7217ac067004a005c03580270212155413381f505ea20bc44e883f01ea07546a48d8705de363217ac2bd05ea21cc8d0887685eb0af440f872905ea1e0441988a1108203d424e81d5097a047c6a4481fa03e0b6407a882b03aa20f217ac2f501ea1a3c452480b882e14ea17ac7290f021c84396806b00d20bd4404882b107a226c02c81d51106352429391aa901314447e3480590d61a3c4374801814a009c10a802506220b544048801100a202c077884490170c44405480d8a4a216a405c55101de211c40b8851026204640348ddf040e016442b85f1109120162a88025002e040c053802910061ffc426885b1016044c405880d014e028c40785730a0a158472248019012009400b83110206009c16a80a7005201ac034881f1006201440087ff05820b6c390872d109a0bd4405885b894a19c4889905709e50bd616082f4909b14a402c8806903f216c01280170622040c0528027042a213440f80a3013221dc0d4819f1af5213642d8809004a005c1888103014a009c10a80990146019c0358069109a06a408e8d611af604c42a8882e90b72024188885b108a0afc16d87290dd2218c0cf886a90c715440ad813110cd202601280170622040c40488751006218c68291a710d521366a68d4506d23542404c80901e203bc4264809900203d4404487590ea009400b83110206029401382150146026440481a923590bd633681131a9a0bd28d6c82b1af6067c4504875804a005c1888103014a009c10a806b00d221d440288010ffe0b0416d87210e521cb43c08d051af60b0408e81251a9a0bd431f84bc9af735d46a382ef044635ec1b38d789a0b026405181a890eb009400b831102063414423881f057a0b6c394878110e946ae8d5811f05de368a43ac0a3013221dc0d48511033e44bc6c1887500b2149c4384d459a8a33340aa8d46a357047c6dd4d4d9a9a0c7c6a24fc58cda3f12682c311004a005c08180a3013206a48d38d04a353126c28084bc9a0b0294051836111820d0468251a78a22) (ReplayFast.packedGroup 6 0x428c24b44cf90ba1d8426783eb1dd6013c7878d9f1afd3c3e056809b092e02a474e4eeb87d61d84267804f1b3e04746aa485d90ba0fe43b0804f1b92013c71c811d1dd63a3a77ac67509ed2176027885d0ec2133c6de83eb1b3d1d861fa83f110ba133c1f587611b3f1a0c46147618ec23702459c4cb0771226608e8cd090bb133c1f584cb1efd20c63c1872b05c120b632a864f09ed133e41684cf0abe455c1f580ad0136125c22788311166013c6e583f11b8520c61f58d9f105b133c2af9157009e00848018eeb105a3c3c42e8f4f1d220fe42c188311e8521761f5804f10ba0fec1fe8f411c72134426b8898905b0fdc2af9157009a00841f883f51e8e3c2c7218ef509b63b64110882ca007013c8018dcb07fa3722801c3f71fd70fd46ea4fe9837240fa7dcc1dd1f6f0b847adc8010b693c4e13b90049de30a6411188849d131bc438d4e87a016083a409ce8707ea3a22267c4cf102622dc45ec68d117920c677a88311de13c3e027804d1e120ff47834ef19da20ff47674d5d89963572418c22110613bb633f86a10fc91b760dc86dc9b3f02b404d8d9e9d5b194432584f29b3f125c2ab801f002a156c0824d1b8a9615da267c3eb1026367c26788c3899a14d2267c693099d20e63ae86f6899f346c1fb83f11b3e133c409804d00423bb44618ead1de220e477ac5bb21d13bc67a386331e953bb602680210bd243a441cc8391dc73b8c11082251e1618e477c4ee39d4e3b6411186391d713ab61fb83f107d602b404d804d0b863c2c7818db1889e125a68dc51b099e204c027804d1e9e3c2431c8d1b1e55368639182e09b3f133c4098da1009a013c6cf8dc90c7236c468dc2231a35368626783eb07e20fdc3b08dc11baa132c6d04e658152026c0d74da187d60fc43b08dc1009a36844098d5d1b26088468d4761815a026c24b86390c6601342278d9d1b8e36bc05f82230ec211146df4761809a36742e1827f08d6354c056809b092e10c405580a9003e008403283790ec217f42ff8da90486092c7f38ead0306156c0a48d6a9ca705f47254d5d8046005482c4d1b8d2620e2684cd091ca6055c68d4d0982b2054c68444cf9aba133c1fe83f507d6204c02785331c7604646e54d5d8152026c77184cf07fa0fd41f58813009e14cc2c58e90899f0fe41fe83f507d6204c0278d5d1dd639942678e2d023a3a1a775c0a901363b8e0b881a89abb0ff41fa83eb1026013c6ae8ee51dd604647718e3a9dd70fd41fe8d5d1dca0fac409804f1b963b8e77185349abb048408e8d5c9dcb013c6f981191afd3b8e054809b0ab206a2262c4c50a553ace2ad81489d4707742da4df98b221e2a456c01100063faa447c5910b59208e1fc8e2c90271a0c409481987ea0fe46de48138be6204c40c888f009a0054010831103f6208c4568ea706da089477c48238442088c454836d1d71204e4098822904f03d426048199026208c40c80a9013606bc409888f104e22b240cc813111e0c3441180a9013606bc00a8021115a088473188a89027223c4098ea31bf22062751c04f07ea3d42732c04f07ea22ae71d811d1d21208e2fc8822914f155c1dd488f902617e444748a389b237ea447c3fd0b0e222a442c04f009a218675182251de9217642e84fb0a1a221242ec88b09fa229a429c3991d41213e40085ac904f17b42fc885c904321048984819815a02a402788190af1204e40988ab1bf21a0c427830d0152026c0d78853115a209c08e8821024208846ad82e91151209e456804f1bee04646c182e911520884418888f0b1a13cc45187a10932209c3bd84bc90a70134430811f024604946a38deb05d208846f4484f8be6204c054809b035e22ac6fc8683002a00840fd884f10a622a41108e649153381c08e8e749103088c0918d8a90c320c47598505114620b2429c8530bf22202429cdf9114617e4459484f802a00840fd801f115a22a443081091146213c282883110a6076c45848ad809a2196709811d1cfd204e4558df90d06013400f801500420c3c188881310ca384c2f981fb1d4e046408e8da31cfe04241b688a31df208944474865803e005443288a3021222a6026811f0246352a430c04d10c121a615e81db0b2244c4335870690cb22cc2fb884f002a00840fd804d0a0a21a441888531162044c0ed8dfa909f005401081fb009a20b442788a903b6218608f8dfa90271a0c4558df9061e204c43088a3116617c44568864916722cc453851b110922ce28285091115228e027889f894a13ca430c8610be2220644085150a22222a440c89f0a362202430ceb311661444451820710c122ce434820711653ace4188511104d37e605680a90ce215e240cc4f3095a15da409c3110d06013c00f80151026390c40c867109e6129408481191ba92066721830f111e088c796836d023a3a5a409c311061e22ac34180ad015237e475985730c723894111882d106220644098e610aa2209a759c311009e007c00a867109e612940848d5b024237dc1b691590446204c07a88269bf30c4405680a90136013c00f80150bf2125c08c811d1bf219c427984a50ab604240d48d829bf317e405680a91d5a15ca455c683009e013427788ab1eb639147868eb3061e37e44474eb38d0622ac72280a9013606bc08e8e989bf3088c31c8f2e9157047c45580a9013606bc0928df89157))) (q (q (ReplayFast.packedGroup 6 0x10542fc8b9d178b473c5528bc30b2643e41e087c10f5616bc0ed89b3938a1a5c4d94b9da3fe480403682b322024764223842f239a483413546058c0a476c8114b9b973a1a445cd4b9d973a1a546334bc19f3213ba302c22923b618145524baf97821a4480a46059f322f0c30286098c122e7e34986950d1a2ed2304c6090d221a5c65c4609978a1a3c5d94605882a111422486050c121a4434b8c9318f2254424e80f70bda32cc2ca86070f821df425e84fd0bf22fe2304cb9f093636145da8ba50ad214ec3cb87c30bda18245d74d858d1e246c5d580f71f79181608381ab09de13e429386050d221a5c07a8bf912a206746be8d7f07da3602302c1ab1b0a2ed45d280f5093a12f43bf87790f863eec302920f8d0a14ea6c2c68f123603d40cf8d850b0236028ffc0af016247fa084c02d003a0422906c01d03f5482e015814ea41312bc0185207825243da902c67109d9472e2ca86632395480e3c087aea40311ec14791fea37348040598283088a46e2900c249039e070422485bca3ff0924017842ea3fb194432584eca3f712742ca86630c121f043e287c90f320aec8fa90f6a3f31f9c391877b05b6191c25e4fbd9ec63ef489751f7869635ea8fac129065920c641884bca21b1434886884c87df1f043be87b7097e12f41f785c49eab15a47aa51ef92b631945088cc723de2d2c07b82071b0d47ce338852709d947c632b832d0ce60d7a7aac3c71ea919be33785e70cae0b2c81451ef9422076c66051ed940a01645fc51eb871a19c427b484d893a21328f4c03105a6479e25886568783164c1e08866a3cb127487b8fbd0975478e2c983c10b5947866528cc9181232241e385611ea1477e346891aa3bb477465a482b8cc6187c41551dd8ac632828edc2b323b210bc00e844d04d611141598237237207ea8ecc48d23af11ec31d51d58d1e1a4c5c151d3856209aa8e8cad50d1e2b2a8e7d1cf0d221a5c65651cf977a1a3c5d64fc9a1fe3f2480d43c18782181a8e6c0210382417413551cba38e1822811d0230d221a5c62b502397321a3c5ce46098b2a187c3044b9f97461a3c5cf4aa7838216f2552caa715de1a445524bc397861a448114bc397862ec28e4c3c71b952f0e3478bc287670ecc0f8c1f10b79471e3e487c0a38b063c05a51c3995a1a3465551c196f21a345bb51bf8812104427751bd906213025cdc68d17352a9e34b868f154d46ee0e3828b049113ee286850f09f62f928dcc63b051e17a431851b798aa1a3462b51b5929e46ce3468950a3631a3457751af9b0637542c18dd6a35b14342878ab6890f030424350df8092437a42bc39710ad437606282a68ea3062c3a8434984f20d2268ac47f21b91a8e06086a28feb02fc3fa4937831e34520c3c187126d45be01c916ea2ef11ac8bb516b850e45aa8d2c49b234946a60c98578845b09e411647e381861f8a3f0c4630fc1403613d900c9e1f07247874e198092386268dc1971a35453e149914ea1b3031c86c51a7858a0caa2a4c1970a9122ce2e788b2a1c3065c8705195a2b2021c8c5c01b003a45c612180b308511a6e2e1869aa2b3027c0508243005e10a289ac481219f0a3c05a4eb78442088c75b50b988fa1394876476d84ae1db421f50a386520dba3b6c7170ed941660ee8256a0af06fc10a504981ea46a2823c7ab0b5d4016142821aa0071ea43804ff1805600640fd4f0f85fa0862778c1bf04313bae05f869a9dcb0b1419648ad8196022234dc8ad0d353ad62408e65833215da44dc1b91135395e1ce915e82cb05948c58e569c7b19a432f8665199138de198825b1f3926fe1ce8399137d389e6018397186d30d662f839d1869152607385489c4306d413e820c9c33096c2dd8e11838207e2702c059142537962d180309b630dfc8574d6186620d826aec5d31a651d1e0e3874690c321841118eb49a3711e468d48fd9aba23f447181db11d523f60ea81d911f9357646588dd03ba233268ac1670351343606681ae99eb08ec13248b38c9619447e880db850a085a056c06101b6060c37d40ab8a0214142858c548153170c6b0405f815a026c1f5805f015602a41fb83f107ea38cc6d88e42910b04846fb40a98156017c77883eb015a026c0118015110a0fac1f883f50152026c2ad88b3035237d2459cf0f089e37c2442c49711660fc41fa8e309047127425d44cf86020bec32b44a183ea16f2225c2ed22750c5625b865682cb05640a98d0c826f193432a830881570464267405f80be133c08c804f024638ea02fc3eb1046133c7729003009e3c3c3418d5d110a046402b8e391c4238148238e2700be33d477580ab02ca03646f2405f809e013408c8e11006e026c02f8253026e05440778f7522de38f4379845f22e104de12981b504e2128480283630d721bcc805916f041a0b5c18a40ab809e0134708827107d63c3c71c809b002a3bac0b280ab1bca1b7c7f88061030a1c7c04b845b054638dc125844b010d02ae027804d1c2209c405680ab004205440b28de500c206148628137026a386429b831d1a2a090471b824b08b63f7c1b18e64a08f0da4732500584a601ca411c4cf1dca401408c804f104638e2802c3eb1e1d3a7674e8496a0070db47324ee5899e3bc40758ee49de3048426748859de2013c4428eb584423ad2775c0a9013606a26cfc679061121763f6867e8ec3) (ReplayFast.packedGroup 6 0xbc00e83810f7a07f476586850c01246e48d869712a1244e4978691122523a6479868f11d1447e2aa91df0d1a44cc479892f20a7255448681dd057a371e4208e5691630af416c458b8b1622c452ac5f3243122c645085850b16409407b8415246629540388dc70d1e2f0c8998ca903ba0e7421f876716761c944584dc781ee33041ce911f22662f0a52aca8f0d1e29f244ec38d1139162e2c288a10b16128421491f723ae15141b3832e909f2a443478a7e8b17414c07b8585239a228420a884f14aa162c34785430a8a0cc415d82cb225e01c46e38cab05b61c9c3e191b10bda329a897c68f185248a458d92310b26077433387270e421a843d6849b22be304c1cc91f3178d162e52a841511421614829884f01ee47342a1854506620aec165912f00e2371c65682db0e4e1ca43b486e9087a162c0b0512f987a30cc615922f03ba1c9c39487ad0f02457c8978399183247cc5e74a55882a22842c2905301ee29542a28331057648443478a7905b61c9c3d68e57242f076c4b75211950e2a041ce82db0e4e1ca43b487812435295652c868f14a9213e07b86930d2a1a34427921100e232b46e3c1dd073a371a908cb97186644cc2c981dd100648ba427c68d0d2a03dc5208a8714b244cc2c9839d1462213c3f75053a0a645642f99212894300bc00e84a0a3ef02cc0509216a363165430f8600a0a7228420a92212446164c1ce922500e2414a8b8c071087d456634991b0a0a710fc90887668f8f0a6482945858b0a1f1c2aa8935927e1a3c49a47c78b0a22848b891f722b21f1c8cacc650d1e314a3e3c229082a465487c87c70e2e46cc0ee825700e230443478c0aa367299c3478a5ea32b31743478c4ea2b347442c2c8a122e247dc11484150b0a15548ac918b92b62536347894ca2b3155447d90f90f821eac49588fd1cad24ae497868f125523ee4aa868f12911db6482868f11f5161e34991b28b0b4874450917123ee462c8ca9159045210540a8810b244e03dc2c385450b0a487c919839d223e1a3c53e81dd00e21db288fca8f245a01c488f8726a467309c3478c3aa45b2a3c9168b4a8b0f03dc11484150a8a487c2c290f90f821f1439287ab0efa1dac918839d1cae10ec26081db03ba161c4b75231a45e1a3c58d922d14a948be52c8b1f245b0774458c2bd05bd1b9e614868f1879161603684152452161434788b114f201c467386890d0a336c674834d069e11ec05a4585995a2a1c0388ce70b0a16043738160a457330c3478caaa453308c3478c32a44f489c812d02515fd489e20a922121f21f143b59223073a10fc038922594461a3c50e5223958e1a3c55e522195ee1a3c573521f85960d2c196521d914218248ac921d085200bc1218283051e18ec2fc8496a43b02cc90bc2b923ad45c6015802d22e147de8c591f7005e12861c78381094147de2148f85039e0704731c5bd0bea0ee249dc041010922862a985551142485c2a2832f06620b441658e6323ee24ec1af4e63813a02c4214801d010a398c13452178aa622842aa9216a01f0bcc80787eea42f24ec30451df8d2a477a323c7af0f621cac3c0864705bd47de04f80b3055a10a4133801d010924ee15991d704ca099c2148041005e021404f80cb220224ec31846478c8e12fa8dbc0cb0109412e3c084c09b8f395c587c855087d22862a988a11b3a2c3c8114d9da36e2456347869318cd22862a985551142150c2a285f3161e24545e14b0f846e17cc15991d70bda10a405e801d220217e40fd904b092d24561148415154a473c87c87c10f8a1df43b58d9d161e25443488914961f17b407b84150452473c87c87c10e4a08dc6e3835523ee1fbc58751f78d221fbc59f4355846e08cc1658d7b06aa47c26e3c38f0b51367634b868f12362e5c07b839d2435228611b82330aa6155445085e90a8a371c5d782b323ee475c7b284290bea00b400e83810216367490b4dc7914215142a982370bd208cc1148555082a182415991f723ae3d9421485f5005a00741c78381021616f40e98d9d2426371c17087270e521f0c3c086070c86165425e8cb10a1a30026cec6930d1a2cfc5778cb312a230ac5028bf901ee367290dc4c10b0e10ea450c8a12433476c90bcccb242b1a3c65a51db8d261a3465b4b95972a1a4461e4bbd8d1a1a545cb91db177948463d585ac914308dc11985530aaa182415991d7085200b400e810b2422484c4508dc781ee36e64ae868f129d228621483810c1208a420a9215195630a465c859321f20e743e08dc50d121a146dc8dc7064e02f419491f7167a0af433387c9093631dc33a88a0a42b1a3c6618c3d21f20e743e08dc50efa15fc260521396021a3c5765211846e08cc11484150d261a345778951195a03dc87c87c10e4a15143f791f7167d367610383951b39475e23791d6a3ff076c8984857890a215a8f1c4850875476e1ce91e2a39b0e1c23b8428a02b18148e6901523b317cc30450158c0a154c8e69015089a099c13482ad1fe2476280ad1cd089a182413485f32029476686180b1032a10bc0e1920ca1870524861501586560cbc168901503f54736159844d04cd18162a9860490ff1a5c347887ea37319d42f34f558c3e3d52635c56518d5405600c801d029202c42174d858f821eac43146058ab618125cec7370649181630291b9173a408c5ce86090452)) (q (ReplayFast.packedGroup 6 0x16bc3d387b11f761cac49590f702523ed4198836b057605dc07582de9257324c6108bef10ae327a431d22910c61a3c37689fd194e2fc40ea861f072a3b32302d1010aba2f14114826902da181248bca8114a62a2c42b8a5890c732b45ff8c33141232f45a18395090a081c78048538ab64052426c7c910a621343d3886310ce0e74554484d9f761ef4426485395ce2afc5708ab115e2158c242861f1eb91f265778af7158e2bec42b8ab881030bd42c287c901021284216855b11d11f2617a8585010223a42ad87c8906330243478bf68f931f14304842b085a02cc237847b005e00741c081fd048644cc3e4884f0dce48ac1ce81dd1d8e3b34765882b8b021a1465c47c98d1a1a4c6568c93140a2cfc5408c2b0b260e7424e882f057a198438347c5a2b2484a040c0810f330acc30440818b0a475c040842a8c8f01241de4605a1920cba2bfc76708750fbe7b18c1887830e7488d4355873a246c3bf84ba81034054302808085eb0bd452a835505ea16141e08647061e15fc347879915d603dc1f78b3b03ba0af450082df0e4e1eb472685ed195d1e663478ca88aff10546518cc115fe127407b922d0e421ca47dd87810a7612f42bf8cb68c8f0bd4323868d2429191e17a901687df10545398a7d1f7a44345358a4f0a4e2f021e0c2f517850d5617a81510b0a4054215846f08f644041aa85f3175d0d562c28151202a10b4016842b016602c4237847b2202430c00e810b02920e3c1c682f51f322ebc8eb91f123d60d542f685f904b60aec3278d0307821a445d48bb9171e2e845df849d09fa15a46fc43c1a3de2bfa17ac585082a1e6407b87c507820bd4250842f23ae17a42f982990bea213c323868f196232445fb85950c3e198c8d8849d07dd191e6528cb91426302424e81d50a1a12f43bf87790f061c4c7dd872b04aa43dc16f8229246d0bd62c283c110621f143cc82f50d1e03dc20a8853061e1bb43e4859303ba191c1cc8917093a17e42f68b15138a2fcc15e882a922f17e45f447c993fa07542f689168ddb1a3c5388a2b14f2127415e86670b261bb43e487c30f2a483c30048538d1e213c91581dd0c8e0e645fb85930bde32c48e685ae85eb16141e088310f8a1e6407b841512560c3c17a89bb0b26077432383990bf22fe44298bee937710546568c9916863ef424e82bd18fe2f0427c919e85eb105453b8a81150e28c424e8fbd0b260af45378bc109f212f442d82f4925703dc20a8ca5109e48ac65c81dd0b26214e2d7849d0f4e1ebc7dd87810a7615fc25e48318782161441884a123ee10ba418c3c10f3203dc41886910d1e473c51f81dd23160b82418d23907821e642c2844502a247dc217802f005a00740fe810b01ee473c41881dd1b2e364c2c0912e9063290434b8a808cdf028405982b887831f143cc81510b0a3e6420a9015085610b405980b108de11ec8eb802f005a00741c6838f070244040a4810b218608a412d85bd10a61a4441891f123d619bc2fc82bb064e24ac1e08b87171a126c8e5492b974e47ec5db4831972a26ec4188bba90a7054421580b3085a00b405890c3045205241c0838f071a00bc23d80f71f32105442991eb06aa19bc2fc8a9b21f20f043e0892b16312a6e6198c7f197a2ffc1e383951b79214e5ca8a13198620c61ce81db0c8d1f163cc80f70b0a1a3434987c51502324c24e88530bea28145fc81d50a2620c2429c6930d1a32b454081dd20a51f160a88585082a4054215842d016602c4237847b23ae00b41c783812202430c114825b0b7a2ef23ccc1510b0a456491c9015154a1e6422288528f332a9420a861d08f610bc1c6838f094248842c986010f821f143be879924260c3c54d868f152a2b7c333849d0a761f242b482bb15b219c432b4a9b95ca2bbc24e853b0afe24d607884bc90a718ec91d85ab03ee484c18785f90bda1124802922510a61a3c4c28ae9126a2a540ec82071d55214e4c68afb15362ae40ec820710a548ee90985f3244148e60a885850ab948de09482bb0661430e0a490c2909b46c4571884d15d1430e861832ea46b08a487c52338a2a21aa8ced19d0981245e59b8ca7057a245c8d8464781ee191c8af5231845244ca825d04b0f5d48be0ed8978a44f0e742d6521d8f821edc2e2521b85be484639387ad226147ce15e866b0d4116162a9858498a3164c2f685af239a31428efc80105c1252e2c985ed0b5e252c8e6c7a70f7a46c28c5c593100544be0ee8a0505c21c9c3d6915f1c9a0e6465985ef17f1447e8ce9048a0a7164c07b8db990060b825cdc1130f061b5c0934b0f84a243e249acaef0c3e2ba2495c7250fdd246e3d68862922f1f0439282de914310fc2c5c85510c516162aa858b126a162c8ca858b0b0a1c462f98d9c8b0b162c450841523a216143478c4f0b2646cc0ee8c0b00e2411c38887670f82096421e86010532120c489c61d0c751db6020808a8b0b162c20a88a10b0a1db48e88c1118ce299c62e807103ba17e45ec8397161e457a3b6c67d17361a348998ad514ce3174594859303ba0af4421458b8aaa162c8c585550b161db42f988e98b0e36e23b6c8a10b0a15542c5876d082a447c47489131256245c34788fb0b2607741ce8e570f4e1ef4300868503ee3b2c1db85f9129d245e899905292271054489891b0d22245c2c981dd073a47dc72b84290f4e) (ReplayFast.packedGroup 6 0x1a12538c4790851245e198832d051a2e52342c5f50f8a156c5a386850d26245c415492b82762e8248bc8630ed312743478693243230242868395122e1da425d48638d261b9a342cb470ab6218c2ac8a71167a2b746488cb5057a30a420b8cb90cce17a4658892b0d0929c65d68be9166229c428982bd0cc219fc3f3872305b207544fa4bad893a1a3490c8b3f17f22be415e86610a26208c3bc86a10b2a2eae2f48cb29743059c7d84b97893a105c2868395090a12ec21d87698ed21dfa431c7c50ab62e5c2ac8ba10c12486441586e7243e12740948f6b15e61e543be8862975330a456e8c911ed632d257dcafb21ee30f420b8cca9743245462a4b978ab6182490f8129168e1a3490c869319262be46158517082e47925cac84d04862e3600d802f07712d1e2ac8d9c961f105c5294afd8b2e450a57dc49d1ad12be6615839517f10e9e1d385bc95e7144428a8bf68a33315c28c8bd895e3147462b46f98df20d0a275c6750aee13ac24085e695bb324424e8c54959b12fc62a45078a0e2adc576850d15a5141e28391ad0a322aaa283caaf0a262b2a27ecbf7197232d463b8cb1078e187c7a944fb89fa13ec28e80ab188913f62838acd09f92b5e2b28e608a0f310462a850717a52b3627f851317b913f65fb84fd18ed2ac632d86610cba2d1a539ca7315ca158456e4a738aca158c56b4a638a16147c5ee494b814215ca169c2d105a600c2495c595238d246e1c08428922f30f4604841723c523ee0d2836e8f93075416c478b8b3a165c6a2467388fe0f82302c7230f0d140e3ca87891f4d0e3e3c4879483fb00fc0414081871e105455880810a0607f41c7808114e62ac421684150942140e2818afd0bda252a040ca73156210ac23d846f071e02048808bc283fb29cc558838f085611bc23d85f322022eba040ca73156210b41c6801d005e3e641c78081082a12840fe85030c0a48642f685f90d1e23ea302cc8f196a29f46548cb7159a17b42fc81dd18ea32bc5fa8569078e3b4a281c38f23b50fbe0cf815a871f1814040841514e63e642ab842b085a11bc23d802f003a0e341c783810be617b456686730bf207ec28183ef0d1e2bc4531878b191a31cc5f989ff0ad20e5c74f478b8b2646c43e087ab226216b40ed839713890fbe2f985f90a06164c49587c90f161a5c1f78e271906246c85343ef95f2440448b81dd208e2bec3ca885707dd1e2e6158cb318f22fe450283c7072e076c761450395e631fc5ff87c9195a140c3c54afb96322f9c2b081131c112be65c88857172d2bce3478bf118e2329c7aa8c8a8f17326463f8cbd17fe2d0c6568561093e165415e878a95d3158c6354a63955e2ba45318ad895e3304c6128a63178d2b860ee9216959b149490246058f8a29cc558842b08f611bc30291010c11181604085590c0920ae648868f194918165398ab1085a0074250802f03fa10ac050808708f611bc302922b0dce23a4427807103ba34a4695882b1a492b0e016801d02052afe33b85a30cad2aee2b4856318ed181630287c490870cc4196828d0485181653980810c1215642ab8a8b085611bc23d9101085a00bc0598243005a02c40a4833105761a3434986051502164c0ee8842956b02c40a44ab18aae0202553c56918e12a6e329832a94e715440404a6f8bde32c2531c6650b26187c8d883c72439214e33a86568f6f477c8af4685997246c465845858f821edc2e340818102465453785f310a61a1453780810b0a298c55385ed088a0c3c20a8a9b08f618c4217802d14e52a6e31d829923662a6c3478c4f03ba314254dcc5d165231844f481dd2262081c801822690a7214c3424a6381024742342ca6f0102161420a842b085a02cc237847b005e00741c6838f070217b4339821d0be62a9c2fc910103fa2a6c23d846f220217cc20a8ab50d1e2ac462c8a6317aa30340ee83970d092ac68d887c10f562ac255acc5d1822299c5948bd918c227a41cb81dd040e3a82558cc4f14be39344f04aa78102408a339c2cb0ce6195a54dcad5159a2aec5678aab23620e5c6c2484d909a090a545c42b085a11bc23d9101094129ce057834d051e3acc1974a6f81023672535c61d14ab0a6431d48058732219c40287ae94a70e548f24a4fa3ca32424ddc6930d2a2eb24a6c7690f86395c587843e929717e44dd46859d9a1a14765481d8d2e2eaa302ccc305eb1a4c65640818c0a17cc2c280810c0a0bd44a58a4f129a156c215846f1f321054216802f003a0e040fe85ed0bf22072527c41512b6156c2f685f911f5252e2c280810c0a3e6420a8853085610b4237802f003a0e040fd85ed0bf223ec40ec94b137620745278a530ad2158c8f58c7494a73b2c7a48f4503b60fd44e44a4f873a0e645e5481d995230bc5fd8563103926ee5798aeb15862be442b8ab4929732546478c1d1936215c5f548fb998232dc61d8cc710ae301a431c0f5097921362ce8aa68c0b4864040c08105ea161420a86050ab640542f988fb0b2617e447e85af0f5e1e04426868f129521364a88947125212742868399097518160408585082a10ac21680b3016211bc23d91d7005e00741c085f30bda17e4426821703f618148fb830f0aba218c2c989bb0d1e1bb40ee85af0f4e1ef430091b10d0a30941ce8eca937710b400e842b0142021c01780b3048601b420a891703ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3ed616382c900613d761668f5c9f4b345c31d4f9f808641127ccca5114fe14345324f6b88ea125a7aec2cf00613d5623984969ea70a4c10b463f8c7e12ea27ecabb09fa3d262b28c6c985f0bac161831895e72bcc6178c549e8b214417582c700613b56615841719253b165bf861f16f93b0e33c84b1059e195a28ccec51d861462766d1e119713b2e604839518cd2c1619c833b16093b166048c670a1a32e2761c5130a1e2fe2750c1191c512f462888bd09d3f19ec32b4e579126017c346889481c303840718656961f196c5874e31829e05da583c2bf057a2c1a716c5631897312c5f68c1f1b0b12146c24de59406081c6584dc78cba320a6c2c3950a1a3d1a6b4c34d2181327e03d82b104cd296e28b850b14b5323e87e91a698e729942808a6c98a70af40ee8c519eb60b62627ce3107ea38b2353c66d093e105c2b486a7173131362c98858989307740ed897698173ac476a85ff1dbd2f0e1bf83e4977717e418c489380be224a5ccc56917312ec6558867e97531f9c33f4b99893e3e923e0c39d0f8121ae07a886a8b17466c411443b872e162c21d4b939f3e3b225c4c1d914252cee15e89b8961f19943338b2c9107126c1aa47c187322f323cbc397105d1a162858c708c93220c7b5457f8c921a143cb857f238519262bf92190ab22c3c32487970f820aec2bf868d1b3a2a042ad81dd1b8e30aa587c7c1058a15fc3e24aff8cda158424f87d90f0e3e9a57dc6750cae16862d08de4959b145c6ce47c18f821a342ac87c10f2e315c2ad85550a2e2bfa4a6c049077600bc0fc47c18ab219223cbc5590d2619223bec55b13b519262bf8685245615fc4a68a7f0efa2bb40ee8cb50b2632e43e087970aaa2b743248b3d243e04a45664649857a199c8918648929b15fc42787970f821df42bf87c524321a3c0ee855510562c3c5a6921f0252156c373894d15f52c3e2bf855510561df43e28d690f812bae14c82548f2f15fc304477d8afe1f0490c884f0b262bac2ad8c29073a155464a84170efa04a43cb8ba895d70b142bf92190f821a3c2aa8ca50ab63a7c61e4acd8ab630a45d4894d961e395a3e0c57f1b391e5e3ca87970f5625323bec2c515ba32d41988f9d04520bac30380eb0f821df45664a95a406208a376cd850c05181663b8b3d140632c47e785170a0231da2bfc5590c0a1a14188857f061e48843768b37189e0af42ad85f90aaa2fc45cc8a7d893a26e2376c6850c0a0c442bf9221061e1a3c5a18c5d0aaa35a464c457f8ab215fc302830f0622156c2aa86ed14fa314c6138aeb1676323c0ee849d073a0af407a82d91083466c25f46ed8d0a1814188855b0aaa15fc18785f9076e2e6454a8841093a1bb45c98b1a8ddb105c5c481dd0dda2a025c9c2bd13722f1a420cc0b14be2c940ee82bd10822e4a5cccc5118912e3e5dd872095ff3b0c65b457f8ab215fa53bc1dd1d411da62948bee8aff1a3c302830f062215542ad85f90ed229dc2bf8d69163e2bfc5a5457f8d1e46cc6328c1117b207742c98417090a0e5c823857e94ef29dc6268b8f17dd1da63478ad50ed22b923ebc49b0b261f5a552c2bd168d18163428605239d26e607a8515233d181634286050ab626e42aa907b154a17e4570855918e62f0c81183b7171312741ce841722be1e9c7dd853b0abe02045c44b939cae3b2a5c4c39d082e07dc7624b8583ba07644c24acb873a2b2a4dcc55b0c0a0b144dc86910aaa156465b90231d8617e428a8bf895970e645e34abd97a601644f049b9858a156c3028bb1172615542ac8ba51732327c28a85f9171518162ac8604900b440c21d46058aaa408c2ad86970c0a17e44dc46058d2e17e42888b89093a1a5c40283551709137e16d860509bd2a562c98abd15962bbc54a8aaf073a127433385150fae0aec64f4ecba2be0e5c5e94ec781ea48ca761cc931856327c62b4eb38f4e463a751c06d20991d663ac87ae9d4348bc5114d2583a60baa5c4cd2517113a7e2888c9e9cc3046471246038b26180a720d1831085389e0ee8ea304ae1c5c3d846d58e461b526fcc2070b8d0e3e089866d093e1584815838f09bd36f644186009b2700bc25b4d69857a468264dc1dd11612e3e286839901ea326a4dccb8f00b226e2692c0591369327e20b839d104647943bf81290f8648d419848058a1a201264dc1dd2379140e24f85610a0640aa587cfbb0f4d1c463888dd0922f0e7441192030b691c4672081171d251a162ac855b0e2217cc34286091b3a48641628555122e04a40b582eb061617d429a8c950bd216ec7788c9b0d1a30a45fb8af3161d326e65c8a05167e2be46598517040e3c0a64acc930d1a20aa628cc511835323627884f308fa15da639cb930d2230aa635c695172531465f4851518a1316615e849d233d31465988adf17d20af407a839523392bfe5cb8b188ed31a3c9118aff172e2ae2388c7110be61a12388c5590e223144349855b0be61b9c41585f50ed13146162855b0ab204fc48b4bd18a3614145e84c338a2a14045ee4c2f8a362f5a60ec0b1092d2fee5fd8254922f17d448b4bfb8452469a5f5c38f1ec52f2e25783d307212f161038e14978312bc32b4bbf88de10aa5dec415240d2eee7dd853c977303fc0f982ea976f0af43e44baf893e15847d34bad8e8e2e8617f832a972b0cc4895832c968f03d488f46858aaa) (ReplayFast.packedGroup 6 0xbc62ad85550772021c178877d03de0acc0f4826706de0a3412485990a6a0c5c18082fb06a6195c579862b1d6a18cc069914b003e008c8ab84b695e74404887846f11251df660583b90efa14d427e4a7d8b3218d430a4a53832a053a3bec3b90a0e4544302c5351109141e01590ee85e30ee417881ef05660dbc1a5831685e3302c1dc853505e213f6174888485e315fc2cc855b0aaa0ee404382f120660704024804502ee04a4194836f0c7218d48b284151a3613f4283869314a5141e62b8c9315f2479227ec5350d1a38b462a8c9116e64792267c38100610ee604380c30bd215542ad84fd034605c429a84cf07720bac32a864f0ca60b1c1618f0f06d20db42de8c8d09f61cd428390451d9a14d4346868f0c0a2af239ac38123ae109a267c087018615542ad84fd02ce17a418b921f15e6141c190c4cf064113f6043877d09f90c8619087348efb030c1dc877d0bd20c2c71885350aaa156c53e85e918162ec45dcce5f0e692ec6347868d196a30a46588c91082e187c7ac4a7d885a166c1c085bc8efb156c2aa85990a0e16f41c08fa11cc6109c07f8dd08773156c2aa85e9058a15fc5dc82eb06161664731853502d616f41c2838106fe3b9433d83b9221d133e347868d196a2ddc53f84cf15d9141e5d8910e89fb156c2aa8087018617a43be8af309fa14642838bb10c6a0dbc8818eb508fe4322283c507018615542ad8af30bd2443c347868d1f3232d45bb84cf95ba30a46588c9104560afc26744fd810e030c2aa855b0efa2bcc27e8e81176229f2740c0c30aaa156c579910f14fb1cd43498aef16f2315c5fc8c93057e29f239acc670e6a32e2718c63506de440c14a8ff49ba302c47184bb18b323f3c2c5c01b005e398a27ec087018615542ad877d0d1e1a3427e858a95e72a2c250859905e2398c213801b016609023bec555010e030c2bf85990b7a0e4c18b921f069604a41b78635221e1054605877c910b22146c1811d1ab51df63be8af30d26315c8f28c9295e7319c8f28ca4949f188c3a187408efb1a3c3468a4f18a90ee675a84ee85e3166430a86190c560366250842681870acc13540878ab20bc406c8609018605cc0f780410ab6021c04f809d01920dbc1858360818705cc2f482f101b218241b185550ab605d417586550c9e194c1638f0f0b7a14d4021912507723a041bf824b056613cc27d8571110a37446e5846301850bc606c8609058a156c5dc85550ab205d40b9816d0a6a0bac90f8ee503de0cd41a78f87224e02842bb85e90b762bcc28c8b0705e22ec47658c3c85e31f9c3f2877b0e5a43048d781191f3e3f0c1788fd31b0a1df41038c369fa7300c10389cc9f872c646c28b1e9f3f31844f48b29040e0bc2442c11911092bce29a868d15e62c1c5b98e2da35e38b425d4b7398aa30a41ca8bf6960f3a2c0908dc281b30364304816d243e0c5a39acccb181230f45cb8ca4899f105c8e540c39b46360c6da8dd11bae09c40c080c300ca3fda25dc1211d3103662ac80d887072634346898a86431a4c8f640d98c12054426785e90aaa156c0ba817302da03641c98043224a0ee47d0802f0046166c1bf83831d0201ec159826518960dbc114910f066a18ac75a914b06a6432416a86570cb20c847e187350ef62dcc859904686431a343478c5515ba2ddc5768b0709760c843bc4e819f3e41148c286191bb303247d240d98bd216f42cd859d0b320364625c2b304ca0dbc388c28d04910366216864b0ca2091c06c83670e2213e427d8c4b0c76032c7aa90ad09d9312e75a8d3309d91c461b38247085a194c1b18c4b0c76032c24b8f55016602c410b8d6105da14d47408e471fa6376438885ff0d1a4772625c36706c63d4c88182950162358429a82ed1896447c8f64c4b8d1a312a06cc36f0c6a22cc06c8c0b8a321a3457940d98a6a03647408c0b1fa747b434990149d9b397c8298a909cbf2ac433f87e70ef61a4c8604c0b8d1a1a3c27eca7f1406075457640d99d623a9c6058d951cbe036475e422f8bfe08ba267c5bb0bd2182427e85550ab605cc76682b306de16e426783169f871cbc3f3867f17062c045098cc9169a0afc7e14b7396d22dcc5af8fd316c5162e62a8c2915da2fdc6488b77072a162c80d5035892e4402766c04103ea167486144fd8bd21824328855b0aaa05cc861807b206a446c2f4865121860acc1b78067062e14d4176835106a640bc27e851923da447c8808f55215a3b3288fc5190a6a18c475a847f1d9b13bc3498ecca237194430a90b50c56224e1c6842689fb14d415985e906c61a344498af3016a312c8808f55215a391c27784fc989718cc240847f1c8e13bc55d8c4b1921430e81a804103ea021c893802f019218ec86186191a2d294e6048c67187a294c652494b813a252a886c291042d3a066d681211d01440e14a8630a1ef11f41f15015a02a2a42864c4f909de13ea861c0870142109a794c599221e18640e08fce9c8f3c6c79787f51e1937666ec81191c8d1b7679183f11e51036606c86dca183324c62b8af910453b362b88ecc938b1a3c4e250a79396280c24289d89d433a846dd5053969a2e0c6658c3d1c363292826c6771eba195a581c3391605411e56a882315c941161238fcf221d298e28e8a62a02f075480d5015999608ac5c150038cf2479a7e7c6190c5a09027dec0f90061)) (q (ReplayFast.packedGroup 6 0x17448c84d8f880a35725d8c3f107ea3d1a5c2cb670a222dda520cd9d0f8a03dc4744a33970a27f2518cd8f1b5209346d744e989d2138c32b4a279462289c5198341148128c65d88a31066e28f26a3c11f024604946a35225909e1a34911c6931501286e50d8251049a33c250dcceb049e37fa473c67909e1238e50d88e701ea238a50dc0ef01e2286a29dc49f0a7548868ae8dc09b9f48846e7843719c5488621c843319c135360608d4d225d162661a8cba87e711742c483f30915487634989fca42f01241df52158ee21d7420c410b808e042a897c433225d358e0338d6304d1484e8c4918704d1453613d914ca41f050c772400f801e0f2a49cc331032a0caa47fc93901ea23fa8e5c1970a82052a482c0f501e22412724c0cb08a63d525d1c6530c1a3582581c657064e18621c8c65305ca0b8c16382c90722012c01848d3960606840cf88d2960726dc0ce88da86770cec5814b6f96de2cbc19b8ba297172e2c5c8869717f12e2e348868f171520ce2ca88329b7b129442944ff893613fc25e4935893a24d20b2c165239535b68c68d430afe194c88e4d63802e009c0fd453b882e36f429d4d1184a2093c6c5444180e2110203ac0751ac520966888e4902ae35ca37dc06700d205dc0518099035d04be2318824825704ac09786fa9a27055c6894d099a1235b288ec06d00d61862836c06b00d244723eec7dd20da061a905c4ad0a9d0b56017802d05a9428e8518266a40f01ac03690b483e30ed40f85205847633d4901c2692403032404251fb95a60e745624ae7856607da570c54b036128764c28ae703b2287253ccae114f207544fe4855888221542da51f78d1e2d328f8c64505b11eee35487ba9f2709f47c98e20a3df08ec89945ad8e0e16b28f6c07d04d5114622890eaa3d7070439b51e7929e03dc62a493d927a03d44814fdd818a3f7237cc27d05de1be41084325857e08ac1924df98cd637e28f2c07b04d547860ed82bd10890c162f391e1060a195a8f1c4e51f0147861488d02a3bf0e342a3842e9d9f0fdc76750a5803642928eec03f011503ee01f803101f6022a8edc3f91e493b3676680309e9312047a451d3895a224a744c20705820bca617cc2f0635078605f826f036e00e41268225053e3a240f050e9837e43a2893c041224d202e24f880a9c5b167c7164f9384a602ec7c951d18c52439a7c3c06b051e3e1a680c15902a634028e7cc810a02317a8e6c29104291a6e235869a9ca30a3c1244d1988e20f9a683cd0702ae054c68c4d079a0e05647284d6d9ada337a6b2cd6519a9472e6728d7102aa360a6b6cd7f02aa35b26b2cd6502aa35d257aca07131607744bb4a9783aa076457a4a2da3962a5c0ea8a2ca397076c0ec8a14912317fc448481f903e02d28e3c2e90fb5470e092811d1c4922f609288bca367086c10b83031fa146b60e682409a0b11e468251ab838e41ca8cfc5370291378e2e786569b6305fc6f14401880236c280ac6610cbe2c4a48dc46f1235248e00c892286470b0419149d793ae01c44b94fdd84ea3f7480a4923805a0eea490c9291246158c4905195838e0a2c10a518b88ee0e1c1f451858016004481f5183894a13c28abc2930435450e07b87eea25f116c244512b88f2109a639c6550c9e13c252dca5b18e5448e8eb862b0c25411625884f28f87164c3d687c3208a16ba39bc049099d14f639b853c9dd709c4775511f847a08cc2bf4ffd831e01a40678ffca237063c0a350ef818a122286ec169029143267e88218902301ac03382631021430e2ed90cca18301ac14580b4a167118c1bc83ca839f091412081cf0c25426e0c5909aa0a7048408e8d4e918b166430a48bd823a381a44ac0bf00b5017e829805f112a22f42fc88c4a0a71a3c44548bd8d26222a45bd12d0b91222e45e88b700be17e444550478f521efc89890458c06074c1148264a06b08ec8d35033a20e08ec54d45e38bc63d4a80ac27521b90d260c28348a027183c9005003823246aa1b2c17f06c92206110888085570ac415580b49fa7197c33f487b90f6407a7e1c0471f4204127cfc0ef203d3e662198e969f0f033c8094f599f9a3ecc80f4791893a03c425e87911f993d2614491689e5344cc1a5825b06dd3c4603d91d29dbf13cc87b84f09d9b3d748014ecb8602195a75ec64d0c9e03a2758c46f092d2dce75e8b731dbd3a0655d8f491921397e0c881768b1716742c54e57895e0e4271ec0d90aed2f0633c8bc09b8f38f46e342ad84d209ac15682489c6308ac12a4e2d8c5218526e8c67523cd350e034806b066134de9058240899f01b42674d358aee346c0cc832c983b30747888d3704a23ae260ecc1d049a094c69a4c1d9a4e093c7584bb99dba350c1298f2e97630cec19c8a2496e71a2c76e4af388e615e2437c099014a0ae21dcc28304890c86256886e85e30a0c12040d9813a3072011c6090ab2008a043c1c1048d008e1dc80870ab60bc40d281a31762008c15981e904ce0c8406c8248864302cc147903481b30acc8c6823515e6395c05a402397620ee417881a3034a156c2aa8dd10bd203642dd85e90a6a0da4185805d0046302c5dc868d0d1e2dcc59e8b7706823cd2011cf2915e6109c24b80230c7618b405a40d986423ca457980d89ba30db41784bb185e22be60b3877c95e718ac8eb910e8efb487c1b48ee5062d) (ReplayFast.packedGroup 6 0x417a2b5c47919c10d7622c80d5005611fc240847b19be339c6708539030e0de41ae4487803e00940bc80b7018202d423a8ce288370cb412443758bbe179432b435d883a0c748ef426d8cea378a048c02b042d023e047826d0056024410a42b1830e3382048c08f012233a414082ff19b50246047826d005641ca047c26d003e0094015817919aa09c413b8cd919ae023c048905d0485024666a827719ae09f466d82b1065200b4012801f00320b4c047809119ce48a404ac4b101d1024666a827719ae09fc674860f19c217f413e8cdb05620ca4667831d04e23364012808f003e45ac668837519c6025404880d50b0614e40c386e10ec61e7c20e841b0ad60de48ae84d519be43b40928ce4856333541388cd902f20094136808f04fa336c00f80b504ee335c0158fa30562442a047ccd504e2336413e8cdb04da05e4047836706b9023e13f8ce908f6338423f8cdf06f21204673801f04ee335c1388cd904fa336c04a808f01aa00b400c8025063a0b4c1948ccf0a72061c36d86e10ec610742fe8e3719a606d401c869e86eb09fc674817908ea41920e4c3750392072c274915a86eb00bc1f4918b248e0f9422c847d19c233a4673848719aa071c66b85ff081610146728cdd22ba15f41ba92150fd5121e23e8ce708b20fac205840519ca33748ae857d06ea00ec3f584870ee208843ae8cd30832070492dc5ff19ad494e20490aea46709fc26d85c324651f56230846b08ce338c66f8ce100da1f52833c4610502401a7caccdb02fe33440668cdb02fe33440bc9066912b088c44a4f8ba28e05e406690668d7b0a54199c17903030d9c1af400f801e06340c08cdb19a20d9c0bc8d0c801f0fd4060846b04f6018c04b86c71f161d5435e83330b86335480282ed199a136c007909a8667018c13d846b01821b1c3aa83f506651af606086c70eaa0fd42df8333a4a63332117c27b045d09367f2889a82f305e492d8ce324ba337c05883f919ba43342e9833282f3496c671817908be339c0c9914682f3451c92d8ce301821af41268cd502f2063c0c88ccf19b6018413e905f04463e5466c92418c6a33a235ec5bf24ba337c92d8ce302f202c4920925f07c644a41bf8ce100ca457435e5241849a335413e9240a4bf456c92e840b19bd497692e8ccca17f0fb485f525d9132496c671845d049a33540c781930322333c6738cdb0182136c3ef5241a482336a92dcf9524b318cc67452518c723362920c191228f48b466845e3839a09221e7c5db042d093612683339f2a33a2126d251245a06fc0e38cd703920f3c668818f0322333c1998cdb063e18d466b8cd319b2098c1268962879f3334057925905da3e5408e805919d23344920818f032606fc8bf914719ce178c2df8cdf2136136c23486d30eaa0f3a92cc0af042a06fc7ca924119d149460579072a483334c11292409f2b456c9168cd124b2063c0c98191199a333c6738cdb24a2335492a82810d1601840bc80b10d8e1f7c3a184d509b6189466f85bf1f2949668ad925788d611b4230846719be339c6718ce1080e478a928c11d19a2494492ac0bf0182491466c525389b60f3a928c19119b60a040c98ce70d1611b40c78ccf00c205e405780970d8e1cf43a186250b7e086c8c482ed0692335a927c00b19ae0f442df9188a49b46540318cd6a4970bb410a524985f22262923c47f07d1491631c8ce2a48711743198ce2a48318d466c523f8b7e0a2c66b828519b20a4c674826d23021e743129237816602bc345857919cd45266748461018a16fc13684d507b233340c4923d19aa0a2c2ef8cd723021e7431086250bfe1a2c6708ce72292139491b523d83120bbc75790071ff6402c00682129d5f001c0048eaea4770a447f38cd4a473018c0dc82231cb548de2a88ce50bda302a91ac26d050a0a1c66a8cdb03720bbc919c2130d9e22d2917c0cd113148b608e8ccca45306642bc51df8bfa092255dc68d157509e60318279200d4196138827719b2419466b51ab88ea15e28c8c2f922eb117422d846119be338467485d3231545161c29144a27f09b4137827104ea335c66a91ab19d130be0c58ccc8acf136c66642a399b20894062827523120a8c1268cd68917159c2454a7185f20fd411280390f97030402d475b9fce3354062875b0ede1f2c3a7879d08d60fd424585670b7e46248bf8cd705224604506ccdb0b030624666456787ea11ac3e99051079e1604670856714e2339a386c27b0e190e361c6860f19d2339c23682830572195412d82eb185e334c66a81b50bfa09fc31087cb2016084c1768312871b0a0c15c865504b60bac89f8c2f19aa334c328864d071a02c423d847708f233a466f85e719ce170c1ae8cdb0d160884506438d871a45d289fc23b010211e48ef4c2f850646242f682b904b630ba7f4c0631fd1437e89d8cce9fcf031413f822312370fd434d44438886246a682c271207e1b147f381b303721e741258cd70c4244e47d185fd064e210a41ec001001220f2538cd1b199e060c666458186f233841b98cdd000a002c1b88275018a117436386c50d7a1ddc3a1870b0862122c2c086210c4616fc2e18cd514e2339c68290df19a644fc8c48cd694e3031413a868b19b60a448bf86c1044a334a2c0c43106f233841b885fd14e216046734ba3852a2e8c8814daf8b860dcc23583d09b53))) (q (q (ReplayFast.packedGroup 6 0x136c04780d51ff60bb417786bd19b50a762e18223015104d605f8ccd03160dd466f84db0122333c047802d0056088c05485c319d204d4031806519ae3384147822d88f6183c1248145085d04d6666808f03160dd466f84db01aa3fec08e915b05da0bbc6688cdb06d242c2054d0f5230a0f42048c37519be333404780610306024466a831f19b20a7405f85bf0152339c26d84690d8e1d541e88011044640fa054c0a919d20dd466f9243026a336c012831f19b208b400f8179017e0ac405a8ccd03060184094808f01aa00b400c86bf0db20ccc1768361063a0b4c09c80e90a6e0d22199c061012233546668183063e336405f829d0b7e023c11186a4826b0c7c66c809119aa33341778134863f02a46748ccd003e00940bc8289090e1794158c0a919d233340c1806106ea337c047845908f6120423a86c719c2339c671875505610a760548ce9199a060c030837519be023c66c80bf06661b1c3aa829d08f6120423a8ce119ce338c158c37909b60fd41e5429d99b233340488cd5053a0bbc66d82ed045a04a40168019003e00940bc831f199a05e40948ebd015233a466c822d053a0bb40488cd505de336c1ae8ce7004a007c05a80bf0306023c03083330d7e1b6406a81791a2e0d84307831d05610d76012801f005a00640158ba306c247a49144333999a024466a829d05de336c1768cd9045a02a4674812906ea337c0168019003e00940bc845908c602d46708d170c1e0c7e1b082d31ac10a7666c822d06ea337c666801f004a05e414e8cd9026a336c05f80a919d233340c1806106ea337c04780d51ff6135426d8ce7090248a209ac22d017e02a4674809119aa33340c1806106ea337c047801f004a00ac0bc831f0d7e1f7c2be81350db21d7426a84db19ae0c74673835d049202d42fe860f19c20de420e853712950c7e1ba8cdf199a007c0128179053b116422e9249016908b605f80a919d2024466a8ccd03060dd466f808f01aa05e414a828f19b6335c177831f045a15f409c84690a6e404467340a981223354666818306ea337c04785c308d602a414e8cd9017e0d94177879f19b50a7605480b306ea337c0488cd50b8633340c180d502f20a0c1438cd719b606e491a831f05de48cc26a900d19ce1bdc36c90db027102a61ba8cdf012233542e18ccd01aa007c0128179053a02a405b80c1017e036c05a8ce319b20bbc239846f19b6339c6708367212a1f72054c37519be11ac0488cd50b8633340c18061011e1b143638fe50eaa0d941998cd9044602a4008811307a10cce666809119aa0d941778cdb053a0cca1b2c37519be11ac6668183011e018436387550d8a3f940488cd50b86061e0c386a4853b0dd466f846b012233542e18ccd0306018404782ed01b61b1436386a51fca1d540c3c213002201641e640db86ea337c66680d5003e00940bc80b7018202d4671847308de339c3a88ce0812300ac0c38091017e036c66c40918252061c1b2802b01220a2c148828519ae336c66c829d0af902460c3809086cb0dd466f801f004a00ac0bc845908d611a46748ce70526087405a82cf01d212d41a4c4b11295061e0158ff324aa061c7c58cd8830f33342df8cdb0baa33a42e7818706ea337c2358183011e0184362873f01aa3fec26a83490f3a00ac2be8cd7026a0c7412091bb049617f4313837519be11ac666818300c2023c19c8ff6826b3334030818301aa023c362873f0d7e1b641b28343026a33441b187f88afb3334030818301aa023c362873f0d7e1b64862831f211205441b28363035633421a4c28b19ae48dc1a4418786ea337c674846b199a060c030808f01aa00b4015817905da177c66c80bf042a465435f86c70166335c36c8755063e04e429b8615085e33841bc818707a241ac67343d788e2338a1bac375199a043c66683750ee233541778cdb0e120f5c2df82ed011e05e43cf857d030233622becccd06ea0bbc66d857d06d222622bec3d70fd617742f0847f011e02fc38485bf04463fa466b8ccd06ea0bbc66d879f05da00b400c801f004a00ac0bc8357227647a466783e100c215f23f5c08f017e1c241eb85bf04463fa466b8ccd06ea0bbc66d82ed19d234143f5806106c6437a3f5c0bf1a0a0a9c0048e870e391e7e143828d19b2335c05f82231fd11dc62ed83d68e1311641eb837505da33340168019003e0094015817922b6047492b8cd119d2453c2f085dd19aa0bbc66d829506d202d41ab91e92321135e23085d319d10346666801f004a05e483b80d119b6416c1778cd487af00b41eb86cf07c50f5e1ba82ed199a00ac05980a1043a33541778cdb211e22621bacccd011e0354016837508b211f423b847119ce3384671818b00ca03047fd84d509ae33941eb840b07c90f5e1ba847d19ce333422c818b08e2338c06080d5011e11dc67080651ff6135c67284d507ae1c221bac37519c61b3c6668179023a334417c8e9c86eb00b436783e106ea1b6c6734375818200b436783e30b7e0f8425884d5199a023c06a818b08be3fec0308eaf199e335407283748dbf1b7c02d46e18446225436fc00304191b6e272915a8d9f102c8ad469f8d9e226a2f2d22f0169177e142802b249514e623e847719ce14e467045839ff60a761768218845b1b7c39f870b0db6402c0dc82ef045a083414e9088835f06bc668457d87d6) (ReplayFast.packedGroup 6 0xbbc13c900b11350056007817900da416c66a8ce319be025c31a8ce904fe08b41108cd3035e0acc7d783670042005466d81f903ea333417785e9061621b20d7c179245a06ba0e4c2831cf5003e66f809708b2080c10986350c7233a467181c919aa22cc90982110bb217bc2f4824d19c211e4673800f19ae0e3417e8656849b0fd4060817920a21d3c3b9912f0912337421883b70996156467281ad07e633420e4c24b08b209fc116822119a6096c66b800f03720722116c0c11235084e1598202842346545688268840719bc1b6914683931c3467385ff0ad5061e1fa87ca812f025c0bc8d0d228d06066918cd0815b22bc6664097815a33542df86350c720abc1598ce919c609fc2e18cdf0d9e03040bc87d506c60454894847d19c2339c032836719b61a2c0c680970d8e1cf43a183450c46453418e85fd0772335a08ac04f016a00a41f140ada48a16fc8c48cd702f218d4674827b050a21d408a8cdf08b203040078ce708f233841bc80ad242619ba056d18719a600e41428217036640148c49133199a02b48d98549199d0456142809107ad039e7e8821681b711741f6908a8153337c66a8271018211647f38ce908f612046708ce700ca0de41fa80a881a333a423d8ce10902339c1fa837900ca030422c81c719ae09bc054cc2f200e1d3c2b383ca812307241e7408f844609c405f85bf107a135c3d2408d8b3216f200fc37f1b1d004614985d510e9002e1ba8cdf0122333c005846908c6339c68d8ce08017333400f802502f2002c673808d015233a424080b52492451c068808d015233a4116800b19ce036c00880e719aa0dd466f8ccd011e007c0128f4907ea336484f81150ea61d547f286b3021e1b8208ac37519be0fd40548ce90016339c00884810122333c01690b3079633841b9854b084e112466e40d1815233a40738cd50016339c00f8025245a33447a4822319b102a6666889901a202340058ce7003e024466780a919b242046718011199a039c66a80db011e0dd466f85c3247a336c012916906d60fd423c866f22ee0884670875319a61e7412d925b0c410346046800b19ce007c0488ccf015233648408ce306ea337c0738cd501b6023c48d40a986ea337c0738cd50b86002c673808d01b60044666808f003e009411180a902fa334483a8fe719c5023600880e719aa0dd466f8ccd011e0604046818719d2170c91e8cdb050e0a3466c8cd7044648ec7898ce30dfe1d548bc8daf19c23dbc66e408d816600440738cd50016339c1ba8cdf199a035404680c1017e338c66c80d105120a0c08a8ce919ae1b442e1824c830f00440738cd5199a023c06a8295051e336c66b818905de41ba0c0c01101ce33540058ce70122333c666808f01aa152c67080650302061c674829519b6062482a418783020244667800b19ce152c67085370022039c66a837519be333404785c3247a45f466d85ff051a335a0c0c0b30022002c6738ccd01aa023406080bf19c633640688289050604546748cd70d961d74169401181ce33540058ce706ea337c0bc84d50022030405f80db19c6336405980d105120a0c2b98ce919ae170c44d883905a500461ba8cdf199a13540738cd50016339c00f8025002205f40c48cd119b60604674818720ea338c7f38cd922d20dac6914187816646a2008cccd0226061c66d84d50016339c00f802502f2004467491ab03023df431a80d2830f0dd466f8ccd09aa039c66a808f05de08440088ce9045a401c35f86af2016061c1e383c90dbe039c66a80d50406014434e4187811e401c805874f01ce33541ba818719bd004610880e719aa002c6738091199e0dd466f808f003e170c13690070d4a1d3c8058223042633640089081079a0fd4671426d8016339c0488ccf003e00940bc806519c211e42a5894b016908460058ce70122333c0bc80b304220194670854b0af508461368cd901ce3354047900720160844674828f19ae088c7f0421186ea337c04785c304460842136c0e719aa0dd466f808f05120a0c6748cd70b86018c7f1889a81cf0a2c66682b1050a336405f829119b606240488ccf01ce0394136923e8517002c67382b10516335c1498ce900c6023c1428cd9017e33341488cdb03121b1c3b182d301660354015817920d6160a169c091199e0dd466f85370a961f8467042b18122333c073802d0032007c012802b042a085c2e7904c830312048d4413588f22b8206dc01f004a05e405b80c1016a11cc671400b805604d466a81810522492c09a8cd503020a44666818b06ea337c26d8091199e039c072808f01aa00ac84d86d30eaa036c7fd806300ca002c66b8ce107a20ca42df91bb043a1844183865681b700ac06d85bf042d060666d837519be0354666818121361b4c3aa86cd026a33540c584db011e0ac47fd8279249d0ac60488ccf01ce02fc66c8285236616fc06d4181826a33542ef8cd9017e0bb4666818b06ea157c0488ccf01ce00ac10c82151dea48fa09acccd026a0bbc0c08cda826b04d466c837519be0ac467485c305a633340c584db011e035406d8eaf1ff5060609a8cd906ea337c1588ce90b860b4c0bc82ed03010b4e1ba8cdf199a0354141828719ae336c177869f21350ac609a8cd905120ac4116c091199e00b4015806300ca335c1168ce0856304d466c8289090e33340c5837519be)) (q (ReplayFast.packedGroup 6 0x337c027800519aa003c0bc8ccd031205f466d8cd12296335c05490710fe900460088ce3011e008466f804f001e001466a8271044602fc0bc80ad19ae00cc66e803b07f2005436086ad00ca00247f78ce1041a11dc8a58132806702b466b806b0022338c047802119be013c007800519aa09c411180bf02f20dfc019900700ca338423b914b016a336c14780d10b7e452441e83eb1f0103460108cdf00ca338423b90cc806702b466b806b0022338c0108cdf009e003c0bc803301a20f8c8a580b507c2336c147914881a3402c00780bf011e001466a82710042337c23b8ce100ca1afc36c822308fa339c8b98719054e0d8c05980ad19ae05e40688cdb06be442c176831d06520834667800d0a7204e2068c00f000a335413880bf0042337c23b8ce1044611f467391730e320a9c1b187e3030102b60088ce3011e008466f800f000a33541388223017e05e403181b91fd2460480385bf0e161e74357801519ba0dfc01991291a660f8c6708ce9016617fc7ee82310c460d8c19c909719b500ce007800519aa088c0088ce30d5e005466e802119be100c8ad401580760fe43e540118c66008466f8471009e003c0028cd5044605e40088a0d2296335c00a875f201602a47f040158066008466f8471015a16fc1f18371002a33846748179009e0044506914b19ae17fc0478419086242b2056c01519c233a40108cdf08e205e40278011141a452c66b85ff000a3354047800f04e2088c85d4011801e001466a8271017e00546708ce921e61c6411180108067008401940158042337c056802119be16fc204801519b6008466f8f81011e003c05f800519aa09c426a923d199900560108cdf08e2023c027800f000a335411180bf02f2452c66b8409225216fc00a8f13247233747f7803b0d5a22541fd8ce523c60306666818b19cd02b62049128811f456c0108cdf009e05e492b8ce9011e339c22f846519c633842038fff0c5e44a2047d25719d2008466f90b909ca33740478ce3080e024e2e99166811f00ec049802119be003c0028cd50446116c1fc87cb19c21ab4047918a80433334010858119b605e40be908d19a102a60878ccc8123044466640218042338c92c800f000a3354666802119c609c405f817908d60a7426a84db15e6339a010c3c3001e001466a8271044602fc0bc8fe701520fd422e8ce90042335c035828f016a333404887fb012f401c360909f2016000c089820c804300846668091801605e40c1818b02fa333c6738cd102ce01362a081488043001466a81b900c611741fa800f04e2088c05f9007213e402c106811319990016007800505262954010841122b500ce2048cde80430014059876122b500567168442800b013400780bf02f200146718fff19c201940108cdf002a118c1bc82250c66334c674917f205e415c17e830304ea16fc2e78cdb199a195c0c490070e9e0f341e883eb07ee0fc426a8ce519ba1a0c2624021800a338c026817908e202d401485db0812435a00ac00519c601340bc8415002a339c23990c1016a335c3198ce90bfe18cc30b8836802b0014671800f0c6633a46178275017e43cc38c801182f2451c13a90091ff100160078179002a337c22e80110b7e17542ec85cf19d209d40108005044a334c3ad902f20ae18943108cdb05fa33342fe868b0cae062467386a319c211e42a38ea2800b02fc0c38033000a00ec01c87d319ba334c3a985bb037e1c7c82081f8804311741fa80bf0d5a1acc3a587770915004600a8cdf001e0a640bc917f19a600e411281870d621c7c151821701a221d2007ccd9001e4944671801119aa0a1400ac5db012100469288ce319b2003c027817900420044230845b19d23384144806d0169004666c924119b2025c0088cd704ee494467180c1015a018c803900b11360084007804f02f20054670806d016a0a1c099c1af19b5005666c80970022335c13b925119c6030400a80ad8042004466b81b919b2003c027809702f2024c7ca828706ce02d431a82b900da33a41258ce10bfe1c32010c01119ae09dc9288ce301823364007809708b211f423b847f19ce33846748c2f002b17fc03181d6802300441108cd324a2338c0608cd9001e013c0bc90610392386423e847708fe0db41b38cdd19ce33846748cd119b60fe4032827f1eed00469288ce301823364007804f012e05e400a90610022116423e847708fe334c6738ce119d201946b3827f1fca02b200ad25119c6030466c800f009e025c0bc8cd700c609dc789900b1fca008400a80b508b211f40568ce6802b335c0368835002a3382010ccd700c60304144828719d2336c7ca9066802b17342e9861b19d217fc41b4011a4a2338c66c800f009e05e48308e1908ee3374670803b07f23532007c639001e337c04b817919c603041fa845d002a3384828874f0ee6004466b806b20b6335431a848919d2457413f822d1c320884669401199be025c6718203002233540108ccc8023080c1148cdf012e338c00a8ce120a21d343ae800f02f201344598285103e004482d861b226633a4034827b0bfe1f8466786a3026621e2101c229002a338466f8ce307ea003c0bc820319aa22cc14288750022416c30d85ef112233a2101c09720a21d3437a81b904ee1a8c31a8ce91f2a08bc143903a835f0bbc666402188ba03041b38cdb1f2a) (ReplayFast.packedGroup 6 0x31c04dc03f0109003e2a885570136043c007813302f2105c652852518dd05e604d800f02f232242918e05181106ce1f88e8e82f3155c04d800f026614a42928c7917ce17cc2f68c7f10ae320a099cc3d0a4a3062007c09b0aae003c3418c3c801f154426a8571021e026c00784cd026605e420b849f036632e42b08f630f2a1e6c0cf87890dd63e9c3048b4d06161f140778fcd1ba602045c141b3893e14a45fc85611ec61e545c587891f4e062e1878b1882f31da46524133821e13540078551099613342ab84f907d604cc29981791926067c0c58b35022606bc5728c93062220720d7c0ef024e1b543f7418b9926067c24283eb061a2b9407785f319320e5c6be8dc103033e34800417982f215840c0418787120f920c0c059140905e624f880b0f2a1e4c3c487a109ba32cc242819f0b1904ce1f584d50bda14ca087c09b001e132c2ab855109f232dc61d8ca3199614a42928c070ae2321c242819f0ac2127c2c687a10f461e4c3c4902b1f4e137409481311696331c5c085eb243e33040d583971d19026e33e92190aa2155c04d86931da9026e33e800f099a154427c809b0d2632545fc85230266043c57780ef0bea32b4502813983b636e2087c13318f2127c32f810f0cfe1f9c3d487d9231e04d615d8d248267164c087c5f51959026e2ab809b01b71a4c615409b899a13e4349867d01b6120c04d8cad0b260e5c42c87a70f5e1ef43b58601087e1874038863b0f322a0204dc0db090619f42f48cb30cba165404d8a810c12440430e860121f619fa04dc65d1182222c33e80710c1228140878aef0616002c59f81d301362172087c65d03aa19fc3f387ed0e1e1c8c04d8257202e2cfc086c22922662de206dc67d0c1210ec65685e91966036c32e8a8100e210f43b387e90cfd036e21d8cad056617a4659865d0b2a2ea43b287bf087a181c037822904cd003e4ad88e90aae24bc2a88947082e254427c85290a4a24a44a28485093e15847b1800f0f2a0e5c3c489550bd213744ab400b8016448417540d1960a2c32066ce81197100e60ed803905c103060608225044239f2060ce6f044639aa056c02b003207e2054c23b04d1026e3dc8703040e37e45358226812f1a0c7a340918c5a42f2047c10d0e01016e7da82ea809f03fc1754039900216c2019c033126603bc564403381e203d447c40218156008428b851d188100860558c770156144462240159f1a15e2008d1b10b2a1612007c417100a202a006c2771fd1002e1d483b509a23d12004c64b0c9e08ec0038bbd0661001e11d8618800b037c86e4003832a397a000cccd1132000400280cd227e3362000c0010042117c673800319be1b6c8ba4003999a001422e92488003000c66a8001199a001404f8179023a334417f902f06d20d5c88b8312800733340018cd3036a001c00586ad1fde08340008005016e04740548cd10f4a0da4004400b8006334c0da8039000e00046668005016e028402d915b023a0fac66882f9019a00540c38cd919ba337c00690ed06fe433426a84e30b7e1fdc72d91551d5d000e0038ccd000a026c005811d19a20be400786ad002a337400186ff20163f943aa801100c6019466b91eb19c100460028ccd023a334417c801519ba456c05b9007115e024467390b919be0fd484e81868007001c0028ccd023a334417c800f0d5a005466e8049000600041b4915b041a0bb48584003802a3374002809b0132002c0d980030062061c1bf8cde801f0004666811d19a20da40038005016e002c7f780090f4a02a40c18fe1199e335c0b3916c8013018c030800919ae333c225820c801b0014666817d19a20be40c58ce707f20ff466e90b919c9001e66680050446013a000cccd000a013c0008007044a088c0198cd3037e3352003c005016e333466d8189000e401c80586cd0f4a1ab4050800f19ba004466a82ef0d4a1b8404780210b7e014c0068187112e337c26a9098802300046668cdb0312001405b80070f4a1ab40078cdd013e48b466890570022334a003c00119b63334002809f0136002c03180650012335c670800719a6070439b8cdd0066003c3568fef011e415c66a408f85de0832019c005013e088c10a8cd4801f001400a82f9228d001e0008ccd19b608940038cd505de206a003d24d0003333466d800500023354007803319ba4924005806319ae071c0328ce1000a026c39b8cd300c2333c00382ed199a02842418f8b19b2034c8ad80110d5a1b2444b84d521da337c84d813519cd004600280a1002100ce66680050066013e9178cd88067003c0308ccf00ca33840318cd7199a0014924804f0e96071c002809f23120f3c019404f87f20014050876f2312173c33b82fd0cae43bc2a684311125003e6668189000a02dc04f87a5200e1ab43a780211f16003c66c8cdd002a08946698d2d22fe00ce66f85bf01b5008666692490009003e6668189000a02dc3d286ad0142026c04c800b09063e2c66c80d305fa0c0c0078cd3002329c48618cde801f06fc8a2400185da333466d8189000a02dc050915b023a334417c80cd19b2088c007801119ba43b466f83f5012e000400490d11129004601d801507f21b0435680091fde0832007c005199a080466d80b7001605e426a86790fbe0c2466782cb028e15540a740058042337c008800508fa0302002c0110042))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e742bf86c09073123c24a80b4906f02b425b4825820220923fdc2650ff6099a1abc50b06ad20d6285851d18f11f763ee901e904b03f4018481f86a602d240ec4af0f41206e06f81049017158c4184573893a210480f45638d1a40b219dc43d0ac615a45ee43378d1e2fc2109c33716160cdc1098b4e866f15cc19b833b16312016714811d1d091d563aa90e68fc70b0411587e28ff701040fd47f9839a091a3f5c2b71f811926098849f0c911fa615e88208fc7105c24f8131173a14fa3f0c0ef10f5192632491a2835f067c28281ae8fbf047c037438f82620e3a3eec131171d180e3d387bd0c051f5625287a0855704ec15547d3917a39d408f8de88f97047c08e8e8b1f323a4a26fc66d09bd1f067c181fa8f77470c74147a3850e0baa317c149037202b488b40c98192022202fc05f0c5d01a602f8068896b017c25a443580be10d2356c05f0d590d1e02f83468bbb017c2ee443b80be10ea0cac05f03290a8e02f82a280b7017c02d420380be080a2d0c05f0b411e8602f8afa84f7017c13d400b80be002a3cfc05f1f61024602f80908f3b017c884439180be0e4207dc05f01f51e6e02f8f868557017c155478b80be3ff2267c05f099d1e2602f8d688eef017c7da477180be3d123b7c05f1eb91da602f892a8ecf017c8a5476580be41723b1c05f21e11d8602f8f7c8ebf017c7d740b580be02d2018c05f00611d7602f8f668eb71ed46fc470785821c1a3acc8ad0112032431d47559f02179a3a9c59305a50f061e08ba88ea347442fd46b3a31e1acc3d8474d8056364a181c0f506051cfe11d8a9b000d1cde045884700820232387cbd70f822ff2386c6570b1b017c84345838b1a160a385c05f01fe3ef2384c3f11e011c0e0f7826a8e030afc410433d9dba088478642058582081419e82f28dff145c07885848df7366c1108d8a8deb3adc75282251ded1b8608282ea8dbf03c46a546db80e2096226fc113057a137a36cce611b691b5e091811f1a9d1b5609280c08da7088470746d186121b3e32a84f28d97413c17b46c987e237ca363cebb04463aa2362c23f06611b062538f688d7f1a3400746bd8c26186414791ac85eb1a3417a415994f2287203ac15900e9054e0a9815702aa36020a9c00102a63472034c06923890566412815902a633fa312ca730c4a2b7a359c7171c611ac623b91d31f010dd60bb857f029d0b7e1ba80f705bd136e32f84da8d5f1a3450246ad97823b3225ac657086b12d42598030850710d41418cf7087238fa031c06300ca3c6222ec45d08c2116c7a646a588aa43aa351c00708f6441a34fcf690cad060e0cf890e82f71a7c0bd81831bd51a7e7298dde830b169c11c861482fb06140c1817d0312393a0c2c69f02f606146f7469f9b62376a34ec23b04cd19de25a80e88c5f01ac89a4627979230341cc8c2c8c4b2bbc2b48ad88c372a9c65646078ac615845f3453d8a7a3dea300c45f131a07640ed8a228bcb1794280851716591796590850b164d178668880008bbf319c2888cb88bbb3d7476545d582ee1554529458d89aa298c2828bf68b0b0e7482592268b07298c5f2851b18ed16062cc85fa8afb164442c457b833e14443c8457986fe43da2b9c33b16bd15ae23d84268acf047c6a84565920a24fc0778ad48a7b43dc75643238a7a0c8a2a6caa1122203dc5b4454b809216ec83c4549836e06d4777410b9f42042a2a3c93d01e203bc56945398ca6179a275ca1309c71a3c50143038982466c18142dfa3360b7a26ec64f0caa178a072c0e50299136e330865b165d135e63b84c58d1e3222245cb0f0cda2d320cbce81194906360c6819686cb198c1b2400f8ab2003a243c3110df5112e22e90be82df0acc13241638cfa112a087c16f021d04ce0b1813288a3032c2284475895a13aa239c4791a6911963328b9888bf0b5c53b444b8cb6371a221c59b0f1510fe1668abe887b2f6c5f7856517d110ee309861908fe433a217c0c721d50d1e0228fca832f0a041a34195832a452a026c19701be05ac026441d851e183c87e437986f20fdc5d8437986f20fec1fe8f4086f30de47a144078c96194c0c344038522086a1f9c7591ec10fb63358e8887af102c6ae42a785660a9c0614015832600521e8d0e109e50f3e1608fc4879b16446fc43cb8a2a370a1e4c5f3076d0f0e36b878c871b0e7424d80f110910de61fc8f4e86eb03dc260437383ba44c21b5c2cb01ca446a1b2c5950c3e171a1afd1d30cad0d762fa802286af145c623434997a230cc5e98509188101be0378a1b19dd0d162cb885286730b541c44333840e044c17b41af822606ba18fc21b05220caa183c23f03a10c0e15f82de85ff484417042f987761a041c242d385821f6215cc3c309e50ac60ee87a90e4647c42d742a7a07207da151d0870c310a762aa8eb482072b0c2d48fa90036040a149c2bf18a10a2e2ea9156850710d4717424d849a0a0c4ea406f80de286c6fe82531c2d0a261c483e0850f006c0158104850727041268395138d09ee07f80f90b4109e602390b684db0ba48a8424d937e2702118c8ff01e203bc567422f818e0222116c553085e115a109c33706822e42108c46f084d083620490ac825f019409741ad8132028c0d6420381c648220ebce890f7637e20e3c0bd22060caa0dcc0df029105e601f91b68267037c0c78148821f) (ReplayFast.packedGroup 6 0x3ac0238fc3020a038422480d501be19640be8053173219fc3f3877b09821a4c55e405380c609fc13b84070a920164029805703c61bbc34c87a5078a11747a745ff8bfe25d42ca8972880f3b641fa8ed083fb1e8c10c84fb0a6216f4329840705d60de44e68731115207f41108ea71a5e094477747318e62294249bc483062214c427d80e30bf6202c49b896306de0c4429884fb06160de42eb8b81173a0a2249bc3110a6213ec071893712c72214172804703f20ef249bc3110a6213ec25b87a3061640a440580e3048e120c44285fb0a620de42eb85cd1f0213ec62180e1007e115c29c824d1fb23b2478b82511a7914e6771822107f23b22241c3110a6213ec07184b70f460c2c241863906de473429c8937222e206c1a690ab109a30747718fd8926f14e425b830b0f4618e41b791cd062214c427d848301c6091c4b185bd126e194c17590ab183a3b8c4b24963889e3f0c44249378bd214c427d8639061616f42c7865305d642ac60e80590bff25dc4b5896312c225a44e28ac88a7312dc18587a30c720dbc188853109f62f6c0718539058a445c42189d5069a42ac194848d183a24dc5cc8a43149617fc5224539862214c427d80e30a722fd45cec2e5110914e618885fb096e0c2c3d1863906de47343198b9d0c9e14e25cec311096e202c07187a3048e14c427d82eb215624da4bcc047077924de31c8c1d00b2232e4b8897511962e744b4476192f21a3c4b740e3896e1e8c0b780c301c6031c1b487612202394449b8ee48ec3303482140e3896e030c0b7918d05661e8c625903d058a445c1888329215600fc29884fb2202041468a80e31b52345c88187610d4a11ec2a7837906762734641cedd044a3cba5fad0af08e20f9c2f481f88db317a48b345ffa02a0f0225bc5ff190612dc628863b1f1a30b431845d18ba2088c36c45d19b46046470944b78bfe320c31d82e30a5a174418885e90ba636a405681f9096e154c40583b706f117fe62882e9061614b42e8831109f618cc06790431eea02bc06c8c4721fa154c6568b9906761a4c7ab8f5f1e3617fc5fa4cad80b222f66af88bc979b1a345e645d18a5a320c62881ef03ce07b418885fb191e44042e885d305c642dc651c3791015323e86c9043185a099c0c78c878efa0922641c36d18a1303622980d895430594474469f8bf619ec55085b9181a1a7a637d1db1e59314618882e909f614c44424c4f8d1e284a623c4451d61311660e8fd8887b10f492949cd939a1a344e54c439e060fe47854337866e2ffa620c207179109fe78483f51e1509de13b827f04fa3c5261dc02d003a041240dc2c5222e210c023881a9867438c1118c2f9e060fc47844c2d813e02bc0d44c0da0da0b1425a4bfd87c20de2425c5d306f1181e2eb83891f0a0a2221ec5d707110cee19d843d0c0e2fe2384c84b231d00de01b83f907ea3bfa01bc7091e0d00d601b803500012fc61f3837897d3313c1fc83f11c712f7628489f297b70c2c5ebd06d00b92f4628d850918ed2f061858771222e01725dec2eb0caa134a5d8c11313e52ea60898b409747276420b89f8973b03c4433c3992096219a5ccc34917ca249c5eb8bf7162e067c41d80f117352e4665c819f12b9250e63b819f12852e3e0898b3c970302cc7fa483f8b2216123cec79d0ede21ca321c68d13b50ece32184be874f44c4657405b83de0bac02d8653074d016e0f7883f05d6016c32983b296bf165430f8df8969f01ac6b14765a32e1d948f280b49697079c02d45ad8b2616b259ac639165f05e41354b2585a208dc590c331127206e258cc1db1161190616c86410cfd2c362cb8dbc96170ea43bb4afba00a455c31d4af385820cca574c0ef05c10b4e24e82d295cb193c36783d30eed21d607880f511ed197e2cb88748917197c245412b85ea48aa030c0610255075e33581d6872319541c840118c3e004223ac65108e91da66b68768850b0a148d9486d90da473a07dc06701f51a6e13f869a8df3062437c4ae184463baa56fc18f0ec52b662e984ee957f19d43298abf0eed2b4e1c28acf808e0efa1ecc67507b2129429184f29593126c1608eec957f0f742f34aa787ba294a1e7c341079d1a1628e8684954307ac3d1426184c244da535c51d14d52a6e29191128c372ba430d4a779dca469c09d911f016929ce0f6807904d521e643c816e94e335946808d131c95271632e89c494d7145c59246e198c2143c65941f9805e00b400e81f90dc129561d783a30eed294e25784f2947f2cfc2878b28943b068c1b78a1b833213ba506c09f013a02840d283610f3d2756057824313a91e8e16387a293ab0d3c8d349c78c8616ca4e2c65f0cc22caa4e0c693195d26fe43c826492b711441354957818e099a4a3c3b5075200c24a2c1311f9124fe1d482c7104924f6065893a92571a445f34929938a273248dc67d1b392446057834f191d241634688ff8d262cfa47cc68d11831a4c50248bda0422842457c68d134522b629984d291371a543498a3e9133462444c40e181c2041244cc217050a099244ac5230aa2222c27848938b323b0a448d1891ea61852445c199191921ee33c8ede90f324ec13348758b3614f2246c493091a02d2436c5170a16310a42ec02f003a07e242cd18922fe099242bc68d10a71a4c6594849894a13da30dc61b191520f60e786168d83)) (q (ReplayFast.packedGroup 6 0x302c3d18fc3036a078c1778703011a090c60e896912de259c6c2896485df078c1268f351c663c0c17785fe8d830c44461830b0c861e8c0da831118163f0c00686730d3f197c2de467383c60934719811d1d15190e0808851001a12941728bdb06221e841c046078a3e146c50143818bf613441c045d78baa0dba2cdd1531c8510f65a6868f1679100679683f51e550c1667d811d1a3d09de2bf823f234d053e2b8833b1c8a04646eb400d86220032026c5590ab60eda006c00d009a15642ad8023076d003602685590a5a003402685f30045003613b804d0aaa156418882e30bf6003420083790b9a175c2e986570712440441b400d862217ec13b82e3101610f4185804d0ab618e431983110bf609dc174855906920c1400681e703da053c2cd88fb06de125c86c80b30492099a2cdc55b0e22327c5c08496829f0ba41888af9110900362ad80d90b7e15641a48555015a449c2bf8375010e053c1b490011ef238ac059845920ae30bc6198057049a003478b43058b6e221213bc311009a15641a485fb04ee202c18283790ba618ec263c36d11090c1617586530c9e195418885fb0c6618e42638305072223ec62344c78ab615642ed820d03c60694255c24d160d0e46329864f0caa2f6c1c88305062b05cc1b74277862217ec5ed830b009a15642aa80f904f60b9413b880b06f2175c1c4831484ef05d4061817101d617ec2ac83490ab618e41b782770afe202c0ff8c1d00b225a44b8886712e909de716919503c609345c98fd8836b09dc0be404d97b60c4402681b505d2131c0d884aa898f07ac2dd81f30d3d12ae0da82e305d20c4402684ab009217ec2ab8551098e132c491894d214a36a415984cf2202474422880d9191e052455044ab8622202c18885fb036a0ba4188830b009a14cc6a484d30c9a19440df864306f219cc88081b505d2013418885330616134c2558d490c9a19440df85510b360b8c303814d0d8106fe3e781bf02fa410c36c46c18a66190c1bc867307c218ec7c686fd1541190e31992530bcd181e48886c08b3719443268e2d232a190a099c36f02663b920dac1b508030c4440543818bb2166a0dac311036206d402684cb036a0c2c026855708020e0415980c3085e43ac268836f013e027488b83608803006c01784d117810e060da804d10a22f6c4a383110bf601342ab81b5108e0c2c26882eb222e193c329838108021b6432182470c0e0f847c68884880310042d04381908e0dfc1c091d1048e168430386d9a0520a2c31d46078bce18d40f18c448b4318cc06c85e7208605f20dac311036201340da801b005e2f0426681b50b4217662ce85bc8b4306d400d804d005e2f041638311099217ec2d185570aa200bc32b86590bb2175c1bc86390422078c8e886d909d506d618881b1062201345ed859b0bf612a442881b5018614cc269810105ca42ac3038378836b0c440268bdb0b3617ec2df84a910a20b5c29984d30aae0404172808b0c0e36a42d083790cae18e406c85d92086078c61788a9036a1d1c37b86f122de22ac1f88b928ddf2ec42ff46d98cfe1f9c3d486ee8b3716f4329859b0db11d1e6b3820f04e23cc203ac075044229c2377c68d1412284462689da8953195425486d9904a0baa34fc75d11591a661fe83f51a7d190e31487548bff22bc4d04583980a1a34603454994ea28bc51d8a7f14da0e3c47845318b862f220d8c1b10b050cf64e9868f13b50a3628f8bdc84a306a40678fa48363298c5e840d5979a2f3a02dcdfb1c1a0944676405387fa0fec780404d80a606c418587a3009a0354188853109f616dc3168629051617ec33d81e30b320234031805b222e09047e79125188903561b6804d83620c2c02983110a6213ec02686290cf617ec2cc80d50119013602981b10f4601341b783110a6213ec185817d03c62f6c31d8549110a0a3427d85312156030c7d1834f1fb212347e1808d049a2e4a026c05303621e8c18884fb0a620c2c0be82b30c6a18e41b3854905e2445c77280df009a0414023808d0bf647447c0854506f20cec19e89cc8363014c628830b06222f6c171836906da14c427d85b70c5618b431986290516459c2fd867b03d607bc0f985bb0b7212d41bc81b10bfe45843be818f0d3d17fe1b1833b1e7a391478682ef1c8d16de31d80cf096e311c88785fa8a9338b446285fa896f18a48e88c470c75016e02d842f0e05120e32189d888bb2f3c3478bc6878b185430b806d0b19038e1038a7080a712dc3d180e300a60f1416291171036210c4ea88a503fa0c4406f904304861d1c29884fb020a02cc0f1801d07c20de44e643c580a6038c25b87a30616091c296831109f60db413b81e3078a17a42ff8c1d1fb6031c17586a522410f1627d880b11963074063822f0106114c00e80431f1a2ff213bcc2d0429014e07184b70f460c2c188853109f6014c16291171086037c082803f02fa07f41b781e3065231120fec2af06ce090c195417da05247341b7405389060c4429884fb01c612dc3d1830b048e24dc2f4821900a618ec36c867b02fa078c4c889a51392270c4b2822b0226387a0f1c1e30442088c75c41e39df20894753417d86f216dc06ac88500c7011c0704053862214c427d8885062214c427d8937056e12dc18580e309061e8c12385e90c6a0d9c0fe85b717860e4c10c85ab05ae) (ReplayFast.packedGroup 6 0x3542718011124a081c48340118dfa074c14c80111dca04a4038800104b21c54374812102b903565268207145100464e6855122c6035453e800f0b061a3400840e58e0a1fc433f883080c7002c174800d008e16ec889803706220db42274047806e0c2c00582e905c60db4188800d08ea0acc31a85fb0cea2b4437e836d129a011c24985e70b46167c0fe8535101625340568551029a0552023d1130919002e188804700c62f6c005853500c60bac023800d0c9e1b3c2f4869f06fe43dc6394063808e00dc1b3836d17b60c44185800d01d60b9407287a302fa06fc2a9853518160acc31a869f0cbe0e4c224806322ca196419585cb040627e44d789e711be15ec50142038cfe1f9c3bd84c11b3906fe006831117b6011c17280e50a6a06fa008cc01162e30245f6866b040e00420fccba3141d06fe023800d06222f6c17280e51f861a7a072cb0d0701011e01b836d17b60c44185800d0bf619d415982af0c6a0adc02382eb222e19544058d03157e11d4044804b076e154426580e5154201643034047806e0c4431a863905660d9c2fd800d0cea16fc1b68bdb06160d8c17284b7008e155c29a8c0b0f4609e40fc81bf0ca2080c2f3803f07be08b471682f1063a16dc4e685cb9152088443245b78b36310c29c86f90b433cec1fc8f34896f40a44598dbd050d011e18885fb001a2f6c461804689271734274404785ca011c246c1bf095a15720dfc6751f2e13ca023c2e510a204043ea4037801a2f6c02382e3037e0ba401b85570b7607bc0f581f306220c2c1af90a11de2154c2d08f8d092612347ba84b6891b428404e80c70aee1232249cf8d185a0da46058493088a18cc03485b70836172a23ac557181611d225bc083091b115c89484ee88eb428444241bf806e0c442fd804705c60c2c00685570a6a06fc2d084b70c7612342e984ef032611d225bc3110bf6168401b8f8d185a0c2c02381bf0aae302c29a82e90926111431984b700d21df42ff81e703da323a2ffc0870b97174445e45a1862200dc2ab8c0b0a6a13f402345978ba618ea271cc41162110a63c4871086bf165c1de4037806e011c1718bdb062200341af8c2d1f1a40042718535181610a40f981eb0b720ef42734429808e138c17482e317b60c44185800d0bf610a40f381ed2202172c1de4429876e415c1b4885d045e10a44058c430b42088c63744e385c6003427185b91b7a139e318863a89c7003425282e3062217ec246cda90c750d7e02382e90622113c023835f0b7607ac01b82e906220c2c0069113001e06d42ff848c8023105c008448d8d1a138a1afc04705d20c44227800d094a011c18885fb0cea0b8c2a88dbd1b52173431d80d91ee221220aac8e91a120fc46838001091a05546b54037808e0c2c2738c2d20ae3e348008369006e0c44605853505d20b8c006835f03e607bc2dd808b0aba12b430285d1139918161bc87f300b216862cd900302321b244c944e7806e011c1748311089f302c30243bd9ba22074018435f8bf619d48e8859f22460d7a127d1291a66443a01bc00d094a011c17183bd0b32195c0f781f3011607ac18582ef1de20ba418885bb2246444c2a884e909ce00dc2278c2d200245842d089cd01aa1cc412786c102320004038843912423712360c6c119da088c67846c180e210e44908e34849f1b0408c80011b66093c6d546c199f238741278e228b432fa408c88191b820fc46e4444f86de3e8c30a86330d8210765f48119089e123201bcef10b4240042db88a5083a00dc06a833d8db20a0a01bcbe9006e0cf411186dd07f20fd478f433d867a1b6608c86c99b9e48846df45a18b421b064e685ff8bfe04640908deb044637b22ffc5ff1af2088c6ba45ffa0a604741118d4a8b43113c24681190d9237c2246cd7d07e235fa227c121023a354c1f88d54877b011c00682e305de0c442fd42ef8b3e36f20f0cf251d92078478b413380e2105c450404785de011c2a983110aae14d4006865f0b7a0ef4227863b09de3ad4808819306dd011e006804705d6193c18882ef0aae14d43678133077b113c00f863a82670c441778bdb008e0bac2ab853518160c2c16381b503c6445c006855302660dbc61685fe8267302c29a848c808f04cc02385a1020a00b41de413386161b0461683690622168429a8c0b0f4606d40f182ef0aa604cc2ffc80b0bf61b642298633088a030c0e785fe8d830dbc18885a10a6a302c18587a3036a0bbc5ed800d0aa612360f185fb091a202c36086d9909618ea360c4530926030c25b81ff0bff30743b0448d8cea0d341a78c8d091a11d456c863a8b43155c177cbdb0622003417782eb0c9e17fc29a800b0b423e3480085510c7617ec2e988490d5f064c80845a186220bbc5ed85ff0a6a002c18885ff0a6a132c2d046438d5e280a2d0c3110bfe14d417782eb0aa20c2c1b782c7036a194c327800d0bf61b0402585a10c76174c32145a18b42032c10646c185d62f6c5e0864f157e0f74321ceb5109117fe17782eb058e445c188830b001a17fc60586430d8230b47c681b518e6078c0c987630e06090462246c186220bbc2ff8c0b06de0da4442464398160edc0da81e3049a370c08c8e328bff003417782eb0c9e19542a885ff06de31cc0c98c8c8bff193c32a888b18e50bbe18888c30d823e34800810f061630b41b483110c86))) (q (q (ReplayFast.packedGroup 6 0x8437841eb8aba1be4175867b02021d6c199860303d6142c1d3850509890cce19984db0a921bda3adc4c90e191d1e7268a668df31b3c18c46cb8c660de2358c06703c61ac2359c5cf10e517362e68eac8d63307440843f191a60fc2342c7cb050519ce2fa8c0a8b7316e443941478116022400c81468c071be430146078db2090a301c9f30a0a280a2d6c8df13b201c44bb45898bce445a19fc41f016908ae8c5822a8537180c8c7422ba48e185a0decf83210904be4d089d9140e27cc4f38a0f05820e7435840dd81ba2c745938b411692220c59640dd8cd20b0406e8cc51976162464085ad18bd03761608669040e19cc2ca86070d0a165410382c104561a640ec87470f4e015402886b3037a1cb43de86a105360fb417b90f901ba0cfc097460798b631f4303849b0d9519ce61c8cbf190a19cc6314261808209823aac51716c91b7e4f085170dbd02b605688508def1be433f87e70f261efc37b897512de259c4b6841712d63d8c4b647478cd6081c45b8e4c8e632b3c90b82ea8e2b105485a435596ce2d841aa8b7a8dbb1b74498849f12651c3e17181e28e0b17bc00547038b26411c3ad46fd8d26309236ec49d09362502364c66918b6281c4a98cbb18fa2d0410382c11076181c3bc872d05ed1a6e41c91008cd31a6c596866916891a6e335866d19011a165328a57145e2a245368a8d073a19ac2d6c49b0b590e3650189d912ee27cc4f388df140e067c1c645498cfe1f9c3f287930e5a1524364460598c6331441f8c3880b72df4584805b16d9138e65d8c7d1682138c10381131c1915262a4869314f629a45158af31471152633f87e70f520764726918f1381142e3028c9716f604c44a943338a921a6c36e81d9066507ae0f5868503b214742858a688df3147428589ec8d931a4c36446f7a43a1a4c50089d31352468c4fa4291a00a086c14886d88d33076434c8e4d0b11016e089820700b51b7636e89768de31a4c36fc9fd13a60f044f046dd93f2283c46f89f3134226bc3f189d88db330b41b746cf8bea002a324c20702261b7a1d3c64914fd07ae3428693074e463c3d387bd03d6142c5348b6b234631a21d3c50b18e90cce1d385490d36192436786d91d661cb436e8b33193a2dc463682c10cd60cca36ec7bd0f0a1b748d18b1d175e305a36ecb09175e2db236ccb7f190a2d244ac838f1941192663b8b77192232d44a7864918510e9e4e2867f0fce1a4c3d487930d92463c1d346c9984631c46548c8b16ea1b244a446cf93f227cc4d088df071e26ba364c13123251b0662a839d18511ac633687d68cef2e3c63b4141828219da237c46f0e1d1a7e038885489c7138c65f469b986232fc5bd89531682325c54287e318f91a662d9915f0b223312339c5910936203a327cc29163a305c2818c1e8c0f2ea463e46059956325c63e85031681051e04e81468bff185430b85a5084d179e902803f0151176e8298d79023237b22eac5e11b11174e0488614884b00c421282a28b8f16442e345c58a2e127477641a1833a17140d0894e87e33a0c74d8e7f1d223a2c05f83f10d3517160ce89188367204c1fc81b28b6f02bc12189388b47049408f8dee8b2f44a48488612843b02cc10e4305860a289a037c11900dd124e644811316990c1618288a904a61eea1c0d129070200bc2494583987625e21afc58307f60d7a2c1cf3307ee3cd2274c3b51615138e5bd822b150913066318c5f0c3e319a25bcec5170512ae2c885c5225a16ba249c5a506e903460688b6e891b404427740d181a20d045828b5088eb480c132446f88de316c1ca8399186111be1cb8399181d06760cf819d17651086328911d0eb90f1688e80910789102e79d83f51e6d0e46329893f0b790e061f18d33225202cc41e43759f9e184a1afc3f11e6d09ee32982590eed09e68138c9884ef322463391a512b909662108618845b1b9c106c68d01b5080e3478cb083e704ec0cbc34f1dc9033674080cd032e158464441eb8a16147460941cf8c9e19540e741e18d1a20d20e7c4f1081613da0dfcfd706dd05761c484f282ab2b2c5e940e581ca26a207fc9e9136228144fd857b11c1039602c8b5881ab23e4275405380a6310a023c6931635004634c8d40801b31bc1fd83fd1e45002e006855b0015003600583110046002c02680110622002c2ac85351816003417484c6801b00441858311001a002c2ac853518160adc157836d008e0bac40586550c9e340c36790ad188614e4255404785ca00340058559062214d4008836717b60acc157804680c705ac196404781fe03e42fd86390c6a09ec3d083bd04ee202c1bc86b10bb6073c6f040118016004418880228023002c02683110016004401bc5590a69004618880110bf6165c1888ca28023002c006801111f642b47aa84ee80230da400880d900160c4400685fb0c6615548e880370bb608342e680cb008e0b8c1748dd102ee17548518374808f002c2ac8311181619ca01bd1d100160c2c0068391006e3f5475691b8806f002c2ac831118160d8c16b82eb215609ac2bf81ff1016078402c824c8023002c188800d08de474c2fd85550cea13d4279400b806e0db4188800b05d211d401b8311001a2f6c00582e3008e07ac0f9835f06160ba41b3836d00c616e427484f90c7216ec0f781d3053214d425286570cb210744e680e5044e) (ReplayFast.packedGroup 6 0x1f0a11bc0c3056618ec148823702ea0baa148c0c3019605bc0bc8085222e0bac00d84dd185a312a142c63b21561044269427f84761cfc197903308f60aaa128c16f018605e404d84c9220202846d480bc846f043406182c702e6312a086c0c302ea445a028c68d01b61a340ff8051061608dc2ac825103fe0144346845f24461a4c460895100e209fc3d887170e56416480d810c84ff1a4c22f91310f2e32cc2f7856284a301441859158846f08dc22f8251182209fc3d8872b01ea0b8213fd1310b6a30dc1cc85ef179d094611b922312360e7407a8fb8848f145c1bd4237931a2b545118ac7073a20bc3d787810a2e0e7431f83c080a3014438288f9025e014411b82f50d1a488c3498aef18562cfc5db91e10e4e32dc3898e2d0452156482c807112a108de33e868d03fe367428b80db04571a4c1e08661167d01861ce839717b1014647c8061025e19f4346822b17ae1564028911723ba0bd4911885303b21a4c482858705220e9c615422b85ea19f434989050f8a32cc22f87e880c32ac4097868d00c21b7c50489e913b6143c1e040618cfa2b34346812f156219f4095867f0fce1ea403082c9186d08161bd8af680c70b1403141ff825e0bd20f5c3c71a7d079601f822a836f1a4c6354163a40e02344498054825f2e7c2fa803c821712941d4887a807b00f428f856280ab0ed41d4879c807b19f401185e9007a0acc01e810b00aa0ccc070812f02c6196c32e885282c719f434686930f8a161c3f08b78825f0db41579133109a132c26888848217042c19985bd0c9600f41b38651050a194c184410b81c2042c01e867d0a6a131a01ec5e9007901ce1de80310caa0f7427b403d840a0154199803d025e09ac0398c4b0036176404284511f4904be13582370c9616f42288fa521d500f602a8073007a0dba039cc2d1f1a4004273403d80aa0ccc0db81e5007a04bc070867d03d614cc0b18c1d00e507ae1a983010aa2129435f8c8c83cb07fc36c8244836f0d2c90f836f031e0942039c67f0fce1c8c34688f3147a3e7c511403d807a19f4011403d80aa0ccc01e826500e609aa05dc34b0e2101ce039834b046e192c2de842f207900f602a8333007a0b2c1a5913303d60c2432585bd171a181a039c58b189630b4124403d8cfa14d402a858b048e01541b1812f01c2041c2d58c1d11c600046ca8dad1b6a00f40db826f01760a9438e871b0de61adc0f2807306f60e3211bd133046e0d2c1658899061101561999207011a166402a83ad07520ed43b7887314c617a402a827f011a0bc426884c684ff02342cc827f0e6a18648c483330b32015404683a9240e0ed43b78873075a19f4299840a84ff154402ac0550cfa19ca02ac5f5066619f402a835d08d101562f4808d0cfa14d45c68599112209fc02a840b83c623e213fc67d06ba157439b83330b3202345c688910b2e14d4176834b243e151488786350c66078c4e6827f0802101c2058f93002111a62cc808d018610bc021903d1cc60bec1808384874f01c41038d20871b1a4c52f437b81ee216c8fc867e84ef0acc13b80c302de08d4875842f013a205a1abc0f71082450a1aac67d062d0cce33e80e1062d0bc6265808c84ef481402180a8845711d404d809f0491081633e835c83d746245d041b58cde18ea0a3c30b0c1104be0448d170eb1016e1858b9e80a303845cf800b0d1a23e4028812b00b6296458f8c110cc2145c33f87e70bde1ea47268c3680b704ac346812f0cc2016c6ce412f921a2ca406ec6ff0a2e18f41e04061878219fc7b6835480a30144070868d0d2630ac4828b9f00160f64346852311f21a4c09588e9150232cc148807103b2081c7538d21045e0494735405b8a2e0f02028c6f900a204bc02d82c70c12002c347812b109e06d433b8b3d140607646fd820714dd01561788a7c80a304bc02d82bb1706257461e8a91142601c402a805101ba051c2a881ea80ab04bc4ae8c3d152201c45098b8300b60aec11580519912319c24d8b4d0cda2574249827701e220ec28087790f061cb43c286a10dd6081417b84e106f6057c0dd846900a20154030422b80b6194c27485bc825f016c0708b9f025e1c141638219071a136c115868d06ae19fc3f387a90ef60d541e0892f10763062164ce4d14b108ae3468c5d197a282463f89550c922d0a097c05b01c20b242a8814d0d1a1a4c095890511d223e45bc8c93150231e4098812e81c31b3c5cf405b80b608ac1d3801905d60c6400586cf0bde022c19986c90cf603ac070858f004236742c286e6874f0c6400585ef04560bac18c86cf071b03ac26d868d06ae19fc34987e70f521dec1aa84ff18f10d566308c5d0e8e27a2115c85100b503764ae8c3d1522124c06e822a86672c244878b7b16da28ec5b089af02260764115c07119d507ae5c1895d194a124c06e81311bb9016e02d8705063104be0ec81131bb903766618b891521016e33d81eb05d603ac8ee85510df208ac3d18c3b0432091c2d4865709320ccc09784e301ba138c334886d14b617942c8805b0e0e1a6206ec60501ba0d52097c9f313ce26bc280812e86671a3426d83570cfe1f9c3bd84bd16d231746328753165108ae175867b03d6154437c8ad30632002c3d18c3b04320ccc297802104560e32199c7a30432002c26d852f00420ccc115c1e305e218e411584128667)) (q (ReplayFast.packedGroup 6 0x53c00583190d06002c18c85f300160c64068906d004a155c2a880a70132125c17c885f110e2224438888d055e201a012c0990146069c0128017020a053e341854c81a305e42ac852d030e0344005831902f2156c2e283b705d20b8c0a7858901b20d245ca81671109053e068817905d20d242aa814e830f002c18c868301a2002c18c81790ab617141db82e905c6061c2c483490b05061e00585c506b2084c068831902f2156c1db82e31de21a040c3834913663cd477e8f3704463c7413086390c6a34ec79d8f3f087214c20bcc00b06321a0c06882e907e10346143855900160c64341800b035605e44428179222e181400580d082f30a1c268850f050e002c18c855702f2036407e810105ca34640d586050b8a154431f82510d0218e42648b950eb60c143fc835e8a1f002c14386050632171417c800b0356221488b80d085f30b9408085890aae0be21afc05906bd03461ac85670a1203421afc5090fbe25aa143c60500161714143855b076e0d24296850f1a32036431c835f0b0716b4442435f85ca05d40b8816b04d62e54182c359060a0d7a287c00b06320de42c483e705ca348c4424287850e14b41f8c00b0c0d0a1e30285c500160c642c18c3b050e0f9410c862f03560d2429686cb0a1e078c1f8462f85ca14b42c4863f08a618ba31fcb350b1118be31c826a8c4f159c7504607835615322b3c1230acd01865ff8061179d098e8ca900504c518160058b8a8bcb227421345e19336044c4f645c5801617cc18c45ad9a4640022cbc5b70292210a2c7c09f218d16261bc8681030d158e3ae84d28a9b351c44245499b0204646fa453b8c1e18c228bc5f50255144e0058608851b0f1c0388d3e83d7272c50589f30b5a0a340f5450f8cde18e45f8450b895e395c27b84790aed054e0a98e5502a6342c6b744ffa312443419544e98ede1ab20f4c59d03d216f2273c65103e21d72271cac31a9113864ab89be89b73e0c1bd44c7867a276204ac2cf0129039e10b874d01cd12f67d981608953076c0ec8a1889370164557448b800217841298da688d304c480e445f8f8a03d46ce440b8d1e15921f9c26704d6070405d43dd872e0fcc2be43c18aae0eec26943bd8b4a14f21d3cc3d073a319a183c5ab0c4e0e74183437b839a11d2101c20319910cfe2e98091047a0cfc30942f181221a6a169c0af016218c2148c55b008d09d65cf810d808e1564086868d044d04361aa800b05ae011c2ad810d03a617bc3468ab10cfe1f9c3d4913110a5089e28b8af0836f1d7438640bf805e4832047c51d0ea9011e5cf868d008e198447f4047808e023c0db800b0cfa1a3434989050aa6281464982b30922440430e85ef1966164438183cd24321ed42ab80bf1b3a0b4c5bc40bf80161244880862b231a08ec05f9034811f06dc005868d008e1a4c48285ef15022814659849103b216447268207011e1e9c11387b30532244c1e6420d8566124414841b7808e155c8ac868d008e154c0db867d0d2636741788c950a3212742f78a0510d21b820dbc90d147e0dec59440dd8476441435180bfa2821e22023c5ab041a19f43048047036e092c00583630cfa0d4c0e985ef0d1a2ac406e85510d2624144748c95140a22fc65982070b2244c404787a70f5e1eb411387b30dd21fb405f83cd0b9219fc2358275024604947fb812d02b506de023800b06a61db434685ef0cfa2ac40e9869311d22a04659807122621eb43f682e90cfe048c00040dd8cfa0372003c2c5047644440038939005a0522023c3a7036e0ef41d3835303a6011c15e88210dfa0f043498845184d0f0671691d10c5207dc11d823504b6475c88085ef200203641b0903c808f0e9c02343bd874e1a3456343a78d1a0d4c8ac81d30d26241415e88b110421c9c65987ad0bde16d41cb8bf885570b4415541e583ca0ab21c7c5690a750e361ce84be86a701445cf432f8a6e13d2183c39717a90bc633e88e906f63672164c07119f50abe282838e8557169c183429380362d2a13fc4d5091509662d2825884ef129444a42518c5e052a11bc2b310f100ce0a8803284571c6439c834283ff1a342b2413d81de1f7206dc51306f501fe15e82bf131d0146028855900fe1a3408681ff1182036c0ed867d1b3a48641ce80f50f6d014603f868d021a014409788c1027a0bd40ed867d04a20afc4229218827b04bc17a867d0d2648640b780c323c208cc1158b3e80ff1a34086805103fe04f403f855901b6230411b8250827b1a340ff810d00a20acc0b78cf5045204f42a88251118219f40ed8fc90d26161c0988c9484a31a4c5bc413d81b604f446082378cfa076c149839d1b3904f616b89b10a9a2da4054c1db073a3eda03fccf501523c44033807f04fe1e2435186530b1a04f48884007800e1a8c213422b8696487c81e8f8d15bd04368ac800b046e1564185868d00a204bc086855505ea094428b822b163e2d8c6108661058217142f78591186d09463498c56846f456402882af04a209dc8c680c302de0c2c11b828f1ca20b2400d802f169509de02882af22b20944185800b055607fc8c680c302de0acc3468277046a08e425482850c3a18a416484d309f219fc42987ed0f7224141e688f88593043c04d90932079094616291170b120942157c1ff0cfa083406ecd9d01ba161a155cab107b2136a148d1010c3a) (ReplayFast.packedGroup 6 0xadc034814300a2155c03688fd0d1a0812036c10703ee045c03681ff1b19045e73c8e0b022e36620a1c0b9226608f490f834b007a183c0bf82cb1a861d7c0a18d1b027618448f7830b002207dc11f830f06c610b40a9806d1dc205dc43980cc82ef041c2a38d9882a715141b68e7102ee155c083815282ef109c561817682ff18ec3c5836e80db0c742fe82ed00da0a0423688bb0d16293a036c281063a17f417685451c1206241a187410e8601b423584611da63b6c22284f480db0a04165862100da16fc8c584ff1b3d02e609d9133007a183c30891ef061600440fb823f243e0d2c165830f0bfa0d8c17680b108b2448c23b8479083e108c7b48051085a0db488a80cd1dc202e475f413ba26600f430791ef061600440fb823d047e0b2c6a1921f06960c3c2fe836305da04ec2ac806508b211dc23c841f00a210b40b3816b02a602e422f8d9882a7117c6c640b9863a0a0403687cd0e7a0d0c0c6817f1ced01b614086230c421a2c2df8ed309fe170c75440658f3e069405a403d8596350c90f834b007a04ec032862b01221d7c47d4065a26608fc16591d109fe0d2c01e8559243e47bc185801103ee0c3c18e836305da156c028816d02d61da40b3842d08b201b47558ed71d8234ac73c827d00c901b622c836308be36346c880011ae60a04032c06502fe02e4872403da26608fc16591d109fe0d2c01e864b061100f6899823f0596474427f91ef061600440fb8d43243e0c3c309862b007a050c2a8875f020e154c028842d0a8e361c6c5822309d500f6899823f0596474427f91ef0616004411e921f06960c3c1848679007a0d2c3159133047a487c0348faa807b18ac8e881f7013a0adc4a5814903720dbc01680cf0ec60fa401e845700a20334263842d0d8d00f62fd81f7081e01b40f1803d11f20332036c0210c06155c0bc835309ad00f60f18bb91fb100461859133047a08fc16591ef243e0d2c187859906ba01b48e8861309fe18ac2fa86330c6a0dbc0c7876303ea16f4866803d0aee052476181b1088e078c7ec8bb90676054c0088253080100f62a98551064200f4605853503c607aa0fac35b03ea141c02280491a6605242a884570a6a1b2c19e845c80db44cc30791ef0616128490f854500da02843f5842680db487c2a291ef06161284899823f0596350c1a5806d0162109c2fa85e9049e155c2228449061e14d4651406d8b320b2c7b4833f15fa13fc036442d95ea10b454b8c49144108163008359040a3172223c5f50a6510b65038a97150906660cc8766880f127c2b490d484230844556800b12562e1a1bac0ef033e3d62108cbe704220dd42f98bde86eb0dd40ed89c286eb0dd45ab84070e022f821bac40717ce2f842c8842d17c6187c4e181db0b5e0a6c3d382290f662d7c589913306e910b65f3837513862f9c10885ab05ae101c5f088870856291c72687b10e56326c1878b12885708ec159816f0d3a1fec7f880bf0082071416881c305461a8c06e8e5c880f2f9c34685ed17c90dd63488b8684231a345f24153880e0ff476740759fd6372a011c06d0be617d403a8023200240f4304402380da01d421584470be617d4011831b050e183c880408d8c1e18ea03ac06d0be602840a9831a80db10e42f985f5004601b4250842d084e166405980a10162174c03a83751aee458203ac43909420844216842708f602c405985f30bea008c04680751aee06e40a48fa10c7645ec265854c80eb128421380a1085a023409782110b3201b405885d3016617cc2fa80230e6e34dc120858b0e6a45ec2688074888f18d412d88c482a717cc2fa8023151608dc159903d0c1e475c800863a80eb054c03a88e882a7237c8538152887317cc1f8c5f506090dd61ad8507156a109a0d8c5f503610d7e5358b270a222cf2047c341011e2e121acc2270bbd0c1618c82f980160c5a157cbcf16220d045aa428789c240f212ac0c71275094633c86d0848b13cc27784ad1f1d05de6c681171c01021e0248043055901ae2bf8244804b156c2aa806b010e00940fb85f90bde4624708801d07d607040bb824122c6156405780b3051e109c2bb863b06ea102420891fd0c120c2c0108251019a04340e442519ebe3d5c7868f511e5e119c2e18ae082ef021c01281f70bf23844020804504a205dc77283690c110946043802503ee17e42f781c103a608a489c855902ce0944185836f053204ac08682870f621c5c12a884e850f44c461a85b484a317e430441c984a2186c63f40878bea00962aa802500d6156c01185fb10ba07dc2cf91d10016109c337912280d715fc04340258be607dc708801d061a0a1c03580a10bda155401283e3055d01ae005801d038201ac0e482f90482021c316863a85f30c342bf85ed004a18ec341862b1a66024450d8a76850f0be4186855b0bda42b47aa828700490be6708830d003a17b42aa90d7004a0abe7c782878d0613ba13cc2b304ce05bc8808617088e24f2130c1d91341094630d8278843f0e14398417982f2218411282231145048e09188810427047c6a541a79dba3cbc10f8f0c830f140428289e082f3218426c86d31bfd053e2d18804820b1b540f140d18d2e26f2052c28906f1009600583190d0603440058319004a121c1748559014602940138219014e01ac3b2886f06921ac2012c0d10146002c04c8319034e)))) (q (q (q (ReplayFast.packedGroup 6 0x143a122d0d70be602fa102c36d0a9907460358671009a0c4410281d10427227c0834205840a43dc0e89183020d081656181d18426368a092c3e517863522035c05904210136188830f009a17b40358adb1656156c60a85f9042217cc092414f83b60e7416e87270e521eb41024125880e31ea035c5ed009a0c442f985f90ab615641db8171029e01ac09283790c7203642aa836f052613ba092cab3066e2f545ad81d103b60c1c181406b829e17e418781710be615642f680e7062244a408a83e31aba43dc1c081f701661554035821b024a078c0e8c4bd17e614445ea41258bda0c44187836d024a2a645608ae3153a409470d8a1e824b07dc09281db0a7105c62fc85ed0489053e2f685f30622053c0fb830f08060d9c1b48104829f0d9c1b485f90ab219c42f680e7022a091482284ef03a205d413680c2824b053c25e8125076e39c473c8e731cee1a2c030414f876e2dcc764805900c1048e09181e2823f19ac3d991f30b92126415c404d8bf2156c026811f0b7e09142aa80e70be615641db867109de4114895814f143a0a4c0e8826d02e10a4e14990110c7507462aa836f0bae3ad4724863a82e316fc18781710a8e0dba0a7c30f06da0d9c31c83790a9a053c15781750d09047e2df824501ce17cc2ac83b70ce20c4418790f71aba435c1f19129022a0e0420f863b170207dc1b683b90a7a13c463981d109623e142a6814f0b9600fc25e811f055d091607382450afe0b546ae91290a7a184a16ac2450afe155433884f30ca20b543098635143a123216ac67109e6195423984ee848b155407386710566045450e84ef048a40447aa9100822b357486b910081cf19c42f98311061e00a4016801d095e294c1ed80bf07160e2416a80e70afe0acc0b780c3064e0c52073d1290546184c581823d0c6a0dbc47d81a3022901362df804d01ce013418785bf005e0864108831122ce2f0c68c85592202014c2f9834903ee0e42073c55b04220c3c0178219062215641a483c906f217cc31c80bf03c501362aa85f30b7e156c10883e50ab20d2402683790d0218e42c780e71865151e20181048a8b0d040eb417782260f1c28481771c750c7605f831c8a7f200444743f7985e0fec1fb8efe843b0f941f3802f043914e60ea8a828a631a3c238452d861e17b4159847703c507f616581fc8a43407c072450f8dae174227fc1e310c205e4290878f0e9642cc37a42838df608941118d86823f047c14140e3994e25240718b3689af01644fa44d185ae2c6c2f98b3709a22c5426b83970b6a1ec439584ff15d2242a27fc4ff05c21c9c3d691310bda2ce227fc0f509b3156419444d783b6266a268c471021a2cf44cd85f103b62ce42ac890b01de0bfa264c2bd201d131e2c88b1903b6200a261c711061112f628d851506510a0614080f101ea2332235ce43023211aa250c5f91251126e2fb892887eb350c1fa42639de2098a1dec59f0779122e88e85d28527033c7aa4027804e0a4a039c67500e50e46100853882170eb4085415d895e0572173c2e70721026604c8a0c87df03bc1f744878a22489c1ce8a948903379459e447b8b761a9406140db81b60ca223bcef11eca05ba238d15915da26142fc849a88db0d2c30444258696109201bc0370355039607285f92381098613091c088d71a0c6ea4407872e076c7ad8b18871f1cb43d342618bf2002c5a9869116f108fe5b681131611003e294800f0aa220aa09ec261145d003e2ab800e81032fac5d7400f8a4614a400780810d1e08fc1c78537191203343049219169a127c01e8b830ab204f4474438f8f8a18241858b4c847f14a4176868f0a6e148c0668571092617bc50982030cf6081c26190c91c2904d6038823e8103003c29b85230a5213e463b8cb5093e020459e813515da31dc06684df0ab203bc4a741358a4614a463b800f196a020459e866d0bea32ac24f84f90bde32e465884650b221e1c26687a90fb204d42d740818a5202040a38aec810314a42918c77093e14dc06686090ab200f44a7813d16ed003e291852909f2003c6148c7708d611b459e814715da105c63b85fd0a6e32e406685710c121994203838f057e1a1c5bb834b01023ce2236c6a7197111ae29485930bea32aa007c68f0bfa003a1d8c3b1025d119e160906888c300f4086445f879a44b4447445da32a3f5413244498be60d72223c5e920fe162c7a9442585960c22211c03f0082445a19fc33f1345107e2f68afa880328b44bd896103ba26721fec60114122a1c0ea8af687eb1e24195426184c22d021d9c1d305350d6e07880ef152508866cb82211b490cfe347899a86532784194805917a50ca62fc8d9c85b701fc16d418d8cba0632190c3290e210ade23882b6816b120405a416982d200142a9809a863b229c32342b788121fda140c8d501de25fa127ceb508e6185a0a2c145084908fe07787ff033e12f2102c5b30f020eca0fac2290e2a14fa0f5c763018506c62bf8167207906363358663169906260c488f701e22aaa0c4c87501de247a0bcc17903c505fe328865301d1054e089868302a605de1f58bc31a32166a0a9c6831c7501be03781438916175209dc01b2195045e08b83f507ee3a5a08bce8f07fa3a4205cc5370ae101b62bf803da43e44cc11e823f23de0d2c1878363061600440fb803d0c1e04ec05c8d1b02fe) (ReplayFast.packedGroup 6 0x3f7c21784592002166a079c50308e103b6009804d09aa0c44187897b01de356c08880f30be203b46c1819f0bc103b6187899f009a050c009831112f603bc076899d0aa226641b1819b06d20db47ac8dbb1b6a263c139806b0686368c39d900b1c420bfa079c30f009a050c009831112f603bc03a8d5b022215444cc824b06c624a42a6819b06d20db402b8f590c4e36d4139822b053d03b626a812480eb004c0a1804d09aa0c4418780ed01e625ec0778075024b17ac2fb899f125204948e440f3809a01fc0a1801301da0c4408980f31ab603bc07d815319f6155c117415380e2155c4be40fb9ab603bc6fb819f08e103ce4af81af12dd03b6009814300fe0134188830f02762b0c3e880ed01e6044c70380fb12be047e0d78a7881f70c3c188804d0286004c03f813b15861f4407680f30226381c07d8df7033e056207dc36d1fb633ec1298e2481e70c44187807f009a050c009813b15861f44076840112c222a47ed8d2700e2155c4c940ed89aa17ac2fb855712520f9407d80ed13262584146899e81db1354089817713ae33ea009c07f11b6013418788cf00260c4407588cd0102236424f856109bd02062a88142802701fc18888cd061e233c15e804d0286154446c811f01e603b446d81130cda1ff426a8baf15fe02043c6837d0d523f1417b827d0376004c7f2820f0b7e16442e088dd02a6126a08fc11f119d050e03f804d06220c3c0a188cf119a236c46a8ad711c1050e0268187062201fc1408107061e050c0b88995133641247368b47033e1e0c4c782bb1b061bac1b491f507dd05c60d78aa50651050e4bd811f8226356a03fc04d00fe039e28484a080ff17cc2ad807f0ab2025e2fc83b680ff01fc2ad8e330ab217e4126407f809a044c187899d0ab6264c26a85e1061e01342f6899f07ba128203ac1f71ab636540898400809b0134188806f130201d44ee830f132e01fc15e89ed2342154c4f5407f809a0c44037898100ea2774187899713a201fc4f782bd012e17dc108409781ea0e5428a919c80ff01bc02689d100ea277418889810bda27c42c880f50b0a14444f640758ab201bc03a85f9042101d6037804d0be627bc18789970bda27c4188898111ae03bc3f787270f5a15f42ab89d080df013403a807f0be60c4404b830f0286155c140806f0bda039c4f2899513c61fbc39387210f5a047c1b98968823f155c1878995057a278c4f28591105210c433883630496154c4ef91f3023e0ddc2518209041605c4494839b0566004c38f84bd054236d20b8c3eb073e077c90d40e780de0c4404b8557050217e418789290a2a0e644ce8c590aa627da037c06f0622025c0a185570502370c07385f1097a24a2073c30f0622025c0a18557050201bc6e180e70a2a1282073c55713ca26540b889e280df17b433883930622025c18781430aae0a042a6819b06d2074403784f301ce195425688d511b20cb42b988d083a30dfc2028f8d07c5039e03784f309321954256832d05b61ca43748781097e277c7e689a6812f025c073851b0941039e2f685f30ce20c440e885f901cd074633885f903a20a041db824d1b8507460e580e78572084a04bc0e7061e0ca446d84d113a603bc3f787270f5a025a0b8c53f0fdd039e18884b901ea041c2f985f912520edc12683ca812f17b42f985f913fe27f42be892880ff01d4026830f012e156c2ac84d901ea17cc0b885f900fe24a412684bd2339025e2fc804d03a2156c2f989290a360c3c2ac83b7049a273c24280970c66163c2f680e71e96086c4f290d71e06170c7a141d1809a01d42ad81d101ea12e4494851b061e264c15e85f3049a46720e8c0f5097224a428d8431090a0e54413877f0f061d5c39583ff203e0f2449483950862146c1878d850c66163c2f681711e96086c4d585c31e0501d6026831100ea07444be84710bda17cc4c48559130e25fc2c884870aaa260a0e8c04d0ab601d62fc83110ce201d410985ed057101d6494831103a20914136897f0502145403a801f06fe152c6ca85ed0be6440431d90f712be0db48d78a3284db24a42ab897d08e2121428d846a848b0744228892906222334338824500de227c4bf851502ca033c16a42458bda15d20e8c9290622444c4bf82810a2a370c1cc85f3130d01362f6804c8287155c08341238a9a0db4091406f87a213ba035cf651e1e0c7a026c5f9009a0c44187806b028603ac03781d104da0a4c88982310312098c1038053048a0fda149c5bb00920a9c0fb426d83a20c44020826d0b760c72136c31103a201bc075830f222608c40c48263040e014c06584531275098e1ad890901ea23d20e8c0eb040a01bc07581228397129488984f3010715e4278406f81d60c441878f651e1e0864778821b200a006c017809f0166020c131880d00de238a0a1c06b0ce20134188830f03a208048ab8f651e1e08642018ef10436401400d802f039604ec195809f01660f8c27984ef101a1264256855f0c2a020c13181430c4e0b741368293203e23bc47688e50e42165408f42dd942a285c1a08a22852709b415f87dd149226e452e426d944a28d459d8a368107099404141d180d601340e88293062219c41098205062219c413642d59eea13ba136c21304d90a4e0358671009a0c4414982b99586041c87b9182855f18d4309429383a215341b6826d8446)) (q (ReplayFast.packedGroup 6 0xb3416582c3002e14940118f9122250076161801d05f640f418d401f8aa2156400f82cd059e00dc033803106fe0e942528085099619e47c784ec806f005c16582cd055a16ec166801705960ab416181fb003f0b341658017010d007600b82cb059a00742ab80230a4a148c32981f1006e0acc00f40238ab2021c8898f9b03c9007600e8559035500762ab82cd05960b0c00b801d0ab230b426e81fb08e9007e16682cb0586005c33c84a50ab21fec61685e2803b00742ab82cf0596194c00b855900aa16f412a836d185a025a00ed18d0ab206b200bc01d020a0b3c07d8f89002d00762ab8017020a0114329803f0aa209ac00e852505fa0bec12884f5055d007600b804501f600fc061831a802f154400b81050ca6155c27a8613003e005c08286530046155c27a8613003a0f5c8894017820a008c32981f10aae007406c85510096005c12d804915361d448918426802f04143298023003a12942ab8551009608d406c82cb0ab2005c07d8353007601e40218a9b0212097403986131ed619e417d84f7009a06cc1b781a080e744ac416404b8c2a15ac30c403b8046012c33c84a5099613ca011c559020a0b341678023232e00c401d837f01b2194c2678613006a155c16580fb06a6154403b81ab0212068403940d98cf2129429284f280ef041416682cf0046465c018803b099e00d40b1830f0ea101ce039863712b501ce26581168077041416682cf0046465c01880350aae058c32980fb0aa2158c2ac8525007601cc2fd403b85960d4c08482cf059a465c018865309ca19e472b84790a1638f40c9841c804704141668653223a13a4011803587462a6a011c1050ca60b3416780fb0062155c01a85510076158c2728e5708f201dc73282fd004501de16681fa8077041416682cf01f601540fd40358ab2036408282cd059e00c42ab865301f619e4252824b0972239c27b852506fe0e1c1ed843b0c26186412d825f05f617f401a900106de182201ac0b706e241fc069880b006e02fc1b185ab067a00ec01a811f00ee000408c8cf2823f1ad435d87450e3e047c0918f211e46116c20c412384460aa208fcef321063bea01dc03b07f20e843a486b900ee000408c8cf881b3154408282cd059e00c42ab81d30596194c07d84a5013a239c88a893b0a4a0dfc1c386190452036408f833d16c22b14614892d06ea307a08fc68d0b0e1f1434980e5128a324a088c2d908e1041608285250a460442082c105094a444c439859901f619e41de80f3075e2d3c386411185de1604439410997da2adc5ae8bf706ea249a082c8730b32169c1778679099a0ef4082867904ed041618490e9113103ee186814681e7103c33c8405208903b680d80e481cf085c8bf85d8816b27e44f389af0ae6262a04bc4dd04cd01d60d1836e80c319d4553404d832602d2019cb0f04fe3222009c5ed0be6015c019809700ae00cc009804d09aa0c4418780610bf20d242c7821b00ea0c3c02684d5006601842fc8d190b1e086c009863902f101862fc804d09aa015c1a4801306220c3c0308ef100eb3fc457391510ba10186340804d09aa015c1a4803300260c44187852d00c216241bc86531e1e44f41f2809323160f9c0f1802f005a00740848339014202c41b6836722ca0f142bf80e700e9018626a8349066e12a476480610d1e055202bc55900ad039e0ac85050b95029669882231a71020678282231e4d015e02b83110066020402485bb017e17e41dd40818d0217cc188804d09aa00cc02b85f909c603cc2a887db09a619542a68f8d04aa4004040842705120cf419d8dcd155203bc48e40819f1a4004052405780260c3c02b81230a9a30b407640578be6015c026830f002603cc188855101021f4c07d80e7020903ee188813b061e05f202bc31102762b0c02684d5061e004c1b68c2d1f1a015c10a85f107d205e2040c04d09aa0c4418784710c4a1414722811311ea067c0408e9881cf0acc07340f3809a13542a8857081db17b410d4081809a0c442388505002613541b68625190501fe25d8dd680670c44019804d0aa6156c2ab807f0aa6013426a857080ff041c238850509aa18942058dd680eb36545b98564806717e4019855b00ea155c009804d09aa0c441878349010201fc2f680ed1b2a098c1188189078e081c768821d1d4d03b60ea88e3044a36d2073c8fd023e28b203fc5ed00ea00cc02684d50aae0d24040830f200a01fa040c311215100ce2f980330aae17e403a85ed009a135418783110692004c5738ef10ba100ce2a9855b00ea155c02684d50ae2013426a830f006617ac2fb834900fe4654802826480ff004c10281e2806701fc009804d09aa0c4418780330102076c0e48dd704420d2414585f1030a0862019c87704c600cc43482310be201640c4403389aa127c01986dc80ff004c02684d506220c3c03f808103b607246eb8221069208942f890051b6d02060268d950a021414194407f90ee098c8f0890080eb155c188855b020d015e009804d09aa0c3c1b68c2d1f1a08541f081788027013407380130622015c04080eb009a0c3c19f8075035e1fbc4fa87210f0a119450240758226260c238819f175e0f0c09340578286154403a824b002601fc026831106c603b408980fb1ab60da41b680ef0aae38a47128815130609cc2fc892900ae03cc0ab812d19f6) (ReplayFast.packedGroup 6 0x404c06185bb08ad02de21c918d0bea002c2ab80a10566012c31d84490be6003402b847b207a07a43578f7f20fa302c09b88e7028a024c36540a18566012c31d84390bea002c05d84490bd217cc05980a10c5611fc033855708f6039c09c8c0b0d960512033c9bf1ca2017e00d8085006d012e21c85f501761124159863300be07a4025858f00ce02848eb89bf221e0922025c05f03d218cc21c80bb08920acc2228453221e030c025826680cf18cc2fa8439001a0acc8008497207a032c18082fb07e61794887405f889216ec22880c280a70a3c8eb853a802b241421e400d8bea155400686cf0aa20da40a3830f020e113a006c5530aaa00642fa800d051e163c880400d8bea00542a98555003240f415985e9030218ec00682d30ade063c307920a801b0acc2a885550aa640f400a85f5030200642f491891efe17cc26a86cf06c6092c033856d0a82017c3b180b7060a030c14982ed1816041c0a280530b4200342cd827d054a1c743668897116a035c6b84145820e0512033c551002a17d47bf85f3095a239c18240158bea154c2aa8019207a1b3c2a882b308720c3c27d852b020e3e346168015200218ec2f4844722ce019c0a880c701860a4c365814482a301a409b854e828f1b3c2f98316828b174449441438d1a0ff208bd21f0616045a04ac68d0d2a1a4c5da868d012a050c33e86931502011c095851f0bea202a0a1c67d0d261a3404a8a81008e04ac33f865d1755025604a86930d1a005c19481450cfe19746598705028611c20a2c017044d0256349868d0129050e07a885a812f025c7fb41398a66005c29a412d861a144a093c55b0bfd04963998fbb026207d487f41238d1e041208fc6910209046e082868f20f5046629280130625045e7f88148821f2a94598410b964624cc0b88c3e820b0414652810b0bf22fba085c05913f504263078456820b1a4c64940678c1e02f2011c5370046033429b80230ae2054408281ab020a066c098802306160da47338de709260d0459680670236003c7344105826205440118e59033e06741858943167a127c19183411971040e11d8145222103ee72682031c5a18a41148aeb0c7503ce211808a81c72b1448180711441036617e8bac812f025c34680970d2622fa067c55706a502ee90f8011069606c416582b3207a063c7c690430c7617a40e34097812e21fc43e8691117d025e04b80a38d06004a04bc8c70d1e22e203bc8570405011e023867d11d2156403b40878616043203bc275173e0c2c023867d11d21a3413a824b173e01b433e915903ba0ac434987e701ca01dc15f8519104217bc659404782a2011c33e86090616021a04ac1e11fa631e2043c6930d1a28140438cb70b2619f412585ab08e207dc09c835301ee155c6ce40878d261a3450281d90cfa18240a8804708c203940438cb31c9a1ec4395901b061611c2043c6930cfa182423080e50d1a28140ec824b0b5638b42f78229001611c40fb8fc906a604c42a98c9480ef19fc320863d100501ce067904300d2065c0d5406782b61b8c7d6405f856618ec02f823680cb01d4032405d869a1b6202bc351103d01362908470807735642a44035802e00d40118316806f40dc13540358046148c00b80570625008e2918017094a154401a80a320da017401140358bde01340f38035074620942528a550a4615440e9803b0ab20eb41c98557002e3bc401b81bd0ce20c64159863b0c3a345c16990eb046e06a4114804b2146019c03981f9141e1c245034073821a4872033c067021a1a3407189550a3a0592033c20302561bb422f8b488097096c38886d9049100de00b8bbb0076440429184d500de012c0268035094a29540e983ad0726005c30e860d0cae196401b922b040616442d887a70f66171c24091f7040e313a025c0350aa20e8c2ab804b0a461014756404d806a0ebc1d191970ee2465c01a83a3104a156401a83af0a46155c00b84a5009a480404d810f013a15445928023002e06fa026c017006a148c252840509e619c406183188077103401aca9b006a15642fa87db15360ba401a4037821a04aa01ac5f9002e0c6415985590aae2a6c00b83d9094a148c2a8826b2156026c087809f013a008c1b780350bce0d8201ac26b1bb2026a011c3190ce2323200ec02f0b4e007200fc1fb038a007611c804a80330acc14340178046005c00e803b0032148c33c84a507b205740de4019809a008c01d801f002e19e42528f83006a00dc00c81ed0aa201042ac8609084a053415983f30ff640f46168d7a806f007c28984a5007619e43e08022806b007435940238ab2019c01a85230aae00ec00e80170cf212942a8887300462c941ec815d0b5100d62ab803b003a005c33c84a5006a2a6c4398559075e03cc8cb87d5006d019e00f80670f320992033c04d003a21cc2e784a5087e007400f80170cf20c2405d860880ab19e404a83210611013601d801f0bf5008e01181e4808711b46bb403b803a12941a288730076010c88c859d003e005c33c831b113205bc21284c28087007443985f5099a197a01dc01d0b71007e01d801f0a4a00742528345021500ee00f8525003a005c33c84a50aae156443983850b9a00de2d481bd0047006c1bd401f8a4a007400b84a50ab2444c186887309c6007c2e68102803f0d142fb853c803b00742ab801f059e))) (q (q (ReplayFast.packedGroup 6 0xd2c033855902ea05b401d85db018a021413780970fea05ea042c12b05360414376403f801a04ac18b8361058a0014114829b03a60bac061803f02ea021205ec369006d02ce11483b2806f17f42f78d17207a0acc2fe85ef017a02cc05881a902e6059c1338037190d02f681e918d056602f40328173051e099a05ec0bd137d06ae159848f220640f40d580bd09c106ae03a81730f36099a0d0c68f021906764318557122901460069133243e0d2c119903d00a23e340c781ea802300448f340c180220302004c011001104860088120832f004433b410f8022043a081c0110205001600880048317004426240b7802202da071c01101c5008e008802281f7004407d4033802200ca05ac0110169062600884fe827b004409e4187802212020c2c011047d003e008800e830700441d3418180221b020bec01108dd033600880cc82ef004426041718022124a0b7c011096d05a600886ee82cb004456e4163802231da0aec0111639056e0088c2882b3004446f415780222a7a0aac0111425054e0088a7e82a30044548414980222cf20a1c011187904e60088b82825f00446444117802232e2086c0111699042e0088c6681c300445b040db802228ea068c0111611033e0088b00819700444d740958022257202dc01114d9011e00889e6805b129c003401d8596195a008c67d00220d7402d401180b60074070915911f2004401680cb03aa0384023867d10ee0b8439583170fe20252065c02d0022011c475824714c100b6070801103ee033a008c01111f203440ea80e10bea00b40658094802319f430480db00220cca068c0d106a6074c44d80e101b617d40168095007a032e3f38723019503462ab80e101a103fe059810a81b7036c2ac80ff0aa2036a07fc10d01c203fc04a87e70e46016c08b812f03a6032a08bc55701b504365cf805b001a0432070c0e100b5043607f80db173e016c18582cb22660d2c5d683090c960ec428381c10b2d03fe199805a81b7016c070805b089203462fa813881971a4c05d405b8cfa04ac023c275008e2e7a028d21f0aa23ca40c78116808f0c2c0238051012a1f9c3d481d30b5e1914065404780b60b5c02381090aae156c06d40478ab6155c02d8291012a1f9c0238b9f08c2154c0688da103b61a3407f40d185ae07fa023c4910aae016c16b8291012a1f9c39187ed008e2e7c159863b041a17bc68b82d3120206a46d0901f207a076c1a589ac80b7456402d8290808f1a3402340878aaa001a023c14301a2043404a87e70e4616ac0238a8f08c228f404383fd2036288a043c08701a1050e068810d012a1f9c3d485ab231e0c2c0a141478aa2001a068c5ab01a104e606d8108825b0e54084410583a6014409591fb03b604e2013c02f004d0376078883b0a022e6a060c00f0a6500262ad801d1986154c1628cb9000e2574464800b0616155c1ac8b4d18ce2e4449a877f0ef21eb47dd8785175e3224060823b206a0374004914107ea093c32883d509ed0306162855702460c2c0908a13020a074c1758b21037208cc8ca841b0efa0d9c06041218aa60482091c1e70f450486003812302422e0a091c197069e063c81e412192ba155c633857b1971047e0ee82e082370de42098108821f2c0415f8b82821708f41fa4105a31e332a081c18301c903b633c84f281b719f434987c501b6161a073c553000d00b61aa80ed04ea26ec08682f4800f046c087800b020a14c4003810f01ce04240918b31005a322c20389f481cf042c0918c1a800f040c187811f021e04b45518109020626d45d2851b000e039c811410f8bf2040a00fc0bf003d001e2ac80068217156c00340e781ce17cc5d340078236040c187800680270e744e3838c800f001c009882a81cf076c4354013820a1a3c00984d70211004e00985290a4e039c0858105021e0482073c10501ce14c2090c68f18d1043e347810e81cf040c2fc80e68207001c41540e78016046a016c0070be620aa003c68d02090016275814703ce07b41628331234e24e4836800b22660acc073834d1072099c2f7910102da001449d84e11a2e0ba4081803b000e1534305840f0662099c0b684e1025215741278035019a020432784331ba6048474a4005858a0cc4159826702da41b48d3834d1272002c41c91010bde0fac073913306c6051c0f7824b0862154c8a08455000a05247b483f5012200b40de84591f1a11fc33d803b0bb6135406284890ee61dd43a7871f054a09bc1388ee908963b9a0a3c2c5066224e488b826504d20ad40b4414588c6418c85940398b2200e209cc9e7073a276208ac1430859044602c8109901617b408881091805044640585f30c0a04442988ab882232e2c19b880b1252131c088868f03150446405830f162904263478bf281db002c8ec40e78696117206bc2d10d89034644d80471375032e3918693022102ee0768470816f284c0ec8cc28143034450240938c660422025c2b523d900768ec800d8566003421c85f30bd217d4224800b009618ec05b801d0aba11ec09c84e3022a028200ec0b70566012c31d84390bea11242f9800d0aba005c049801d014304e4365880a803b17a4159804b0c76345c2cc8449016e00342ae81f1231a0074273809d013e028421c85bb0752030c3b787630cae0c0481e40b78566012c31d84390176003405b914100fa) (ReplayFast.packedGroup 6 0x12629b814a808f14dc0a64007827e001a022c4ad000d010601e81fc807f027c07f403b89aa01ba01cc0950a320b7a01bc3970211009e701811d1ce5008e2f78076803f105c0a34019890a0422006c63b08fe046a004c60900070014001800b02120034095853518160024520810700b20e0c0238ec70732074c6e180c308aa0eda004c0050006002c084800d02560acc2aa855b000e05f402c83830c86011c2418ec701ea2e5c0e980b519ea4862002c551000615640028051000e002c3e2810900b200fa002c2f90007002490c85ef00ee0064002823b046a00e4058801f23120c2c00185510ab200d40038571019a009c81e80690046032c06881851789009e0ca802323aa0982011c02311d1000e00f830b0006007c15980092432006400282350072009c18585ef00ee063411d800d0256164401b84910aa6048431d861d0d1e05940728149030e119a013c01f0616009c01d8491045900ee00492190032001411a8039207a066c8c680b10566019400f830b004e17bc03b823b001a04ac2c8863b0c3a00ec2a98121000e01041af808f0d1e190c0eb80e480831a3c19491b50f220392013c00d0862002490c85ef000a007c8c48019046a00e40588239231a0acc001855d006e40f40348193004e46fc29780210cf603540f1870f03da471c0a084350e1900de00492190aba007c00c8005046a00e405885ef056600340cc81950322009c8df852f0042153427e8b2e804f18ec307854f2416193432a84b30a5e0fa410f811a8007007c00492190032001411a803901620acc03a81a30332000c135817505d615340e7852e8007097c8cc8002803f002490c8019000a08d401c80b1231a0acc00f804100e9007e00f80c30012486400c8005046a00e4058823b0bde0acc01b903d00d2064c013863b10b20c5c30781370a9e001c0228557020e2904141803f07050116352809b0aba00d406084d2807f190c065837502b1009e00f80c30012486400c8005046a00dc35285ef00ee00341598859062e04dc2298633050a009a01bc0092432001400c8235007202c48c68040803f002490c8019000a08d401c82b304be007c022803f006d010602b8316807f000c03a4039a31a0bc201bc2b300124864002825f003e012401b82350bde45fc0228077001a04ac01c8551006a001c06685710f8a08b406a800f014a02048ff84d3086e1e9c24c86aa8073003400492190bde007c159800504be012401b802700ed00463478010804f04ac52080d5004e033c0c18038806f1244049863a804f290406a868f08e2060401c401f800a097c00682a6800b00640049219231a0acc006826704ca01040028027137e155400f4027808211347f882a2800b0c2c1598009243209940f38005004e02c40578267008200648c6803f04b209ec22680310c32194401b903d00d20ba40744037a0320ba401b403f801248642f78077000a009c05882b304ca074c1338019001a04ac2c889bf0ab215540b98175000e049c30e854d09f200ec48b8d9c806f05fc2c640278032002490c918d0122122c13c91010c2e16942aa855b091e109a00cc0092432009c01b8c9f0032012c002803e80970acc1338079193e0064132918d001a10ac3fd80bf003e3fc47eb85a70bba150c1514037806e0c5c00682b3001248648c68037092a18ec3068239004e012c06180d3034a1f6c0049219006e0034159918d092a17bc01382390c76183402580c3054e014c024833d0459012e03d80c700f20dbc18082fb0cae12d4210855c807f0c2c7eb4037801248648c682b3092a18ec53985ef00a6183411c823b004e187404e809f001a04ac03b859107d60c2c1b0818d013240f406380c303a60ba417180370aba14dc25a867b09aa00ec255833d077e103c1b881451aad00ee0ae8483028615140704037806a108474f40278566125431d861d00124864006812b0bde01dc2c884310aa6450403e804b000e024c0e98393075616c415387a70f5e1ecc3c0830b00ee06342e38187033a14444114009801a04ac1598027092218ec30e8009228202cc0254009801a04ac15980270bde01dc248863b0c3a411c3da820d0efe1c9c2ad8557006e02c401d8553000e00fc00483171482041c1a58d47009a3f1c48a400980ee0c2c5c0818d0012171c3478186807f009c01b855b1f1900ee2ad81a9207900de2f780270922156c159863b0bfa440c81e82d30351009e2fe918d056600dc880848f092a017c01d89bf004e15440918429207a06a4616920f0491009e01b9101092a00ec2f7848f007e017c23b8411081217f41f5800701aa009c5df82b3137e40f47b98c2d0aba13bc03984b91fda06240bc818a807700dc02f85ef00ee0acc880848f092a00fc23b800d0256164c2fe918d0ab2155400380d5004e40f40328173052e030c11481d300760a6a013c077001a04ac2fe918d05660cd43c4836900ce1e9c89881d30186312c855802680cf01dc2fe872d0f7a019c30f816f07da0432033c7031066057202fc5ef006e44042478495062e00fe2fe918d0566015c81e830b007e26fc0d48c2d031e017c6bd403fa07a01dc006812b0b2617f415985590aaa05cc00382670452021401dc61f02ee045c2438142806f17bc2fe82b3001a0d8c125861d035600dc14a80bd10b20b4c68b863108b200fc176830b07e6)) (q (ReplayFast.packedGroup 6 0x39c000400991d2367430480070f8a000c91280d503aa0b84390873300020054347800901ca365c0fb801301cd005608781172342039a004c68f0d12039423480e68003006c0188039000e182400187c5004e002400080c90eda0dbc19a834b0066005426482010506035200dc0071482182400180110013182400192251b3a08b40138001108e032404580890eda006c04f82411462007400440398c12000c1178031004e0002018c0071481009e91288e900e208b2012d1a10d1e043a00ec5f50259001e6ce8609061600740128163015614bc0cb800700a602e47224007804a045c304830b032e14bc0b180ab0292000c073800701ca0f3c397877b010e20ec474400782b6054c00380f3059246d2012c1170c120c2c00585ef00ee063400180110bea04ac03b815301ca05240c3864306820b04179838f1c990076288801d01e21a3c30480950006156c2248087028604ac0138916803b182400585ef0c120c2c00e8025033e1a3c08680dd025d0096304802500ed007603b8609003a00963478003012a05440aa808710121dfc3d68e4d00471124095401d8c12000c00880770016067c347815102aa04e42bd80e7028601c40b086e50f56393428b40138e6612740988125004900460038023001a00ec01e80150062004401d82d700460034025801d1b3a17d4095811505c21c9c39487ad0f02004c116403182a2025408b8135028500760068d9d004600ec006803d002a0af491288e901aa08b407b81d5176e01140a78727237a00e409587b9009a17a403b801d030e0d9490c40238076003401e801501ce00fc0208023122a013462c40238bea04ac018802280830af40a98117236a0ca43218667093a1fbc62c835703aa1c9c39087ad0e261a8402885f5092204ac07d8593243100fe16b8011007d00f633c82cb0c1200f41a580d9061100fe02b810a80530b14014403b8f8a00ec3828608807718243e28077001a002c2fa803f0c3a04ac00580d51b3a4894474803b1c9a1ebc3d8876b0e2e010411684910c760d9c14c8bfa80830e7436d87c7088100fe3e2807702561644185818d007e1e9c3d985c700ee03540c383cd034100fe01d85ae806b4894116803511d200dc34f40358f8a077400fc0032449005e0c7919e801b007c0068017060900ae01582d10386070449c919e803f17d42f7801f006a0034095803b81aa0764912401f801a1824006803b0ab201dc2ab80350256005c0568bd701aa489411688e91c9a01c43d787b10dd21dac38b8257045200fc8b8841500820ebc151801f2431010600685232226051c08081330546486201fc00d0a46156401f80eb0202051c0b0815f15ca04a40988331020500ee0068077002e04ac3e28031809e1a3c06a84c7029100a649c919f0661003600b81190bf2010c2928671113e12940418525007619c4020889f01fa04042ac8029094a155c8e382e507121fdc15b80310cde0032021c5250ce2010444f84a50d8601841ef82e50fed010602185ed0081010e29291130ce2129420284f28083149433881ca805319c429285eb008200a4889889f219a0ed41d485bb014e1dc2014c0410bd617dc3388525094a040407e889f0886195c16382e700523512020c5250076005c1894031a32e136c0184017802e17cc00b802f8bea044406a4017802e0c2c00b830d0c11009e05b8150802f009c2928679094a00bc27984a5002e051c2ab80270a4a010c17786790ab2010401d82b70bf20f8c6ae81b4808719e432982cb01da0cbc35e402f804e14942ac84a5005e03b4639847d0bda43342fc84e307c500be01780270a4a156433c84a50cae01042f685a880830e14271402f804e14942ac84a5003600bc09d8062804f1824013802b0036129400b85570ab2022c33c8f83039a051c89980470085009e00b81f700b2051c2ac8679002e129430480412396011c27880df0996009a020d133007a010402e8242804f15640a380590c12155c00b8a9b004e063c1b58049233e44cc01e80d900a9009e0958115004e00dc11640598aae005c2ac8059045e03248ee860911d240c406a87c501de0a0a021d22511d2045402140598ab223a402f812b00b207743e240598aae005c2ac8147244a010e09580650086055c072819f01de01647d9811e80cb04c467f80e300e20dd40ad40638bf20f0202fc017244900fe1c98a9b006d0096192921880130e74095400786ba18242ad803f0256017c0038025001201b42bf8559010e367402981a1057a018c20a91d100ee131c06a4063a1a61e5406a87250f9100fe095805f000e002403681490ab2060462940078ab21f14012800900da15fc162803f0a5e008400380d71dca08543be8367010e02e40298e4500fe05a417481a6800f0094010800900da14bc00380b900a639140b8868f032d013e08684c702a90096004806d060a0c5c83682c50afe17bc0358025009e445c155806500c603e438584cf0b1a0f4c309840f053a13ba012c2c5007e41b40f98839004a469c4528d6106ce05b431d80d3012101962bf82c5007e41b40f98839009e445c155806302d603e43858367066216340468bca80bf002491240599f9a058406d807101c1015e06780f70129014e55d81170ac204ba022c12d1b3900762f98599008a0fc433c801c80a30fec084404d8a1a0422025c5370ab9) (q (ReplayFast.packedGroup 4 0x17e4000c6090002155c00385ef0002156411680090256000c0008005022a002c00f80370b6a1ec43e28027006a1cac7138019246202ea005c003062d00262f48007805e01dc0008003000a0454095859100021564001812b0b5e1ec439587c515d223a2001c30b0006000400d855700121db400380090002002c2fa800d0e0a19ec00a801b17ae00440a38013002e003a009c00100161df4007c00f0a99004642e8fbf068e00ac0164009803a0054000800d0e0a19ec5eb800b05d60404009806b00120aac0db40098002003400d855705d647742fa8009005a014c05c802700210026000800d0cf6006c72080090052467c0e685b68027000400d855723ba001e0008015003623a40098006803b0b94000800b0aae005400d82c517ae2954009801d001e2ef200ec8e900021db4003c007028d006e2ac8000802b000400585f5000602b2009c0010aae009a008c12b0002003467e8d2902d204f40ec811300b500260a38000800f000400680530172011c67e8d0f02620612000cd9d001203d400387c50002367406a8011045a02a401140118ab6000600381070001002600387c48003001c52088e9000e1f146ce86090006489406a81d505c21ca43c08001126a0024008802080133674000849d000e1f1447480090abe00943ee80e48003) (ReplayFast.packedGroup 0 0x6044400286910d1e00044db40058142000605180008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30567 : (runProg 6 (evenMask 217) (s30567,get4 s30567 0) p30567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h75 h76 h84 h92 h94 h110 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s30567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4060,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5174 u84 84) u112 112),Z917,Z917⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7206 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4474,Z293,Z293⟩,⟨(R u7 Z1149 7),(R (R Z5297 u112 112) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5809,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7430,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨Z486,Z4948,Z486,Z486⟩,⟨(R u92 Z1374 92),(R Z5417 u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u12 Z2246 12),Z6919,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3509,Z7607,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R Z5079 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5583 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),Z7077,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4138 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z5206,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1903,(R Z5731 u127 127),Z1903,Z1903⟩,⟨(R Z2848 u56 56),(R Z7241 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4564 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1204 u56 56),(R Z5339 u127 127),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4994,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5464,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2263,Z6946,Z2263,Z2263⟩,⟨Z3563,Z7706,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z777 12),(R Z5100 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1737,Z5621,Z1737,Z1737⟩,⟨(R u121 Z2547 121),Z7102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5246 u127 127),Z1070,Z1070⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5754 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7279 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4672 u112 112) u127 127),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u57 Z1248 57),Z5368,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5859 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩,⟨⟨Z638,Z5021,Z638,Z638⟩,⟨Z1566,Z5497,Z1566,Z1566⟩,⟨(R u110 Z2325 110),Z7027,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3612,Z7798,Z3612,Z3612⟩⟩,⟨⟨(R u65 Z843 65),(R Z5128 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5648,Z1764,Z1764⟩,⟨Z2629,Z7147,Z2629,Z2629⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5782 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4920 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5391,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6895,Z2213,Z2213⟩,⟨Z3449,Z7565,Z3449,Z3449⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5058 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),Z5540,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2402,Z7053,Z2402,Z2402⟩,Z3668⟩,⟨⟨Z885,(R (R Z5150 u84 84) u112 112),Z885,Z885⟩,⟨Z1813,Z5675,Z1813,Z1813⟩,⟨Z2656,(R Z7176 u75 75),Z2656,Z2656⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R (R Z5182 u84 84) u127 127),Z932,Z932⟩,⟨(R u116 Z1850 116),(R Z5707 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2745 u61 61),(R Z7212 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,Z4484,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),(R Z5816 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 Z3221 64),Z7463,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4956,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1393 u75 75),Z5429,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2251 12),Z6925,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z5083 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5590,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z7083,Z2472,Z2472⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4151 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨Z1920,(R Z5736 u112 112),Z1920,Z1920⟩,⟨(R u120 Z2852 120),(R Z7261 u75 75),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),Z5352,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u121 Z2117 121),(R Z5839 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z7498,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z5001 u127 127),Z599,Z599⟩,⟨Z1487,(R Z5472 u127 127),Z1487,Z1487⟩,⟨Z2282,Z6956,Z2282,Z2282⟩,⟨Z3569,Z7713,Z3569,Z3569⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5108 u84 84) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1746,Z5628,Z1746,Z1746⟩,⟨Z2556,Z7110,Z2556,Z2556⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4268,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z5250,Z1075,Z1075⟩,⟨(R u110 Z1955 110),(R Z5761 u112 112),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7293,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4732 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2169 110),(R Z5868 u127 127),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3422,Z7542,Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z5036 u112 112),Z647,Z647⟩,⟨Z1579,Z5504,Z1579,Z1579⟩,⟨Z2334,(R Z7039 u75 75),Z2334,Z2334⟩,⟨Z3635,Z7809,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R Z5134 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,Z5658,Z1779,Z1779⟩,⟨(R Z2637 u52 52),Z7153,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4342 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5278 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5789 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7392,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4930 u112 112),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u92 Z1328 92),(R Z5398 u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2223,Z6900,Z2223,Z2223⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5063 u84 84),Z683,Z683⟩,⟨(R u92 Z1638 92),(R Z5550 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2413,Z7059,Z2413,Z2413⟩,Z3675⟩,⟨⟨Z897,(R (R Z5156 u84 84) u127 127),Z897,Z897⟩,⟨Z1817,(R Z5680 u112 112),Z1817,Z1817⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7188 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4124 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u3 3),(R (R Z5189 u84 84) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u116 Z1861 116),(R Z5716 u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2764,(R Z7220 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z4500,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5312 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),(R Z5821 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7470,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4978 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u92 Z1433 92),Z5443,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u12 Z2255 12),Z6932,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z5090 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5597 u127 127),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7089,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4162 u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R Z5221 u127 127),Z1049,Z1049⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R Z2877 u127 127),(R Z7267 u75 75),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4650 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5357,Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R Z5845 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩,⟨⟨Z609,Z5012,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5481 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2292 u76 76),Z6968,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3579,Z7729,Z3579,Z3579⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5114 u84 84) u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1755,(R Z5634 u112 112),Z1755,Z1755⟩,⟨(R (R Z2584 u52 52) u58 58),Z7121,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z4284,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨Z1963,(R Z5769 u112 112),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4907 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5378,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2180 110),Z6886,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3428,Z7548,Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R Z5041 u112 112) u127 127),Z652,Z652⟩,⟨Z1584,Z5512,Z1584,Z1584⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7044 u75 75),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3647,Z7827,Z3647,Z3647⟩⟩,⟨⟨Z859,(R Z5139 u84 84),Z859,Z859⟩,⟨(R Z1791 u3 3),Z5663,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2644 116),Z7159,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3824⟩⟩,⟨⟨⟨Z267,Z4376,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5285 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5796 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),Z7402,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4935,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1362 u28 28),Z5403,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2238 u75 75),(R Z6906 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3489,Z7577,Z3489,Z3489⟩⟩,⟨⟨(R u110 Z691 110),(R Z5067 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1659,Z5564,Z1659,Z1659⟩,⟨(R (R Z2448 u112 112) u127 127),Z7064,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3690⟩,⟨⟨Z909,(R Z5160 u84 84),Z909,Z909⟩,⟨(R u4 Z1822 4),(R Z5687 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2700 116),(R Z7194 u75 75),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5196,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R Z5724 u127 127),Z1894,Z1894⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7231 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4554,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5322,Z1182,Z1182⟩,⟨Z2083,(R Z5827 u127 127),Z2083,Z2083⟩,⟨Z3317,Z7483,Z3317,Z3317⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4989,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5453 u127 127),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2259,Z6938,Z2259,Z2259⟩,⟨Z3545,Z7674,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z5094 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5610 u112 112),Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z7094,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4182 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1056,(R Z5228 u112 112),Z1056,Z1056⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7273 u75 75),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4667 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5362 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R (R Z5852 u112 112) u127 127),Z2136,Z2136⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨Z625,Z5016,Z625,Z625⟩,⟨Z1557,(R Z5489 u112 112),Z1557,Z1557⟩,⟨Z2310,Z6989,Z2310,Z2310⟩,⟨Z3606,Z7784,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z823 1),(R Z5123 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5639,Z1760,Z1760⟩,⟨(R u116 Z2590 116),Z7137,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4300,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5267 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z3018,Z7304,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4913 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5383 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6890,Z2198,Z2198⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R Z1601 u127 127),(R Z5525 u112 112),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7048 u75 75),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3658,Z7839,Z3658,Z3658⟩⟩,⟨⟨Z877,(R Z5146 u84 84),Z877,Z877⟩,⟨Z1799,(R Z5671 u127 127),Z1799,Z1799⟩,⟨(R u116 Z2648 116),Z7169,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3835⟩⟩,⟨⟨⟨Z285,Z4408,Z285,Z285⟩,⟨(R u7 Z1143 7),(R Z5292 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R (R Z5801 u112 112) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),Z7410,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z472,Z4944,Z472,Z472⟩,⟨(R Z1366 u28 28),Z5408,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,(R Z6912 u75 75),Z2242,Z2242⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R Z5072 u84 84) u127 127),Z705,Z705⟩,⟨(R u1 Z1672 1),(R (R Z5571 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7071,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3707⟩,⟨⟨(R Z913 u84 84),(R Z5170 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1831 4),(R (R Z5692 u112 112) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7199 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,(R (R Z5176 u84 84) u112 112),Z921,Z921⟩,⟨Z1846,(R Z5701 u127 127),Z1846,Z1846⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7207 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4476,Z294,Z294⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5810 u127 127),Z2030,Z2030⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7440,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4950,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u92 Z1376 92),Z5419,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2247,Z6920,Z2247,Z2247⟩,⟨Z3512,Z7608,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z5080 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5586 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z7078,Z2463,Z2463⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4142 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z5207 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1911,(R Z5732 u112 112),Z1911,Z1911⟩,⟨(R Z2849 u56 56),(R Z7243 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),Z5344,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2102 57),(R Z5834 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4995 u112 112),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5465,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2270,Z6947,Z2270,Z2270⟩,⟨Z3564,Z7707,Z3564,Z3564⟩⟩,⟨⟨Z787,(R (R Z5101 u84 84) u127 127),Z787,Z787⟩,⟨Z1740,(R Z5624 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z7103,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4252 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,Z5247,Z1072,Z1072⟩,⟨Z1951,Z5756,Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z7283 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z5369,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u110 Z2163 110),(R Z5862 u127 127),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩,⟨⟨Z641,Z5027,Z641,Z641⟩,⟨Z1574,(R Z5498 u127 127),Z1574,Z1574⟩,⟨(R u110 Z2326 110),Z7031,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z5129 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5649 u127 127),Z1765,Z1765⟩,⟨Z2632,Z7148,Z2632,Z2632⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5272,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z7332,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1316 92),Z5392,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2217,Z6896,Z2217,Z2217⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩,⟨⟨Z679,(R Z5059 u84 84),Z679,Z679⟩,⟨Z1606,(R Z5541 u127 127),Z1606,Z1606⟩,⟨Z2404,Z7054,Z2404,Z2404⟩,Z3670⟩,⟨⟨Z888,(R Z5151 u84 84),Z888,Z888⟩,⟨Z1814,Z5676,Z1814,Z1814⟩,⟨Z2658,(R Z7179 u75 75),Z2658,Z2658⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4088,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5185 u84 84),Z935,Z935⟩,⟨(R u116 Z1852 116),(R Z5710 u112 112),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2757,(R Z7214 u75 75),Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4486 u112 112),Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z5306 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),(R Z5817 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3231,Z7464,Z3231,Z3231⟩⟩,⟨⟨Z491,(R Z4959 u112 112),Z491,Z491⟩,⟨(R u92 Z1421 92),Z5431,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u12 Z2252 12),Z6927,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z5086 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5591 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2474 64),Z7084,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5215 u112 112),Z1032,Z1032⟩,⟨Z1921,(R (R Z5737 u112 112) u127 127),Z1921,Z1921⟩,⟨(R u120 Z2854 120),(R Z7262 u75 75),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4602,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5353,Z1210,Z1210⟩,⟨(R u121 Z2119 121),(R Z5841 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z7500,Z3341,Z3341⟩⟩,⟨⟨Z602,(R Z5005 u112 112),Z602,Z602⟩,⟨(R (R Z1495 u94 94) u125 125),Z5476,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2289 u112 112),Z6958,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3570,Z7714,Z3570,Z3570⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5110 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1751,(R Z5631 u127 127),Z1751,Z1751⟩,⟨Z2560,Z7113,Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4272,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1076,Z5252,Z1076,Z1076⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4904 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z5375 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2173 110),(R Z5871 u127 127),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3424,Z7543,Z3424,Z3424⟩⟩,⟨⟨Z649,(R Z5037 u112 112),Z649,Z649⟩,⟨Z1580,(R Z5505 u127 127),Z1580,Z1580⟩,⟨Z2336,(R Z7040 u75 75),Z2336,Z2336⟩,⟨Z3642,Z7814,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R Z5136 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u3 3),Z5659,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2640 116),Z7154,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4344 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5281,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5790,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7398,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5399 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2226,(R Z6903 u75 75),Z2226,Z2226⟩,⟨Z3458,Z7572,Z3458,Z3458⟩⟩,⟨⟨(R u110 Z685 110),(R Z5064 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1640,(R Z5552 u112 112),Z1640,Z1640⟩,⟨Z2423,Z7060,Z2423,Z2423⟩,Z3677⟩,⟨⟨Z899,(R Z5157 u84 84),Z899,Z899⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R u116 Z2694 116),(R Z7189 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4126 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R Z5192 u84 84) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1866 u68 68),(R Z5718 u112 112),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7223 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5317,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2072 120),(R (R Z5822 u112 112) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7475,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4980,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),Z5445,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨Z2256,Z6933,Z2256,Z2256⟩,⟨Z3531,Z7654,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R Z5091 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5601 u112 112),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4164 u84 84) u112 112),Z35,Z35⟩,⟨Z1051,Z5222,Z1051,Z1051⟩,⟨Z1925,(R Z5742 u127 127),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7268 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4654 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),Z5358,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2126 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩,⟨⟨Z615,Z5013,Z615,Z615⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6976,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3589,Z7769,Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z5115 u84 84),Z811,Z811⟩,⟨Z1757,(R Z5636 u112 112),Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),Z7123,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R Z4286 u112 112),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1088,(R Z5257 u127 127),Z1088,Z1088⟩,⟨(R u110 Z1965 110),(R Z5770 u112 112),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4908 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z6887,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3430,Z7549,Z3430,Z3430⟩⟩,⟨⟨Z653,Z5045,Z653,Z653⟩,⟨Z1585,(R Z5514 u112 112),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7045 u75 75),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3649,Z7829,Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R Z5141 u84 84) u112 112),Z864,Z864⟩,⟨Z1793,(R Z5665 u112 112),Z1793,Z1793⟩,⟨(R u116 Z2645 116),Z7160,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3825⟩⟩,⟨⟨⟨Z268,Z4384,Z268,Z268⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5797 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z7403,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4936 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1363 u28 28),Z5404,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2239 u75 75),(R Z6909 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3491,Z7580,Z3491,Z3491⟩⟩,⟨⟨(R u110 Z693 110),(R Z5068 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1663 1),(R Z5565 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u112 112),Z7068,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3691⟩,⟨⟨Z910,(R Z5163 u84 84),Z910,Z910⟩,⟨Z1823,(R Z5688 u112 112),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7195 u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z5198,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,(R Z5725 u112 112),Z1895,Z1895⟩,⟨(R Z2771 u125 125),(R Z7232 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4556,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1183,(R Z5326 u127 127),Z1183,Z1183⟩,⟨(R u57 Z2086 57),Z5828,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z7485,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z550 12),(R Z4990 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),(R Z5457 u112 112),(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨(R u12 Z2260 12),Z6939,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3546,Z7682,Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z5095 u84 84) u112 112),Z758,Z758⟩,⟨Z1728,Z5615,Z1728,Z1728⟩,⟨(R u121 Z2541 121),Z7096,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4192,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1058,Z5233,Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5749 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7274 u75 75),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4668 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5363,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z5855,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,Z7519,Z3378,Z3378⟩⟩,⟨⟨Z628,Z5017,Z628,Z628⟩,⟨Z1560,(R Z5490 u112 112),Z1560,Z1560⟩,⟨(R (R Z2316 u46 46) u61 61),Z7005,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,Z7787,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R Z5125 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z5641,Z1761,Z1761⟩,⟨(R u116 Z2602 116),Z7141,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4316,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1103,Z5268,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7308,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4914 u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5385,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,⟨Z3445,Z7558,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5053 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1602 u127 127),Z5527,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7049 u75 75),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3661,Z7843,Z3661,Z3661⟩⟩,⟨⟨Z879,(R (R Z5147 u84 84) u127 127),Z879,Z879⟩,⟨Z1802,Z5672,Z1802,Z1802⟩,⟨(R u116 Z2649 116),(R Z7173 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3837⟩⟩,⟨⟨⟨Z287,(R Z4420 u127 127),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5293 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),Z7411,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z473,(R Z4945 u112 112),Z473,Z473⟩,⟨(R u92 Z1368 92),(R Z5411 u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2243,(R Z6913 u75 75),Z2243,Z2243⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z5073 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),Z5575,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2453 u127 127),Z7073,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3708⟩,⟨⟨(R Z914 u84 84),(R (R Z5171 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u4 Z1833 4),Z5694,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7202 u75 75),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R (R (R Z5177 u84 84) u112 112) u127 127),Z922,Z922⟩,⟨(R u116 Z1847 116),Z5703,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7208 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5812,Z2041,Z2041⟩,⟨(R u64 Z3219 64),Z7457,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4951 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,Z5422,Z1378,Z1378⟩,⟨(R u12 Z2249 12),Z6923,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3515,Z7609,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5081 u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5587,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2464 64),Z7079,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4148 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z5208,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1914,(R Z5733 u112 112),Z1914,Z1914⟩,⟨(R Z2850 u56 56),(R Z7244 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4588 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R Z5345 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2112 121),(R Z5837 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4997,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5466 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2271,Z6954,Z2271,Z2271⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩,⟨⟨Z798,(R Z5103 u84 84),Z798,Z798⟩,⟨Z1743,(R Z5625 u112 112),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z7104,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4256,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1073,Z5248,Z1073,Z1073⟩,⟨(R u110 Z1952 110),Z5759,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2946 57),(R Z7287 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4730 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z5371,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨Z3388,Z7540,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z5028 u127 127),Z644,Z644⟩,⟨Z1577,Z5501,Z1577,Z1577⟩,⟨(R u110 Z2330 110),(R Z7037 u75 75),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3620,Z7800,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5131 u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,(R Z5652 u127 127),Z1766,Z1766⟩,⟨(R Z2634 u52 52),Z7149,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5275,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5785 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z7334,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4922,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),(R Z5396 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2220,Z6897,Z2220,Z2220⟩,⟨Z3454,Z7569,Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z5061 u84 84),Z680,Z680⟩,⟨Z1614,(R Z5544 u112 112),Z1614,Z1614⟩,⟨Z2407,Z7055,Z2407,Z2407⟩,Z3672⟩,⟨⟨Z889,(R Z5152 u84 84),Z889,Z889⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨Z2659,(R Z7181 u75 75),Z2659,Z2659⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R Z5186 u84 84) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u116 Z1856 116),Z5712,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2758,(R Z7215 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),(R Z4488 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5308,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),(R Z5818 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7465,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4965 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u92 Z1424 92),Z5434,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2253,Z6928,Z2253,Z2253⟩,⟨Z3525,Z7627,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5087 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5593,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2476 u46 46),Z7086,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4154 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5216,Z1044,Z1044⟩,⟨Z1922,Z5738,Z1922,Z1922⟩,⟨(R u120 Z2855 120),(R Z7265 u75 75),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4618 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),Z5354,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨Z603,Z5010,Z603,Z603⟩,⟨(R (R Z1496 u94 94) u125 125),Z5479,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6959,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3572,Z7723,Z3572,Z3572⟩⟩,⟨⟨(R Z808 u112 112),(R Z5111 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1752,(R Z5632 u112 112),Z1752,Z1752⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7114,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4276,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5253,Z1077,Z1077⟩,⟨(R u110 Z1959 110),(R Z5767 u127 127),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2956 121),Z7295,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4905 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5376,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2175 110),(R Z6884 u75 75),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3425,Z7545,Z3425,Z3425⟩⟩,⟨⟨Z650,(R Z5038 u112 112),Z650,Z650⟩,⟨Z1581,(R Z5508 u127 127),Z1581,Z1581⟩,⟨Z2339,(R Z7041 u75 75),Z2339,Z2339⟩,⟨Z3644,Z7822,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5137 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u3 3),Z5661,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2642 116),Z7155,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7399,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4932,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1341,(R Z5401 u112 112),Z1341,Z1341⟩,⟨Z2236,(R Z6904 u75 75),Z2236,Z2236⟩,⟨Z3477,Z7573,Z3477,Z3477⟩⟩,⟨⟨(R u110 Z687 110),(R Z5065 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u92 Z1649 92),Z5557,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2438,Z7061,Z2438,Z2438⟩,Z3679⟩,⟨⟨Z907,(R (R Z5158 u84 84) u112 112),Z907,Z907⟩,⟨Z1819,Z5685,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7191 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4127 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z5193,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7224 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4510 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5320 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2075 120),Z5824,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7476,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4984 u112 112),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5447 u112 112),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u12 Z2257 12),Z6934,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3533,Z7659,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z745 71),(R Z5092 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z7091,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4172 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1053,Z5223,Z1053,Z1053⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7269 u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4660 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5359,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z5848 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩,⟨⟨Z620,(R Z5014 u112 112),Z620,Z620⟩,⟨Z1553,(R Z5487 u127 127),Z1553,Z1553⟩,⟨(R (R Z2294 u76 76) u112 112),Z6978,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3591,Z7772,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z5119 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5637 u112 112) u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7124,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4292,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5261 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1968 110),(R Z5772 u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2963 121),Z7302,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4911 u84 84),Z387,Z387⟩,⟨Z1282,(R Z5381 u127 127),Z1282,Z1282⟩,⟨Z2189,Z6888,Z2189,Z2189⟩,⟨Z3433,Z7553,Z3433,Z3433⟩⟩,⟨⟨Z654,(R Z5046 u127 127),Z654,Z654⟩,⟨Z1591,Z5521,Z1591,Z1591⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7046 u75 75),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3651,Z7831,Z3651,Z3651⟩⟩,⟨⟨Z875,(R Z5142 u84 84),Z875,Z875⟩,⟨Z1796,Z5667,Z1796,Z1796⟩,⟨(R u116 Z2646 116),Z7163,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3830⟩⟩,⟨⟨⟨Z269,Z4388,Z269,Z269⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5798 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),Z7407,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4937,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1364 u28 28),Z5406,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u75 75),(R Z6910 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩,⟨⟨(R u110 Z696 110),(R Z5069 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u1 Z1666 1),(R Z5566 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7069,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3694⟩,⟨⟨(R Z911 u84 84),(R (R Z5165 u84 84) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5689 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7197 u75 75),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5201 u112 112),Z969,Z969⟩,⟨Z1897,Z5728,Z1897,Z1897⟩,⟨Z2825,(R Z7233 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4560,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5335,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7489,Z3319,Z3319⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),Z4991,(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z6941,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3547,Z7701,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z770 12),(R Z5096 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1729,(R Z5616 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7099,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z5234 u127 127),Z1064,Z1064⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5752 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z7275 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4670 u112 112) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5366 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩,⟨⟨Z631,Z5019,Z631,Z631⟩,⟨Z1564,(R Z5492 u112 112),Z1564,Z1564⟩,⟨(R (R Z2318 u46 46) u61 61),Z7012,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,Z7791,Z3610,Z3610⟩⟩,⟨⟨Z833,(R (R Z5126 u84 84) u127 127),Z833,Z833⟩,⟨Z1762,(R Z5642 u127 127),Z1762,Z1762⟩,⟨(R (R Z2611 u118 118) u122 122),Z7145,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨Z194,Z4322,Z194,Z194⟩,⟨Z1105,Z5269,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5778 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7309,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4915 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5389 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,Z6893,Z2210,Z2210⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5056 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z5530,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7050 u75 75),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3663,Z7847,Z3663,Z3663⟩⟩,⟨⟨Z882,(R Z5148 u84 84),Z882,Z882⟩,⟨Z1805,(R Z5673 u112 112),Z1805,Z1805⟩,⟨Z2651,(R Z7174 u75 75),Z2651,Z2651⟩,Z3839⟩⟩,⟨⟨⟨Z289,(R Z4443 u112 112),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5294 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5805,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u92 Z1369 92),Z5413,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2244,(R Z6914 u75 75),Z2244,Z2244⟩,⟨Z3505,Z7601,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z5077 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5579,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2459,Z7074,Z2459,Z2459⟩,Z3710⟩,⟨⟨Z915,(R (R Z5172 u84 84) u112 112),Z915,Z915⟩,⟨(R u4 Z1836 4),Z5696,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2719,(R Z7203 u75 75),Z2719,Z2719⟩,(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4076,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨Z1849,(R Z5704 u127 127),Z1849,Z1849⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7211 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4480,Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5302 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z5813 u127 127),Z2052,Z2052⟩,⟨(R u64 Z3220 64),Z7461,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4954,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1385,(R Z5424 u112 112),Z1385,Z1385⟩,⟨Z2250,Z6924,Z2250,Z2250⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z5082 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5589,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z7082,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5209,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z5734 u112 112),Z1919,Z1919⟩,⟨Z2851,(R Z7258 u75 75),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),(R Z4594 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R Z5351 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2115 121),(R Z5838 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,Z7497,Z3333,Z3333⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5000,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1484,Z5471,Z1484,Z1484⟩,⟨Z2276,Z6955,Z2276,Z2276⟩,⟨Z3568,Z7709,Z3568,Z3568⟩⟩,⟨⟨(R Z805 u76 76),(R Z5105 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,Z5626,Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z7107,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4260,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,Z5249,Z1074,Z1074⟩,⟨Z1954,(R Z5760 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z7289 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4731 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5372 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2167 110),(R Z5865 u127 127),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3390,Z7541,Z3390,Z3390⟩⟩,⟨⟨Z646,(R Z5035 u127 127),Z646,Z646⟩,⟨Z1578,(R Z5502 u127 127),Z1578,Z1578⟩,⟨Z2332,(R Z7038 u75 75),Z2332,Z2332⟩,⟨Z3632,Z7808,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z5656 u112 112),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z7151,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5276 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5788 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7367,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5397 u112 112),Z1322,Z1322⟩,⟨Z2221,Z6898,Z2221,Z2221⟩,⟨Z3455,Z7570,Z3455,Z3455⟩⟩,⟨⟨(R u110 Z682 110),(R Z5062 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u92 Z1637 92),Z5549,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2408,Z7056,Z2408,Z2408⟩,Z3674⟩,⟨⟨Z895,(R Z5155 u84 84),Z895,Z895⟩,⟨Z1816,(R Z5679 u127 127),Z1816,Z1816⟩,⟨Z2665,(R Z7185 u75 75),Z2665,Z2665⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u3 3),(R Z5188 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u116 Z1858 116),Z5715,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2761,(R Z7216 u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),Z4494,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5309 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),(R Z5819 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7469,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4977,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u92 Z1427 92),(R Z5436 u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2254,Z6929,Z2254,Z2254⟩,⟨Z3528,Z7637,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),(R Z5088 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5594,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7087,Z2507,Z2507⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4160 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R u120 Z2858 120),(R Z7266 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4624 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z5356 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2123 121),(R Z5843 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩,⟨⟨Z605,(R Z5011 u127 127),Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5480 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6967,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3574,Z7727,Z3574,Z3574⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5113 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1753,(R Z5633 u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7120,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4278,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5254,Z1079,Z1079⟩,⟨(R u110 Z1961 110),(R Z5768 u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4906 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z5377,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨Z651,(R Z5040 u112 112),Z651,Z651⟩,⟨Z1582,Z5509,Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R Z7042 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3645,Z7823,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R Z5138 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u3 3),(R Z5662 u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2643 116),Z7158,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3823⟩⟩,⟨⟨⟨Z247,(R Z4368 u127 127),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5284 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5795 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z7400,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4933,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1358,(R (R Z5402 u112 112) u127 127),Z1358,Z1358⟩,⟨(R Z2237 u75 75),(R Z6905 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3488,Z7574,Z3488,Z3488⟩⟩,⟨⟨Z689,(R (R Z5066 u84 84) u112 112),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5558 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2440,Z7063,Z2440,Z2440⟩,Z3689⟩,⟨⟨Z908,(R Z5159 u84 84),Z908,Z908⟩,⟨Z1820,(R Z5686 u127 127),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7193 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z5194,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7227 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4528 u112 112),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1177,Z5321,Z1177,Z1177⟩,⟨(R Z2078 u112 112),Z5826,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7479,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4985,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z5452,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨(R u12 Z2258 12),Z6937,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3534,Z7663,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R Z5093 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5607 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z7092,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4176 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1054,Z5225,Z1054,Z1054⟩,⟨Z1931,(R Z5746 u127 127),Z1931,Z1931⟩,⟨(R u120 Z2914 120),(R Z7272 u75 75),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨(R u120 Z1228 120),Z5361,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2131,(R (R Z5849 u112 112) u127 127),Z2131,Z2131⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩,⟨⟨Z621,Z5015,Z621,Z621⟩,⟨Z1554,(R Z5488 u112 112),Z1554,Z1554⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,⟨Z3595,Z7778,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5120 u84 84) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5638,Z1759,Z1759⟩,⟨(R u116 Z2589 116),Z7125,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4296,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5266,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),(R (R Z5773 u112 112) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7303,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4912 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5382,Z1288,Z1288⟩,⟨Z2196,Z6889,Z2196,Z2196⟩,⟨Z3439,Z7556,Z3439,Z3439⟩⟩,⟨⟨Z657,(R Z5050 u127 127),Z657,Z657⟩,⟨Z1600,Z5523,Z1600,Z1600⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7047 u75 75),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3656,Z7837,Z3656,Z3656⟩⟩,⟨⟨Z876,(R Z5143 u84 84),Z876,Z876⟩,⟨Z1797,Z5670,Z1797,Z1797⟩,⟨(R u116 Z2647 116),Z7167,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3833⟩⟩,⟨⟨⟨Z270,(R Z4396 u112 112),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5291 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5800 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z7408,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨(R Z1365 u28 28),(R Z5407 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2241 u75 75),(R Z6911 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),(R Z5071 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1668 1),(R Z5570 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7070,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3696⟩,⟨⟨(R Z912 u84 84),(R Z5166 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u4 Z1827 4),(R Z5691 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2706 116),(R Z7198 u75 75),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4136 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5203,Z971,Z971⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨Z2836,(R Z7234 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4562 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,Z5338,Z1203,Z1203⟩,⟨(R u57 Z2095 57),(R Z5831 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4992,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1461,(R Z5463 u127 127),Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z6942,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3550,Z7705,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z771 12),(R Z5097 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1734,(R Z5618 u112 112),Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z7100,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R Z5240 u112 112),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),Z5753,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7278 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4671 u112 112) u127 127),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1242 57),Z5367,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5858,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩,⟨⟨Z635,(R Z5020 u127 127),Z635,Z635⟩,⟨Z1565,(R (R Z5493 u112 112) u127 127),Z1565,Z1565⟩,⟨(R (R Z2320 u46 46) u61 61),Z7018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,Z7793,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z5127 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5643,Z1763,Z1763⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4324,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5270 u112 112),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7316,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4919 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5390 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2212,Z6894,Z2212,Z2212⟩,⟨Z3447,Z7563,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5057 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z5531 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,(R Z7052 u75 75),Z2401,Z2401⟩,⟨Z3665,Z7850,Z3665,Z3665⟩⟩,⟨⟨Z884,(R Z5149 u84 84),Z884,Z884⟩,⟨Z1808,Z5674,Z1808,Z1808⟩,⟨Z2655,(R Z7175 u75 75),Z2655,Z2655⟩,Z3840⟩⟩,⟨⟨⟨Z290,(R Z4467 u127 127),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5296 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5806 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),Z7419,(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨(R u92 Z1372 92),(R Z5414 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2245,Z6918,Z2245,Z2245⟩,⟨Z3506,Z7605,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),(R Z5078 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2460 64),Z7075,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3712⟩,⟨⟨(R Z916 u84 84),(R (R Z5173 u84 84) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1839 u52 52),(R Z5697 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2735,(R Z7204 u75 75),Z2735,Z2735⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30567 ok30567)
