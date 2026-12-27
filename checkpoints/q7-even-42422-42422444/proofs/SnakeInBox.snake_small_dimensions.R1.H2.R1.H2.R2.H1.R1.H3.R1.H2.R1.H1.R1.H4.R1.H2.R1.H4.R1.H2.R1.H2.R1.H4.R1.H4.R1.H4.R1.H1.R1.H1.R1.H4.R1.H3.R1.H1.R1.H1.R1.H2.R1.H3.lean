import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s13280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 104465953390654) (lf 90117) (lf 90117)) (lf 35738356211743) (lf 3244303) (lf 117653516058652)) (node (lf 10403111059) (lf 16040845519) (lf 3375473) (lf 954857687056285740)) (node (lf 1318945) (lf 990912328639266970) (lf 6845628427) (lf 116556688949312)) (node (lf 3288719403) (lf 69826572574799) (lf 8265096191712208519192) (lf 119855224127578))) (node (node (lf 1409359877) (lf 1017928978064244931) (lf 3195179) (lf 116555078336540)) (node (lf 30238650343447) (lf 14295916739) (lf 3219847) (lf 981883680853590068)) (node (lf 1008894837821472912) (lf 123710025195735) (lf 123154362843232) (lf 6845923392)) (node (lf 1466419) (lf 1666396739890462770) (lf 1008889887468552216) (lf 128651317149802))) (node (node (lf 1188963496839159814) (lf 12027736546106338197510) (lf 3293511) (lf 123153758814236)) (node (lf 18143619751945) (lf 9003002017000365523092) (lf 83571944439832) (lf 981884780365217846)) (node (lf 56628540137507) (lf 7181475939) (lf 774702701744455704) (lf 963882477289128012)) (node (lf 99517816152213) (lf 8523800663) (lf 94564711235612) (lf 828750302432985110))) (node (node (lf 1695879) (lf 44535388921925) (lf 3440993) (lf 819749698234925100)) (node (lf 1946378253) (lf 53332287348761) (lf 98960341893127) (lf 100064014680118)) (node (lf 10994466657705893576714) (lf 1071986469458690250) (lf 774702706844860440) (lf 1053958868151615572)) (node (lf 101717107974297) (lf 2105568) (lf 98963563118620) (lf 101165807747104)))) (node (node (node (node (lf 548875) (lf 114355115524166) (lf 548875) (lf 548875)) (lf 69823216672799) (lf 3162391) (lf 6845628444)) (node (lf 46731190542357) (lf 62127843418129) (lf 3482023) (lf 981879284820557868)) (node (lf 53330676293663) (lf 14832853197) (lf 8053587979) (lf 1053959967663112256)) (node (lf 7449468967) (lf 16040935630) (lf 954846691403137048) (lf 123153759010912))) (node (node (lf 13221601413) (lf 55531042086981) (lf 3211569) (lf 116556688949276)) (node (lf 84023517438318590189256710) (lf 14430134419) (lf 3408255) (lf 1053941275965259828)) (node (lf 11476967587) (lf 1843297) (lf 123154363039840) (lf 8456536128)) (node (lf 12282405043) (lf 1859795) (lf 83570400722968) (lf 675614715594063880))) (node (node (lf 614411) (lf 1663051) (lf 3490125) (lf 8456536092)) (node (lf 10330573015638421454856) (lf 52232775720983) (lf 4295196679) (lf 1053942375476887606)) (node (lf 10847144912192639614982) (lf 15772442787) (lf 918817891967795224) (lf 112158240014412)) (node (lf 1098977826827436180) (lf 16577650871) (lf 94566053412892) (lf 792716003695263766))) (node (node (lf 927837191354318982) (lf 114912724082885) (lf 3391845) (lf 981879282807078956)) (node (lf 6375596055) (lf 66526426865689) (lf 98965107114036) (lf 112156897542208)) (node (lf 1053937981860438178) (lf 15906726093) (lf 819738699360550936) (lf 981902374564741206)) (node (lf 12013887643) (lf 3227907) (lf 918834384642424860) (lf 999887084515426336)))) (node (node (node (lf 1106053) (lf 4362477601) (lf 3195163) (lf 8456241180)) (node (lf 117108257235091) (lf 1728595) (lf 3375481) (lf 94566053871660)) (node (lf 53330676293661) (lf 1826911) (lf 1008922873824018516) (lf 119853479051328)) (node (lf 12819226795) (lf 202317723713616) (lf 963853889852588056) (lf 128650914381924))) (node (node (lf 319495) (lf 14295802051) (lf 3359031) (lf 1053959967663112220)) (node (lf 6715326495144419672198) (lf 48933972254741) (lf 83571943637016) (lf 954862083760619572)) (node (lf 55528894341157) (lf 1585320401054597152) (lf 128651921014886) (lf 8456552512)) (node (lf 1499315) (lf 2007253) (lf 1053925884144992280) (lf 855785093397463048))) (node (node (lf 112161729912964) (lf 120410282221763) (lf 3473749) (lf 128650377510940)) (node (lf 828746454143238280) (lf 135254830145746) (lf 117656804573212) (lf 918834387595395126)) (node (lf 1450149) (lf 195719848296484) (lf 83569729044504) (lf 8634040113371674230868)) (node (lf 11437512784544503578662) (lf 206716307161176) (lf 918833285130780700) (lf 82469278236694))) (node (node (lf 5435957257) (lf 6376005711) (lf 3359079) (lf 1053936877918748716)) (node (lf 12819112095) (lf 1558297154224275530) (lf 116557292929088) (lf 112158642372672)) (node (lf 3020251173) (lf 1957999) (lf 83569595121688) (lf 1053959967663243350)) (node (lf 11946770586) (lf 3514795) (lf 100062269456412) (lf 909828290939273254)))) (node (node (node (lf 1335443) (lf 5033746499) (lf 3162407) (lf 1053954470104891420)) (node (lf 117110136316053) (lf 5839151171) (lf 3473785) (lf 819754092523339828)) (node (lf 53330676293649) (lf 53332690001951) (lf 117656804687958) (lf 123152148201536)) (node (lf 62126769446957) (lf 974931) (lf 963853891597418520) (lf 128650914381926))) (node (node (lf 1368199) (lf 117111747289221) (lf 3547567) (lf 119853613269020)) (node (lf 1253401) (lf 1531272257522401300) (lf 963853892201398296) (lf 98964503052340)) (node (lf 99517413499043) (lf 1013431976714698912) (lf 128651921178730) (lf 8456634432)) (node (lf 1466515) (lf 8121147495) (lf 918828887084204060) (lf 936823495189987336))) (node (node (lf 1433745) (lf 129207314768067) (lf 3473755) (lf 8456634396)) (node (lf 14698143899) (lf 53332287348821) (lf 9060679708) (lf 963870383869182006)) (node (lf 1450121) (lf 1925227) (lf 774702703086764056) (lf 1008922872817385556)) (node (lf 9076626847213796245654) (lf 140753864851676) (lf 1008905279020367900) (lf 882790195266093082))) (node (node (lf 10134659219) (lf 6375989319) (lf 3391851) (lf 7896161321232462676012)) (node (lf 14966579355) (lf 122610245001371) (lf 9060515904) (lf 116555078336576)) (node (lf 1062946280693907620) (lf 62129856929839) (lf 83570937298968) (lf 117655798153302)) (node (lf 434221) (lf 3227913) (lf 100063611633692) (lf 96762929397808))))) (node (node (node (node (node (lf 155653) (lf 107758045675588) (lf 155653) (lf 155653)) (lf 69823350956087) (lf 3260687) (lf 119852807749660)) (node (lf 1220629) (lf 1712209) (lf 3408241) (lf 954857687458938924)) (node (lf 18144022470681) (lf 999919527894007962) (lf 9060614208) (lf 1008923970718318656)) (node (lf 3288719399) (lf 69826438324327) (lf 954846690597830680) (lf 123153356193888))) (node (node (lf 2483101701) (lf 1613893) (lf 3244331) (lf 1053958868151468060)) (node (lf 47832447000599) (lf 14295916691) (lf 3416479) (lf 1008905279020466228)) (node (lf 123156108083344) (lf 123710025195727) (lf 1053965467167572064) (lf 128649974808640)) (node (lf 3691421747) (lf 2023651) (lf 1008889887871205400) (lf 8456700016))) (node (node (lf 1253513) (lf 98531217821735768159698950) (lf 3195211) (lf 6845923356)) (node (lf 48930482233353) (lf 1098999269653250196) (lf 98959536390151) (lf 1008906378532094006)) (node (lf 56628540203047) (lf 7181492323) (lf 810731499300290584) (lf 963882477960216652)) (node (lf 1098979476296319140) (lf 8523800631) (lf 94564845453340) (lf 720658409657204758))) (node (node (lf 1433759) (lf 44535388921869) (lf 3490145) (lf 918828887084367916)) (node (lf 2214830101) (lf 66526426882073) (lf 98965106720820) (lf 100063612108854)) (node (lf 11611234467) (lf 1071986469458690218) (lf 810731500105793560) (lf 116556286443604)) (node (lf 12416622745) (lf 3162371) (lf 98964099989532) (lf 101165807894560)))) (node (node (node (node (lf 286739) (lf 122052099637318) (lf 286739) (lf 286739)) (lf 12819292335) (lf 3227927) (lf 128649974513692)) (node (lf 46731190509573) (lf 62128917192721) (lf 3359091) (lf 1008900882584829996)) (node (lf 18143888220177) (lf 15101305045) (lf 9060728896) (lf 117655261069376)) (node (lf 12819243183) (lf 16040935598) (lf 954846691940007960) (lf 7517028452))) (node (node (lf 13221666949) (lf 55530505150469) (lf 3244337) (lf 1008923970718318620)) (node (lf 118208171548823) (lf 14698569923) (lf 3441023) (lf 98963563216948)) (node (lf 11476983971) (lf 1585320401457315920) (lf 9060532324) (lf 128649974825024)) (node (lf 1482931) (lf 1859763) (lf 1053925882802782232) (lf 675614716802023432))) (node (node (lf 42334217805837) (lf 58829979623499) (lf 3375445) (lf 128649974824988)) (node (lf 10330573015638421438472) (lf 52232641372183) (lf 9060220956) (lf 100063074844726)) (node (lf 10847144912193109417990) (lf 128658095751330) (lf 963853888912588824) (lf 8265105231896812109908)) (node (lf 1098979476296204436) (lf 16577642678) (lf 94566456066076) (lf 909828289865531414))) (node (node (lf 1140957193) (lf 8707854109071898132676) (lf 3424613) (lf 1008900880973955116)) (node (lf 6375858207) (lf 66526963769369) (lf 1008906381149601846) (lf 112157031759936)) (node (lf 1417261) (lf 15906726061) (lf 8633895965198249279512) (lf 1008923972329013334)) (node (lf 12752142506) (lf 3260675) (lf 954863182198259740) (lf 90165859631140)))) (node (node (node (lf 1204357) (lf 1441187619047604256) (lf 3178789) (lf 963882476215304220)) (node (lf 117110136283283) (lf 5839167571) (lf 3408249) (lf 94566053888044)) (node (lf 35736342700049) (lf 53332690034775) (lf 1053958868151468043) (lf 1053962166686400576)) (node (lf 12819226791) (lf 202317723713584) (lf 963853889986805784) (lf 8053981284))) (node (node (lf 581639) (lf 117111747289283) (lf 3424567) (lf 117655261069340)) (node (lf 7896026202252887867526) (lf 1531272257522516036) (lf 810731504870522904) (lf 954862083894837300)) (node (lf 10773132750418740527108) (lf 123710025113761) (lf 9060614246) (lf 128650377510976)) (node (lf 12282388643) (lf 2007221) (lf 810742494416699420) (lf 101164197281800))) (node (node (lf 81605370723245044590002182) (lf 129206375243971) (lf 3490133) (lf 128650914381852)) (node (lf 828750302635278472) (lf 122060220809366) (lf 123154362794012) (lf 8634031089679745056822)) (node (lf 1515685) (lf 61029808136231) (lf 1053925882802176024) (lf 963886876006727764)) (node (lf 11437512784544503578646) (lf 25233924184) (lf 954862082686615580) (lf 1071939182068809750))) (node (node (lf 5436219409) (lf 5302214727) (lf 3408231) (lf 94565516705836)) (node (lf 14966595743) (lf 1558297154224275482) (lf 117656804573248) (lf 963886874261880896)) (node (lf 3288703013) (lf 62129856929895) (lf 83569729339416) (lf 117655798071382)) (node (lf 532533) (lf 3547567) (lf 100062403674140) (lf 91265371258918)))) (node (node (node (lf 1597587) (lf 13624713411) (lf 3211559) (lf 112157702848540)) (node (lf 117110136283269) (lf 6107586579) (lf 3506553) (lf 918833285130879028)) (node (lf 88521290481808) (lf 69825498701903) (lf 117656804704342) (lf 1053965465221333056)) (node (lf 62126769446929) (lf 811091) (lf 1008889886126374936) (lf 8053981286))) (node (node (lf 9739988966106397196292) (lf 954875284410613892) (lf 3162439) (lf 123152013983772)) (node (lf 18143619768329) (lf 1098999269653364932) (lf 1008889888475185176) (lf 918834384642506806)) (node (lf 12148121765) (lf 1153045214564843680) (lf 9060728944) (lf 8456699968)) (node (lf 1482805) (lf 8121147479) (lf 954857684640038940) (lf 999873890375893000))) (node (node (lf 1695889) (lf 981897982156300482) (lf 3277151) (lf 810742495222071340)) (node (lf 14698111123) (lf 66526426882133) (lf 1008900883591462956) (lf 1008906380142968886)) (node (lf 1515657) (lf 1630363545429098570) (lf 7822194189957278826520) (lf 1053958868151599188)) (node (lf 9076653869361651826838) (lf 1720444884563640414) (lf 98962757812252) (lf 738678305724858400))) (node (node (lf 10403094675) (lf 7449731143) (lf 3441003) (lf 8265096202707324796972)) (node (lf 12819095703) (lf 999920078253867210) (lf 6711410699) (lf 1053958868151468096)) (node (lf 1062946280693907596) (lf 69826572574823) (lf 83571339952152) (lf 117656200872022)) (node (lf 434205) (lf 3293449) (lf 100064014286876) (lf 999895880608448560))))) (node (node (node (node (node (lf 286725) (lf 909834882774548548) (lf 286725) (lf 286725)) (lf 69823350956063) (lf 3293455) (lf 123151745286172)) (node (lf 15944596496403) (lf 62127843434573) (lf 3441009) (lf 8265105209906579554348)) (node (lf 35736342749209) (lf 15101305051) (lf 8053587975) (lf 117654455763008)) (node (lf 7449468971) (lf 61030076833871) (lf 954846690732048408) (lf 123153356210272))) (node (node (lf 4630814725) (lf 55530505150531) (lf 3309867) (lf 116555749425180)) (node (lf 47832447049751) (lf 14698602707) (lf 3359103) (lf 98962757910580)) (node (lf 2617548835) (lf 1008928926440472734) (lf 123154362925152) (lf 7517012032)) (node (lf 3691405347) (lf 2023635) (lf 83569729634328) (lf 630578720528236552))) (node (node (lf 221195) (lf 1712325) (lf 3244363) (lf 128649974808604)) (node (lf 10330573015638421454868) (lf 1761367) (lf 98965106622492) (lf 100062269538358)) (node (lf 10846928735012479320070) (lf 7181459523) (lf 819738698689249304) (lf 1008918474770874444)) (node (lf 1098979476296319124) (lf 7986798647) (lf 1053936877918584860) (lf 738672808166719510))) (node (node (lf 1695903) (lf 1495237412451287052) (lf 3514795) (lf 954857684640202796)) (node (lf 2214846487) (lf 66526963769429) (lf 98960341893131) (lf 100064014827574)) (node (lf 15772000427) (lf 1062978719843958954) (lf 7822230218754297856024) (lf 1053958868554301524)) (node (lf 101717040857240) (lf 3187075) (lf 98964502642716) (lf 882793493800976416)))) (node (node (node (node (lf 548899) (lf 130849266401350) (lf 548899) (lf 548899)) (lf 105015575691422) (lf 3293463) (lf 7516717084)) (node (lf 83417800140907063963435012) (lf 15101206733) (lf 3391859) (lf 1008900882987483180)) (node (lf 35736342732825) (lf 15101305037) (lf 112159246647372) (lf 117655797940288)) (node (lf 16040468655) (lf 16040706222) (lf 954846692342661144) (lf 8053899364))) (node (node (lf 73735) (lf 55531042021381) (lf 3309873) (lf 117654455762972)) (node (lf 118209782161559) (lf 14698569875) (lf 3473791) (lf 98964100087860)) (node (lf 8338730055520019054755) (lf 1585320401457315872) (lf 9060614244) (lf 7517028416)) (node (lf 12148170915) (lf 1728691) (lf 83570937610264) (lf 828750301493461000))) (node (node (lf 112711552835717) (lf 99739700883462732043010058) (lf 3391829) (lf 7517028380)) (node (lf 101715631349909) (lf 103367511432038939215151126) (lf 4295196683) (lf 100063611715638)) (node (lf 819750800901554310) (lf 195719848542276) (lf 1008889885857382424) (lf 963886875201421396)) (node (lf 1499191) (lf 206716307161176) (lf 819754091852234780) (lf 101165136805910))) (node (node (lf 2214731785) (lf 8707854109071898083468) (lf 3457381) (lf 94564711399468)) (node (lf 10805829787) (lf 1794139) (lf 100064618659894) (lf 1053954470104891456)) (node (lf 26941055131685) (lf 15906480301) (lf 954846689523925016) (lf 1053959967663226966)) (node (lf 12752142490) (lf 3318163) (lf 963870381587218460) (lf 1071946878650351652)))) (node (node (node (lf 1597573) (lf 1597507) (lf 3195173) (lf 1008918473160097820)) (node (lf 99516071190661) (lf 6107603027) (lf 3424633) (lf 94566053969964)) (node (lf 53328528744465) (lf 69825498701915) (lf 116557293158484) (lf 119854821228608)) (node (lf 1450033) (lf 202317723467824) (lf 963853890657894424) (lf 8456634468))) (node (node (lf 1122439) (lf 14295867589) (lf 3522871) (lf 117656200593436)) (node (lf 7896026205551489900678) (lf 1531272257522515988) (lf 819738704125280280) (lf 954862084565925940)) (node (lf 10773348927599370608674) (lf 123709890896033) (lf 9060679782) (lf 128650914381888)) (node (lf 12282388627) (lf 2023543) (lf 819749693805658140) (lf 74772696842248))) (node (node (lf 1187975) (lf 129207314784459) (lf 3359063) (lf 128651317035036)) (node (lf 828750302635262088) (lf 135254360342678) (lf 6711115787) (lf 963870382661222454)) (node (lf 1351817) (lf 13208400242012121219142) (lf 83570400133144) (lf 963886876543598676)) (node (lf 11437512780695877238806) (lf 2105565) (lf 963869282075574300) (lf 999881586957287446))) (node (node (lf 11879456909) (lf 6375989323) (lf 3424615) (lf 94566053576748)) (node (lf 10671579287) (lf 1558295504352788506) (lf 119855827861568) (lf 1008922871206674496)) (node (lf 97318390292621) (lf 69826572574827) (lf 1053925882802470936) (lf 1053959968065929302)) (node (lf 532525) (lf 3178761) (lf 1053942375476805660) (lf 999890383050309670)))) (node (node (node (lf 1597603) (lf 14161584323) (lf 3227943) (lf 1008922871206674460)) (node (lf 954846693886673028) (lf 14430150867) (lf 3539321) (lf 954862082686713908)) (node (lf 123156108132504) (lf 69825364451415) (lf 117656804786262) (lf 123153356161088)) (node (lf 11215908654132681342992) (lf 811059) (lf 1008889886260592664) (lf 8456700006))) (node (node (lf 9739988966106397196292) (lf 56630687948871) (lf 3211591) (lf 123152148201500)) (node (lf 48930482233367) (lf 1098999269653364884) (lf 83571944243224) (lf 954863182198341686)) (node (lf 12148056197) (lf 1859683) (lf 8456699911) (lf 7896161338824648720460)) (node (lf 3557072917) (lf 8121147447) (lf 963864884028997660) (lf 7674638245168773726220))) (node (node (lf 1302663) (lf 1053955576194228418) (lf 3318163) (lf 7822230229749414133804)) (node (lf 119857371898002) (lf 48934106603545) (lf 94567060521004) (lf 100063612010550)) (node (lf 828759099600830600) (lf 1630363545429098538) (lf 7895981166252251250712) (lf 116555749556308)) (node (lf 9076653868811560468630) (lf 1720444884563640382) (lf 98962892029980) (lf 828753601639006240))) (node (node (lf 12013707411) (lf 14027448523) (lf 3457387) (lf 954857685714108460)) (node (lf 14966579351) (lf 999920078253867162) (lf 6845628423) (lf 116555749425216)) (node (lf 1062944631225090188) (lf 62129856897103) (lf 7822338305145354944536) (lf 1008926171352268890)) (node (lf 368669) (lf 3162383) (lf 112155286831132) (lf 104465953243198))))) (node (node (node (node (node (lf 548869) (lf 999906875724726340) (lf 548869) (lf 548869)) (lf 69823216672815) (lf 3277077) (lf 6711410716)) (node (lf 46731190509587) (lf 62128917192781) (lf 3457393) (lf 963864886311043116)) (node (lf 53328528793625) (lf 14832853205) (lf 9060679744) (lf 117654589980736)) (node (lf 4228243495) (lf 61030076833839) (lf 8634031073187070640152) (lf 123153758945376))) (node (node (lf 10000375941) (lf 55531042021443) (lf 3178801) (lf 116556286296092)) (node (lf 84022336846697872777953286) (lf 14430134467) (lf 3383707) (lf 98962892128308)) (node (lf 2885984291) (lf 1004422578034032798) (lf 123154362990688) (lf 8053882944)) (node (lf 3691405331) (lf 2023603) (lf 1053925882802765848) (lf 828744803935240200))) (node (node (lf 352267) (lf 13960249480) (lf 3391821) (lf 7517011996)) (node (lf 10330573011789929414664) (lf 52232775721031) (lf 98959536390155) (lf 100062403756086)) (node (lf 10847144907794593103878) (lf 15772442819) (lf 83567178907672) (lf 112158239916108)) (node (lf 9002839869819446395028) (lf 7986667575) (lf 94565516541980) (lf 747680007421476886))) (node (node (lf 1695919) (lf 1495239061920055308) (lf 3375461) (lf 963864884029161516)) (node (lf 6375596059) (lf 53332287332377) (lf 1008905281637974068) (lf 963882476215304256)) (node (lf 15771984035) (lf 1071985919098699946) (lf 810731502655930392) (lf 116556286525524)) (node (lf 12819194011) (lf 3195139) (lf 100059853537308) (lf 87966836375584)))) (node (node (node (lf 77978150488493595035746308) (lf 35738356162593) (lf 3490073) (lf 8053587996)) (node (lf 99516071190675) (lf 1008921229322190992) (lf 3252619) (lf 94565517000748)) (node (lf 53328528777241) (lf 14832804045) (lf 963886877550231636) (lf 117656200593472)) (node (lf 11745452199) (lf 62129856716849) (lf 8265105198911463276568) (lf 128650377511012))) (node (node (lf 188423) (lf 13758931139) (lf 3391797) (lf 117654589980700)) (node (lf 118209782145171) (lf 1744981) (lf 83571943604235) (lf 98964502741044)) (node (lf 1351717) (lf 12986944728738332016672) (lf 9060728932) (lf 8053899328)) (node (lf 12148170899) (lf 1108019663920054450) (lf 1053925883205468184) (lf 747672310840082440))) (node (node (lf 112159850864772) (lf 99740291233317385788735498) (lf 3424597) (lf 8456552476)) (node (lf 6789122479188201341064) (lf 135804653068439) (lf 116557292929052) (lf 100064014368822)) (node (lf 1515687) (lf 195719848542244) (lf 83569594826776) (lf 963886875335639124)) (node (lf 34638307581975) (lf 25233924214) (lf 98960341893148) (lf 882787996242837526))) (node (node (lf 3288473609) (lf 5436465223) (lf 3506533) (lf 94564845617196)) (node (lf 10805829783) (lf 52232909840411) (lf 100064618741814) (lf 112157702848576)) (node (lf 3288703019) (lf 130307833036972) (lf 963853888912883736) (lf 117655261184086)) (node (lf 12752076954) (lf 3482023) (lf 1008906378532012060) (lf 101166210400294)))) (node (node (node (lf 1204359) (lf 4765294659) (lf 3309861) (lf 112157031759900)) (node (lf 117108257235077) (lf 6107619411) (lf 3449251) (lf 94566456688684)) (node (lf 53330676293657) (lf 69825498701911) (lf 1008923973335646294) (lf 123152013983808)) (node (lf 62126769446959) (lf 974947) (lf 963853891194765336) (lf 8456700004))) (node (node (lf 1237127) (lf 14295801989) (lf 3522881) (lf 1008926169741606940)) (node (lf 7896026205551422750854) (lf 1531270608053633044) (lf 83571943931928) (lf 963869283015376948)) (node (lf 12148056227) (lf 141302345375905) (lf 9060728934) (lf 8053981248)) (node (lf 1466531) (lf 8523817079) (lf 94562295316508) (lf 909801897425715208))) (node (node (lf 1302673) (lf 129207314800843) (lf 3391835) (lf 8053981212)) (node (lf 10404368998033136959498) (lf 135254830145686) (lf 6845333515) (lf 8634040096878999814198)) (node (lf 1515697) (lf 13208400242012121219110) (lf 83571339657240) (lf 963886876946251860)) (node (lf 7010591510958326464662) (lf 1941725) (lf 981883680853491740) (lf 1071939182068957206))) (node (node (lf 1812127763) (lf 7449731147) (lf 3457383) (lf 94566456229932)) (node (lf 12819095707) (lf 122610379350171) (lf 123154362794048) (lf 116554944118848)) (node (lf 792728653582860428) (lf 62129856929871) (lf 83570400428056) (lf 1053959969005453398)) (node (lf 532509) (lf 3211529) (lf 100063074762780) (lf 101166881636400)))) (node (node (node (lf 873787397950718084) (lf 15235326147) (lf 3309863) (lf 116554944118812)) (node (lf 954862087049461892) (lf 14698586323) (lf 3187075) (lf 963869282075672628)) (node (lf 123156108132496) (lf 105784551419033653416149022) (lf 123154362826848) (lf 123153758814272)) (node (lf 11879702701) (lf 679987) (lf 8634085116382599184408) (lf 128650914431082))) (node (node (lf 1188959098322862084) (lf 12027664488512300269574) (lf 3227975) (lf 1053965465221333020)) (node (lf 48929945346057) (lf 1098995421161226388) (lf 83571944325144) (lf 963870381587300406)) (node (lf 99517413499013) (lf 6913040483) (lf 8456699915) (lf 954875279242330188)) (node (lf 1387137825643986964) (lf 8523800679) (lf 1008900880973791260) (lf 101165002588180))) (node (node (lf 1433735) (lf 1679437) (lf 3408225) (lf 819749694476828716)) (node (lf 2214830107) (lf 66526963769431) (lf 94567060717612) (lf 100063612026934)) (node (lf 1400875) (lf 1630361895557480490) (lf 8264916047727113371672) (lf 116556286427220)) (node (lf 12416639157) (lf 1720444884563509310) (lf 1053941275965161500) (lf 747685504979615776))) (node (node (lf 14161191059) (lf 16040714443) (lf 3285391) (lf 954857685848326188)) (node (lf 14966841503) (lf 999920078253801626) (lf 9060532288) (lf 116556286296128)) (node (lf 1062946280693858444) (lf 62129856897071) (lf 7896161310237346398232) (lf 119854821408858)) (node (lf 1564735) (lf 3211535) (lf 116553870213148) (lf 909831590682116158))))))
set_option maxRecDepth 524288 in
private def p13280 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x35e09280d690e30dec1aa40a986f6080c424403d87760f42001c06f0306103405483f5000600f219ac33501a51296252883488530fac21441dd87920772437c0990fbf134c0fd84e689d30ea41d182d4849b0edc1ed424183e613a2006c21904990016006800504811ebe19f834c8f4f00e401b80350f5e1f1c05d87de817b1ecc05e87a690db13fc101853683bb06c40ee486b807200dc0d481d8814f029c0a3486987520eb409648678c5a0b7c31d42ef824a06240a3404585de011222cc45b08b1219624984690699218e1dc83cc90c30a7442fc3c9075d21761a0834c832303c40c8485b876e0f32224c44908dd127e1a0849f06b521660d780930391215e18a82f090ab0dcc1a1835a8477004c11d4853888e12120e5c13b0395214611182be8567114c159480f8496203a22fc45f065911f6185847c909f0d041a7482b852a0ad21e3c3c71055112e14982dd056910161e380a305ba0224166844b05690fce1de81d307a20fcc24e4047808e060420243e3806204941f14847830e03ac423484d824a04ca425c095039521261df83dc8d271cbc0fa86928d2b1cdc0fa8694894b129424848438682207241dc81b079d1c5634b81f50e751a2634487148fff00dc169468983ea1a22203c40706b91fc61c987cb87de126219dc33b047d06460c88068815300bc05444118302067420881608f7b03d404080b68ce70d740ff815f03d5193e19f834e8b8f0a4c16c82b4889f113c25545018276070a26bc30b0575129e1ba83dc853f0a7c21a44a383220832250c29f0575127e1a68497888e11ea247c307053e0af2246c44d08d20d341cd82b289170a7c16044898356072223fc29d057d11f614e82bc88ef05940f8447585b620ea230c49307a1117e22f8461089a125415a839907a111c614f82fa88db05941b1442b8856135a235c16503d510ae0fb8500881706ac0f54129825205a2024c049008e0d7a203c49508f50f5624a83d086bf0d041af406b80e201ac03787bc84830904205802c8677102c01e433986760f5419c42a5854a0c1419082fa86930d24215440388061ffa1fdc29d05750cce199812081fb03f405843e586d20d921ecc29d086909d610b823e801f101c007421d81f601e405841db86d20f620ebc21f043a0eba0a5c83d07f600b20a2c1d7074e076a072c0310295029e01983e4807f09d4053400b81ca002a016c02d007d00f6016803c81af00c40a24045808a035a120c033048108fe019823e848700cc121414980620522126c0490499093e024824e88cb19cc2e34463892e11d2219c4970865111e24b846a8873128c22343e9891e0fa2206c49f08190f8e24f83e2886f10e421b445d88ca118a229c46508a51126232844888b7122423e4443891211da21fc48908d90e8625383a0887b129c238441788ba105a20ac47f08b50f9e25083e687d7128420a43a189160e82007c3eb001d0fa61f4800e87cf0f9c00743e387c6003a0e3c3b3038d07261d981c8829b00e40a642bd87620af2058c037016102d601b80b4816f00dc05b40b3806e02ca161c3b105850afe1d882be85770ec415d42c187620b020e2c3b30389072e1d981ca83870ecc0e142d787660b5a095c039025510ae1a3801e88430db40bc441190861082201c7f1039e1f2a11dc01b0475051e018814680a7100c029440788fe101a205c43b07e91006208843c8297052c02943fd887a128422140a980a6102c054400780a60ff4200849f091e0fd421f803d000e08fa1f6c05307fa100424f848f07ea10fc1f6823e883f0dcc3274409805a1022206c3fd00a5102602983fd093e0fd401f43ed800e00fa036c4a3091a0e82020c3f9085500ee0168040801702ec0368183005a00ec22e841f028a002c0028408807700b41fd840d0075052e1f6814a884b117421243ff87fe014a179c29706260bca0b0c04702c1210614a82e910750fc61f88452907f208c1964835876e0f3a22bc4a308ad125624b8494880b1014029444d894611321efc3c1062e0f7a252c4a7094a20d220ec48f08390fe624783f88833205423343ed908210721f2c419083e0f941f683f5088220fa423c40100a520fe41f803e908b123c21f40a784320b2c121403b8076000c0534843894210a2205c40b1083123c200442d87da10b241fc0070481104625084108877127c21d4409814e00ec204849f07e920f61f6841e890f12a423cc4a308f1109e0ce8053084e127c1fe43ef87de121a40cc3b7103110d61d88235061e0aea1f9c3f3086920ee15a845307a20fc61f8849a9073043c1964837815a076241ac3b707bd10be251842e90670ecc0d481c490630f0c1ef4431894e10c2417c1e3105b0ec40d58099038920ae05181d2889f125c227440f87e2103a225c44b08ab129c22a434b8032006c1a54829878e0b8405182cc904f0da4184825504d520961e6832b1047125424b846083a30f0c10181d090430a4c159481f83da07c40948337832205a216bc1ab0385048e186826c823f015402e811e823b048c02b811c831b06341c642d385ae0e941694335866e0cd41ec481d879e0d3c40dc49308d3128c23442f584960bd240cc3cf07ba205e2488815894e1292409c3bb05c60f42408c3bd07a119ce0fb81fd0ce5171e30681f50b8d063e15082a3003d04ae095818f0299203e189829705e1) (ReplayFast.packedGroup 6 0x152a2aec56f021e1802294c5290e3e15ec08786108a5314a4320810d0b4514a608b81110aad00be017803103a9149e03c80b28a4b03ec05a43f190420fc401e43d585be0f52291c1ad003e023c0e2452181320afa28fc1f70b7113de27b855f05ca156a28bc6810d160b9c2b044f785d60ba433d42d18aba0b42255c3750956213a275c39110a60d32273c37b10ca193a22dc25905f5106643f84190c9d109e0398271084d05e61a0843f08b605e41a7421984e6086411f44db806e1f0c16587e68287050c1ab43a385ca208a098c7df0262145c1d184eb0a4e148429283b9079e13dc2488815015214a21d1c3c9074510963e583ce826304c429043a383be21aa0ecc039006e0eac1d181d882631094275852707760f3c24984690a4a147c327812f097604c427344bb83be0b5a098c527079e124c234864f08f204c426d85270a520dec2914425884a028c25d877d10be149c1dd8039006a05740ca8527006a0f3c24c83ef0a4a147c2878395119f088c437c283048d217e29383bb025e0f3c24984690c9e147a269c1a107411096212877d0a4e00dc25d82e310be1f0c27b810d09a5217e02e8055024110962938037084a12ec17187cc884b149c162803710be10943e6485f806e00d443780d08efb078c3ef4523903207fc0d881eb02be0594468852282f32344097815f02f111b61b5846c89430c1c250476983ee17d20dac5f503ee1b22057c0af09d106ce0d981b4862b0c543b4877c8d7306c435c48378792233a07ac0ff03d902c60d581c4810303d404080b09003086c00f47f78352217a154c25104d506d61e482a8835b06b40d7801e836706cc0da801e800700c40014769862e1da2386c6c907061b1a2b6c56d0e191ae61e48836841f20043fb820f0fc50006019800080fb01f403f83ae87bf0edc1ef4495879e20d435c424d892a0932386c70d0dfd15b62b682db0ada0ba42b748dd85c616222b6c6f305c615b2386c70d05ba15e246dc28d0671157646d82db05d2157246dc67905c6156a343c3730e610b46340868705ba158207ec2d501fa0b4246cc6c90aea028c38448d786820d6a43bc19910ed235605187cc911b0ef423741c39132070a42dc3750fe2216a36cc2230a1d12ae234888c87bf0f041e186d882e30dcc0b843d587be0f5425548b585be0b9433c4899826e04f400f469184920bc20b9c69103ea1c9a0b8c173090611a423c884f02e2234240dc89911a1011e0c080468b1f0ef445a4497879a206c427441585d20b6c2c7431f88d2113442784970569014e0298415063d234e14d81a700d9125e041812f039105ce1a0839302de05cc24b88d08d5f1abc468c34106b9116622c835a915322a434e432d86260cb2205c1ff02be102a153c2a70441233e15383ae919b11e440a867290530a5c189882891970dd41ee44a383e2128c0f6408d83320e4a007c1a7034a003c04648c9824e0fa4455c42302c1101e20383ce8ba722ac2e946b987721ae2463c1b903d51b861db83bd07721b82462c34306e60d72461c1ed037306dc0dc801e91830ef41dd86be917f086c12e467386860e0c3398848917b1fc441a48bb86f60e4245cc81507b5194e32981f70e6922de10183de862b0c7418a876a866f07c419b81ec9077206c1e6420b8362082c0f5465b83f6181a2dbc20d03d511be41d885c85670acc23745b38b6607cc0fd85b68b67196c2d943db87060efc1ed48b5834601b4230465d845212322e9c65d03fa174a229c45308dd10f621e849091670cfc1dc881c9163068c1e283a0915f07cc2ed48ad87720f3a2d9c5b303ea173a32dc1f70cb522ae0f988a983f219922dbc1f90b6d196e0fe865a914f07cc2ec48a583f61a8a229c4530571228e0f986088ba317440fb869a91430ab406d82fc913f08a4410489d83d603dc06e417b809a05ea263c4c703ee1392266c1f30999166e088810d0b3521c64388606913704442a94823865a208c1e643d5876e0f5244cc47b088e217244bc2a7003d0f761e1820307b9225615b845308dd1ab62ee81f70d4d178e35685e29127177c24ac495095522461d483a305a11ab60fd81f30c1d178e2f181f70d59222e44585e0911f124c1e945e591121792446c4830721177e1df837b07b5138e27185de911707ec0f9860c911307ec0f9861085530aa41d7488783f6179a442c089108111d6149847491070cc4440c82307a511d61dd84748bc317840fb86aa8d5f116c25683dc8bcb17940fb86ae892b125441a487f86f6212243dc87b10fb07ec0f9860490f717640fb86a2892f125c1a74871821e15c2430c6a5109b07dc2ed46a98d5207ec0f985fe8d53174c0fb869c8bbf177c0fb86a8898b132c2624847822e150a2bfc2df0afd132e0fd81f30995138e0f981fb0c15131626281f709c520c61df88708a2300c442340e786d61442022c0e700890ec61d88860880b008c426433b8526101201fc033007d0be607c82f88657080c418400586a60012004c2870655001e1f888128003001c00080090675029e1d681d8800b0014053487986160af243bc35110cb214c1c9438b86d20d1c129836087130e24033838a8a2305940bc42e185ba0b8417187588a1f0ee419f8865079d1096212851105be143a212c2e505b6145a17cc2f901b9011e0b08425008d21d6279887383ee1342005c1cf0015)) (q (ReplayFast.packedGroup 6 0x11c2068c2df05e5033e0fa80cc80130c4c00440a7806a143c46780bc8007000c066403d8002078c262401185b60fc2000c4f3000200440664001819a000401e81f7099d00f633d80d080030334000800383ee1362000c4cb09e6033401c8037000212cc00181ff028a12d410184c0802307dc25840038022000c25c40118ffe0c4425284c08007062423a4001800204c415780d10106000c23a80d1002200d401b80d3019a017401b81f709a20b4c0d5832101da128a001c0d1010603340ae847510e5000626584f30002000c08080cf006e00e40a281ff03b2029c259814b09720f54260400385ca0ca402e8055000604843f1400380020ca407484c510d60ed41d1811f0fc200dc3e082cb10e9000601e8001000621d4074c2e5006e0b4c06883110106117a001c001007a0b9419480cd09e6017402a8039006e00d42578121096a1f043f087dd0f5a0ef440881cf0746127413c80e9086e000c1094001807a0b9406684cb09e6040408c8109019e12cc25a8811092612442268815086200040c4c0830161000627984b5019a017c02e8035056a0e7c260820d06560f7418d820303a21ec40c480010ff9033e01b803501a500f617284cb09e600dc01a803d0526124c22682b5010613d408080cf016212ca27ac2e5007a124c22688210446126c22e803510de0cc2008c037002113ce05c805d00aa046c01b8035017513c61d681c4896f04bc16b415d80721ae2066c503019a00e401a84ff0a0e13e41dc88b30a1e04bc111815d032a091c1e8c28301790336066850a87830dcc1c8435386a61f42193c03707a1033628180cd0262190427983170a0e0b7c19340cd8a06033432084f2819b0334281806100be00dc1e084ff06f60e341e8c80d05961f5a1e0c0cd0a06141c193c3b707a2124440a8684819b141c281864109e60b8c25b82db09e20c9c1e083cf092220543aa831d09ea123c25080cd048a0ce23aac5030d0b177c27f43278a061904279806100ba0c9c28382db05c613c425b848f0cf7026426246418ffe0c44283889309fd034601a803701a1014e07580528bbb0dcc130c2610721174604482f08b3f22d434282db0cf515be31b862b063a19021c7c809071e1fe216cc30b0585060641b8180846b0b6411a435d875e0ab615682ab003d05b61e7849308f211c40b6835c88db0ee41b988ad05aa22cc23884990ade0fbc039839085ab0ee416a427f86ca09fc236418d8bc206342ee859f06f617922cfc5b302ca0eac0f581ff0bb617742cf8393032a039c09784190bc9167e0ff8481102a21242f2418d8b660d94236827f06e217742f085db0b3e0e4c24184690c9e04bc0c680e68b3f16cc0ca80e7025e22cc2f143a58ba207cc1d2435b85b62372130c26106b5114e408881707b90d9e1a3825906cd0cee19d877887fb07d42b642a9845e0aa204fc76b0ead003600683fd0431005e114845303c100460088017006a027c0684415853a135a1d2c1fb0bf90dfe1bf871b0c7e04342cf4333862a1e02048c091012e007a134c30704d109ce1df875481e703cc199400d84e6003213ac26f04e90aa618482a882970ecc3fb40f981f201ec0a540a7874a029a1bfc37f021e045c305437f913615d20d9c22905ca06ca196c2eb110220e2108c211110507a60cb837f072506e6051841482f70db40f4817b03710bce41f803c81bf0bcc06f832c88e31fc41e74269894209a4238412b85c62352003c089000e0bc207dc0fb025607aa3b5c76b0f360e0c3cf476b86ea0dec3cc47578f3a1e8c1b987a08eab0d0c1c183568b331d5c17485988e970dec05f4167861e0aea096c167025919ae07b820c884b0ee421283908b4307f40fb866a8b2f0dd4468407f80fe225a076c07b01da0372027c027009d162e08e87e28b030c543c4417d86d605940be457f850e0e42275c1ad03910786114834c838f06a40f08095038d10561e980c5081e126a170c13b09750b6617082d905d20bac3a542d985c21dac17082e70ea908d611a85a10b160b642cb4235846a10542c0423585ca15fa05fc33f09d502ee05d80be818708d4061469785b6227a346c3410b1d0d961b5816506c90bde09f809b03910bbe07680b104e301ec06e419387120e3413f8364829b0b7c17286f282970bdc06e41498292008c0a540fb83260532038c07104e2102205bc0fb016d090e1218353088220f4177427d80e200b2134c26904f9090e1a9821704f6090a345c56303f6151a05fc7e30f5a02fc3e046818e021c7c172873a8b231a5c34682e50d05145e0fb85c889ef13dc28b4045852e011222cc1f101ee07aa200c28706610bc614982db0569062e039856e808b092c22c82f0807f00fc200804482eb20ec42e406982ea062c0f880f700d1036e06d8163118d036e00f80db118512360b280e702fa01d40274449845221720a4c1250291099e133844906a1101e174859085ab0d0c1b9840682f306540bc41b3891a11820c0c1b3003d03d607c80f480df01bc0c08127004605b40ce8429026502b61e480ad05a916e61dd8313104916b618280dc8b470dd41ae42fd80f601fc17e43958ee616b416e8762800b09ec00240c3861e0b0a05ec425072902ee05e80c301761f32020c041033909f613e88be8adf049c0b684108ac31fbc0e787fc8abf18f42a881170c1115762ae81170222) (ReplayFast.packedGroup 6 0x11a4248845b0856126c20781bb027621640598079000618242b984fd0e42213c42e8025010a017c088810f016e1c62042c083010a07240d081468223028c02f80c7021600b41fb814f07d610143e34003871a0f34249849108b601e409d845502220a8c00182d685470c1c18581f70895044632184250b49000e09d846910ba088c00180830136117c088805f0545117e26b813b029e05240b1886888b7192c0fb872a88a7163c14882bf0a4e07ec0f987cd0c02028c2a3444b8c7a18bc2a888290c71045e08b859b10e21c5a21bc6450b4e1c8c3b68425821a0fb6076805e811f06ac047413185ca04c21cac03307d90dae1b5848c86570cac1ca41178c0e153c08b863a8837102c2e78563021e1a8a205c1f7108e17621adc35b078e0b8c203c54707e707f42ac43f18bce07f432f43d18b4218121e3c66703fa180218fc3410526134c18f435b83ea07dc2a082e30b790d1633281fd0bfd0bf613685fd03fa198a136c1f50a3d01ee03d867103fa182a03dc1f503ee1712026c04d00f505fe30c81210c4503fe37781f70c35036e32881f70e6501361b6804d005605fc136819507a101ee04e801b00f60bf407f80da864311642db42b3846e135a0d6c3bd079a12641f7849308f2125c1a0837510b606b42d141678df606e4380401983c6059c00c4237846e08c4102814910f10a8e0fb8550853316a4392875d0ede204c0fa84930d1e113409d80ed089502de05b812a83ab0acc0fb8186831319f40fe861e830f1c1417886f6828f10c405183c703aa04940c3814708360f9c1a282990741033e1ba84528033062400c80ce84d3026423e42658f1e1e2c3ca825d8706114a02dc321054a09a402d825c816f02cc29382a310f101de0698077016d023e0f1808f0161038607082648603187c16d862c85830d6c3a982e90b290ace30f82f10c5907460fb85f081ab1ab40fd88a280f30acc383407781aa01e4069403f80ee00fa0e3c1c703a1036606c82c085ff036418082ff075a03d2180c0d9060104fe0f986b2812b04fc04a8488815702ac07a82d2871b0ee41c643dd8df20ba42b9439983d60e62157c2af0b8607d430442af83ee0aba1eac6c703ee17ca1d4c1ab0ce50e8e11b823102cd06be0fa859e81fb0eb40d780fc83d707dc0f543998c2207f433b439783ee07d42da85bf0b7a080c1ea41eb83ea172a094c1ab05ae04a4335881e825306ac16b812903d50e361dd83bd0da90e0610186ae82bb0574244405b80b60ce21aec14905750d4e37e834b83ee18921a4c05900ce0a3a197c66903fa180a0a6c14d0e060b6c37a41118abe0434088859c81831ecc3df80c10fc501f61a5807c84670c6c11941e183c2101c3a6432b86561d3c171858486570ba416d8592864f07dc310431b83ee07d42e0430f83ee153a181c1f710cd0bce38b81f70c750b2e39481f70c910b260fb862c8583000418142b383ee18ba157c1fd0cdd0ab61d482fa840b026c102425f861e0a840a4809104720b0a126c59905b60b8c2c6424383ee1752120c1fb0c0108ce30381fd0cd9084e0f986b4841b07ec30642058126007a0f0c2e305b6160a0eec1c70c0d07660f9886083a322bc30341c783ee07ec35241c3827a071a0dcc491102a124c23c85970816129a0d9c07b013906b60c58390832f08a423740ff81fe128a0c8c2230829046e1ba811e80b7016c032811a80030004156418180020602048c001012105ee000817a831f0004275407f800201fa034c00100d1036e00080da831300042914179800220020b3c001035905760008898829700040c8401f8002007a0a4c001031d03ce09780f2828b06ac0f18500826308a40d9839707320acc1a641218cba118208fc3ef02f20e4a08cc24b093d042632e888e81e7078c16b40ed81061222075c001055a116c00f40e580020d22047c08f019f00040e140cd8612076a053c001026e22641a3835c811b026424740618466059a02fc2e30371017616f85b88007000c0e44055814203ac1f940398072072201ec2dd104100e61d68878806f0c1c245403586e60232002c26f047d000e1d682c08003033400080030a6600f402a8153097a10ac29a805d0506017c28d83bb10260b8c05e84990922065c0cd83ef102a0e44002806101e61e9c29b84a507020cac10280e4800b00dc01a80050f6a0b2c3d54005807200dc00287f30fa21fac0518148800b00e401b800505961f1a030c039006a1eec3fa80051015017e3ff83110a6e00e401b805e80bb000c02e8039006e146c3ff83110a6e017e25281ff10da0774276405d80ba033c00081570006054c26e80e70a6101761dd8003006a091c111846f0a55000e001805d0a5a018402f852f071a224c1bd80ed06221ffc28c405d819a00044568491102a029c084805d03be13bc1ee853a82130904066405d819a000445680a70212126c22e803d00ba015401a86d90232091c0a982830a1a0a34098812105d6045c19787a70fb61f9c3f284db0485046600081df115a124c234833f04be07840308055006a091c277828f0a2a105428e82e301460462084c03d097d029e06688ad09320fbc2498469067e00d4327834d025e088c05381950332091c141842511760dcc0844119807200dc1a987c68213137c0738538814f0ee405340ed806e093419382c705921f4a074c3b906e6))) (q (q (ReplayFast.packedGroup 6 0x1ce201ac3a701f90086354802100060a740f281d9077a0f34249846910ba088c0f984d70816162a010c003077a0f3424c83ef092611e41ec80d5038e0e941a181750bba001e10686aa800700d401086d700061b4c2b580070be900d6010807b000600841c683cd007a124440a80350ee21dd40548776806b000c010838d079a00f42488815006a16ac2d780a90b6100d60018021006a04ec1c683cd007a011c149849108aa124c22685d101460b34188864502fe0a8c08088db06fd011e1c683cd0936103c24c83ef0886124c234813b0eb6144c2c387510ec20cfc24480830eca07a43d7864f004a043c11e837d06a900f6249844d0df615d438485d10c1500d62718021816e00840818035016e0e341e68499004200f41b681f707aa17dc06485f0807b0e341e6849907de124c23c844d03ee0f542f685450bee17a41a185dd007900d605b8021000600b60fb85ea8043008405b881109320fbc249847908d2000c01680470376204424c83ef0886124c1de80b5019601e40fb8633006a16f2065c36d03ee18cc317862d01930dcc08f40b5859211e424b834102ea197411687430e8200d416a837310aa049c1aa821900bf04cc20b8440808f1d4c3a78343006a0b54074867902be065409d84210e7a177442e874c805b008402080b6804302dc408849907de124c23c8469000600b40108047102212641f78493077a07dc2aa85510a9e00d416a80e9092e19742a0815f032a04bc0a340478b0a16241a1803505aa03a42ad815f032a04ec210857d0bba21742c14021805a011c003802100be190a010c047005a02dc00180210532017e1de810d1021011e05b800306960084193403183ee07d42dd402d816e00c4149802d03ee011c2b3868d0b49011e1a1858f0a8500b60f280b7025600b405a852501de05641074031816e000c01881f30ac900c6109813f0043028c408849b081e12641f78443077a0d0c08880cb006a0b541b980e907820d5c0cd80310282011c0b081050846017c06483f9004209f205bc0b70d7e000c35e856911820f34249844d0ba2179a086c491063e124a05bc8c1079a12641f78443092611e405b87070e160d0c08882d506e6215407483c106aa08640398441085a05bc0ce40b79182000c1e68493089a02dc37c85730ba2182205bc3cd09320fbc2218343016e043416a837301d20f041ab8073028205bc208410d879a124c22686fd0ba21832076c34302220b541b980e90782049c0b68073033a10a409a40c18922124c37e831f0e4902de2bb846d0ae100b609580b50a4e03bc0604003800600b43b480b7005a000c07683d4820707dc0fa85b481db0e341e684930922205423c81f7035619cc2fd40b7805a000c050c1f303ee1732016c003071a0f3424984690ad21b2435f86c5109e217409782230046179c01686c305b2026c0fe865f00df117c16b402d8bce0cb418b86ce8047221c34c4003871a000c011802d00de0f1c11983cd0932110c06581110936103c2488455092611e4234884f10ba01240978025044602dc05083f3079a126422180cb0222126c207849108aa03b408640a18142151a05bc3cd092611a442e8223109e009423c80490932110c06581110936103c16c808308da183408183f280df00b4011800300de08cc1c683cd0932110c06581110936103c249847908d2213c42e8049025e009403881430b6501c60fb81f50a8101be0fb81f50b7900b603d802380060e341e6849b081e124422a84990886124c23c8469005a0d0c088802300e2213c42e804900de009411180b3019602dc345810d814207ec08186a3010620a401b86a0816f079405b84530ac502ce120869e80e3000c0168023038d01be001802d004607940f9804100de047420d87e280df02dc0fb8542808307cc1214023871a0f3424d840f027621640598023008201c42b880a3021a04ec0dd80390f8a1c9404182d501d201bc063407182760e341e68491102a124c23c8469109e21740248223004a01c407681ab020f19cc2bd40ed879a126422180cb0222126c207849108aa028407681038146017c063810302161022050c0a30c0a20a430180370106017c0638115020e1022020c38d079a124440a849308f206ac339870e804704ec1c683cd0932110c088804101960284187885901660f3424d840f0146008c086c11d022e1f0a011c0a300721f14041805f018e043408281130046135420440a1871a0f3424c8443019604ec088849b081e124440a849308f211a4427885d00920094050814303ee153445b8556828f10842a4414381da043e051805f018e0414089840881970d0c1c2823d06a902861e6849300e311a442e822309ae0b641d6809b021d010609d838d079a124c02082c903ee0f342498469109e2174012847900921264221811109361174207854b0c5615742448083018a032c050833100e2208a088c343070e050a020c13b08d200e4164809b02222172016c4e30276216421b80b3010a051c305857511b200b408e837f0f8500b609d8859016605ac001838d079a126c20780b700721f140418157029e143c02f80c70f921f1c012810b005a060c02041478276021421b8003028e0dfc0fb82a387da154a0a3c13b0072026c28781118446135c1d6810f88be1402042c63103ee1c22001c0d5055e05ac1c683cd0926) (ReplayFast.packedGroup 6 0x11e4226846909220d04024846f109e088c0128041009a173c34f84e100421a74043830d051a0db4149822704d60e8412481a506be235c1f48185115501361de8085079d010622683bd01121a7c178869c806b002400183bd0616010401a85b280830b0c111846f03b900d61de830b012e0774237822309420aec02d8148805b078c0e5400980120ef400183cf005a124c24c814d006a1c1438583c700820db408d870e806b0ef4016814d006a0f3c24d845d0926115c22680c1009a1c5c0c3823301be020c07180950e2212240688331080204e418882830dd20db418482a91142007a026c3bd079e124c248831f028a0d1201ac3cf0922124c3008607063e17fa016c3cf0926115c2348099011a030c016884f002301bc09781a10391002600183bd079e126c22e8493089a1264004814d009a16cc03e85cf0d461a7c27284e10d4a1a7401a86ab01160044043834105260db4113806d01c6069408f80d106620f9c1bc837706320a2c1ff40098012030c14f84350b66016c12f4009877a0f3c24d845d092611a41d2800900be07ec43e82df0c0100260e3834110ba088c25080b70d461a7c2f080090d4102de2c781fb0c020a5c301407d80fa196a026c44d03ba0d04044804d0d4502260d181fb00da1aa41498600810b124c03ec469037a213a037c34108d201b442e829110a1017e35182df0d3d016e0db816303e21164138405585b208dc09c8038809b1a742e3869e80831b9c32e86f2806b0084352402d8dd21c5c382880f0e21000e01680030aea07dc2a94003805a000c17480350df607dc3114035806a000c175802d0082013420a822300fa143c0fb8644809b07dc31f4041805a1c6c20a805f0e5500d600182e3010a00b601680350ad207dc2a2402d806a000c1748041005a1af2020c00305d60b8c01a8041009a015420a82230dc211bc0e8405583ee17ba026c2e303ee17b2020c6bf0d861b1420a83d9044608c435d804d00b604643604035806a0154038804100ab000c1de82e900de0f3c2488815092611e402a803503ea174c0d586830ce619fa037c00305d2015401a8701077a0f3c2488815092611e445481ab0ce61be202ac055006a01c401a840700ab00d41de83cf092611a40448055000600d41ad4055882a088c42e8232808301540204035806a010402a81f7077a0f3c2488815092611e40d585510ce6155a02ac3bd079e124c2488479102a06ac0838572806b000c01a83bd00de0ba4171804103ee0f3c24c83ef088606ec0b5861f068211bc40e862100aa189201ac06f00060ba437b8003006a0f72037c0c503ee0ef41e78491102a124c23c8469016e010403784150446217416580c70c8501be05b800305c601041de806f0c5903161de800305c602dc02083cf09222054249847908d2031420a822310ba0b2c39080c7874619ca062c70500df06ac1a0846f103a0bdc111812f00dd02de00182eb05d2022430e81f70de9022600182eb05c6010404483bd079e124440a849907de124c23c81f705e618ac1a0846f07b206ac30a863d0bba19cc3c3408980060bac02083bd0e2e0f3c2488815092611e438c846d016d0106020868b03ee07cc2a1404180060ba435480c500060b8c04483bd079e124c2348041082a088c42e81d88113031400182e3077a02cc04481dc818b000c175887a816b07dc45340a1914a1812044c19108dd008634f869b0d2e1a72001c021036a008405180210112000c0dd816b058a028436286c70d960d041dc886306e605d42498499023e11e41f7836d0bba1aea051c10307e102861e98493093211a422183ef03ee0f542f885f707720d0c3d780550c9d022601080238142008a026c70d0d9d00860268021077a0f34248881501b607dc32580a90ca901f60fb864a809b008403d8021077a138c399800302761cac3058575079a126c22e849308d21c8c3d7822300fa1bec09088850dda1c4c18481ab009a122203ec4150e360dfc20083d90dd9017e36c8722808f01f404e403d83ea119402a85c2804300842d983bd079a124440a849308f20abc1d48398804300f401080a304c9008601e881109320fbc221800302d600841de82c50682048424b817503ee07cc02f836d008d017e30b861b00ab00941b982d507820d54093805f04e900f601083bd00060b1401e857109f60f3424984990922126c2268443102a103c39083430222181c04482b5073e1ca41ed838304e601544248355039e09e406280c702160e5201ec021016a0ef409083bd079a124440a849308f2126401e836d016e06b4343811e816f1cb41d48738816b00841de83cd0932048406a83a506da0324003407980620d12010c02100f207dc1a980cf0c5101e601086f70df200d623686fc8043008401a80791022124440a849308f20abc0d5867303d501e601a83bd00060f3424c83ef092611a411983d910ba088c20a83d108ca0abc17e83730afd00d603c803503ee191c051c0cf059501e601a8003077a0f34249846910ba088c24c83fb07ae07dc023c047019e107c08f40478cb209743264035877a0f3424c83ef088604ec0dd80350e421ca41c4872506f603b43f64035800600d41e6403d8dd611b407f4035892611a442e8223082a0f641fd803507ae126c22e8491102a124c23c8499007a046c339872c807b1c7c37885290802)) (q (ReplayFast.packedGroup 6 0xb40a2808f05ae055403b82ed02a200740d580fb105a00f402880b1010604bc10a801b01720ecc16280ab00be128c111821b043e075c1da800d00d60dc402a8465013e012c1ac836106ce0f5c0f380eb059e100c13b824f088a21141fc823f007600ba035c05508ca012c035823305fa0abc20c80bf04060a1c1e8406b8d02164443b87968097198436886db0dba012c2fc40558466143c157404d8332139a025c04b050e099a006c06b001a013401d83f5087601541c7827b047d0156026805500da0ae4228843f07de0d44037406d8ec61d7c03680be80ef006c0d58081015600fa036c7590ece0a1c39f4061810200fe03680f100ed00f609e884a806309641558220805b00f403081ab05ae02c403e8501027a06cc04381ed01ea01c40d5850105ae04f4058809d012203c40ff8065036600c404a88db025e08ec12d871505a600b4045823305fa01e420c8229100e200c3e787d9007e201204ac0f10356140419c828d05a6022c0464091860a2282046c23305fa042403c408b87fa0b42044c28d06d2048a030c2d7027605540d580b100fa01c408e80ba807b0b5c09b813d007a0524159403d85ae04f409b803d038a024c102814900c208c4250808100ae0194147805e807b07041d1803c810f06ac05880858366128a038c071080d020606e84a280fb020410e81ec80df15fc3a3406d835607b43de82ef01a501ae1e6849308d211341a882b9031100b601687670dc60cec32b405f82aa091a02ec25307c9016e234864e80ab1d643a28783002e1e12026c7490f261e6c00b876680930c542c0833306261dea01ac369006900363d287b90f6e1ed4131800c807b13c415f401984a6006201dc06b007500d60c9836280171fec3fa87e90faa002c3dd40318036005404e402f8ac21ea2016c7790efe0c743d14017867e005a010c43d079d00261a1838307b60b1c1aa40038006028c02a802300070024001807a80130154004400f88d211341a6839b056d002600184e2800f0b6c0904003877a001c1e78493000600242d981f7037612641f7844308d20b14119834108de00f442740038006051400383bd0041001e0078233077a000c00383cf092611a4079884e801f000c0a280078b66003c1de81dd000e0db41e78499023e0dcc06a40118d4207ec301400f80120ef4001800f002200b4134802f079e124c234826d0062112418d402f801e0024001802d04d200441de834505fa065c119402d8b6600460018145077a0044010c3cf092220540f985e111961792008c05500220e940ee86a9077a065a008c00f00121054111800304d222340ee400f8012000c008800f077a16cc01081f703ea16fc172882f006100862d983d105ca0d1414e8521044611bc119400f80aa05ac00883a5001e07dc0f980b505ca1aa42ed83bd079e124c23c846909860d04237884f009208ac1128034801f077400880a105ca1aa41de83cf09320fbc248849308de088c2508469109e11e41d28225004a0d040b580d50bba17841a08431034607ec458802f001e180a008c3bd002200b40fb81f504da16fc0108464805b01540b5802d002101261de84a1044607cc2378860805b20442498479077a07dc0f983a5038e130c1a0802d02ea125c1118025044a128401ac5d70496234c02440118006004401a8233077a0bf41e88497026204bc1a28099091100d602a80118b660ef400881dd005b1aa409083a4802305ac1de83a5038e05d411184a1077a05d41128497004a0f3424984790682124400881fb09c21a8412580490536069c1d04011877a05d41128497004a0f342498479068213242e786030b1e003e125829b009100260018009001e00d4008802d00720ef41e78493089a12640fb805b06020f3c24c846f0562013202dc36d03ee075402682db0c6a046c319404d86da18a408d8352807307dc0fa803105b616f2008c05b006a003c1de8009079e124c0018011007200c423481f7009900460d783bd079e124c04c83030682004440e405b801e01560a28002809b0b6c02a86128073026401c804d025e210a02ac4490c5900d60018009001e00d40a2831b077a0f3c248849303ea07dc018831f0b79012602488d706be0614464404d8132015418d4035801e20bc001402d8132030a010c2870069003e0048003004200b40f9800f0d6e0b6c358400f877a0d0440e846f004a0f3c2498479009202e4007402d8042002400181f310c202e41de83cf092611e41a08175092e0124012800f877a0f3c249844d092207dc35484c30baa0a4c11382f1001e0e82010c00903b2000c004802d00420c2c1de804d08dd00b601681d9001100b6016830b00060ef40ba804d8446135c16184a1054216cc02d8090805b0024001802d109a07cc0044041840202940e9402d877a05d40f9822303ee02d401685d4806b084405e402d808612842eb886f00b900860f981f7016a0b7c2ea4009806a1c1400486f7077a0b6c1e68493089a0bc40418021000600b4119403580420ef41a0881d025e122401083bd079e00d438581b90e1d00d61de80210012020c1e78493089a0bc40b3835280130084004800301320c2c15e82c3011a0ef411182a1052202641e7846f0926181c38880350472097c1198139031d00d622b84390dd2092c07082f4804300d400481dd0b6605ac1de83cf0926) (ReplayFast.packedGroup 6 0x85e30002071c0018005025e000400a849308d2193c06a4003800e000c0dd888b1112003406a40078006005400080090362001a004c0010006178400a849907de124c234800b02ca082c01a833d069e04bc2108195072600242f2400789222054249847901aa001c2f2400d86f60cfc0e68015001e224c00888b310321264006844307de107441888bb04de01cc0094015879e0ee441a873103e6000424a40138a22004c00084c6802707ec266401186f622f2007c3b900420d5a006c18301ad001e33984e2800700040038003004617941de83cf09320fbc2d9888b02ca00540048819072607fc0ca846b02f607ba004c37b01a9001e00083a5000e07cc003800303ee0632003c007000a04bc0fd88b30d4d001e30883b7000a04bc003881d0682138a003c005025e22cc1db8835103a124c19e839b073a11a4217845706a2088c11485cf03f206fc04185ff006e0b6423f80070b8618e41b2824910ad001e2df86370ade1a441b24005800200140ec800103ba00160028001074900160008007000a17940f981f7031a06c400b40078b66003c05980070d5200342f280070d52222c271834107760dd400c801300221284111885d02ea035423388150011004e18e8044800f0eec003400f801e02842d9800502621aa400681b1002e1792007c5b3000a003c27185e5076e11bc1118229082a1aa2007c1b102fa0dac23b846b01ce003c00980f701ba16b413f832304ae0ab2002c00300360e9400282fc8037000400185b3001a1aa4114850f01a900661a0847308c611a423c848504c2217200ac34700b9003e03a8068801b05941b5800f001a004c00a803700320eac44e847680330d9413f825a802f20d4249849109c6233406a400f86d600a40be400b800216ca002c00d0911000600b81ab0a02002c00082e1000900361b5802702f900060028017000206a400683c9106612ec09b801b001e0c1c00c401b802e0014000800d097604dc419809303520ec41a3801a801b00741ad800c8033024c04d83b3003e075c00c401d802e20b4000c00d000a005c1d98025000200741e482d7016204f4023401d896e00aa000c025000a06a400b81c305ae02c409b800f000202b400e800c804b003400281a9002e0ecc16b812f026e04f4012802b030202bc072402b849a07842b682d1058201341954025801a00140d483b3002e0b5c09e8137011e0d1c0c0801d80f200e416d83c6801b005c16b812f001a0ee4157400d801a0f3200bc1df0009003e19b827100c605a422c400b803a07d401e40058016000c04f800f0056057c002879f0f361e4c39b86e30f460efc1c040058016003c015815f02d6000c04f81bb002e1e843ce853f0f2e14f439d86e50686234440d83c508f611e4223843308c6120c327811106aa0d5c1e08393004a085c1378125033604cc209843b07c6103400281a70081005e005800f0056057c0b581ab0006027c00b802d005e000c01d83bf04061abc329402f8dbe1e641e18380805b1e443c686dd0686232c24385a2805704ec24481ab064201640cf8421009e05da00bc0030e6a1cbc39386cd0a0a142400b84a9095a11a423c83ef0c9e23141e0818b0725005e339887f0bbe11e4104820709060f042138392801f000c34a804300061a4c018873502e219d2005c00b035604ec0b280e7033e0c82006c4930466016c157400b835600340f183b302ae054c0a7815b091201f40058859013603940968149040a00fc1d7802f0795002e24481ab0766002c1cc802b0652020c024802d02e6005c038846501460bf4157804b05ba0f0c114833f0e960dec176800f05120a142398483095220c41ab83930152177c43f803303061424029404b85fa0abc3448229052a22543d7402b851a00ac0d984a303da07c402b806501ea052c19c402b8056009c044404980921b841e78491102a020c146830d009601c423280a300f20abc42080a9065d012e12a882705fe00ac042400b8732020c0058049005a08cc00b84f703ea15e4173871c802f0bf400b82ae809301c403c82e90119002e1f0811d00fa020c0ed80cd0096015411a83df00a200b4024800b00bd01460388079072e014202fc695055e1a2443f844f10550156025807d05a50146420832e809703d407c84a28087000c0b9403f8462081201ec60f03fa19d2016c02d0c4d00ee0fb85f8805b07dc37f401d8b9207dc33a401b840a057200cc09b06b90036006802d011e0b5c00c828d045e017a00cc019001a00b4047801d028a06ac01e803b003603d406c8043007d006e00d81ab01020c2415582fb064a019c140838b025100ee00c800d005a023c00e80b1028a00f403f8043045e091c1108283068e22440018311013e1a541c8848107320abc45c807a80330034016808f003605140d5803d00320944094806301010036016800d00860b5c097808f028a06ac01e83b300760f2c0eb82470096207c1b787bd0669012e016803d05ae04bc006803b0796010c047801b03560ecc05380608077010c047801b003a05140d580ab01020a940bc8259048e000c1418695073208cc255807a807300e4018c1f50a2d00be00d84e905a60a9c07a82f909450036016808f028a0034021834902520d1c122803100ed003601682d7011e06ac1d98155001a0f2c0eb8246801b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13280 : (runProg 6 (evenMask 217) (s13280,get4 s13280 0) p13280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s13280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7737 u28 28) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1559,Z3385,(R (R Z4982 u78 78) u96 96)⟩,⟨(R u65 Z424 65),(R u71 Z2023 71),Z3826,(R Z5275 u124 124)⟩,⟨Z758,(R Z2346 u125 125),(R (R Z4451 u96 96) u115 115),(R (R Z5616 u96 96) u127 127)⟩,⟨(R u7 Z1132 7),Z2833,Z4861,(R (R Z5837 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z37 1),(R Z1706 u99 99),Z3519,(R (R Z5016 u78 78) u115 115)⟩,⟨Z499,(R u121 Z2117 121),Z3868,(R Z5344 u96 96)⟩,⟨(R Z809 u96 96),Z2428,(R Z4654 u115 115),(R (R (R Z5638 u96 96) u114 114) u115 115)⟩,⟨Z1235,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4887 u124 124),(R (R Z5871 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z1788 u36 36),Z3649,(R (R Z5041 u78 78) u127 127)⟩,⟨Z557,Z2187,(R Z4046 u127 127),(R Z5435 u96 96)⟩,⟨Z932,(R u57 Z2512 57),(R Z4734 u78 78),(R Z5720 u115 115)⟩,⟨Z1322,(R u57 Z3030 57),(R (R Z4931 u78 78) u114 114),(R Z7192 u28 28)⟩⟩,⟨⟨(R u71 Z329 71),Z1925,Z3760,(R Z5220 u124 124)⟩,⟨(R u30 Z660 30),Z2249,(R Z4261 u96 96),(R (R Z5502 u115 115) u127 127)⟩,⟨(R Z1044 u29 29),(R Z2766 u125 125),(R Z4782 u124 124),(R Z5779 u115 115)⟩,⟨Z1423,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z4949 u78 78) u120 120),(R (R Z7446 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7823 u99 99) u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1572,Z3422,(R (R (R Z4986 u78 78) u96 96) u115 115)⟩,⟨Z453,Z2046,Z3830,(R Z5290 u124 124)⟩,⟨Z768,(R u126 Z2382 126),(R (R Z4463 u96 96) u124 124),(R Z5621 u96 96)⟩,⟨(R u7 Z1148 7),(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4865 u120 120),(R (R Z5852 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z68 65),Z1729,Z3546,(R (R Z5020 u78 78) u127 127)⟩,⟨Z515,(R u121 Z2125 121),Z3882,(R Z5348 u96 96)⟩,⟨(R u65 Z843 65),Z2454,(R Z4670 u127 127),(R (R (R Z5642 u96 96) u114 114) u127 127)⟩,⟨(R u121 Z1265 121),(R u121 Z2961 121),(R (R Z4891 u114 114) u120 120),(R Z6757 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1871,Z3677,(R (R (R Z5046 u78 78) u114 114) u127 127)⟩,⟨(R Z571 u28 28),Z2196,(R (R Z4069 u78 78) u96 96),(R Z5439 u96 96)⟩,⟨(R Z941 u20 20),(R u121 Z2551 121),(R Z4740 u78 78),(R (R Z5750 u120 120) u124 124)⟩,⟨(R Z1339 u94 94),(R u121 Z3060 121),(R (R Z4935 u78 78) u124 124),(R Z7244 u108 108)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1951,Z3776,(R Z5239 u96 96)⟩,⟨(R u7 Z723 7),Z2258,(R Z4302 u120 120),(R (R Z5602 u96 96) u114 114)⟩,⟨(R Z1072 u69 69),(R u126 Z2806 126),(R Z4800 u96 96),(R Z5794 u124 124)⟩,⟨(R u93 Z1490 93),Z3321,(R Z4955 u78 78),(R Z7483 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u30 Z1620 30),Z3443,(R (R (R Z4990 u78 78) u96 96) u127 127)⟩,⟨Z470,Z2083,Z3858,(R (R Z5301 u114 114) u124 124)⟩,⟨Z774,Z2401,Z4562,(R (R Z5626 u96 96) u114 114)⟩,⟨(R u71 Z1169 71),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4870 u114 114),(R (R Z5858 u114 114) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u100 Z1740 100),Z3572,(R Z5025 u78 78)⟩,⟨Z540,Z2151,(R Z3974 u78 78),(R Z5376 u114 114)⟩,⟨Z882,(R (R Z2480 u46 46) u64 64),(R Z4694 u115 115),(R (R (R Z5646 u96 96) u115 115) u127 127)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u126 (R u121 Z2997 121) 126),(R Z4900 u127 127),(R Z6839 u28 28)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1902,Z3712,(R (R Z5051 u78 78) u120 120)⟩,⟨(R Z596 u108 108),(R (R Z2236 u99 99) u108 108),(R Z4086 u78 78),(R Z5462 u124 124)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4746 u78 78) u115 115),Z5757⟩,⟨(R Z1363 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4941 u78 78),(R (R Z7274 u99 99) u108 108)⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1986 7),Z3784,(R Z5243 u96 96)⟩,⟨(R u71 Z739 71),(R (R Z2316 u46 46) u61 61),(R Z4430 u96 96),(R (R Z5607 u96 96) u127 127)⟩,⟨(R u30 Z1081 30),Z2825,(R (R Z4832 u96 96) u114 114),(R Z5807 u115 115)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z3337,(R (R Z4960 u78 78) u114 114),(R Z7591 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u1 Z1672 1),Z3498,(R Z5008 u78 78)⟩,⟨Z482,(R u57 Z2097 57),Z3862,(R Z5314 u96 96)⟩,⟨Z778,Z2408,(R Z4598 u114 114),(R (R Z5633 u96 96) u115 115)⟩,⟨Z1197,(R u57 Z2940 57),(R Z4875 u127 127),(R (R Z5864 u115 115) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1756,Z3620,(R (R Z5031 u78 78) u115 115)⟩,⟨Z546,(R (R Z2162 u46 46) u58 58),Z4014,(R (R Z5411 u115 115) u127 127)⟩,⟨Z895,(R Z2502 u108 108),(R Z4718 u127 127),(R (R (R Z5651 u96 96) u120 120) u127 127)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u57 Z3020 57),(R Z4926 u78 78),(R Z6874 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),Z1914,Z3738,(R (R (R Z5055 u78 78) u120 120) u127 127)⟩,⟨(R u93 Z641 93),Z2243,(R (R Z4114 u78 78) u124 124),(R Z5479 u124 124)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2719,(R Z4771 u96 96),(R Z5772 u124 124)⟩,⟨Z1391,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z4945 u78 78),(R Z7373 u108 108)⟩⟩,⟨⟨(R u65 Z415 65),(R u7 Z1995 7),Z3803,Z5268⟩,⟨(R u71 Z746 71),Z2336,(R (R Z4446 u96 96) u114 114),(R (R Z5612 u96 96) u115 115)⟩,⟨(R Z1124 u94 94),Z2829,(R (R Z4836 u96 96) u124 124),(R (R Z5814 u120 120) u124 124)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3353,(R (R Z4964 u78 78) u124 124),(R (R Z7714 u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7799 u99 99) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1560,Z3386,(R (R Z4983 u78 78) u96 96)⟩,⟨Z440,Z2030,Z3827,(R Z5276 u127 127)⟩,⟨Z759,(R Z2347 u125 125),(R (R Z4458 u96 96) u120 120),(R Z5618 u96 96)⟩,⟨(R u7 Z1135 7),Z2836,(R Z4862 u114 114),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z38 1),Z1712,Z3521,(R Z5017 u78 78)⟩,⟨Z503,(R u121 Z2119 121),Z3875,(R Z5345 u96 96)⟩,⟨(R (R Z810 u78 78) u96 96),Z2429,Z4658,(R (R Z5639 u96 96) u114 114)⟩,⟨(R u57 Z1239 57),(R u121 Z2955 121),(R Z4888 u127 127),(R (R (R Z5872 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1791,Z3663,(R (R (R Z5042 u78 78) u114 114) u115 115)⟩,⟨Z564,(R Z2188 u108 108),(R Z4057 u78 78),(R Z5436 u96 96)⟩,⟨Z935,(R u57 Z2518 57),(R Z4735 u78 78),(R Z5722 u120 120)⟩,⟨(R Z1336 u94 94),(R u57 Z3031 57),(R (R Z4932 u78 78) u115 115),(R Z7198 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),Z1928,Z3762,(R Z5236 u96 96)⟩,⟨(R u30 Z664 30),Z2252,(R Z4262 u96 96),(R (R Z5506 u120 120) u124 124)⟩,⟨(R u93 Z1054 93),(R Z2767 u125 125),(R Z4786 u96 96),(R (R Z5781 u115 115) u124 124)⟩,⟨(R u84 Z1434 84),Z3317,(R (R Z4950 u78 78) u124 124),(R (R Z7449 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7827 u99 99) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u93 Z1590 93),Z3425,(R (R Z4987 u78 78) u96 96)⟩,⟨Z458,Z2050,Z3833,(R Z5296 u124 124)⟩,⟨Z769,(R u126 Z2386 126),(R (R Z4466 u96 96) u127 127),(R (R Z5622 u96 96) u120 120)⟩,⟨(R u71 Z1163 71),(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4866 u124 124),(R (R (R Z5854 u114 114) u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1731,Z3547,(R Z5022 u78 78)⟩,⟨Z526,(R u121 Z2126 121),Z3883,(R (R Z5349 u96 96) u120 120)⟩,⟨(R u65 Z849 65),(R (R Z2475 u46 46) u64 64),(R (R Z4674 u114 114) u115 115),(R (R Z5643 u96 96) u115 115)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2962 121),(R Z4894 u115 115),(R Z6760 u108 108)⟩⟩,⟨⟨Z267,Z1879,Z3707,(R (R Z5047 u78 78) u115 115)⟩,⟨(R Z572 u28 28),Z2207,(R (R Z4070 u78 78) u96 96),(R (R Z5440 u96 96) u120 120)⟩,⟨(R Z942 u20 20),(R (R Z2556 u114 114) u115 115),(R Z4742 u78 78),Z5754⟩,⟨(R Z1340 u94 94),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4936 u78 78) u127 127),(R Z7251 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1971,Z3778,(R Z5240 u96 96)⟩,⟨(R u7 Z725 7),Z2261,Z4342,(R (R Z5603 u96 96) u115 115)⟩,⟨Z1076,(R u126 Z2807 126),Z4809,(R Z5800 u124 124)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z3323,(R Z4956 u78 78),(R (R Z7548 u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1631 u28 28) u64 64),Z3488,(R Z5003 u78 78)⟩,⟨Z476,(R u57 Z2086 57),Z3859,(R (R Z5305 u115 115) u124 124)⟩,⟨Z775,Z2402,Z4575,(R Z5628 u96 96)⟩,⟨(R u71 Z1172 71),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4871 u115 115),(R (R (R Z5860 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1743,Z3575,(R (R Z5026 u78 78) u120 120)⟩,⟨Z543,(R (R Z2157 u46 46) u58 58),Z3986,(R Z5377 u115 115)⟩,⟨(R Z885 u20 20),Z2489,(R (R Z4698 u115 115) u120 120),(R (R Z5647 u96 96) u120 120)⟩,⟨(R u121 Z1276 121),(R u126 (R u121 Z2998 121) 126),(R Z4921 u78 78),(R (R Z6844 u28 28) u108 108)⟩⟩,⟨⟨(R u7 Z317 7),Z1903,Z3713,(R (R Z5052 u78 78) u124 124)⟩,⟨(R Z597 u108 108),(R (R Z2237 u99 99) u108 108),(R Z4094 u78 78),Z5469⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2632,(R Z4747 u78 78),(R Z5758 u120 120)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4942 u78 78),(R Z7277 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1990 7),Z3786,(R (R Z5244 u96 96) u120 120)⟩,⟨(R u71 Z740 71),(R (R Z2318 u46 46) u61 61),(R Z4434 u96 96),(R Z5608 u96 96)⟩,⟨(R u30 Z1087 30),Z2826,(R (R Z4833 u96 96) u115 115),(R (R Z5809 u115 115) u124 124)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z3339,(R (R Z4961 u78 78) u115 115),(R (R Z7614 u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1692 65),Z3500,(R (R Z5009 u78 78) u120 120)⟩,⟨Z486,(R u57 Z2102 57),Z3863,(R Z5341 u96 96)⟩,⟨(R (R Z805 u78 78) u96 96),Z2409,(R Z4602 u115 115),(R Z5634 u96 96)⟩,⟨Z1202,(R u57 Z2945 57),(R Z4883 u114 114),(R (R (R Z5866 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1763 u114 114),Z3642,(R (R Z5036 u78 78) u114 114)⟩,⟨Z551,(R Z2183 u108 108),Z4022,(R Z5432 u96 96)⟩,⟨(R u84 Z901 84),(R Z2505 u108 108),(R (R Z4726 u120 120) u127 127),(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨Z1288,(R u57 Z3021 57),(R Z4927 u78 78),(R Z6878 u108 108)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1919 u69 69),Z3754,(R Z5195 u96 96)⟩,⟨(R u93 Z644 93),Z2245,Z4226,(R Z5492 u124 124)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z2740 u54 54) u61 61),Z4774,(R Z5775 u114 114)⟩,⟨Z1392,(R (R Z3232 u61 61) u64 64),(R (R Z4946 u78 78) u114 114),(R Z7407 u108 108)⟩⟩,⟨⟨(R u65 Z418 65),(R u7 Z1996 7),Z3805,Z5270⟩,⟨(R u71 Z748 71),(R Z2342 u125 125),(R (R Z4447 u96 96) u114 114),(R Z5613 u96 96)⟩,⟨(R Z1126 u94 94),Z2830,(R (R Z4837 u96 96) u127 127),(R (R Z5816 u124 124) u127 127)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z3357,(R (R Z4965 u78 78) u127 127),(R Z7727 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7804 u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1563,Z3388,(R (R Z4984 u78 78) u96 96)⟩,⟨Z441,Z2033,Z3828,Z5278⟩,⟨Z764,(R u126 Z2377 126),(R (R Z4461 u96 96) u124 124),(R (R Z5619 u96 96) u114 114)⟩,⟨(R u7 Z1145 7),Z2837,(R Z4863 u115 115),(R (R Z5845 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z45 1),Z1718,Z3524,(R (R Z5018 u78 78) u120 120)⟩,⟨Z512,(R u121 Z2121 121),Z3880,(R (R Z5346 u96 96) u114 114)⟩,⟨(R u1 Z814 1),(R Z2452 u127 127),(R Z4662 u120 120),(R (R (R Z5640 u96 96) u114 114) u120 120)⟩,⟨(R u57 Z1250 57),(R u121 Z2956 121),(R (R Z4889 u114 114) u115 115),(R Z6727 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u116 (R u100 Z1856 100) 116),Z3665,(R (R Z5043 u78 78) u114 114)⟩,⟨(R Z569 u28 28),Z2189,(R Z4058 u78 78),(R (R Z5437 u96 96) u114 114)⟩,⟨(R Z938 u20 20),(R u57 Z2524 57),(R Z4736 u78 78),(R Z5736 u124 124)⟩,⟨(R Z1337 u94 94),(R u57 Z3033 57),(R Z4933 u78 78),(R Z7211 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1949 u46 46) u54 54),Z3763,(R Z5237 u96 96)⟩,⟨(R u7 Z710 7),Z2254,(R Z4263 u96 96),(R (R Z5508 u124 124) u127 127)⟩,⟨(R u93 Z1058 93),(R Z2770 u125 125),Z4789,(R Z5783 u120 120)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3318,(R (R Z4951 u78 78) u127 127),(R Z7464 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7829 u99 99) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1604 u96 96) u127 127),Z3428,(R (R (R Z4988 u78 78) u96 96) u120 120)⟩,⟨Z461,(R u100 Z2067 100),Z3835,(R Z5297 u127 127)⟩,⟨Z770,(R u126 Z2388 126),(R Z4542 u120 120),(R (R Z5623 u96 96) u124 124)⟩,⟨(R u71 Z1165 71),(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4867 u127 127),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1732,Z3550,(R (R Z5023 u78 78) u114 114)⟩,⟨Z529,(R u121 Z2128 121),Z3884,(R (R Z5350 u96 96) u124 124)⟩,⟨Z859,(R (R Z2477 u46 46) u64 64),(R (R Z4682 u114 114) u120 120),(R (R (R Z5644 u96 96) u115 115) u120 120)⟩,⟨(R u121 Z1270 121),(R u121 Z2963 121),(R (R Z4896 u115 115) u124 124),(R Z6783 u28 28)⟩⟩,⟨⟨Z292,Z1893,Z3708,(R (R (R Z5048 u78 78) u115 115) u120 120)⟩,⟨Z584,Z2212,(R (R Z4071 u78 78) u96 96),(R (R Z5441 u96 96) u124 124)⟩,⟨(R Z969 u115 115),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4744 u78 78),(R Z5755 u114 114)⟩,⟨Z1341,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4937 u78 78),(R (R Z7253 u28 28) u108 108)⟩⟩,⟨⟨(R u7 Z339 7),Z1976,Z3780,(R (R Z5241 u96 96) u114 114)⟩,⟨(R u71 Z733 71),Z2295,(R Z4350 u115 115),(R Z5604 u96 96)⟩,⟨Z1077,(R u126 Z2818 126),(R Z4828 u96 96),(R Z5803 u114 114)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z3326,(R Z4957 u78 78),(R Z7563 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1659,Z3489,(R Z5005 u78 78)⟩,⟨Z480,(R u57 Z2089 57),Z3860,(R (R Z5310 u120 120) u124 124)⟩,⟨Z776,Z2404,(R Z4578 u120 120),(R (R Z5630 u96 96) u124 124)⟩,⟨Z1182,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4873 u120 120),(R (R (R Z5861 u114 114) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u100 Z1749 100),Z3579,(R (R Z5028 u78 78) u127 127)⟩,⟨Z544,(R (R Z2159 u46 46) u58 58),Z3990,(R Z5379 u120 120)⟩,⟨(R Z886 u20 20),Z2495,(R (R Z4702 u115 115) u124 124),(R (R Z5648 u96 96) u124 124)⟩,⟨(R u121 Z1277 121),Z3018,(R Z4922 u78 78),(R (R Z6865 u99 99) u108 108)⟩⟩,⟨⟨(R u71 Z319 71),Z1905,Z3716,(R (R Z5053 u78 78) u127 127)⟩,⟨(R Z598 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z4099 u78 78) u114 114),(R Z5476 u115 115)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z2634 u52 52),(R (R Z4748 u78 78) u120 120),(R Z5759 u124 124)⟩,⟨(R Z1365 u28 28),(R u126 Z3202 126),(R Z4943 u78 78),(R Z7287 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R u7 Z1992 7),Z3787,(R (R Z5245 u96 96) u124 124)⟩,⟨(R u71 Z742 71),(R (R Z2320 u46 46) u61 61),(R Z4438 u96 96),(R Z5610 u96 96)⟩,⟨Z1105,Z2827,(R Z4834 u96 96),(R Z5811 u120 120)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z3351,(R Z4962 u78 78),(R Z7627 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1694 65),Z3501,(R Z5014 u78 78)⟩,⟨(R Z488 u78 78),(R u121 Z2112 121),Z3864,(R Z5342 u96 96)⟩,⟨(R (R Z807 u78 78) u96 96),Z2413,(R Z4610 u120 120),(R (R Z5636 u96 96) u124 124)⟩,⟨(R Z1203 u20 20),(R u57 Z2946 57),(R Z4884 u115 115),(R (R (R Z5868 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R Z163 u36 36),Z1782,Z3644,(R (R Z5037 u78 78) u115 115)⟩,⟨Z553,(R Z2185 u108 108),(R Z4030 u115 115),(R Z5433 u96 96)⟩,⟨(R u84 Z904 84),Z2507,(R (R Z4729 u124 124) u127 127),Z5708⟩,⟨(R u30 Z1305 30),(R u57 Z3022 57),(R Z4928 u78 78),Z6987⟩⟩,⟨⟨(R u71 Z327 71),(R Z1920 u69 69),Z3756,Z5198⟩,⟨(R (R Z647 u69 69) u78 78),Z2246,(R Z4234 u115 115),(R (R Z5497 u114 114) u124 124)⟩,⟨(R u84 Z1017 84),(R (R Z2741 u54 54) u61 61),Z4775,(R (R Z5776 u114 114) u120 120)⟩,⟨Z1393,(R (R Z3233 u61 61) u64 64),(R (R Z4947 u78 78) u115 115),(R Z7413 u28 28)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2007 71),Z3806,(R Z5271 u114 114)⟩,⟨(R u71 Z749 71),(R Z2344 u125 125),(R (R Z4449 u96 96) u115 115),(R (R Z5614 u96 96) u120 120)⟩,⟨(R Z1127 u94 94),Z2831,Z4849,(R Z5821 u124 124)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3382,(R (R Z4980 u78 78) u96 96),(R (R Z7734 u28 28) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7812 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1571,Z3417,(R (R (R Z4985 u78 78) u96 96) u114 114)⟩,⟨Z447,Z2044,Z3829,(R Z5283 u124 124)⟩,⟨Z765,(R u126 Z2380 126),(R (R Z4462 u96 96) u124 124),(R (R Z5620 u96 96) u115 115)⟩,⟨(R u7 Z1146 7),Z2838,Z4864,(R (R Z5851 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z66 65),Z1720,Z3545,(R (R Z5019 u78 78) u124 124)⟩,⟨Z514,(R u121 Z2123 121),Z3881,(R (R Z5347 u96 96) u115 115)⟩,⟨(R u1 Z817 1),(R Z2453 u127 127),(R Z4666 u124 124),(R (R (R Z5641 u96 96) u114 114) u124 124)⟩,⟨(R u57 Z1251 57),(R u121 Z2957 121),(R Z4890 u114 114),(R Z6754 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R u100 (R Z1866 u99 99) 100) u108 108),Z3672,(R (R (R Z5044 u78 78) u114 114) u120 120)⟩,⟨(R Z570 u28 28),Z2194,(R Z4059 u78 78),(R (R Z5438 u96 96) u115 115)⟩,⟨(R Z940 u20 20),(R u121 Z2550 121),(R (R Z4738 u78 78) u96 96),(R (R Z5741 u114 114) u124 124)⟩,⟨Z1338,(R u57 Z3034 57),(R (R Z4934 u78 78) u120 120),(R Z7223 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1950 u46 46) u54 54),Z3775,(R Z5238 u96 96)⟩,⟨(R u7 Z720 7),Z2255,Z4286,(R Z5599 u96 96)⟩,⟨(R u93 Z1067 93),(R Z2771 u125 125),(R Z4794 u115 115),(R (R Z5786 u120 120) u124 124)⟩,⟨(R u93 Z1487 93),Z3319,(R (R Z4953 u78 78) u96 96),(R (R Z7470 u99 99) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1614,Z3437,(R (R (R Z4989 u78 78) u96 96) u124 124)⟩,⟨Z469,(R Z2080 u120 120),Z3854,(R (R Z5300 u114 114) u120 120)⟩,⟨Z771,(R u126 Z2391 126),Z4554,(R (R Z5624 u96 96) u127 127)⟩,⟨(R u71 Z1167 71),Z2888,Z4869,(R (R Z5857 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u100 Z1739 100),Z3564,(R (R Z5024 u78 78) u115 115)⟩,⟨Z535,Z2136,Z3895,(R (R Z5351 u96 96) u127 127)⟩,⟨Z864,(R Z2479 u64 64),(R (R Z4690 u114 114) u127 127),(R (R (R Z5645 u96 96) u115 115) u124 124)⟩,⟨(R u121 Z1271 121),(R (R u121 Z2964 121) u125 125),(R Z4898 u120 120),(R Z6814 u108 108)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1897,Z3710,(R (R (R Z5050 u78 78) u115 115) u127 127)⟩,⟨Z593,Z2234,(R Z4082 u78 78),(R (R Z5442 u96 96) u127 127)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4745 u78 78) u114 114),(R Z5756 u115 115)⟩,⟨Z1358,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4939 u78 78) u96 96),(R Z7268 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1984 7),Z3782,(R (R Z5242 u96 96) u115 115)⟩,⟨(R u71 Z736 71),Z2310,(R Z4358 u120 120),(R (R Z5605 u96 96) u120 120)⟩,⟨(R u30 Z1078 30),(R (R Z2821 u114 114) u120 120),(R Z4829 u96 96),(R (R Z5804 u114 114) u120 120)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z3335,(R Z4959 u78 78),(R (R Z7590 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u1 Z1663 1),Z3495,(R (R Z5007 u78 78) u115 115)⟩,⟨Z481,(R u57 Z2095 57),Z3861,(R (R Z5312 u124 124) u127 127)⟩,⟨Z777,Z2407,Z4594,(R (R Z5632 u96 96) u114 114)⟩,⟨Z1191,(R u57 Z2939 57),(R Z4874 u124 124),(R (R (R Z5862 u114 114) u124 124) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z1753 100),Z3619,(R Z5029 u78 78)⟩,⟨Z545,(R (R Z2161 u46 46) u58 58),(R Z3998 u96 96),(R Z5384 u114 114)⟩,⟨(R u84 Z892 84),Z2500,(R (R Z4706 u115 115) u127 127),(R (R (R Z5650 u96 96) u120 120) u124 124)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u57 Z3019 57),(R (R Z4924 u78 78) u96 96),(R Z6870 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z1911,Z3735,(R (R (R Z5054 u78 78) u120 120) u124 124)⟩,⟨(R Z625 u29 29),(R (R Z2240 u99 99) u108 108),(R (R Z4103 u78 78) u115 115),Z5477⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z2635 u52 52),(R (R Z4750 u78 78) u127 127),(R Z5760 u127 127)⟩,⟨Z1388,(R u126 Z3207 126),(R Z4944 u78 78),(R Z7289 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R u7 Z1993 7),Z3789,(R (R Z5246 u96 96) u127 127)⟩,⟨(R u71 Z745 71),Z2325,(R Z4442 u96 96),(R (R Z5611 u96 96) u114 114)⟩,⟨(R Z1123 u94 94),Z2828,(R (R Z4835 u96 96) u120 120),(R Z5813 u127 127)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z3352,(R (R Z4963 u78 78) u120 120),(R (R Z7693 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z1695 65),Z3505,(R (R Z5015 u78 78) u114 114)⟩,⟨(R Z491 u78 78),(R u121 Z2115 121),Z3866,(R Z5343 u96 96)⟩,⟨(R (R Z808 u78 78) u96 96),Z2423,(R Z4650 u114 114),(R (R Z5637 u96 96) u127 127)⟩,⟨(R u84 Z1209 84),(R u57 Z2947 57),Z4885,(R (R Z5869 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1787 u36 36),Z3645,(R Z5038 u78 78)⟩,⟨Z555,(R Z2186 u108 108),(R Z4038 u120 120),(R Z5434 u96 96)⟩,⟨Z907,(R u57 Z2509 57),(R (R Z4731 u124 124) u127 127),(R Z5715 u124 124)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3029 57),(R Z4930 u78 78),(R (R Z7133 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z328 71),Z1924,Z3759,(R Z5209 u96 96)⟩,⟨(R u30 Z655 30),Z2248,(R Z4250 u127 127),(R (R Z5501 u115 115) u124 124)⟩,⟨Z1023,(R (R Z2744 u54 54) u61 61),Z4777,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u84 Z1422 84),(R (R Z3234 u61 61) u64 64),(R Z4948 u78 78),(R Z7419 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2019 71),Z3823,(R Z5272 u115 115)⟩,⟨(R u71 Z751 71),(R Z2345 u125 125),(R (R Z4450 u96 96) u115 115),(R (R Z5615 u96 96) u124 124)⟩,⟨(R Z1128 u94 94),Z2832,Z4859,(R (R Z5835 u120 120) u124 124)⟩,⟨Z1553,Z3384,(R (R Z4981 u78 78) u96 96),(R Z7735 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13280 ok13280)
