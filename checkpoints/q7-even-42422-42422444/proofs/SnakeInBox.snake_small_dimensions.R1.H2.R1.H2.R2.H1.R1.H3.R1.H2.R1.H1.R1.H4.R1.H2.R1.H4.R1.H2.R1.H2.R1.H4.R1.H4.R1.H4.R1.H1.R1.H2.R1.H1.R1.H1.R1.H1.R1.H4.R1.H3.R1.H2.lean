import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s13084 : Store4 := (node (node (node (node (node (lf 1138821) (lf 5033730115) (lf 3457381) (lf 7305676342096147333132)) (node (lf 1220629) (lf 1712209) (lf 8043618171436002656284) (lf 1220629)) (node (lf 12953329821) (lf 123710025195727) (lf 1053941275965325364) (lf 12953329821)) (node (lf 62126769446957) (lf 1007699) (lf 14630469704) (lf 62126769446957))) (node (node (lf 10000375941) (lf 13356253318) (lf 3375485) (lf 7674728336952530599984)) (node (lf 14563942537) (lf 1080987069898670224) (lf 10469687324) (lf 14563942537)) (node (lf 99517145063587) (lf 1013431976714764496) (lf 128654940913716) (lf 99517145063587)) (node (lf 1482805) (lf 1933532) (lf 123159530176596) (lf 1482805))) (node (node (lf 42334217805837) (lf 129207314768067) (lf 1105992) (lf 42334217805837)) (node (lf 8043618172539944263818) (lf 53332287348821) (lf 1053936877918666796) (lf 8043618172539944263818)) (node (lf 792726454291169416) (lf 6912811049) (lf 15704342582) (lf 792726454291169416)) (node (lf 94905178124558541550665754) (lf 3522869) (lf 14630551642) (lf 94905178124558541550665754))) (node (node (lf 1695903) (lf 114912724033677) (lf 94568469331996) (lf 1695903)) (node (lf 2080595991) (lf 999920078253801626) (lf 128654404042796) (lf 2080595991)) (node (lf 24741897609229) (lf 16175177933) (lf 918839883811356736) (lf 24741897609229)) (node (lf 4094009373) (lf 3375445) (lf 972859991139221526) (lf 4094009373)))) (node (node (node (lf 1335431) (lf 46734412161093) (lf 3441003) (lf 7453250300183650320406)) (node (lf 12147990677) (lf 62128917192777) (lf 864776895194464284) (lf 12147990677)) (node (lf 12953329809) (lf 15101321375) (lf 954862083760619572) (lf 12953329809)) (node (lf 132504104607919) (lf 679987) (lf 15704342600) (lf 132504104607919))) (node (node (lf 1122439) (lf 58829979623499) (lf 3506557) (lf 972886378545872966)) (node (lf 118757994430600) (lf 6107619411) (lf 10469802012) (lf 118757994430600)) (node (lf 810742502202319010) (lf 1013430876934635680) (lf 6711476278) (lf 810742502202319010)) (node (lf 12148048020) (lf 3482023) (lf 128657088397396) (lf 12148048020))) (node (node (lf 7527046280383705464964) (lf 8634058123378647646346) (lf 14630871130) (lf 7527046280383705464964)) (node (lf 33537051025429) (lf 15101272277) (lf 864785691287486508) (lf 33537051025429)) (node (lf 102815948431523) (lf 61030076604459) (lf 8634031091878768312378) (lf 102815948431523)) (node (lf 12752216218) (lf 3506491) (lf 15033204832) (lf 12752216218))) (node (node (lf 10805715085) (lf 8707854109071898132676) (lf 7822230220953321111580) (lf 10805715085)) (node (lf 10671579287) (lf 14832853205) (lf 7822257255745224917044) (lf 10671579287)) (node (lf 11068316684945203691532) (lf 62129856929895) (lf 12885606464) (lf 11068316684945203691532)) (node (lf 12953575599) (lf 3539285) (lf 909820591069544490) (lf 12953575599)))) (node (node (node (lf 1597579) (lf 117111747289283) (lf 3482023) (lf 7231871364596804927524)) (node (lf 14295670933) (lf 132506252353741) (lf 8043645193033766928412) (lf 14295670933)) (node (lf 8265006124671624773776) (lf 1843297) (lf 981883681524891700) (lf 8265006124671624773776)) (node (lf 132504104607917) (lf 958517) (lf 123158993305676) (lf 132504104607917))) (node (node (lf 756683911430455428) (lf 120410416455883) (lf 11275427880) (lf 756683911430455428)) (node (lf 102815008792731) (lf 12544308434414017740820) (lf 11274731560) (lf 102815008792731)) (node (lf 810742502202318980) (lf 13134604253569890156580) (lf 13690830902) (lf 810742502202318980)) (node (lf 4362526773) (lf 3440925) (lf 819286) (lf 4362526773))) (node (node (lf 1433745) (lf 42336231399437) (lf 1106022) (lf 1433745)) (node (lf 10478020865789331144716) (lf 12765696389844703002650) (lf 11543314476) (lf 10478020865789331144716)) (node (lf 129205167055019) (lf 13355992207350703931434) (lf 123157785346106) (lf 129205167055019)) (node (lf 4094124085) (lf 3522881) (lf 835684) (lf 4094124085))) (node (node (lf 14026940553) (lf 5436465227) (lf 98966515908636) (lf 14026940553)) (node (lf 14966841503) (lf 15101305037) (lf 102266661453876) (lf 14966841503)) (node (lf 1062944631225090188) (lf 132507057660081) (lf 12885721152) (lf 1062944631225090188)) (node (lf 864796144299262110) (lf 3359067) (lf 972888578441543754) (lf 864796144299262110)))) (node (node (node (lf 7158066364012550996100) (lf 116561454579844) (lf 3506547) (lf 7969876236634862157862)) (node (lf 86871553228934) (lf 1080987069898670284) (lf 105563585773596) (lf 86871553228934)) (node (lf 29140078370853) (lf 1585320401054597152) (lf 1053941275965554740) (lf 29140078370853)) (node (lf 8855234388183685070992) (lf 1007677) (lf 128656551526476) (lf 8855234388183685070992))) (node (node (lf 1269899) (lf 129207314784459) (lf 1105974) (lf 1269899)) (node (lf 120409073885339) (lf 120960574849172) (lf 11275124776) (lf 120409073885339)) (node (lf 95668720124038) (lf 6913040457) (lf 15033172022) (lf 95668720124038)) (node (lf 1531963) (lf 3457325) (lf 8634085152666482901082) (lf 1531963))) (node (node (lf 1695883) (lf 1495239061920055308) (lf 6641602571436743295004) (lf 1695883)) (node (lf 990879889489084564) (lf 121510733373595) (lf 119858310889516) (lf 990879889489084564)) (node (lf 8633913990596238000266) (lf 129758144315562) (lf 12483084346) (lf 8633913990596238000266)) (node (lf 4362575917) (lf 3342667) (lf 16107044966) (lf 4362575917))) (node (node (lf 1812127763) (lf 14966989007) (lf 1053928081825644572) (lf 1812127763)) (node (lf 123705863954589) (lf 14832738461) (lf 864790091213045812) (lf 123705863954589)) (node (lf 11745452199) (lf 16174940336) (lf 13690830920) (lf 11745452199)) (node (lf 12953567392) (lf 3375457) (lf 5682272791614206427148) (lf 12953567392))))) (node (node (node (node (lf 1204357) (lf 13624713411) (lf 3506533) (lf 7674728317161321299980)) (node (lf 46732801187861) (lf 53331750395977) (lf 837755299309240348) (lf 46732801187861)) (node (lf 15100813469) (lf 15101321435) (lf 12080185396) (lf 15100813469)) (node (lf 106114751783085) (lf 1007667) (lf 15033172040) (lf 106114751783085))) (node (node (lf 11074117765) (lf 13826056326) (lf 3391869) (lf 7969885260326791331908)) (node (lf 87970997764232) (lf 1080987069898653840) (lf 123155772080156) (lf 87970997764232)) (node (lf 99517413531813) (lf 1013431976714764448) (lf 131953475846196) (lf 99517413531813)) (node (lf 93091568025196665124454420) (lf 1827007) (lf 1080980466318475348) (lf 93091568025196665124454420))) (node (node (lf 112710479126669) (lf 8043708269824413548682) (lf 1138760) (lf 112710479126669)) (node (lf 8043618171440365453450) (lf 48934106603593) (lf 11543167020) (lf 8043618171440365453450)) (node (lf 96768366002312) (lf 7584129097) (lf 16107044918) (lf 96768366002312)) (node (lf 94905178115550791936065562) (lf 3359035) (lf 14630568026) (lf 94905178115550791936065562))) (node (node (lf 1695919) (lf 121510062301325) (lf 6862999529118679597084) (lf 1695919)) (node (lf 6375596059) (lf 120960977551514) (lf 131952938975276) (lf 6375596059)) (node (lf 33538124898317) (lf 16175177901) (lf 8633995066380284166208) (lf 33538124898317)) (node (lf 1564735) (lf 3424597) (lf 765696606900404250) (lf 1564735)))) (node (node (node (lf 1597575) (lf 55530505183301) (lf 3457387) (lf 7674611229068567592982)) (node (lf 14295474325) (lf 123709085573325) (lf 7527136358968959959068) (lf 14295474325)) (node (lf 15100813457) (lf 14967070927) (lf 8634031088580233429044) (lf 15100813457)) (node (lf 106114751766697) (lf 13651140117477859147826) (lf 16107044936) (lf 106114751766697))) (node (node (lf 1237127) (lf 99740291179273090748661770) (lf 3539325) (lf 1237127)) (node (lf 1269787) (lf 46734814781461) (lf 10469818396) (lf 1269787)) (node (lf 774711505958748292) (lf 6913040483) (lf 589878) (lf 774711505958748292)) (node (lf 12148048020) (lf 3383707) (lf 131955623329876) (lf 12148048020))) (node (node (lf 7527046286980976582794) (lf 8634058124478159274122) (lf 15033524320) (lf 7527046286980976582794)) (node (lf 18143888187405) (lf 15034163412) (lf 864785693166534700) (lf 18143888187405)) (node (lf 129205167038635) (lf 13355992209000575549514) (lf 116560715481146) (lf 129205167038635)) (node (lf 104466155389082) (lf 3522875) (lf 15033221216) (lf 104466155389082))) (node (node (lf 11879456909) (lf 8117504253868195217548) (lf 8043591149838238384156) (lf 11879456909)) (node (lf 12819095707) (lf 14832853197) (lf 8043618184630142189620) (lf 12819095707)) (node (lf 11068316686594672459788) (lf 1974385) (lf 119859653066816) (lf 11068316686594672459788)) (node (lf 12953575583) (lf 3359063) (lf 891820486613844036) (lf 12953575583)))) (node (node (node (lf 1335443) (lf 117111747289221) (lf 3359091) (lf 7674728330355460833316)) (node (lf 117108525670533) (lf 123709085556881) (lf 8265006121918684200988) (lf 117108525670533)) (node (lf 11476967587) (lf 53332690018337) (lf 8634058110177997701172) (lf 11476967587)) (node (lf 106114751733905) (lf 1007723) (lf 112157031956556) (lf 106114751733905))) (node (node (lf 221195) (lf 129206509478091) (lf 11543863340) (lf 221195)) (node (lf 120407194837147) (lf 12544308436063486509076) (lf 105564391079976) (lf 120407194837147)) (node (lf 56628540153895) (lf 61029808365607) (lf 14227767350) (lf 56628540153895)) (node (lf 3691421737) (lf 3490077) (lf 835670) (lf 3691421737))) (node (node (lf 1695889) (lf 1495239061920104516) (lf 1138790) (lf 1695889)) (node (lf 10478020867438799912972) (lf 12765696388194831515674) (lf 112161729380396) (lf 10478020867438799912972)) (node (lf 6862972516324592599178) (lf 15839617226) (lf 102261427306554) (lf 6862972516324592599178)) (node (lf 4094124077) (lf 3547567) (lf 15704342628) (lf 4094124077))) (node (node (lf 14027071633) (lf 7449731147) (lf 837755296490635292) (lf 14027071633)) (node (lf 1318945) (lf 15101304989) (lf 7527136372163099492404) (lf 1318945)) (node (lf 11879702699) (lf 16175169744) (lf 12885737536) (lf 11879702699)) (node (lf 1581121) (lf 3440987) (lf 972891876976427088) (lf 1581121)))) (node (node (node (lf 9463472261) (lf 116561924366468) (lf 3539315) (lf 7969885243834116915238)) (node (lf 10805747849) (lf 1008921229322190992) (lf 10469572636) (lf 10805747849)) (node (lf 55528357437477) (lf 123710025212113) (lf 12080414772) (lf 55528357437477)) (node (lf 3691421747) (lf 958525) (lf 131955086458956) (lf 3691421747))) (node (node (lf 1400971) (lf 120410416439491) (lf 1138742) (lf 1400971)) (node (lf 120409073868947) (lf 990910679573102740) (lf 7084360466799689891884) (lf 120409073868947)) (node (lf 97318121824421) (lf 6913040425) (lf 128649974808630) (lf 97318121824421)) (node (lf 33539064487963) (lf 3522861) (lf 123159932829786) (lf 33539064487963))) (node (node (lf 1433735) (lf 130306155323595) (lf 6862963500321660567580) (lf 1433735)) (node (lf 990879889489084556) (lf 122610245001371) (lf 123156845821996) (lf 990879889489084556)) (node (lf 8633913991695749628042) (lf 16175177963) (lf 128655343566906) (lf 8633913991695749628042)) (node (lf 4362575901) (lf 3457357) (lf 131957099724906) (lf 4362575901))) (node (node (lf 10134659219) (lf 13893198023) (lf 10469425180) (lf 10134659219)) (node (lf 15100813471) (lf 8265136760400524181660) (lf 8633941016587685855284) (lf 15100813471)) (node (lf 12819226795) (lf 958563) (lf 116554944118856) (lf 12819226795)) (node (lf 106115624206496) (lf 3408225) (lf 6125012663782550487052) (lf 106115624206496))))) (node (node (node (node (lf 1335429) (lf 13624729795) (lf 3539301) (lf 7969876222341210996748)) (node (lf 12147925139) (lf 62127843418185) (lf 8633913981795782049820) (lf 12147925139)) (node (lf 123705863938193) (lf 123710025195679) (lf 8043699249423435006004) (lf 123705863938193)) (node (lf 132503030849709) (lf 811091) (lf 819272) (lf 132503030849709))) (node (node (lf 13221601413) (lf 113263053914246) (lf 3441021) (lf 891820485741428804)) (node (lf 118757994446996) (lf 5839167571) (lf 85768752889884) (lf 118757994446996)) (node (lf 95119098552453) (lf 1013431976714698912) (lf 12482723894) (lf 95119098552453)) (node (lf 1482916) (lf 1818814) (lf 14227898452) (lf 1482916))) (node (node (lf 6346382602072256233604) (lf 8634004080183119200394) (lf 13691347020) (lf 6346382602072256233604)) (node (lf 8043618172539877081226) (lf 53332287348809) (lf 7084387488397454164012) (lf 8043618172539877081226)) (node (lf 1400875) (lf 6778593321) (lf 105565599039546) (lf 1400875)) (node (lf 105015911211163) (lf 3440955) (lf 128657491050586) (lf 105015911211163))) (node (node (lf 7600842271574581133446) (lf 130306155323533) (lf 7084360458003596869660) (lf 7600842271574581133446)) (node (lf 10805829787) (lf 122060489179290) (lf 12080037940) (lf 10805829787)) (node (lf 33538124849165) (lf 15906480301) (lf 112163071557696) (lf 33538124849165)) (node (lf 35738356244535) (lf 3473749) (lf 972862190162477082) (lf 35738356244535)))) (node (node (node (lf 1204363) (lf 55531042054213) (lf 3506539) (lf 7674728322658879438870)) (node (lf 12147925125) (lf 132505178595533) (lf 7822284264148849655836) (lf 12147925125)) (node (lf 15101075617) (lf 14967070879) (lf 116560312827956) (lf 15101075617)) (node (lf 132503030833321) (lf 958565) (lf 116561923440716) (lf 132503030833321))) (node (node (lf 1368199) (lf 99740291233316286277107722) (lf 3383707) (lf 1368199)) (node (lf 50031738724379) (lf 12544308436063486623812) (lf 128653330300956) (lf 50031738724379)) (node (lf 810740302977712260) (lf 7181475939) (lf 112156897542198) (lf 810740302977712260)) (node (lf 4228309015) (lf 3195163) (lf 14630469718) (lf 4228309015))) (node (node (lf 1187979) (lf 1679437) (lf 1106020) (lf 1187979)) (node (lf 10478020867438799962132) (lf 1794139) (lf 8633941012189639344172) (lf 10478020867438799962132)) (node (lf 102816082649251) (lf 13355992209000575549482) (lf 12482953274) (lf 102816082649251)) (node (lf 12550750362) (lf 3350935) (lf 128657893703776) (lf 12550750362))) (node (node (lf 14026940557) (lf 8707800064226900869260) (lf 810733701544968220) (lf 14026940557)) (node (lf 14966579355) (lf 14832853149) (lf 837768493448773684) (lf 14966579355)) (node (lf 1062946280693907620) (lf 7584210993) (lf 123158187999296) (lf 1062946280693907620)) (node (lf 12819325103) (lf 3424599) (lf 972885279906660420) (lf 12819325103)))) (node (node (node (lf 1597587) (lf 116561924366530) (lf 3424627) (lf 7305793449980110340134)) (node (lf 117110136348821) (lf 132505178579089) (lf 864776897073512476) (lf 117110136348821)) (node (lf 11476983971) (lf 1585320401457315920) (lf 119858847760436) (lf 11476983971)) (node (lf 132504104607913) (lf 1007707) (lf 13691027532) (lf 132504104607913))) (node (node (lf 614411) (lf 120410282221763) (lf 12080701492) (lf 614411)) (node (lf 102814874558611) (lf 120960776315076) (lf 11274879016) (lf 102814874558611)) (node (lf 783718705347707014) (lf 61029808136231) (lf 704566) (lf 783718705347707014)) (node (lf 4362526761) (lf 3522845) (lf 15704342614) (lf 4362526761))) (node (node (lf 1302667) (lf 1495239061920104460) (lf 15704612970) (lf 1302667)) (node (lf 88521223397517) (lf 122610379350219) (lf 116559775957036) (lf 88521223397517)) (node (lf 8633859947400709554314) (lf 15839617194) (lf 1080966172667314234) (lf 8633859947400709554314)) (node (lf 4094124061) (lf 3211591) (lf 16107044964) (lf 4094124061))) (node (node (lf 14027202705) (lf 7449862223) (lf 864776894657511452) (lf 14027202705)) (node (lf 53330676293661) (lf 14832804045) (lf 7822284277342989189172) (lf 53330676293661)) (node (lf 11879702695) (lf 16175169712) (lf 128655746220096) (lf 11879702695)) (node (lf 11806208975238779502624) (lf 3473755) (lf 999917872787210328) (lf 11806208975238779502624)))) (node (node (node (lf 10000343173) (lf 56630687899719) (lf 3449251) (lf 7674728333653995716650)) (node (lf 14563942549) (lf 1080978823360118928) (lf 112160655638556) (lf 14563942549)) (node (lf 55528894341157) (lf 123710025179345) (lf 1053941275965571124) (lf 55528894341157)) (node (lf 3959857203) (lf 208915397509180) (lf 14227783764) (lf 3959857203))) (node (node (lf 1663115) (lf 129206509461699) (lf 12483387450) (lf 1663115)) (node (lf 6862900449933387776138) (lf 12617996333166656897094) (lf 98967589650476) (lf 6862900449933387776138)) (node (lf 97318121808009) (lf 7584145481) (lf 819254) (lf 97318121808009)) (node (lf 32439015923739) (lf 3424565) (lf 119853613351002) (lf 32439015923739))) (node (node (lf 1695879) (lf 114912724082829) (lf 7084324429206577840156) (lf 1695879)) (node (lf 990878240020267148) (lf 122060556427466) (lf 11543543852) (lf 990878240020267148)) (node (lf 26941055131661) (lf 15906726093) (lf 105559827742784) (lf 26941055131661)) (node (lf 4094074925) (lf 3490125) (lf 972854493581082636) (lf 4094074925))) (node (node (lf 10403094675) (lf 14966972619) (lf 7084387479601361141788) (lf 10403094675)) (node (lf 123708011454623) (lf 1826911) (lf 105565196386356) (lf 123708011454623)) (node (lf 12819226791) (lf 958547) (lf 14227767368) (lf 12819226791)) (node (lf 12953452704) (lf 3514795) (lf 7674539165976971395084) (lf 12953452704))))) (node (node (node (node (lf 1597573) (lf 1613893) (lf 3359083) (lf 7231862349700968775702)) (node (lf 14295408787) (lf 62128917192781) (lf 102265050841116) (lf 14295408787)) (node (lf 123708011454621) (lf 15101321423) (lf 112162266251316) (lf 123708011454621)) (node (lf 106114751783081) (lf 811059) (lf 835656) (lf 106114751783081))) (node (node (lf 581639) (lf 1663051) (lf 3473789) (lf 7969930296323065118788)) (node (lf 118757994446984) (lf 6107603027) (lf 1080949679992897564) (lf 118757994446984)) (node (lf 99517145063557) (lf 1013431976446263456) (lf 12885426230) (lf 99517145063557)) (node (lf 1482900) (lf 3416479) (lf 14227914836) (lf 1482900))) (node (node (lf 7526974222789667537028) (lf 8634058124478226456714) (lf 14228217940) (lf 7526974222789667537028)) (node (lf 1286173) (lf 53332287332425) (lf 102266124582956) (lf 1286173)) (node (lf 58827831877675) (lf 7583899689) (lf 12482838586) (lf 58827831877675)) (node (lf 12752216234) (lf 3473723) (lf 131956025983066) (lf 12752216234))) (node (node (lf 9731940489) (lf 130305886822541) (lf 7527082315773431414812) (lf 9731940489)) (node (lf 12819112095) (lf 15101305051) (lf 837768491569725492) (lf 12819112095)) (node (lf 11068316686594672508964) (lf 1080994218401956012) (lf 116561118134336) (lf 11068316686594672508964)) (node (lf 12953575611) (lf 3490133) (lf 972868787232243750) (lf 12953575611)))) (node (node (node (lf 1335435) (lf 55531042086981) (lf 3457393) (lf 7969876227838769135638)) (node (lf 14295408773) (lf 132506252353743) (lf 864776896133988380) (lf 14295408773)) (node (lf 123708011454609) (lf 1008928926708908190) (lf 12080300084) (lf 123708011454609)) (node (lf 106114751766673) (lf 958549) (lf 119860458373196) (lf 106114751766673))) (node (node (lf 1630343) (lf 99740291233317385788735498) (lf 10470121500) (lf 1630343)) (node (lf 85232590957989897410068490) (lf 12544308436063486623764) (lf 98967321215016) (lf 85232590957989897410068490)) (node (lf 810742502000967812) (lf 7181492323) (lf 1053954470104891446) (lf 810742502000967812)) (node (lf 3691307031) (lf 3326235) (lf 15033172054) (lf 3691307031))) (node (node (lf 1302673) (lf 44535388921925) (lf 1138788) (lf 1302673)) (node (lf 10478020867438799962124) (lf 12765696389844703002698) (lf 105564659515436) (lf 10478020867438799962124)) (node (lf 129204361715875) (lf 13355992209000575352874) (lf 119859250413626) (lf 129204361715875)) (node (lf 4362575931) (lf 3408193) (lf 131956428636256) (lf 4362575931))) (node (node (lf 11879456905) (lf 8707854109071898132620) (lf 8633886960198017777692) (lf 11879456905)) (node (lf 14966579351) (lf 15101305045) (lf 8633913994989921583156) (lf 14966579351)) (node (lf 1062946280693907596) (lf 1657386792661942320) (lf 1053947873035321408) (lf 1062946280693907596)) (node (lf 12819325087) (lf 3490135) (lf 972886379418288198) (lf 12819325087)))) (node (node (node (lf 1597603) (lf 954875284410613892) (lf 3473779) (lf 7674728331454972461094)) (node (lf 7822230220957683957892) (lf 132506252353681) (lf 8633941003393546321948) (lf 7822230220957683957892)) (node (lf 1351717) (lf 1585320401457315872) (lf 123157382692916) (lf 1351717)) (node (lf 132504104607889) (lf 1007675) (lf 13691043916) (lf 132504104607889))) (node (node (lf 1155211) (lf 129206375243971) (lf 12080734260) (lf 1155211)) (node (lf 120407060603027) (lf 120960776315028) (lf 11275108392) (lf 120407060603027)) (node (lf 95668787273862) (lf 7584145509) (lf 14630469686) (lf 95668787273862)) (node (lf 4362510377) (lf 3375405) (lf 16107044950) (lf 4362510377))) (node (node (lf 1433739) (lf 1495237412451287052) (lf 16107266160) (lf 1433739)) (node (lf 720662262378037388) (lf 122610379350171) (lf 11543429164) (lf 720662262378037388)) (node (lf 8633913991695816810634) (lf 129758144315562) (lf 12483067962) (lf 8633913991695816810634)) (node (lf 4362575925) (lf 3195211) (lf 15704342630) (lf 4362575925))) (node (node (lf 1812111379) (lf 14027448523) (lf 918820090991263772) (lf 1812111379)) (node (lf 106113677910173) (lf 14832803997) (lf 8043645206227906461748) (lf 106113677910173)) (node (lf 12819243183) (lf 132506990543024) (lf 131954281152576) (lf 12819243183)) (node (lf 12953567408) (lf 3490139) (lf 118755511091288) (lf 12953567408)))) (node (node (node (lf 11074084997) (lf 98531217785703672605851654) (lf 3219847) (lf 7969876238833885413418)) (node (lf 14563844233) (lf 8855446076609906966672) (lf 116558702215196) (lf 14563844233)) (node (lf 95119098552483) (lf 123709890961617) (lf 12080431156) (lf 95119098552483)) (node (lf 3959873587) (lf 1941725) (lf 119860995244116) (lf 3959873587))) (node (node (lf 1155085) (lf 129207314800843) (lf 12886007872) (lf 1155085)) (node (lf 8043492070650799079562) (lf 1777753) (lf 94564711317548) (lf 8043492070650799079562)) (node (lf 96768366002340) (lf 7584145449) (lf 835638) (lf 96768366002340)) (node (lf 94905178124558541550665770) (lf 3506485) (lf 1080983764853358682) (lf 94905178124558541550665770))) (node (node (lf 1433759) (lf 121509793849485) (lf 774704902646890524) (lf 1433759)) (node (lf 990879889489035404) (lf 122060556427418) (lf 11543560236) (lf 990879889489035404)) (node (lf 33538124898341) (lf 15906726061) (lf 12885491776) (lf 33538124898341)) (node (lf 4094074909) (lf 3539277) (lf 972858891627593748) (lf 4094074909))) (node (node (lf 10403111059) (lf 14966972615) (lf 7822257242551085383708) (lf 10403111059)) (node (lf 10805813393) (lf 53332690034775) (lf 98961818452020) (lf 10805813393)) (node (lf 1450033) (lf 1007715) (lf 704584) (lf 1450033)) (node (lf 4765294659) (lf 3424613) (lf 6125057699778824273932) (lf 4765294659))))))
set_option maxRecDepth 524288 in
private def p13084 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4435a8449086600dc01c804d085e0bdc360404d815a0d5c14f401185ea00441ec845480230bd435a84490866074c01b8039028e0eac00880ad072210bc21b809501b900460a382f50d6a11240e98397006e00e420b83a907560ee40f180ad085e03740fb809502fe10dc227811d02cd0006219843b001a111c1c7813b0002004422a84570896016402682a1007606b41448442805b0cbc2124011807a00ec1ac4001827610ec0068057001e180c01684310886111c21980110002003c22782190256083410b460386c21a4a09dc4330876003409d42178236181a0d6c19f028e0ea40d6860a82771114223844b00b2015c02680370022000401d800f0886085c14d82830412183430e8603005a05740b086210276184a306c2830412185c0d7860c8c0f181c0d786108bf70a1c32e45f98bf206bc2fd46cd835a0ea2365c4130d930f9c15646c785ea0f62362c30f07490d5e1ad83568d870b9c35d46c181160372355c0370076064435546b9806e00e435c46bf81020372068c39d076a034235ec14707551aee01e803906060b8235cc2f3020e036a35bc2a7055d1ad601e80390d670ba417145fd865a051c11483308bc70f041f4429f88ae112c02c804d006e00e4222829f0bf90eae1cb803b0072070c2f183aa8d570d8c0b745fd850e01042fe43a9872e074c355436f882e0ea41b74357807a00ec1ab46b1872e1aaa357c01f03f91ab608081f88d0b1a14207402b8d2e0ab2006c055001a00aa355c147037d06660b9815503321aa61ad83528d4f044c0a946a5865a02ba351c0e900ca09fe01c81cc81d300ec0bd806480ff03a403f802a84f709fc111420584f608120e2c0eb038a05ec0f846a1853a0c9203ac07503f9086e08682ef043501d603a83288d3f0a9416082ae8d3b02240d3468185ee1a0234dc07d017908961ad83a0840b0814112421b86520c8c0fe807503f1085610a800704351a6603680488d2f0f9c20c469585d20ada1a5c421080e0d2a349c19506e91a4620b840b06611a3e08381f88d1b0bac11c82dc8d170bb43434689846a0b72343c0b905bd1a161f182ae8d0706540fe4105876a0e72049c093057103e608280f900c91a0604582b68cff020c068467d832207f233dc19103f5052e0a583548cf310840ce8637038519de0c883768ceb06740e14673831607da338c3a3039119be0ed866d81ea033a335c32d066119a61af83a08ccf0a9c169462b85d60b8a216c2f301bd011e00d804688570b74060442985ee0e82134c2f104d1109e1b0828d06e5087e1fe83f3043d0ef61de81a286b30d741ac441f86b60d5a078c2f5074101d60bb80f100e910761b0863c88370d841d0407b80f600aa0dfc3ab037d10561e5838a87df0f441ce435187de104a130c06d04c20122039c07305350d3e129834d87ba1062097c007025d0d2e1c9834e86630e4c1a842cf87260d32115c3930695087e1ca82ce815f0e341984033806602ba013c027043d00d601a822a845b00d41164411850e094a0d1c39103450ace1c782b285630e3c15842af871e0aba117c035045d06fe1cb81be85a70e5416942d1872a0b420e1c397038507061cb81c0855b0e3c15643ff83b218aa1fec41d08290fb620e83ec87a710741ff43d187a60f421e5c3d307950f061e983c087770f4c1dd43b587a60ed21fbc3fd07ed0fbe1fe83ee87cf0ff41f343dd87fa0f721d9c3fd0765102e208840a87b710441ed440188221002124c42d0491101e2168406873b10ac1ce441988520e7220bc42707390e2e20d838a882710641c542a3882e0e2a124c413071509161ca8666848700ec1514135807a090a024c037009100b60168134844300f4122415b807a092209cc02d027104de016813682b300ec0ad41538076054a0aac03b02a9026601d8158805700ac04c4047806e011a022c0370089012e01b804a817f00e405f40bd807202f2061c039018500be0178220844700bc1114115805a04521ecc35d07410ee620883b8825f005c0974225805e08921e6c3cd07b100c601c80ed00e900a60148030827b01f400c401f803e04f21eac19d03a2109203ac07504f20192098c13107a90f5e1ea841f07ad091e01e8246849700f4125466785520bfc1684665821a0ca2331c10703f50f0e08080de87570eac1e14637885a0f0a212c38b073a18dc209440f884a0e721d6c10703f9055e01e827700c904c620f83ac818300e40604129807605ec0ab40058252001409843a98752103a062c0390189198608681fc8cbf02b4066411180e604421d5c3ab084310841ce465d88460c52321c21d05790c5e18b842387f60e9e1d3842307390ef61ce86430779196e04881a68cb30b1410e8628882b10541c543e3883a0f8a32bc3f707fa0f2232ac3e107e310b41f8465385a219461c583f3083a1052327c2bd07c20fae21683ea8c9b10741de464b832e062403242a382f6054a14cc29900a60a8a324c38f05860a9415646478392073401d811302f60552322c1e70391190e20e84248c830d941d0413d805201bc09e80308c7f0c6c1d0463d85f20e8231dc39504520b3c31cc39d07e218de21684208c6b059c1ce83b90822109a319c3650c630bc41d0462f872a08a41694179872e067c0f281cf037d045608a8179027118b61ca82ff05520b3a315c18102cd0a1614282890b21) (ReplayFast.packedGroup 6 0xe3c08e820f08ea095c0d183db0706105a1efc1df04ae0f7c1da867f097702ac16f4473871e083c129c39308320f742758252880b07840ed84ba879309dc1b940d381a612041ccc50d02e30e6c2b3416f880610141e083e702de068a069c4810dc21a2c0b8848101a61264345817101a60e64238417185ce0e82069c47309020f24113817101a615b20b8c481044e05c406983d1836214e20b8c1db02e105be1c482b081a70e4c1c780d30ae2159427e820f03be106420b83dd080213a2069c393071e076c07a8171073a020c1e883b50c86034c055803f039605bc0f184ec82e30e4c1c7851b0a0e106420b820f07ba100412b81710d4913b60bf81f489d70a041b944e9888a095c0b8c117007e05c2273c2c70b0d12be2b284a7836214c2248c1d70ca9123613b8376890702ec16f447388e612061d082d90c8911fe13b822088e70514345822707fa1b441fe84730ca61af223ac3bf07820f9c1ce8381056111ce1fe85d3072211ae32a85d085671a5c15944698ba611a404184a888d30e4c1c885b1054a1a12231c20f06b10ff628d84750ca614821e4c2eb0d0e03221cdc1b10a650e660d8847a84bf06c429b412d895e06d427240c981920eac1d0825f02de05c40c6812d038e07bc1c3c0bf03990a8e02782a286fb0bfc18b437b87a61a9209ec03d056a0adc101813c8697123427d42a3817e014c00a824a84270d0c2c4409385ea084c049429f871a146a115c657038506fe2b585730ada15a429382a7092106ee083829e82b30a941fe405d80160172064c63d019103fe07f80da80bb017412540c987560514113846902b206fc064847f03be074424081bb065a120a0ddc2a703a2077c1cd8399066210243698472819308ac0df839b0732051411384e90c260a9c1968331081a102c1fb86670192118c0dd82a28193089c1158145037e184c1968331081a0fdc333840907c60a9c0ea80c905620834273422b89d6075423541bf8cbe182a0acc3ab08d20dec0ac81bf070e051411383910c3a0e4c1be822b06960da42a980ad09490df62d184a706fa15521c3c391028a089c30e85bf06960da42de41bf88d20dec1c383c9072205140df81e307490f260a282270ab602b433a83c907ee199c2a44387875617121bec0ad0cce195c33a4159874a05ec0ac801704960184146867703e10dee23483ab070d08ae276837b06fa0cc411582d289db108434883f10c05124e31c8666870f051411384e9071e184421083f1092618741c384ed0a2202b4236449389de144c23780ad0ccd1246316819b065e1942247c1b10a8511a61d5846888eb11c40ed84fc88d318c40a28227074a079c37186dd072211a436e83910dc60e4c1d281e7028a089c36781df03ae11d42478491092a066c152832d08260fdc31684928dbb1b8c1d281e7028a089c35a86dc8dc70e940f386e18d7a148236fc697056119561978690855b0a9c333865505591b7636e84fc89eb0e440ef861d0ae111a623484f48dbb11c40ed861d0a351b6e33385c08db30a341bb45538c3a0d2c2aa83690aa51b5e1c886208dab07c41d240a98152029a324c1d10ce910e60d8843887df075c1f781f4890b083432441bf890a0e5c0ce81be8da7066c1fe46d183be075c24c46cf8722187436046cd8722020c34246c18ae206c429e46bd8aea185e0d885408a930e4430b85488d770ff420446b5871e1432249c6b503be075c24946b58b920e4430e469187261a4233cc0f50821197e0e881df09090e1e1ce84170796102c1c344f58c3a1692246c1df03ae125a234c46903be075c246446988d2076c27a4653871a187227dc46f03b613ea321c0f50199142e0c881f68a130b1c160857e88ff07440ef847e89d3142423484e90a1618441c6832d03aa1a42310c1d10c2d18761c9832d0d21185e1cb867881a30e3c0ef808301a10e1e1988387065a070c276461389da07542364611872e0e4c277460d8582143a1a5c3930695182e27781d508dd0a7e179829e8c13075432f460785d21a1a301c38505a517e61cf86868bd305540bd81c88b270b24190445787220e5c0e8841688ab079c1d2444b821a0c8a224c1dd023a05a20bac107027504de0ba8136825b004c001812c815301ec054444780da012a222c20f0d49110e0ef81e109790cf61a1833d0ba10d1e2c28347096d10f62d3820f0b2d10ee19b84378686161a023c067008d08de1ae823706a510ce17983f48863075c217c19b0849108e15382ac8823108c18c431f863e0e821fcc14702f10fd61b183a0847308e41a943eb86c20d6c11043ab85d60e821acc2a505590d4617680b901b10d360f381fa862b0bb41d042ab86a2190a150c2a50c860c541f583f8808b011431e8048821f043c1498324853f036c216807d018909661e483f705a108ae20583f4842f0e540cf80ad0ca506b6196832f0b2504ee179832482570e1415580ae80b3078402c402181b60364010804881bb0f7420140598082013620b83db04b100de1a68410801b0da4197822a800310f400086b9087610cc217800d05e200dc35d8448806f10cc0e986b9085e067c05680110d7a1152008c2f107b100360068057006e003c01c844500821b0c22480ad027217e2000c43b033e003401e803b0866000435a8449002211140268455028e08a430485e90d99013621d819f0002)) (q (ReplayFast.packedGroup 6 0x12f20dbc1b7036206cc2594369854a00aa05ac0b50a120da205ac3870b41016e02d80b4807300e40078382870f160c16185ae86d31674162857c86970cbc1b482ce812b02540d3412d825a13f202dc05b02a9072e01c803b039502d600c80b507050af626c824509ad07e60f381f884ab0e541c985c4848f14dc29a85310a820bfc31d41b7896206dc29341bf88420fc431740ff81fe01920aec391081e105c32683b9034605a401f86be82b703cc06c40c9872a11ca02ec2870082095201ec2bd07da0fca005c03d00160f7c02e85210016057402e80c9048e09dc0688391044e17142ba839503ae10841f881be81930574005815b002e091c0318155002a018401e8403070d002e01e82e901920b7c20d800a8193115402e8521007a181c02e834b02ba0ba41fa82e905be02ac2e98599095a15d42e684e10bae150408e80c90656066c06783b080bb00f402e83b307bf0bbc1ef859287670ecc202c51f0a360ff619c8502876701740ae815b074a079c00b803d044e101417b83a106c60e0c05583cf07220e4c207842107e2109c19683b304be0b4c316838907fa135a213c5c10b9218b42d844058722056c123801500c2089c05f86d1039a0514329846a8807056c101821a87fb047406743d183ba11821e7c1d703ba133a1d9c3d10ad9097e12f856a870717a40e6421b85ee022c15c415d807a04f61b080f0819f19341e981a3080a02ba02ec45500b90336164821a81930104336405d807a04f4066803d0c0e100c17482df019201741c88393019e1274230811d081e0f4c352820b0935033e01e82e90c0e0b7c066832d0806032411380cf0aca133c020811d01ba082c2af40cf807a0ba430382df0016033419684030192017411380cf09b6164408e804101ba082c2c140cf87220ba416f80ab072610641d3865307660f3c1d281e302ba0e0a066c03d0c0e100c17482df019201741c8839309ba04f42b884a90156002c2ca84590b9103260558393044e0a7c25e80c908ca109c238851b09fa0a7c1c98517081e10641fe80f507a60ecc06680cf0102058415c82070d49119623884fd0156002c283851708b3010420c83b30cd9109e1488592827b0d841cd400b884e088400b800b000e0b2409e442784ee164a202c20701020ae2201c363007a0e6e17483a0807b115401e40d186c619da01ec03d0ace034401e839a81a3143401ec03d08aa15d4068803d0a420e3c2e985d70a8217141958395054e10c20dfc5cd0b6a18b42e2403d88aa00f415181be87df1b2420142a385e2106a0dfc0d1007a0f7c123815b00c6005c00a81bf02aa0a8a1e4c2a7064f0a942d642a3874a078c1c98227064e0a8c1cf83250642073407982bf01560e4c1c7849108ce0de4156817f041e0fbc2b24327844e12f4151839f0642073415f80ab064e13e427b849509e50c9e1c781d908320fdc3338514854701841c3824b85e60e820dfc0d1048e0e940f1815b007a005403083df044e0d8c1d0848d05e605fc05f81cd028a0ff40df824b0ca6077c24c424b871e13d423c41bf87260e3c0eb861d08d20afc19383ee8193101422c81d908c901760eb81df03ba117201ec3c901a2092c00b81bf01920d8402e803d074a07b40f7806502aa18f415181cc8793109c0df40c986c203241d041bf81a2089c123815b00c6005c1d281e708da0f241b18155039a02ac1c9849107260e3c0df846703ae124a24ac20f055912461c784dd03ba10641fb86da879303441e4824688db056c00b824700c60e4c1c7822709fa12440aa84bd03b210641fb81cd0156199c282846d0a21124613b836306e5122e0ee841888cf163c23384d88903083c0154479892a124425240c985f203221efc27707bd11de081813a864f03cc1934473854e00aa233c1dd08d910360ec841887bf0a4412340d3817e004c0aa40d181a20e940f3839881a3034c1b08363073e089c2fc80d109da12b42cc85d307be1382068c0d30bf20344206846703ba0d8411384a9093a11b61c984e888cf0d8c2fc8460881b0e940f3836106c6089c25e83930a0e146c23384fc835b051433540d18726034c1c7836106c60e7c113846d0106077c207864d08e610340d6869105be02ac06881610346066c298447383be0e3c26e861d028a071c0f3846f8706133a236c39306c211b40f0851b09d2141a236c363097910360208393097603420b2c20f081210341e983dd088a059412b446783b213a21c1c1b10985034e1d580d284a706540fb402b871e00aa07fc04301fd07d6148832482e3192c0fe415d81ea19b40ae81f481a7034c129848102e1094e28680d381a60c54240838304a6119c23c81b1092d119e1138481062a119c0eb84a908e606c423b4467892a117424581dd08e5094e1c783150902089c233845908de11b4232820f03b2094a1c1c48101a613ac257838281bb095c06e80ae8707020c0ef8227097e158c26683830add12fe04181df044e12fc26581b109820e0e0208382899706c429744bf836214ea1efc20f00820f7a257c0d309d61204113839303be0e3c20c83dd097e11cc25744bf89de12fc0208257041215740d88528897f12fc0d884ca89df14b40d8856089d7120427584ed8a32147419c850089d7089c202850708e6146a274c20f071e1064207861d07ba0f4c12b8161088911d615282ae8707) (q (ReplayFast.packedGroup 6 0x2f2037c06f03f90eee173830305bd0ece00c8085034d0ec6246835282ff078c0bf438984820b721c3c53f0ae606c428f436d81ca02f21afc2e905bd02e605c86710d150916056824484930e5c0ce8248864f0d8c0c8837482ff05fc0fb414b86be052a168c1db0c850a7e1ad8354816f0bb405b426d85d20ad2135c391053d00b61c9802c831f09b41cf826a8307063c0c18064836f0b9c0db42cf8246069214dc23105b909860f581e900c9097e164844a836f0c0c192406780ce0122050c0a101bd05ce141858682d7051c31040b7816e0b7a0a9c17302a5059602784688133044c04c416381d603120adc2090b0505661c886b4829b091c193859e825b02cc16f40ef833a0ea206ac02504c1029e07780a6816309e414d405b850608241638626807306dc096400982d61a7405286e1012a0afc02d8393029a05941458293070e00e40ac80b10012056c0b180ab059e091c17e80d505a1053604a82bf05e6024a06ac38d0c7100260e483830012073202dc38900b502961b6809501aa0bcc0458103014a03a603f80d88013002407440a58116029207cc4df023a147a049c1030651016e04a82f3007202c40e380f9029a0ad4049821100b503e612f80f8871307bc0f680950072059407cc2f302b60c84194830701f10db604a82c901a90d0e14782970d450af619c85d884bf00240aa41ad87fa069209dc20f027505ae0df809482cb05ac21a415f88b21082058c1ef0162072209dc20d0af1035604a81bf01a9037618383a481ab03540ac809505e60e841b3813b048e097c1b5815904aa0e340af82bd035a037420683e7055e02040d38164857b159c2c685a703b208a40ae80ab07d904ee12a813b0806167c1b485ac84bf135427081ad09a5057e2d485750b32076424040d582b20254126815f0276091c0df815904aa0e3406a84e1099e130c196843081ab0e340ac8255079e10841f8824d0276025401c811d04be02ac05882d105a60bf411382bd040e0b3c0b580d4859f07b41d242bd871a105c200802b0d4a16a212fc095007207241c181ed03de0e8c004815b08ed05ae21c843e82bf057c222809502d606fe08381f882d7091c20e816b09c60cdc26f416b883a06940d38081037e0e541c681d90d0a05aa123c2a7055216720dfc57702f70cdc2b9415f849a056409dc15f066e170a06ac2f302b609ac06a804302760c1c032415b85260a2c0324159812a03fe17983030d0d025604a85c9012a174c04a84dd02b6146c0ee839107260fcc04a815b073102560ac85cd012a056426d81dd01fe109c2dd83b10b5e0aa429c832d071a10ba0b3c5cf0686160a0aec393037d025607f8159012a145a0adc09501fd05661ef825f01fe0bdc34e83b302b202ac0ae4159879e0e54166838d02b2059c08e84d70552056a0acc385065a05642da4167872a0b341e7838d081e108c0bd415d8d3a097c1d983cf072a03fc17b838d039a05140ae832d02ce0474261846b09ad05761e784e102ba15020b3c3b3072a0b3407f82f7065a0f3c1c68421080e0b3c237838d073a0eec23681670712066c1b682470a4e107415e43b3871a148425e850f07660bfc154863b0a0e111620e85230686140a12fc3df0d3a111407f842704bd111607f8515084f02e40e483a30c0d100e2b581d909b10ff6090812700310ece1e7842681ff03fc2e484dd0b4a174c1c783930d3a146c0ee83b307e7191405580b90b8218e412285b087671a741ccc6c10a350c5e1fe851e857b123c2914165894e141a0b1c25f0a29057e2e3841d0b1d0376196856b0aee10742b28229041e058c0b2833102be03720b5c38d09aa16a420683f7022e191c055862f05a6163417c816b083a16aa0acc255071a056419684e108e617120acc15b03ba0af40ac84c282b7103c20c86d307ee091429b40ff87be03fa0acc6d307e503fe34e80ff0b4215b42e685af0a2e14e4152832d07260e3421840ff89220e6434e80ff02b2056c16081b10a69056e0ac838d04aa0f3c20c83e704be0a9c15780810362095429a817b048e0bfc05582f902b60c5a0acc255071a12f428785150c1a14840ec840d05fe058c1f383f7062e0ecc283869f01e602ac17c840281ff12441cc869d0926185c34e83990922124c1e7838d07260cb420783d301fe047426b8159098503fe2488399088a06c407f8530892712f4287860d0a42076415283930056083c07f850689230e6434e838d0ad215d426784fd054a0e4c19681dd081e1b4c29343998d3a0e6207fc0b901fd05ee2938541098614d40bd853688f3089c33542ad8336104a0b1c393055903760b180dc8847066c067415d823a066c0ae4159833605621ffc0ab01b10dbe16084628693083401542ad845213a20c0c2ad0d4905ae113818103b20e341ce83bb02d600fc1ff841708021a941a4820708460dba239c1dd0c720912236c11d02b9108e140826a82f709141fb840c81ff0be42118039070607340e4800902f607bc07f4423861608c4170430f84fa0c3a156c117034906b6114820f08460ab41f280ab081606b40e64369841e0da2235c19b05521092206c393081911a6030829a88cf018c362436f830207641b744658c720eca22cc3f105a1109e0ec84fc8807020406c43ed8caa05140e643df83ce1ab21d9c2a705a10ec61ca83930b710e1e1e784fd03b2) (ReplayFast.packedGroup 6 0xd410a827100020d6c1ab813b026202d4165807301a215e403b84d10936010430240d1888e012c035837680e70f7c1ab80d102ca01cc0b8413187be0d5c18183a500da0a5c1304079800209c401a813100f2044e2a384730b0a009c2bf8589022614ac152832d07ce067c209413185da089203cc3df05da0c0c361817507420dc414b828f04c2198a01ac54708e600d403c8585004e04c40e781d50911057601381318262103a09dc3df00c6014c030845e82630f8c089c5790afe0dbc2c140e3874a0b7c0e2829e80f309c42a3800108e60b9c1fa80e1022500d607181310a8e00d423980788263000413882ed07e9044e01a807989a2009c21086370abe16240a3807881c70004176822504e1038618183a5053e07141dd408d88560b8203dc261074901b608681b6800315f403d806d057a000405a82bf05220bc433240018b020384239806d057a01ec098854701c60a9c1d380270b0a134424d852b015a067c0008589065a051c20a81c280030f7c0008237034a069c04683b302260a7a071c58509a2140c0d6811d01c504c603682bd00f60f7c355819106c2142c33e81090db2098203dc07b0af9038603680c9883a0af203dc1310a8e0af4036858108e602d415380e106c218f4013855f0936160c0568439019210841ce8281040e0fc41da82d300f619ba098c2bd054601b2071c2c708dd03860e7803503aa10bc244407b807e089c0c7407982f214aa036c579057a151c03685810b0a11cc03c857d004e0a9c2c4832d064e14ac268819f0d7617f203cc35b0d260d12036c5810a8e1614036857d08e6157c1538027039e162419682290d2205740de842480db15f42c2855f041e0af41ad854708e6009c0e7837305021aa4113834e806b074c0e784c8806702040d34027872616240fa844107260e5c1ca83fd004e06d418682cb016a0e8c17582d705aa08542f285f10bda01ec10085e100f2038401983af079a00d411685f304a201b42ee40778afa04ec2c2402787fa07d42208393072a0e8c175821500ee0b5416580b50be217b410082bd083e17dc13d811504e617bc2f3822f07ae009a03bc3fd03ea02d41d181f508820bac10a839f07fa0e5c1ca82bd06a60b2c10282d90bbe17b42fa85f7053e17bc2f28275022a07fc03b80e30bce009c098803280330f7c1c4801887fb11041fdc2bd05ce08920dac1b5074907d60fa844105d20e8e11282bc83eb0e4c2c441ad880615f2042c08507be06b20dac1f50abe0f7c21f844103ea0e4c1fd8503007606940d3852b036a162425a808507fa09041d1847688bf08fc23e445184de0d4a220c3950b0107d61ca858107be1104186830b087e079c0e581f5057911361ad83748883115421fc3970a8d0c8e181832287f70684182412583aa0492141c1cf05050f7e220844d067211421e7c2a5081901a617f806887630c2c1af41fd832607f21a2c3b106770cec1a0c5d1068a161a19dc341067616121d8c4b5096e0ce425c41fd821207f21d3c1d303aa117a1c7c07f08d50aee17b82ba816310fc05842138ba6084c2ed4069855201a219ac38d071e1692026c20f0099025e0ea8096863307540e8847080a3013c02883030da9048e09181aa85a3014403186a082c7079c0e340d781ae037c176816281270e7c0494105820a0b42155c2c505520bfc15543138656083420642c78bc61ada13fc0ad0505025e15380ad072e0cd4342831304fd001e00a8007012d049605682a704b20f7a08fc11f024a0062141c1e507bd032e1d383fb071e082414182c705660c64065804c8187178c0d1408f81860b8a043c087011e0062134c46904d108d611a83ce849f0d6c1d841e980be07a201ac24f00690c6e1b283aa80db0c6c036423185ce08c2087c2f1021d119e17482dc881b0e3c365430f87221b4a0f4c1e908cd0b6e0ef867e84df0b6c1874269885e02520fac1e70c9607da0afc38f0d0901d617980750d1d03ee164868080d302b40af404585e61032012c1f505220d8407d83a506ee05dc0f881f505220bc41b083f5001609a4137802500d2011212fc2ef04bd07d617881f48407080c1f5448d88da04540e3447d80ca0c2c23bc2dd073e0d4a239c38d071e15ea237c19d03a2068a236c17d027111ae00d80a288d30d7431e4465841a0aca22ec1470c910e2e195838a88b7119422e81cf08b511960ec81d308f90ace1c782b2818702f406180ed05b904d613b813484ff075413f433d80fa02fa15ec271067a0af42ea43058abe06c629581b10a0504b6182812c84730d7411c42bd867a0af2033c067074111661778328861f03b4187416b872205aa225c36306ca0a72222c18b03f903a607480a2866b0e541c7846484e3161421d858a804f0cd4013403584e2080401a443f86c20dd2096c2ed025910e60ed8678886b073407581c684c703ec191406d80da098c0584431839e067c0f286b084ff041430440578c6e05e202ac05700aa00040f8403b807609fa1e7c0150c560f3c16e442f86ca18f2118c23106020b72119c23306a5109e06880948847097403682770539103608383228807020c24d40e581ca19121f9c1e703ed019e17382f3017d006e00d80668047008c34c435986b20a9432742b985ee0ae2134c29104d10e9e1c783a68233046408d851a87db0bbc164832887bf067c0e043cf81da)))) (q (q (ReplayFast.packedGroup 6 0x19c01440198cb6017c01981a5024e048401d8019003e00cc02f81a5024e048401d80190cb600a202fc0770cb60bec1cf8033034a048416781a702f203740a8803b010a017c15e83730c7e0a5c1d281ef004d01de01981a5059e04840d383a302f101360af807680670b3c0d38091009a020400e80490066007405a800102be0cd40c0815d05660ce42d34033834e0134048801d00020204019830307761a6c07583a48067057c0248165006604241e482b107c218dc19c818e809b0b3c02641938b62169434f85c8831f156425585c304fe14fa026c2bd009a06920c1c55703ca14f20c0c5710ba6155c29e843109b904fe09f85d2806716542e98557095214f42e084dd006616c20bdc5b30b4e0b042e54029842a000405a82cb053200a2091c123009a06a202bc0f500ae1082084c09b0a66167c2d385a50a9605ec123819f079604220bdc5330b5213541fc854a81e303c41b641658292133c24c85270aca15a42a2856b006615d20aec3970726156a0a9c57702f615c209ac56b0ace03ee04b856c81eb076c0e7848680bf08f41a9404d86b60dcc090804d00be02a635480a9053d017e148828d053e1a9c121805f0d89013602682410d510136093812106ae0132054c35b089a0dcc0a980170269006618182e702ba006200fc02303de00ec0f6835b034a0dcc07a801d0d3a0d6c1b980fb0596007c0544149829205942674179870605c419e4165829205920b8c05f02aa10d20b6c12d004d055e18f831d04b60b72014c02902be189a00fc01f06e9029e05380a8827f155c0a384dc827304e409f412b8b52055c2a5402b882e0acc01584010255028600d80a082cb076c230415f82be05942d24169881e0dec2d4859906d216d20b2c209041a16520afc20b041a16320aec2e7090505260f081d90931050e1e4815e824b04942d2409b872a0e5c2a7406580ca0e92037c6830579016e0ca844c80530a142cd85ab00b6173a00ec2bd005200740a481a68053069415e8345032a04840a1401d8356007404d868300de00a20a1c14308da07da0abc14709a9049625485570a7a04942e0414981361aba09dc2e7064504c61c282b081bb073421a833c8113005c0c6808906c6037208fc2c90089044e1c8824880ab079c02a411185d608d2084c38d071503a608080e881e300541104085810a069a03ec07d0d29037e1b280f081b30bdc045810101be0e3c06c40ff815a1172058c1df01610276192809d064103ee0b2811081eb0a541468026819f077c366404988b6033c0ea81e10989000e0018048811f0b24086845880fb0ba4047807d05c503760a4816c810f0bd415b82b50422021a067c1db08b5030e18082dd046205d411d823f08fd02c6152808301860aba03ac18b0cc1011608386b900ea0112019c19f028e03fa000c27101ba00040f380b10a0614ac12981b30969008e1ad83a508a20722000c0cf0936042426880330b06151c2c28271000204f42bc80b10a06008c07a858901f614aa07ac19d0082074c196814702d203d41db81c3080e02ac05683310b02089c35940fb8a8e0e341ad839b0b02161c2bf832b05fe0aa410b40cf821213442a3858504e2000417b8429027a08942bc85890cb6140c011852b028e03d417b81d3033e070c05580cf0b020ec417182030435033e19681d30bfa033c20440f5865a0f141e383d30772102c057844904a20cc2019c5470b0a09c400082ef07ea14ac268819f0066126c07a81d30afe0bbc15182250af216240a380ff038616041e38303081603ea084c271064e037207fc229055202b411582d281fb0c2413140fb88f2119a07bc193030e009a07ac0ab015a0eec2c040dd8002196c18240cd8116033202ac05500c9035618483a480871ae4021826502ea0c1c032868e819b0bdc1d082f70572099c1e1407980f20eb2058c65b0001029604582f702060b2406f832901aa0aea011c0230a0500ce07d80008047047426840018002008c15e80a5019a03440f38253039602c40cb819100660e94185827d038e191405f8013033102c60fd8109074a02c41bc40d181ca07e2066c00100460af40f381cb07e607e40cb818901fa037401340a583ce06fc0528191012a1aa41d2826f0c89029605c81e703f603dc36283a504f2093c213409386061152035c06b0095008e2be80230abd02261ef811e810f0f7c043407587be01d203dc3df02ad01e61ef818280cb0f7c130404d87be0eca01fc3df068500d61ef80cc80630f7c018403387be192a013c3df00c9008e2bf8033057a0d841d082eb004618f405a8473004e160c24d858101ea076c1be4033804611cc2c28033006a13fc0eb815c806b0a942bc80b5004e00d424040338b0a008c05a869d006615fc01382a5090215e2019c1db0935008e2af81b10046161415e82a3093601dc2bf82a500660a8c2bc83e507b600fc1738581009a13440208257044e08a43548588809b0b3c1a2403f880208940c08588806700cc15840238b0a0af4000810301fe0a8c0118035079215e403b82f308e6009c03c802b01020afc2168329007e0a04026402382060bcc044822507ea092c0d4842d014a008c15f809280f311cc01380770dbd00d60eb850280030004138803500e70d841d540358afa00d40398112806b0f7c01a827100020c0c361806d052e0a3c03d407380f2) (q (ReplayFast.packedGroup 6 0x2405a82ff01ea0002037c01f062d01b600f84048037006c2a040698a6a02a423d403b867612da009c1e70396004c08683450c8a094c017803b0616119c014401383ce040408680e50062058c32281e9017e004c024815480cb053c1aa403180620af2031c18b0689018632283f303f20d140c380e501a6058a024c673068900be06880f707e50056017827b04460054024405f8afa002402cc3390b490156086825f0592023c13c808880a7020c16381a280a306141ba404f8b6201a42e04021803e02ec05c8020808f025c00040458006172201ec1c7018100e617f862d05520874162803c804b17b40644023858611d200bc10b05260fb2007c2eb014d002e009800e800f0e44245400386060e94003800b00720d4405b80d706060e9400183bb01d607c417382dd036e009412e84230742011400b80228073002c18183a500060eec075803903e202f400a804585ce0c0c16e81b7004a04ec0ab83a107d60b4201cc303000e002c1d283bb01d601fc17382dd036e07b403d80710145009618182e704ee0b72003c3fb001606dc09d82e702ae009400581b702760c0c17382dd003e11fc1648006804b002c09d81b7013e0c0c17380b905ba04b413b8157074200941108023803e000c18183a500a207c40bb817d089604bc0114025836e09dc001830305ce038c028829c80170af401c80e7003e000c070830305ce0b741dd800b03e2018c0058025020603c201cc3030749000e086800300720c0c0db83a500aa0a5c15e400380720c0c04982e700c6014c030810d036e09dc1458003011900e618182e705ba00e413b806c80730b9c02386c3008a19a401c404787761b0c059807905ce030a022c2e70c8100e6173830301260eec16e8221002a02f40278064803b0074261403583360322011c1410071007607d853c803708e429b40038122000a00bc0470866006a004c009070e0d0400b84b8801300742ec83270011007621b85d0801300d415e8009027a165a004c0cf0ba2008c00e85cb02e60022011c2bd003a0e5c1c985590046175a004c39100de137c0048059095500d606785a7001212ac00e853f033616cc0bd80b1034203e42e8401d89be002425581e10a7e007428f83910336174407c80450bae0e4c01a805e80df082c2c3403588a600d202fc0d50779011602280110b2d011600e85d101f2137c29f851f0336002425581e108a600d412685a701aa10f40d1816f077e02bc1f381308057058416d400989be00240ee80ce8013033c0158045020e002403784b8808b00ac02285b3013a169c0d085d101f2165c29f819b00560bcc15f846307d20f040d1808100bd027608f802b8ba2036c2d384df003a147c0ee8391013a172c07c843d09ce00aa06dc0d9013b11a426f85d7012a15640678393013a1742067c01d0a3d00260d98008808712dc08c84dc8043033c22184708013008431e835d00860414319810705f2036c076800903750416181802081f7047408d84e5002e12c2004c0090a7903be1c880ee81eb0a2415040e9828a0d2a006c5d30066003201fc21d007d03761b582bc81ab169c04184aa819f110c1e8409d828e06740ee838d075205fc04e40c985860f3a062c31909e2077c24340bb817612f40e984f0817707740e884c681530a94067402b80560dfc1c083ef015d029e185829a80431ae40ba810f05160192001c02100060312050c35d046502761c6811d0c69026e10e86228113029c038829c801f003c0444099872a087a04bc395055500c6354844d06b606440c4819706e601ec0f583a500620c3432280a881231ae417980c302d9021615281128007000c0dd4021820e0bcc010405f814203a202bc1330bfd008e0f380228093018405e82e4807f08241ac403b84de1152019c5950b8208a42e9401f802e0d1200cc1eb01a9005e1678019007e00cc1b083a105d6107401d801f034e05e400b8084803f00fc0198019027a0a8c00f40338d3a0b3c019803f003a052404e804902a6069c0d280810c8e02ac02b83930425015e19a841907ce064c04b810502cd0126019803f007600641788085034e005c0bc83030d1100ce0198469003100ce1678019047200640d38081003a0524008804900ae0e5405a803280af170c2e383370b8101263638018807f006406482cf00be020400c803f04720574048809d003a012405a833500ae0004232818080bf0074048809d003200fc11c8057066a06040888049059602d400081a9041a045c09380990432017a02bc33502ba152c29985670256015a02fc15d0c3e00ac095403f807e0204048809d003a0cd402f403f813a024400e8049057a048c05d83c9003a00fc04d80b50692000205dc1090acd027615e813d0031024615e82a30031017e02f80f50122151202fc09b081e0e7402f8418807f17042d8803f05fe1722048c135093101de19c800080cf0834000405f87c60fdc1e5805f012e019c04880fb00ed025e24f84a10d3e128a048c06700ee025c05682830a7101de2d6869f0b75019e2ce859f048a168202fc54b0a9a1a7c2a8403f8ae2060c09240338286169c2d283370b55006634e865b00be00cc16781a50242045c00e81490032191c0b8848d00fe02ec033803f05960cd410a804d016a17b430c860f02d206bc29e403f834e0b9c181809d074a07b401f406786ce) (ReplayFast.packedGroup 5 0x155c001802c802300d404a400f83ce18cc00480130cf607ec2ea818b067e12da001c003027a006a001c0030d8e006a001c01f0a36000c134844f0a7a06cc25b802f001e0182001c5d50a7a079c00880030ba6191401282550b620aa4004801900f20c3c347840901d200f201ac01f073211a4018402d803e0e62014c1d10aad009e2e9851b0952155c07f84dc804b170400ec01d000100860658000802f0b2404382f106ba03f400b80a100ca009a00ac2050029007619c80088037007c005851b00de002e00582bd0546007415e835b06a6081414f8115007e002402f8001009a085410e86150bd61894199801a803b0af400582a3000201b400480790016000c12a805f009a006e19c853d006a16c2005c0dd0012016401c800b003a08e401285db0726006c18d8020804b00e4039800a803b08e4004832f00e6176a00dc06d0036066c01c800b047202d400e85b5079e019c2e9401d80da006c01c800b0012007c0ac819b005a0a9403985b6803700e400582cd00da02d400f81590a66006c004832f072614d4152806901720f54292400b80da0d1401285330a7214c429e853500120cac107836f066e0f941f08543080202140578525022e00740058363031a014409c4025868a01b401c802900e2009402f405980b215f2038c01f03ae077c0108363031a0c54062849900260d32012c03f00da066c00480b500e20cac1658215000201340124071807e01b4014819b001202d400f815900e20d6c1a9820505960854000804d013501c61528009005a174a023c01303f100fe00480770b6100e60368009016a05340388047001202d401c85330a7214dc29882ff007e14aa01cc00900ee170403d806d0336011c0a68009016a007c0ac839505fe165403f808106b60d4c1138039000102062ea85fb03a207742ab814b09b901fe0198079013101ee0368047029a002405a85a10b76164403d832b0b9101ee1ca819b02b61032023c06d001202d403d80470b920ce42c1407b829a01c62ce80810001011e004804700f201c429e83390a5501e6195832f0ba501c6036819b008e09540a68009003e056415683e70002025c2cf84850b81011e038806d0012007c0ac80790b9e150c2db85d5008e171a03cc07906ba05340368009016a0a7c165800106a6045411382050102087403f85ef0c3618a429c807b0b91020629a85ad0b62066c1ca831280ff087401c86590bde186c2e0853700f70ccc106819b081901e60368009003e056403c404783360cac023407180da002400f815900e201e62d0859d0a66167c0cd85a50656025c2be4071801201c419b85b080e310ec2e4843b0b82))) (q (ReplayFast.packedGroup 4 0xfc400d802501be16c4019862c801300242e480750075002600f851b0aae0e5c014800504d6002401b831b0952165400c80208013155c0128009095202b400f851b033a0e5c014826b073a0f2c0e081e30091002600285d50aae007c28d842f08ae102c00a800d0011005621780308017011c2ab801b000a007c135801900aa1722002c00500b600ea002c03b0016007c01780090ba616c4000821d065e0654254851b000a155c0ce8327027e1374135866104a607f420d85c90252012c2ca80970082009400a86008017007c000851b000a155c0ce85d3001616c2017c32703e610740174005864e13740f9801f00061654009802f0a7a00241a684a9032a01ac09b8041096e010c00280568017007c28d826b00160ba41778009004a17241978096804300842d24037805a00e401a85c9006e033400840398622011201ac035006f0404222803a806b00b406c801a805f15c4017836702021a0c01d402f8852006a00cc5d50b2a0e5c0dc80c703aa0064017822708ce01f417e82bf0bf500be1cb81d508320f74143805d006e1374103826d057e104419d802d01e6111425b4019872e075402740118622006425480110aae007c28d84dd005a1ab423481e301de174a00cc5a5003e146c04184dd03ba0c4419a8019081e0f8c0c94019872e) (q (ReplayFast.packedGroup 3 0xbe41ec813f020200142e480110dae022c1ff4005814a006a000c5b10006155c0028045004a02b400f851b033a002426e81dd000e169404180010586008c02983e107d218dc1da802b0c91001e0028045004a0aa40018557015a1724063800b0012007c227801704be009c17e8258800b002c0018557072e007c28d800909ba077400285d504d6004400383f700020a242d88245058a009432e82fd0d1a0d7c2e980ab02d5002e01a800b0951000e0048003008d0026004800d0636004c031834c801b002400780050baa007c28d800d03be12a41348013069a062c1a3400d8012003c0a585d30726172400f826b0842) (ReplayFast.packedGroup 0 0x1d005a007c28d80090006155c00580010952)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13084 : (runProg 5 (evenMask 217) (s13084,get4 s13084 0) p13084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h60 h64 h76 h94 h100 h114 h119 h123 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s13084 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u1 Z1666 1),Z3780,Z6975⟩,⟨Z440,Z2030,Z4971,Z440⟩,⟨(R u76 Z796 76),Z2429,(R Z5359 u100 100),(R u76 Z796 76)⟩,⟨Z1197,(R u57 Z2943 57),(R (R (R Z5685 u60 60) u100 100) u124 124),Z1197⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1815 u100 100) u107 107) u115 115),Z3873,Z7707⟩,⟨(R u76 Z590 76),(R Z2081 u100 100),(R (R (R Z5027 u60 60) u107 107) u124 124),(R u76 Z590 76)⟩,⟨Z892,(R Z2501 u128 128),(R (R Z5413 u60 60) u124 124),Z892⟩,⟨Z1288,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5772 u60 60) u124 124),Z1288⟩⟩,⟨⟨Z267,Z1914,(R (R (R Z4506 u60 60) u100 100) u124 124),Z267⟩,⟨Z649,Z2243,(R Z5218 u91 91),Z649⟩,⟨(R Z1019 u116 116),(R u52 Z2676 52),(R (R (R Z5504 u60 60) u91 91) u124 124),(R Z1019 u116 116)⟩,⟨Z1470,Z3570,(R (R (R Z5826 u60 60) u114 114) u124 124),Z1470⟩⟩,⟨⟨(R u71 Z331 71),Z1963,(R (R Z4935 u60 60) u124 124),(R u71 Z331 71)⟩,⟨(R u7 Z716 7),(R Z2345 u125 125),(R (R Z5308 u60 60) u124 124),(R u7 Z716 7)⟩,⟨Z1082,(R u126 Z2812 126),(R Z5602 u114 114),Z1082⟩,⟨(R u62 Z1520 62),Z3707,Z6219,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1723,Z3805,Z7232⟩,⟨(R u76 Z478 76),Z2047,(R Z4979 u100 100),(R u76 Z478 76)⟩,⟨(R u76 Z801 76),(R u127 Z2437 127),(R Z5376 u114 114),(R u76 Z801 76)⟩,⟨Z1217,(R u57 Z2947 57),(R (R (R Z5703 u60 60) u100 100) u124 124),Z1217⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1879,Z3878,(R Z7829 u119 119)⟩,⟨(R (R u76 Z598 76) u92 92),(R u57 Z2095 57),(R (R (R Z5045 u60 60) u114 114) u124 124),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z912 u114 114),(R Z2506 u128 128),(R (R (R Z5448 u91 91) u100 100) u114 114),(R Z912 u114 114)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3335,(R (R Z5784 u60 60) u124 124),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z296,Z1922,(R (R Z4644 u60 60) u124 124),Z296⟩,⟨Z658,(R u76 Z2281 76),(R Z5235 u100 100),Z658⟩,⟨Z1054,Z2735,Z5547,Z1054⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3595,(R (R (R Z5841 u60 60) u114 114) u124 124),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z1971,Z4942,(R u71 Z362 71)⟩,⟨(R u71 Z742 71),(R u126 Z2380 126),Z5330,(R u71 Z742 71)⟩,⟨(R Z1101 u54 54),Z2826,(R (R (R Z5623 u60 60) u107 107) u124 124),(R Z1101 u54 54)⟩,⟨(R u127 Z1588 127),Z3715,Z6469,(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1743,Z3830,Z7493⟩,⟨(R u76 Z482 76),Z2070,Z4983,(R u76 Z482 76)⟩,⟨Z808,Z2454,(R Z5391 u114 114),Z808⟩,⟨Z1223,(R u62 (R u57 Z2972 57) 62),(R (R Z5736 u60 60) u124 124),Z1223⟩⟩,⟨⟨(R Z190 u100 100),Z1899,(R (R Z4184 u60 60) u124 124),(R Z190 u100 100)⟩,⟨Z628,(R Z2161 u46 46),(R (R (R Z5100 u60 60) u91 91) u124 124),Z628⟩,⟨(R Z916 u114 114),(R Z2585 u54 54),(R (R (R Z5462 u60 60) u91 91) u124 124),(R Z916 u114 114)⟩,⟨(R u28 Z1395 28),Z3454,(R (R (R (R Z5805 u60 60) u107 107) u114 114) u124 124),(R u28 Z1395 28)⟩⟩,⟨⟨(R u71 Z321 71),Z1931,(R (R (R Z4702 u60 60) u115 115) u124 124),(R u71 Z321 71)⟩,⟨(R Z677 u46 46),(R Z2318 u46 46),(R (R (R Z5256 u60 60) u100 100) u124 124),(R Z677 u46 46)⟩,⟨Z1064,(R Z2744 u54 54),(R (R Z5570 u60 60) u124 124),Z1064⟩,⟨(R u62 Z1507 62),Z3619,(R (R (R (R Z5855 u60 60) u114 114) u115 115) u124 124),(R u62 Z1507 62)⟩⟩,⟨⟨(R u71 Z367 71),(R u7 Z1981 7),(R (R Z4950 u60 60) u124 124),(R u71 Z367 71)⟩,⟨(R u71 Z751 71),(R u126 Z2388 126),(R (R Z5338 u60 60) u124 124),(R u71 Z751 71)⟩,⟨(R Z1127 u94 94),Z2920,(R (R (R Z5641 u60 60) u114 114) u124 124),(R Z1127 u94 94)⟩,⟨(R Z1600 u91 91),Z3733,Z6659,(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1762 u100 100) u114 114),Z3840,Z7608⟩,⟨(R (R Z545 u91 91) u107 107),(R Z2077 u100 100),(R (R Z4989 u60 60) u124 124),(R (R Z545 u91 91) u107 107)⟩,⟨Z875,(R (R Z2480 u46 46) u64 64),(R Z5404 u114 114),Z875⟩,⟨Z1231,(R u62 Z3183 62),(R (R Z5748 u60 60) u124 124),Z1231⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1905,(R (R (R Z4362 u60 60) u91 91) u124 124),(R u71 (R u65 Z231 65) 71)⟩,⟨Z635,(R (R Z2187 u105 105) u122 122),(R (R (R Z5185 u60 60) u115 115) u124 124),Z635⟩,⟨(R (R Z969 u91 91) u115 115),(R u52 Z2669 52),(R (R (R Z5492 u60 60) u91 91) u124 124),(R (R Z969 u91 91) u115 115)⟩,⟨Z1447,Z3531,Z5819,Z1447⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z1950 u46 46) u54 54),Z4921,(R u71 Z326 71)⟩,⟨(R Z701 u94 94),Z2330,(R (R Z5290 u60 60) u124 124),(R Z701 u94 94)⟩,⟨Z1074,(R (R Z2770 u113 113) u125 125),(R (R (R Z5579 u60 60) u115 115) u124 124),Z1074⟩,⟨(R u62 Z1515 62),Z3670,(R (R (R Z5866 u60 60) u115 115) u124 124),(R u62 Z1515 62)⟩⟩,⟨⟨(R u1 Z398 1),(R u71 Z2012 71),(R Z4962 u91 91),(R u1 Z398 1)⟩,⟨Z788,(R u126 Z2394 126),(R Z5346 u114 114),Z788⟩,⟨(R u71 Z1167 71),(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u71 Z1167 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z3758,Z6901,(R (R (R Z1655 u92 92) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u65 Z1692 65),Z3782,Z7011⟩,⟨Z459,Z2041,(R Z4973 u114 114),Z459⟩,⟨(R u76 Z797 76),(R u127 Z2430 127),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u76 Z797 76)⟩,⟨Z1210,(R u57 Z2944 57),(R (R (R Z5691 u60 60) u100 100) u124 124),Z1210⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1816 u100 100) u107 107) u115 115),Z3874,Z7799⟩,⟨(R (R u76 Z593 76) u92 92),(R Z2082 u100 100),(R (R Z5040 u60 60) u124 124),(R (R u76 Z593 76) u92 92)⟩,⟨Z901,(R Z2503 u128 128),(R (R Z5415 u60 60) u124 124),Z901⟩,⟨Z1313,(R u127 (R u123 Z3256 123) 127),(R Z5776 u114 114),Z1313⟩⟩,⟨⟨Z288,Z1919,(R (R (R Z4508 u60 60) u100 100) u124 124),Z288⟩,⟨Z650,Z2244,(R (R (R Z5220 u60 60) u91 91) u124 124),Z650⟩,⟨(R (R Z1021 u92 92) u116 116),(R u52 Z2678 52),(R (R (R Z5506 u60 60) u91 91) u124 124),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1472,Z3589,(R (R (R Z5830 u60 60) u115 115) u124 124),Z1472⟩⟩,⟨⟨(R u71 Z332 71),Z1965,Z4938,(R u71 Z332 71)⟩,⟨(R u7 Z720 7),(R (R Z2346 u105 105) u125 125),(R (R Z5310 u60 60) u124 124),(R u7 Z720 7)⟩,⟨Z1084,(R u126 Z2813 126),Z5604,Z1084⟩,⟨Z1553,Z3710,Z6245,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1724,Z3806,Z7233⟩,⟨(R u76 Z479 76),Z2058,Z4980,(R u76 Z479 76)⟩,⟨(R u76 Z802 76),(R u127 Z2441 127),Z5378,(R u76 Z802 76)⟩,⟨Z1219,(R (R u57 Z2948 57) u59 59),(R (R (R Z5705 u60 60) u100 100) u124 124),Z1219⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1894,Z3879,(R u71 (R u65 Z125 65) 71)⟩,⟨Z599,Z2145,(R (R (R Z5049 u60 60) u115 115) u124 124),Z599⟩,⟨(R Z913 u114 114),(R u57 Z2509 57),(R (R (R (R Z5452 u60 60) u91 91) u100 100) u124 124),(R Z913 u114 114)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3341,(R (R Z5786 u60 60) u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z297,Z1923,(R (R Z4668 u60 60) u124 124),Z297⟩,⟨Z663,(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z5241 u114 114),Z663⟩,⟨Z1058,(R Z2740 u54 54),(R (R Z5549 u60 60) u124 124),Z1058⟩,⟨(R (R Z1497 u94 94) u125 125),Z3596,(R (R (R Z5845 u60 60) u115 115) u124 124),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z1972,Z4944,(R u71 Z363 71)⟩,⟨(R u71 Z745 71),(R u126 Z2382 126),Z5332,(R u71 Z745 71)⟩,⟨(R Z1102 u54 54),Z2878,(R (R Z5630 u60 60) u124 124),(R Z1102 u54 54)⟩,⟨(R u127 Z1589 127),Z3716,Z6603,(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1756,Z3833,Z7541⟩,⟨Z484,Z2071,Z4984,Z484⟩,⟨(R u65 Z843 65),Z2461,Z5393,(R u65 Z843 65)⟩,⟨Z1225,(R u62 (R u57 Z3129 57) 62),(R (R Z5738 u114 114) u115 115),Z1225⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1900,(R (R Z4248 u60 60) u124 124),(R u7 (R u1 Z205 1) 7)⟩,⟨Z629,(R Z2162 u46 46),(R (R Z5125 u60 60) u124 124),Z629⟩,⟨Z926,Z2626,(R (R (R Z5471 u60 60) u91 91) u124 124),Z926⟩,⟨(R u28 Z1396 28),Z3456,(R (R (R (R Z5809 u60 60) u107 107) u115 115) u124 124),(R u28 Z1396 28)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1945 u46 46) u54 54),(R (R (R Z4704 u60 60) u115 115) u124 124),(R u71 Z322 71)⟩,⟨(R Z678 u46 46),(R Z2320 u46 46),(R (R Z5266 u60 60) u124 124),(R Z678 u46 46)⟩,⟨Z1070,(R (R (R Z2766 u113 113) u119 119) u125 125),(R (R Z5572 u114 114) u115 115),Z1070⟩,⟨(R u62 Z1509 62),Z3620,(R (R (R Z5858 u60 60) u114 114) u124 124),(R u62 Z1509 62)⟩⟩,⟨⟨(R u71 Z369 71),(R u7 Z1993 7),(R Z4952 u91 91),(R u71 Z369 71)⟩,⟨Z758,(R u126 Z2390 126),Z5341,Z758⟩,⟨(R u71 Z1158 71),(R (R (R Z2925 u116 116) u119 119) u128 128),(R (R (R Z5645 u60 60) u115 115) u124 124),(R u71 Z1158 71)⟩,⟨Z1606,Z3737,Z6675,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1764 u100 100) u114 114),Z3841,Z7614⟩,⟨(R u76 Z583 76),(R Z2078 u100 100),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u76 Z583 76)⟩,⟨Z877,Z2482,(R (R (R Z5406 u60 60) u114 114) u124 124),Z877⟩,⟨(R u57 Z1239 57),(R u62 Z3190 62),(R (R Z5750 u60 60) u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1908,(R (R (R Z4364 u60 60) u91 91) u124 124),(R u71 (R u65 Z232 65) 71)⟩,⟨Z644,(R Z2188 u122 122),Z5195,Z644⟩,⟨Z997,(R u52 Z2670 52),(R (R Z5495 u91 91) u114 114),Z997⟩,⟨Z1453,Z3534,(R (R Z5821 u60 60) u124 124),Z1453⟩⟩,⟨⟨(R u71 Z328 71),Z1953,Z4923,(R u71 Z328 71)⟩,⟨(R Z702 u94 94),Z2336,(R (R Z5296 u60 60) u124 124),(R Z702 u94 94)⟩,⟨Z1075,(R u126 Z2800 126),(R (R Z5582 u60 60) u124 124),Z1075⟩,⟨(R u62 Z1516 62),Z3675,(R (R Z5869 u60 60) u124 124),(R u62 Z1516 62)⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z2016 71),(R (R (R Z4964 u60 60) u91 91) u124 124),(R u65 Z415 65)⟩,⟨(R u76 Z791 76),Z2396,Z5348,(R u76 Z791 76)⟩,⟨(R u71 Z1169 71),(R u57 Z2935 57),(R (R Z5666 u100 100) u114 114),(R u71 Z1169 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z3759,Z6919,(R (R Z1656 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u65 Z1698 65),Z3783,Z7012⟩,⟨(R u76 Z469 76),Z2042,Z4975,(R u76 Z469 76)⟩,⟨Z799,Z2431,Z5365,Z799⟩,⟨Z1212,(R u57 Z2945 57),(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),Z1212⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1817 u107 107) u115 115),Z3876,(R Z7802 u119 119)⟩,⟨(R (R u76 Z595 76) u92 92),(R u57 Z2086 57),(R (R Z5042 u114 114) u115 115),(R (R u76 Z595 76) u92 92)⟩,⟨Z902,(R Z2504 u128 128),(R (R (R Z5429 u60 60) u91 91) u124 124),Z902⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R (R Z5777 u60 60) u114 114) u124 124),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z294,Z1920,(R (R Z4548 u60 60) u124 124),Z294⟩,⟨Z651,Z2247,Z5222,Z651⟩,⟨Z1023,(R u52 Z2682 52),(R (R Z5519 u60 60) u124 124),Z1023⟩,⟨Z1487,Z3593,(R (R Z5833 u60 60) u124 124),Z1487⟩⟩,⟨⟨(R u71 Z333 71),Z1966,Z4939,(R u71 Z333 71)⟩,⟨(R u71 Z733 71),(R (R Z2347 u105 105) u125 125),(R (R (R Z5325 u60 60) u91 91) u124 124),(R u71 Z733 71)⟩,⟨Z1093,(R u126 Z2818 126),(R (R Z5606 u60 60) u124 124),Z1093⟩,⟨Z1554,Z3712,Z6279,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1726,Z3808,Z7267⟩,⟨(R u76 Z480 76),Z2059,Z4981,(R u76 Z480 76)⟩,⟨(R u76 Z803 76),(R u127 Z2443 127),(R (R Z5380 u60 60) u124 124),(R u76 Z803 76)⟩,⟨Z1221,(R u62 (R u57 Z2970 57) 62),(R (R Z5715 u60 60) u124 124),Z1221⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1896,Z3881,(R u71 (R u65 Z126 65) 71)⟩,⟨Z609,(R Z2157 u46 46),(R (R Z5052 u60 60) u124 124),Z609⟩,⟨(R Z914 u114 114),(R u57 Z2512 57),(R (R Z5458 u91 91) u114 114),(R Z914 u114 114)⟩,⟨(R u28 Z1347 28),Z3443,(R (R (R Z5794 u60 60) u107 107) u124 124),(R u28 Z1347 28)⟩⟩,⟨⟨(R u71 Z318 71),Z1924,(R (R (R Z4686 u60 60) u114 114) u124 124),(R u71 Z318 71)⟩,⟨(R Z675 u46 46),Z2295,Z5243,(R Z675 u46 46)⟩,⟨Z1060,(R Z2741 u54 54),(R (R (R Z5557 u60 60) u107 107) u124 124),Z1060⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3613,(R (R Z5848 u60 60) u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z1973,(R Z4946 u114 114),(R u71 Z364 71)⟩,⟨(R u71 Z746 71),(R u126 Z2384 126),(R Z5334 u114 114),(R u71 Z746 71)⟩,⟨(R Z1124 u94 94),(R u52 Z2885 52),(R (R Z5636 u60 60) u124 124),(R Z1124 u94 94)⟩,⟨(R u127 Z1594 127),Z3719,Z6615,(R u127 Z1594 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1759 u100 100) u114 114),Z3837,Z7605⟩,⟨Z485,Z2072,(R Z4985 u114 114),Z485⟩,⟨(R u65 Z849 65),(R (R Z2475 u46 46) u64 64),(R (R Z5395 u60 60) u124 124),(R u65 Z849 65)⟩,⟨Z1226,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5741 u60 60) u114 114) u124 124),Z1226⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1902,(R (R Z4306 u60 60) u124 124),(R u7 (R u1 Z207 1) 7)⟩,⟨Z631,(R (R Z2183 u105 105) u122 122),(R (R (R Z5136 u60 60) u100 100) u124 124),Z631⟩,⟨(R Z964 u91 91),Z2632,(R (R (R (R Z5479 u60 60) u91 91) u107 107) u124 124),(R Z964 u91 91)⟩,⟨(R u28 Z1399 28),Z3458,(R (R (R Z5812 u60 60) u107 107) u124 124),(R u28 Z1399 28)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z1948 u46 46) u54 54),(R (R Z4716 u60 60) u124 124),(R u71 Z324 71)⟩,⟨Z680,Z2323,(R (R Z5275 u60 60) u124 124),Z680⟩,⟨Z1072,(R (R (R Z2767 u113 113) u119 119) u125 125),(R Z5574 u114 114),Z1072⟩,⟨(R u62 Z1510 62),Z3644,(R (R (R Z5860 u60 60) u114 114) u124 124),(R u62 Z1510 62)⟩⟩,⟨⟨(R u71 Z370 71),(R u7 Z1997 7),(R Z4953 u91 91),(R u71 Z370 71)⟩,⟨Z774,(R u126 Z2391 126),Z5342,Z774⟩,⟨(R u71 Z1161 71),(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R Z5648 u60 60) u124 124),(R u71 Z1161 71)⟩,⟨(R Z1630 u64 64),Z3738,Z6691,(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1773,Z3861,Z7662⟩,⟨(R u76 Z585 76),(R Z2079 u100 100),(R (R Z5010 u60 60) u124 124),(R u76 Z585 76)⟩,⟨Z882,Z2485,(R Z5408 u115 115),Z882⟩,⟨(R u57 Z1242 57),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R (R Z5759 u60 60) u107 107) u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1909,(R (R Z4416 u60 60) u124 124),(R u71 (R u65 Z233 65) 71)⟩,⟨Z646,(R Z2210 u59 59),(R (R Z5206 u60 60) u124 124),Z646⟩,⟨Z1008,(R u52 Z2672 52),(R (R (R (R Z5497 u60 60) u91 91) u114 114) u124 124),Z1008⟩,⟨Z1464,Z3566,(R (R Z5823 u114 114) u115 115),Z1464⟩⟩,⟨⟨(R u71 Z329 71),Z1954,Z4924,(R u71 Z329 71)⟩,⟨(R Z703 u94 94),(R (R Z2342 u105 105) u125 125),(R (R (R Z5301 u60 60) u114 114) u124 124),(R Z703 u94 94)⟩,⟨Z1079,(R u126 Z2806 126),(R (R Z5592 u100 100) u114 114),Z1079⟩,⟨(R u62 Z1518 62),Z3677,Z6087,(R u62 Z1518 62)⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2018 71),Z4966,(R u65 Z418 65)⟩,⟨Z794,Z2401,(R (R Z5350 u60 60) u124 124),Z794⟩,⟨(R u71 Z1172 71),(R u57 Z2936 57),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u71 Z1172 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z3763,Z6927,(R (R (R Z1658 u92 92) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1712,Z3801,Z7207⟩,⟨(R u76 Z470 76),Z2044,(R (R Z4977 u60 60) u124 124),(R u76 Z470 76)⟩,⟨Z800,(R u127 Z2435 127),(R (R Z5371 u60 60) u124 124),Z800⟩,⟨Z1213,(R u57 Z2946 57),(R (R (R (R Z5700 u60 60) u100 100) u115 115) u124 124),Z1213⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1871,Z3877,Z7808⟩,⟨(R (R u76 Z597 76) u92 92),(R u57 Z2089 57),(R Z5044 u114 114),(R (R u76 Z597 76) u92 92)⟩,⟨Z904,(R Z2505 u128 128),(R (R (R Z5441 u60 60) u91 91) u124 124),Z904⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3331,(R (R (R Z5781 u60 60) u115 115) u124 124),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z295,Z1921,(R (R Z4584 u60 60) u124 124),Z295⟩,⟨Z652,Z2253,(R (R Z5233 u60 60) u124 124),Z652⟩,⟨Z1032,(R u52 Z2685 52),(R (R (R Z5530 u60 60) u100 100) u124 124),Z1032⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3594,(R (R Z5835 u60 60) u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z1969,Z4941,(R u71 Z361 71)⟩,⟨(R u71 Z739 71),(R u126 Z2377 126),(R Z5328 u100 100),(R u71 Z739 71)⟩,⟨(R Z1098 u54 54),(R Z2821 u114 114),(R (R Z5615 u60 60) u124 124),(R Z1098 u54 54)⟩,⟨(R u127 Z1583 127),Z3713,Z6435,(R u127 Z1583 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1729,Z3829,Z7268⟩,⟨(R u76 Z481 76),Z2064,(R Z4982 u107 107),(R u76 Z481 76)⟩,⟨Z804,(R Z2449 u107 107),(R (R (R Z5388 u60 60) u107 107) u124 124),Z804⟩,⟨Z1222,(R u62 (R u57 Z2971 57) 62),(R (R Z5730 u60 60) u124 124),Z1222⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1897,(R (R Z4116 u60 60) u124 124),(R u71 (R u65 Z127 65) 71)⟩,⟨Z625,(R Z2159 u46 46),(R (R Z5086 u60 60) u124 124),Z625⟩,⟨(R Z915 u114 114),(R u57 Z2518 57),(R Z5460 u91 91),(R Z915 u114 114)⟩,⟨(R u28 Z1349 28),Z3449,(R (R (R Z5800 u60 60) u107 107) u124 124),(R u28 Z1349 28)⟩⟩,⟨⟨(R u71 Z320 71),Z1925,(R (R (R Z4688 u60 60) u114 114) u124 124),(R u71 Z320 71)⟩,⟨(R Z676 u46 46),(R Z2316 u46 46),(R (R Z5245 u60 60) u124 124),(R Z676 u46 46)⟩,⟨Z1062,(R Z2743 u54 54),(R (R Z5564 u60 60) u124 124),Z1062⟩,⟨(R u62 Z1504 62),Z3615,(R (R Z5850 u60 60) u124 124),(R u62 Z1504 62)⟩⟩,⟨⟨(R u71 Z366 71),Z1974,Z4948,(R u71 Z366 71)⟩,⟨(R u71 Z749 71),(R u126 Z2386 126),Z5336,(R u71 Z749 71)⟩,⟨(R Z1126 u94 94),(R (R Z2902 u54 54) u64 64),(R Z5639 u114 114),(R Z1126 u94 94)⟩,⟨(R u127 Z1595 127),Z3722,Z6639,(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1760 u100 100),Z3839,Z7607⟩,⟨Z491,Z2076,Z4987,Z491⟩,⟨Z864,(R (R Z2477 u46 46) u64 64),(R (R Z5401 u60 60) u124 124),Z864⟩,⟨Z1228,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5745 u60 60) u115 115) u124 124),Z1228⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1903,(R (R Z4308 u60 60) u124 124),(R u71 (R u65 Z221 65) 71)⟩,⟨Z632,(R (R Z2185 u105 105) u122 122),(R (R (R Z5181 u60 60) u114 114) u124 124),Z632⟩,⟨(R (R Z968 u91 91) u115 115),(R u52 Z2667 52),(R (R (R Z5486 u60 60) u91 91) u124 124),(R (R Z968 u91 91) u115 115)⟩,⟨(R u28 Z1405 28),Z3527,(R (R (R Z5814 u60 60) u107 107) u124 124),(R u28 Z1405 28)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z1949 u46 46) u54 54),(R (R Z4724 u60 60) u124 124),(R u71 Z325 71)⟩,⟨(R Z699 u94 94),Z2325,(R (R (R Z5283 u60 60) u107 107) u124 124),(R Z699 u94 94)⟩,⟨Z1073,(R (R Z2769 u119 119) u125 125),(R (R (R Z5575 u60 60) u114 114) u124 124),Z1073⟩,⟨(R u62 Z1513 62),Z3663,(R (R (R Z5864 u60 60) u115 115) u124 124),(R u62 Z1513 62)⟩⟩,⟨⟨(R u1 Z392 1),(R u71 Z2007 71),(R Z4955 u91 91),(R u1 Z392 1)⟩,⟨Z787,(R u126 Z2393 126),Z5344,Z787⟩,⟨(R u71 Z1163 71),(R (R Z2928 u119 119) u128 128),(R (R Z5650 u60 60) u124 124),(R u71 Z1163 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z3739,(R Z6699 u119 119),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1788,Z3868,Z7663⟩,⟨(R u76 Z587 76),Z2080,(R (R Z5019 u60 60) u124 124),(R u76 Z587 76)⟩,⟨Z891,Z2491,(R (R (R Z5410 u60 60) u115 115) u124 124),Z891⟩,⟨(R u57 Z1248 57),(R u126 Z3207 126),(R (R Z5766 u60 60) u124 124),(R u57 Z1248 57)⟩⟩,⟨⟨Z247,Z1911,(R (R Z4462 u60 60) u124 124),Z247⟩,⟨Z647,Z2242,(R (R Z5216 u91 91) u114 114),Z647⟩,⟨(R (R Z1018 u92 92) u116 116),(R u52 Z2673 52),(R (R (R (R Z5501 u60 60) u91 91) u115 115) u124 124),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1469,Z3569,(R Z5825 u114 114),Z1469⟩⟩,⟨⟨(R u71 Z330 71),Z1959,(R Z4925 u100 100),(R u71 Z330 71)⟩,⟨(R Z704 u94 94),(R (R Z2344 u105 105) u125 125),(R (R (R Z5305 u60 60) u115 115) u124 124),(R Z704 u94 94)⟩,⟨Z1081,(R u126 Z2807 126),(R (R (R Z5596 u60 60) u100 100) u124 124),Z1081⟩,⟨(R u62 Z1519 62),Z3679,Z6155,(R u62 Z1519 62)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2021 71),Z4969,(R u65 Z424 65)⟩,⟨(R u76 Z795 76),Z2402,(R (R Z5354 u100 100) u107 107),(R u76 Z795 76)⟩,⟨Z1182,(R u57 Z2942 57),(R (R (R (R Z5678 u60 60) u100 100) u107 107) u124 124),Z1182⟩,⟨(R u1 Z1663 1),Z3778,Z6946,(R u1 Z1663 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13084 ok13084)
