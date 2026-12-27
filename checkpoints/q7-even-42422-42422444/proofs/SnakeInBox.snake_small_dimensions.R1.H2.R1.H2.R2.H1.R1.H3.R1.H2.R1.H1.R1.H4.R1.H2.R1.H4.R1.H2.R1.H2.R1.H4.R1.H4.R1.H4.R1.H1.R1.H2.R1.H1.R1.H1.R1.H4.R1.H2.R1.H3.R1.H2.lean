import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s39291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 6125039685380314759180) (lf 90117)) (node (lf 1302679) (lf 1053944576715079738) (lf 8781442903887011250214) (lf 1302679)) (node (lf 13624729795) (lf 8855392013067104190508) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1053965465221333064) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1269899) (lf 3490139) (lf 6125039689778361270292) (lf 1269899)) (node (lf 7046750245) (lf 136347495530507) (lf 8781587035567761784900) (lf 7046750245)) (node (lf 129207314768067) (lf 8043735278220454035508) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908841) (lf 9150666047623862812768) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 819740897712504843) (lf 8781442895090918227990) (lf 1204243)) (node (lf 3288719399) (lf 1117021358502264843) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1116992771199696950) (lf 14295916691) (lf 14295916691)) (node (lf 16040943847) (lf 7453151213295266594824) (lf 16040943847) (lf 16040943847))) (node (node (lf 87970997764232) (lf 954862082686615563) (lf 7305676353091263610912) (lf 87970997764232)) (node (lf 100617260679318) (lf 9150548916650155622428) (lf 100617260679318) (lf 100617260679318)) (node (lf 15101272277) (lf 963875879145504832) (lf 15101272277) (lf 15101272277)) (node (lf 1711434936395595836) (lf 7305703361494888349704) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1597573) (lf 3473723) (lf 7231871351402665394188) (lf 1597573)) (node (lf 15100813469) (lf 963875882433953856) (lf 8191327237512327004198) (lf 15100813469)) (node (lf 56630687899719) (lf 819754093328646196) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 1080983764853276748) (lf 1859683) (lf 1859683))) (node (node (lf 774704907479523466) (lf 3424615) (lf 7231916391796985692180) (lf 774704907479523466)) (node (lf 1400875) (lf 1117009263874179083) (lf 7969930299621600002122) (lf 1400875)) (node (lf 1695823) (lf 9150566944242804670516) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 891797396467007514) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 1080949681804935196) (lf 6051252716781923729434) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 810733699665920028) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785941) (lf 8634058111277509328950) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192074449) (lf 5903651732698609958920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008792731) (lf 1080962874132037643) (lf 7969885240535582031904) (lf 102815008792731)) (node (lf 11585104750433446215706) (lf 7896017206044386557996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 122610245066955) (lf 8486457142587358347328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 8560181037701221892104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7674638245168773726220) (lf 2483134469)) (node (lf 15235063971) (lf 9328754760) (lf 8781587021274110623786) (lf 15235063971)) (node (lf 57729259987013) (lf 8486340042399976734772) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906660549) (lf 8855419056655101018196) (lf 15906660549) (lf 15906660549))) (node (node (lf 1302667) (lf 3506545) (lf 6125012669280108625942) (lf 1302667)) (node (lf 8633859947400709554314) (lf 1008926172627337306) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 8043618185729653817398) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458493610) (lf 1071947978631921702) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295474325) (lf 94567328743468) (lf 8560036932408750424090) (lf 14295474325)) (node (lf 1080969475564880016) (lf 8264961085922410414108) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151126) (lf 8265006138411358617658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 7674566185375712411656) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 954863182198259723) (lf 8560036937906308562980) (lf 18143888187405)) (node (lf 4094009373) (lf 9150404810258172526636) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 8634085138372831739968) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3342673) (lf 8191291194421656813580) (lf 319495)) (node (lf 810742502000967812) (lf 131950724382792) (lf 8781587024572645507120) (lf 810742502000967812)) (node (lf 57729796874249) (lf 963869282075738164) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 8855491115348650704982) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473609) (lf 3375485) (lf 7674593214670058078230) (lf 3288473609)) (node (lf 97318390292621) (lf 1053965467436007520) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 100060658991158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 819754097288069172) (lf 7969903251635556663322) (lf 14429642899)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1116994970222952506) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7231871349203642138632) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 1116992772206690358) (lf 8191327236412815376420) (lf 990878240020267148)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 981901273039798344) (lf 15101321423) (lf 15101321423)) (node (lf 3375389) (lf 6493929530858903093260) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 7305631306099873546252) (lf 548871)) (node (lf 53330676293661) (lf 1116994970222805003) (lf 7453376409769309945894) (lf 53330676293661)) (node (lf 15235375299) (lf 8855419034664868462636) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1117019159478976584) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3318163) (lf 7453205263087864905748) (lf 42334217805837)) (node (lf 319497) (lf 963886877818667092) (lf 7674755370644922777670) (lf 319497)) (node (lf 1053962173196812426) (lf 8855392017465150701620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500755017) (lf 693629117257695240) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570224147) (lf 864776899690758172) (lf 7969876227838769135638) (lf 5570224147)) (node (lf 7449468967) (lf 1117024658312331376) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8486457137089800208438) (lf 14698569923) (lf 14698569923)) (node (lf 16040911055) (lf 5903633718300100444168) (lf 16040911055) (lf 16040911055))) (node (node (lf 118757994446984) (lf 963869285632622644) (lf 7305703374689027883040) (lf 118757994446984)) (node (lf 532535) (lf 9150593952646429409308) (lf 532535) (lf 532535)) (node (lf 1794139) (lf 1053947873035092032) (lf 1794139) (lf 1794139)) (node (lf 1949918) (lf 8560081958509419560968) (lf 1949918) (lf 1949918)))) (node (node (node (lf 1597575) (lf 3375425) (lf 8191102043237306908684) (lf 1597575)) (node (lf 12953329809) (lf 1008911876090232843) (lf 7231916403891613597738) (lf 12953329809)) (node (lf 98531217821735768226848774) (lf 8264961099116549947444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13060772241828601151522) (lf 1080990361923141708) (lf 13060772241828601151522) (lf 13060772241828601151522))) (node (node (lf 385041) (lf 3441003) (lf 7305793440084505690132) (lf 385041)) (node (lf 58827831894059) (lf 981902375839809622) (lf 8560262142076933308496) (lf 58827831894059)) (node (lf 7449747535) (lf 9150593965840568942644) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609002) (lf 792721503602212896) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46731190509573) (lf 810742494416699403) (lf 7305631313796454940698) (lf 46731190509573)) (node (lf 91882494649641645491191824) (lf 8043591149838238384156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 8634085132875273601078) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 6493947543058389352456) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073885339) (lf 1116991672963498036) (lf 7969930276531855818784) (lf 120409073885339)) (node (lf 12550824091) (lf 8633886968994110799916) (lf 12550824091) (lf 12550824091)) (node (lf 999920078253867210) (lf 8043744292016778559552) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 8560199052099731406856) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 7305793435686459179020) (lf 10000343173)) (node (lf 12013887651) (lf 117657073008712) (lf 7969876242132420296752) (lf 12013887651)) (node (lf 44535120453641) (lf 864790089333997620) (lf 44535120453641) (lf 44535120453641)) (node (lf 15637979301) (lf 8855473099850629562452) (lf 15637979301) (lf 15637979301))) (node (node (lf 1433735) (lf 3473779) (lf 6493974572352735019030) (lf 1433735)) (node (lf 1417261) (lf 1053962168901124186) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8855274924974350483510) (lf 16040845519) (lf 16040845519)) (node (lf 7584194667) (lf 891809491497566256) (lf 7584194667) (lf 7584194667))) (node (node (lf 99516339626117) (lf 981879282806915083) (lf 7674611231267590848538) (lf 99516339626117)) (node (lf 3959857203) (lf 9150404801462079504412) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 102259682246714) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 10478020867438799912972) (lf 981884783385329718) (lf 7969759141945038684196) (lf 10478020867438799912972)) (node (lf 1581243) (lf 8633913990591875072044) (lf 1581243) (lf 1581243)) (node (lf 53332690001951) (lf 8855473088855513284672) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3473749) (lf 7305586274501646270484) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 117657073008716) (lf 8560289146082511536176) (lf 88859811120685952352403462)) (node (lf 99135754527527676485861384) (lf 1053941275965325364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608643239) (lf 8634085152666482901082) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436219409) (lf 3473789) (lf 7305676347593705472022) (lf 5436219409)) (node (lf 130303739125901) (lf 1117015860944044043) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 1008906378532159542) (lf 123159329751184) (lf 123159329751184)) (node (lf 110620845065368920025317422) (lf 6051162634893771505672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 837768496066019380) (lf 6125057710773940551712) (lf 118209782145171)) (node (lf 99517816152213) (lf 9150449837458353291292) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 9150548933142830039098) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 7969741112153366380552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846487) (lf 102259413696523) (lf 7453250308979743342630) (lf 2214846487)) (node (lf 1441187618913386528) (lf 981879282807144492) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245099679) (lf 1117009263874179144) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522845) (lf 7674521151578461880332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 8191075021639542636556) (lf 286739)) (node (lf 10625756967207516209168) (lf 105557948629003) (lf 8781541983078813581350) (lf 10625756967207516209168)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 981901273039798348) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017453136196747268) (lf 3440993) (lf 8560027921910960783380) (lf 81000834017453136196747268)) (node (lf 7046832165) (lf 1008922873824018516) (lf 7969930297422576746566) (lf 7046832165)) (node (lf 59928551710789) (lf 8486466143189543338036) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121098345) (lf 792710508083281932) (lf 8121098345) (lf 8121098345))) (node (node (lf 10403094675) (lf 954848892238331932) (lf 8781541974282720559126) (lf 10403094675)) (node (lf 16040468655) (lf 7084324429206577840156) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 8043744286519220420662) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 6493929528659879837704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437539397651) (lf 1008905281906409524) (lf 8781442900588476366880) (lf 32437539397651)) (node (lf 8120705077) (lf 9150638988642703196188) (lf 8120705077) (lf 8120705077)) (node (lf 12765696389844703002650) (lf 1008911876090331200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 7674728314962298044424) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7305676342096147333132) (lf 1335443)) (node (lf 8265006124671624773776) (lf 1053947875249963072) (lf 7969786166841337839658) (lf 8265006124671624773776)) (node (lf 127008023044291) (lf 9150404814656219037748) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1117024657037197388) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 3285391) (lf 7674737328758622568468) (lf 385055)) (node (lf 90068884532267569981440010) (lf 1035945571099918422) (lf 8560289168072744091736) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8855491096656953032756) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245291) (lf 792724802137096230) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10182981046450943836164) (lf 837764098019508268) (lf 6125057707475405668378) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 8855247889082935050268) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 8855473083357955145782) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919390896) (lf 7969687068957837836296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043618172539944263818) (lf 864791188308672523) (lf 6272640672762163413028) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 7084369473998944649260) (lf 4094124085) (lf 4094124085)) (node (lf 999919527894007962) (lf 8855401031261475225664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 8560226073697495678984) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 7453376395475658784780) (lf 11074117765)) (node (lf 3557138469) (lf 123154362794056) (lf 8560181059691454447664) (lf 3557138469)) (node (lf 48933703852101) (lf 8043645206227906461748) (lf 48933703852101) (lf 48933703852101)) (node (lf 127558517031076) (lf 9150666041026793046100) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1695919) (lf 3375481) (lf 7674566193072293806102) (lf 1695919)) (node (lf 33538124898317) (lf 1080983766665396314) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 7822284278442500816950) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 972874284387729456) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 7969786158045244817434) (lf 1237015)) (node (lf 12148170915) (lf 8486340029205837201436) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1035930175722291258) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 7453223270889304653832) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 1008906381418037302) (lf 8560081973902582349860) (lf 121506572230797)) (node (lf 1581215) (lf 864785691555921964) (lf 1581215) (lf 1581215)) (node (lf 12913153249393756454942) (lf 9150666030031676768320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3408215) (lf 6125012668180596998164) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 123154631229516) (lf 8191246189211708604484) (lf 819750800901554310)) (node (lf 58829040083011) (lf 963869282075770932) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407143526599) (lf 9150621008329054142554) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 100064886702087) (lf 8781415873493153955862) (lf 14026940557)) (node (lf 130303739076749) (lf 1080990361923141643) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430928) (lf 1116992771199664182) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192090855) (lf 7453115184498247565320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14563860629) (lf 98960878764039) (lf 7231871362397781671968) (lf 14563860629)) (node (lf 12148048020) (lf 1035913683047874588) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865737) (lf 9150593969139103825978) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712007896) (lf 6494019600652427411464) (lf 16712007896) (lf 16712007896))) (node (node (lf 6375596055) (lf 954865381221548043) (lf 8560054953404329705510) (lf 6375596055)) (node (lf 4765294659) (lf 1080958476085690412) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1053959967663112264) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 6125012663782550487052) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 7453223273088327909388) (lf 1106053)) (node (lf 15100813471) (lf 105562445021248) (lf 8560199068592405823526) (lf 15100813471)) (node (lf 14295802051) (lf 9150666019036560490540) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714764448) (lf 1080981565829988428) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95118293049477) (lf 3539297) (lf 8560036929110215540756) (lf 95118293049477)) (node (lf 401417) (lf 1053958870366240852) (lf 8191327255104513048646) (lf 401417)) (node (lf 12249124497688531386436) (lf 8265123228703135580212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712016103) (lf 936830094608564244) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 1008892087766876188) (lf 8191291199919214952470) (lf 12013723795)) (node (lf 1433767) (lf 9150359765465805717532) (lf 1433767) (lf 1433767)) (node (lf 12544308434414017740820) (lf 8855401025763917086774) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510795824) (lf 7674521149379438624776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85231410240267290920763402) (lf 1053941277911760948) (lf 8191237162221244547104) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 7084360466799689891884) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 1116998268757835840) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293443) (lf 7453376393276635529224) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8781415867995595816972) (lf 872488965)) (node (lf 2886000675) (lf 1116998268757737483) (lf 8781541985277836836906) (lf 2886000675)) (node (lf 1035945575865442438) (lf 7822257255745224917044) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442819) (lf 8855401042256591503444) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3408241) (lf 7969930269934786052116) (lf 1187975)) (node (lf 129205167038635) (lf 1080981567642140758) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 837769591081353270) (lf 14027448519) (lf 14027448519)) (node (lf 131407411765419) (lf 936839989810561062) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670547) (lf 94567060275244) (lf 7453232287984164061210) (lf 117108525670547)) (node (lf 864788446912544912) (lf 819740898920677404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 9150666024534118629430) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 6125039683181291503624) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 100064618446902) (lf 7453232293481722200100) (lf 18143888236565)) (node (lf 4362575917) (lf 8043600165833586163756) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 8634058116775067467840) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 8560289124092278980616) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 7674755338759085572108) (lf 13221798021)) (node (lf 99517413499013) (lf 126450682888203) (lf 8191264192615101841456) (lf 99517413499013)) (node (lf 48933166948361) (lf 8855301945472603127860) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 8634085150467459645526) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 3473785) (lf 8560027923010472411158) (lf 2214731789)) (node (lf 90673421238059478307651596) (lf 1035951068658057312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 8486367065097252634678) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 972891876976427088) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777044238822162438) (lf 1080958477897957420) (lf 7674737332057157451802) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 864776895194464284) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 963872580610654266) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 958517) (lf 8560027915313891016712) (lf 958517) (lf 958517))) (node (node (lf 121506572181645) (lf 1053942377423388726) (lf 8191264186018032074788) (lf 121506572181645)) (node (lf 1532063) (lf 8265006130714777223212) (lf 1532063) (lf 1532063)) (node (lf 123710025195679) (lf 128649974612040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163)))) (node (node (node (lf 221195) (lf 3359067) (lf 7453178241490100633620) (lf 221195)) (node (lf 8486322024707295297670) (lf 131950455947340) (lf 7969903274725300846660) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1053941275965358132) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071984270166999238) (lf 8634112177562782056544) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11879587985) (lf 774704907143184412) (lf 7674638250666331865110) (lf 11879587985)) (node (lf 1062944631225090188) (lf 1117019160754192486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 1008906378532192310) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 5682263782215928414216) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805747849) (lf 98965106819124) (lf 8191102054232423186464) (lf 10805747849)) (node (lf 12282388647) (lf 1080949679992700956) (lf 12282388647) (lf 12282388647)) (node (lf 14564384981) (lf 9150639005135377612858) (lf 14564384981) (lf 14564384981)) (node (lf 1007725) (lf 7674611221371986198536) (lf 1007725) (lf 1007725))) (node (node (lf 14966595743) (lf 1008908580441292858) (lf 7674638259462424887334) (lf 14966595743)) (node (lf 13356277955) (lf 1053936877918847020) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1035947767908483144) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 6272613637970259607564) (lf 155653)) (node (lf 14966579351) (lf 1080966174210916410) (lf 7305793449980110340134) (lf 14966579351)) (node (lf 14161600707) (lf 9150539918246993887276) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1117015860944044104) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1400971) (lf 3539291) (lf 6272613642368306118676) (lf 1400971)) (node (lf 401447) (lf 136348770959436) (lf 8191327254005001420868) (lf 401447)) (node (lf 981897982089117834) (lf 8265096207105371308084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642343) (lf 8855491124144743727206) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 819740903416971292) (lf 7305793441184017317910) (lf 1543675923)) (node (lf 7449485359) (lf 1117021359777448042) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7896161326730020814902) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994831) (lf 7674512142180183867400) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972865490509791368) (lf 954862086377865268) (lf 7453250305681208459296) (lf 972865490509791368)) (node (lf 4362526773) (lf 8855419025868775440412) (lf 4362526773) (lf 4362526773)) (node (lf 16711885013) (lf 981890277923422272) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 7453277314084833198088) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1138823) (lf 3506491) (lf 7305658327697637818380) (lf 1138823)) (node (lf 106113677893777) (lf 963875879145439243) (lf 8560262118987189125158) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 7822239241346715402292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 1053965465221333068) (lf 7181492323) (lf 7181492323))) (node (node (lf 774704907278172292) (lf 3457383) (lf 7305703368091958116372) (lf 774704907278172292)) (node (lf 32438747504683) (lf 1117009265149542484) (lf 8191291228506517274698) (lf 32438747504683)) (node (lf 5436465227) (lf 8486511179185817124916) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 936833393143447578) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1220629) (lf 1116978478555529244) (lf 6125039693076896153626) (lf 1220629)) (node (lf 7583703085) (lf 810733699934355484) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 8855419040162426601526) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 6051225685288554807304) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 1080962875944468532) (lf 8191246169420499304480) (lf 120407194837147)) (node (lf 94905178115550791936065562) (lf 8043591158634331406380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 8634031095177303195712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 7969786150348663422988) (lf 4630618117)) (node (lf 11476983971) (lf 116557292929096) (lf 8781623050071129653290) (lf 11476983971)) (node (lf 40136939708425) (lf 8633913994989921583156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235326117) (lf 9150566961834990714964) (lf 15235326117) (lf 15235326117))) (node (node (lf 1433739) (lf 3359091) (lf 7674539171474529533974) (lf 1433739)) (node (lf 8633913991695816810634) (lf 1035947767908483083) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 8264979114614571089974) (lf 16040714443) (lf 16040714443)) (node (lf 1062978719843958954) (lf 909820591069544490) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12147925125) (lf 954857684640038923) (lf 6494019610548032061466) (lf 12147925125)) (node (lf 1080969475564863632) (lf 8486322014807327686684) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511405016791359471638) (lf 8633941019886220738618) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007715) (lf 8560009900915381501960) (lf 1007715) (lf 1007715))) (node (node (lf 10478020867438799962132) (lf 954863185889493046) (lf 8781397866791225835556) (lf 10478020867438799962132)) (node (lf 12953542839) (lf 7084387488397454164012) (lf 12953542839) (lf 12953542839)) (node (lf 53332690034775) (lf 8855446067257749012544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3375445) (lf 8781587004781436207116) (lf 581639)) (node (lf 3691372583) (lf 136348502523976) (lf 8191327243009885143088) (lf 3691372583)) (node (lf 57730333745161) (lf 981883680853655604) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 9150639020528540401750) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957257) (lf 3391869) (lf 8560036930209727168534) (lf 5435957257)) (node (lf 130304007577771) (lf 1080987064931844192) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 954863182198407222) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856929895) (lf 5534653800828964536328) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12282224791) (lf 819754091852234763) (lf 7969930273233320935450) (lf 12282224791)) (node (lf 3557187605) (lf 8486367050803601473564) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603593) (lf 8855392020763685584954) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489035404) (lf 1116992772475125814) (lf 8560262117887677497380) (lf 990879889489035404)) (node (lf 4362575905) (lf 94563100852268) (lf 4362575905) (lf 4362575905)) (node (lf 15101321375) (lf 1008922871206674504) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 7231799293808627335180) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 7453205258689818394636) (lf 155659)) (node (lf 10625612834976808796176) (lf 1116994971498381370) (lf 7674737338654227218470) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 9150566939844758159404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1080992560946430024) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 7674566191972782178324) (lf 80999653353768227677749252)) (node (lf 860199) (lf 981901276059746388) (lf 8191264204709729747014) (lf 860199)) (node (lf 8634058124478159274122) (lf 9150539922645040398388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032807) (lf 747672313188892680) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570256915) (lf 85770967253020) (lf 8781532967083465801750) (lf 5570256915)) (node (lf 11879702699) (lf 6641602571436743295004) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8634031089679745056822) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 6051207670890045292552) (lf 16040911023) (lf 16040911023))) (node (node (lf 118757994430600) (lf 981883680853491723) (lf 7453277327278972731424) (lf 118757994430600)) (node (lf 8120705079) (lf 8855473069064303984668) (lf 8120705079) (lf 8120705079)) (node (lf 52232909905947) (lf 1080969471201968192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 8781442887394336833544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3408193) (lf 8560036924712169029644) (lf 1204363)) (node (lf 15100813457) (lf 1008911878976176192) (lf 7305703380186586021930) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 8486322028001467220020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 1117019159478976588) (lf 1892579) (lf 1892579))) (node (node (lf 647185) (lf 3457387) (lf 7453367392674450538516) (lf 647185)) (node (lf 58827831861283) (lf 1008923973335646294) (lf 8781623070961850581072) (lf 58827831861283)) (node (lf 5302214727) (lf 8634112153373526245428) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261412394) (lf 936836691678330912) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801187861) (lf 810742500255236140) (lf 7453205266386399789082) (lf 46732801187861)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217476) (lf 8855446061760190873654) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132506789224625) (lf 7305604282303086018568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868947) (lf 837769595309211702) (lf 8191291205416773091360) (lf 120409073868947)) (node (lf 12550758555) (lf 8855247897879028072492) (lf 12550758555) (lf 12550758555)) (node (lf 999920078253867162) (lf 8265105220901695832128) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 8781559980984648679432) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 7674728317161321299980) (lf 11074084997)) (node (lf 15235113123) (lf 119855827861576) (lf 7453376415266868084784) (lf 15235113123)) (node (lf 57730333745223) (lf 864790089602433076) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906414757) (lf 9150621005030519259220) (lf 15906414757) (lf 15906414757))) (node (node (lf 1695879) (lf 3506547) (lf 7231844335302459260950) (lf 1695879)) (node (lf 26941055131685) (lf 1080983764853276679) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 9150422830154240180278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742797) (lf 909823889604427824) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136348821) (lf 981879286095626284) (lf 7969759136447480545306) (lf 117110136348821)) (node (lf 3959873587) (lf 7084387479601361141788) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 963872580610621498) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 6493992579054663139336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 981884783653765174) (lf 7305703376888051138596) (lf 88521223397525)) (node (lf 12953510047) (lf 8855274919476792344620) (lf 12953510047) (lf 12953510047)) (node (lf 52232909938767) (lf 9150620994035402981440) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3490133) (lf 7453160227091591118868) (lf 1630343)) (node (lf 100617059360931) (lf 119852807847947) (lf 7453376426261984362564) (lf 100617059360931)) (node (lf 1663051) (lf 1080962874132201524) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 8855446081551400173658) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940489) (lf 3506557) (lf 7453250300183650320406) (lf 9731940489)) (node (lf 97318390243469) (lf 1117015862219309152) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773392) (lf 1035927976699035702) (lf 131955422773392) (lf 131955422773392)) (node (lf 13503521126143666798638) (lf 6124949611188743929864) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7896026205551422750854) (lf 864790093561856052) (lf 7453223284083444187168) (lf 7896026205551422750854)) (node (lf 12148162724) (lf 85767007830044) (lf 12148162724) (lf 12148162724)) (node (lf 66526426882121) (lf 8634058113476532584506) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040040) (lf 8191102041038283653128) (lf 2040040) (lf 2040040))) (node (node (lf 6375612447) (lf 102263910105146) (lf 7674611237864660615206) (lf 6375612447)) (node (lf 12953460897) (lf 1008900880974020652) (lf 12953460897) (lf 12953460897)) (node (lf 14967070927) (lf 981902372551442504) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 8191029985643268849676) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 8781370831999322030092) (lf 548883)) (node (lf 10805829789) (lf 105562444988480) (lf 7674755353052736733222) (lf 10805829789)) (node (lf 46734143692805) (lf 9150620983040286703660) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709890896033) (lf 1080980466318344268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 86321394720901) (lf 3473761) (lf 7305658332095684329492) (lf 86321394720901)) (node (lf 303113) (lf 1008922874092453972) (lf 8191291226307494019142) (lf 303113)) (node (lf 42336231399437) (lf 8634040095779488186420) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161865) (lf 936825696159399948) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 963856091493089308) (lf 7674755344256643710998) (lf 12013707411)) (node (lf 11745452199) (lf 774704902646890524) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 8265105215404137693238) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 62129856716849) (lf 7231799291609604079624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 1035926879402246196) (lf 7305793446681575456800) (lf 50031738724379)) (node (lf 991285) (lf 9150666010240467468316) (lf 991285) (lf 991285)) (node (lf 12765696389844702937114) (lf 1035933474257207360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 7969876220142187741192) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7453250294686092181516) (lf 1597587)) (node (lf 1335331) (lf 1080969472745799744) (lf 7674728333653995716650) (lf 1335331)) (node (lf 963883583311200390) (lf 7084387492795500675124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772475619) (lf 8043744303011894837332) (lf 15772475619) (lf 15772475619))) (node (node (lf 647215) (lf 3309935) (lf 7969885233938512265236) (lf 647215)) (node (lf 129204361732267) (lf 1035945568885194763) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 9150639001836842729524) (lf 7449731143) (lf 7449731143)) (node (lf 130307900137643) (lf 891803993536774182) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12147925139) (lf 864785695515344940) (lf 7453223280784909303834) (lf 12147925139)) (node (lf 132504104607917) (lf 9150395794262824747036) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573102740) (lf 9150620988537844842550) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1085497268139327664) (lf 8559982879317617229832) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8043618171440365453450) (lf 864791193341919286) (lf 6494001601647080685604) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 819749695013699628) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 9150548936441364922432) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 8781587002582412951560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 7674737324360576057356) (lf 13221601413)) (node (lf 99517413499043) (lf 123151745351691) (lf 8781541988576371720240) (lf 99517413499043)) (node (lf 57729796874309) (lf 8265006135112823734324) (lf 57729796874309) (lf 57729796874309)) (node (lf 129757540286628) (lf 8265123247394833252438) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7969714098252183502870) (lf 7600842271574581133446)) (node (lf 59926403964941) (lf 1117012563415990362) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 7896071254737473241142) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 936857582399258694) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 1053936877918584843) (lf 7674728324857902694426) (lf 47830836371475)) (node (lf 12148170899) (lf 8633913981795782049820) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1053944574500208698) (lf 122609976533143) (lf 122609976533143)) (node (lf 15168323762) (lf 7674584199774221926408) (lf 15168323762) (lf 15168323762))) (node (node (lf 88521223348365) (lf 1035927978913873974) (lf 7453376408669798318116) (lf 88521223348365)) (node (lf 12550856863) (lf 7822284272944942678060) (lf 12550856863) (lf 12550856863)) (node (lf 12913153249393488019486) (lf 117653516157000) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79174032212100) (lf 3424599) (lf 6272586620770541846548) (lf 79174032212100)) (node (lf 1035923583015338118) (lf 126450682920971) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 981883680853688372) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 8855491117547673960538) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 126452897726475) (lf 7231916392896497319958) (lf 10805715081)) (node (lf 792728653582860428) (lf 1080990363735162982) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 954863182198439990) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 7674476113383164837896) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805764233) (lf 98965106786356) (lf 7305658338692754096160) (lf 10805764233)) (node (lf 1499191) (lf 1053928081825792028) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 8855473085556978401338) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007723) (lf 7231889363602151653384) (lf 1007723) (lf 1007723))) (node (node (lf 10805829787) (lf 963872580610506763) (lf 7231916401692590342182) (lf 10805829787)) (node (lf 5033730115) (lf 1116987273641525292) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1080981565829988424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 6272586616372495335436) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7969732107153134878732) (lf 1138821)) (node (lf 123708011454623) (lf 954868683179196480) (lf 8781559997477323096102) (lf 123708011454623)) (node (lf 14295801989) (lf 6863008549512073887796) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976714698912) (lf 1117010363385823308) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6494019607249497178132) (lf 6346382602072256233604)) (node (lf 860209) (lf 1080980467862077524) (lf 8560262136579375169606) (lf 860209)) (node (lf 12249124497688531386380) (lf 8486484157588052852788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803303) (lf 936831193717538838) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 1035913683047514123) (lf 8560226081394077073430) (lf 14161207443)) (node (lf 16040452263) (lf 6715425576528734748700) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 9150548930943806783542) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13577312605488242360368) (lf 8191029983444245594120) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 85232590831888008332066826) (lf 1053941275965161483) (lf 8781532972581023940640) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 810742495758942252) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350219) (lf 7896161332227578953792) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 7231916387398939181068) (lf 2483101701)) (node (lf 11208532131) (lf 1116998270033264704) (lf 7674755355251759988778) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 7896044232040197341236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 9150548947436481200212) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 3441009) (lf 8191291198819703324692) (lf 1302673)) (node (lf 129205167055019) (lf 1117010363385823243) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 837769591349788726) (lf 14966989007) (lf 14966989007)) (node (lf 129207851638955) (lf 936839990213214246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283283) (lf 94562832187403) (lf 7674593216869081333786) (lf 117110136283283)) (node (lf 1080969475564880044) (lf 819740899189112860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 864793387868880954) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007735) (lf 7231844327605877866504) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236557) (lf 100060658843659) (lf 7674593222366639472676) (lf 18143888236557)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8855419045659984740416) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 8781650052977196253192) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7969903243938975268876) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 128649974579211) (lf 8781560002974881234992) (lf 12148121765)) (node (lf 57729259970569) (lf 9150449850652492824628) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 9150593984532266614870) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 3506553) (lf 6272640665065582018582) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 1035951066443415563) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 8633941017687197483062) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974509) (lf 999913474740699216) (lf 1974509) (lf 1974509))) (node (node (lf 10256777044239291965446) (lf 1116987274648551468) (lf 7969885237237047148570) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 864776895462899740) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962077846) (lf 981886979388571706) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 1053942377691824182) (lf 8560199067492894195748) (lf 720662262378037388)) (node (lf 1499311) (lf 8486367059599694495788) (lf 1499311) (lf 1499311)) (node (lf 123710025162959) (lf 131948912148552) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 352267) (lf 3391835) (lf 7674539170375017906196) (lf 352267)) (node (lf 3288653861) (lf 131948912148491) (lf 7969930296323065118788) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 1080962874132234292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071984270166999206) (lf 9150621011627589025888) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14027071633) (lf 810733698323546123) (lf 7969786155846221561878) (lf 14027071633)) (node (lf 1062946280693858444) (lf 1080992562489983082) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1035927976699068470) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 5903624711100845686792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563942549) (lf 98961147199499) (lf 8560036935707285307424) (lf 14563942549)) (node (lf 12282388631) (lf 1116978477548535836) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930391) (lf 9150666026733141884986) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007677) (lf 8560054936911655288840) (lf 1007677) (lf 1007677))) (node (node (lf 10671579287) (lf 1035930175722176523) (lf 7969786164642314584102) (lf 10671579287)) (node (lf 13624713411) (lf 1080958476085723180) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1080983764853276744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7674539165976971395084) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 6493974566855176880140) (lf 286725)) (node (lf 1826975) (lf 1080966174479351866) (lf 7453367402570055188518) (lf 1826975)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 1053968763756265544) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1663115) (lf 3162463) (lf 7231844334202947633172) (lf 1663115)) (node (lf 3288653833) (lf 963886877550231636) (lf 8560262135479863541828) (lf 3288653833)) (node (lf 1053955576127045770) (lf 8486457135990288580660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454243913) (lf 9150666050922397696102) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 837755301926486044) (lf 7453367393773962166294) (lf 1812111379)) (node (lf 3154468903) (lf 1117024658043895920) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8043735279319965663286) (lf 14430134467) (lf 14430134467)) (node (lf 16040943823) (lf 8559955857719852957704) (lf 16040943823) (lf 16040943823))) (node (node (lf 118757994446996) (lf 963869285364187188) (lf 8781415878990712094752) (lf 118757994446996)) (node (lf 450613) (lf 9150566931048665137180) (lf 450613) (lf 450613)) (node (lf 16711950553) (lf 1008911876090298432) (lf 16711950553) (lf 16711950553)) (node (lf 1933532) (lf 7674638242969750470664) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1204359) (lf 3522875) (lf 7453232280287582666764) (lf 1204359)) (node (lf 123705863938193) (lf 981890281211904064) (lf 8560289140584953397286) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 7896026217641687826484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 1117015860944044108) (lf 6913024067) (lf 6913024067))) (node (node (lf 139275) (lf 3359083) (lf 7674638249566820237332) (lf 139275)) (node (lf 32438613270563) (lf 981902375571374166) (lf 8781587038866296668234) (lf 32438613270563)) (node (lf 5436465223) (lf 8634085131775761973300) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 999883787524096026) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190509587) (lf 1116978477548142603) (lf 6272613645666841002010) (lf 46731190509587)) (node (lf 62126769446957) (lf 7822230220953321111580) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 9150566945342316298294) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507191877809) (lf 6125012661583527231496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102814874558611) (lf 1116991672695062580) (lf 8781541979780278698016) (lf 102814874558611)) (node (lf 11585104749883086422042) (lf 8264952087519248678956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 8855392024062220468288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7674755336560062316552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8560081960708442816524) (lf 4630683653)) (node (lf 12013854883) (lf 116557561364552) (lf 7305793455477668479024) (lf 12013854883)) (node (lf 48933703852103) (lf 8855274923874838855732) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709701) (lf 8634085149367948017748) (lf 15906709701) (lf 15906709701))) (node (node (lf 1695883) (lf 3391859) (lf 8191048005539336503318) (lf 1695883)) (node (lf 8633913990596238000266) (lf 1035947770391609434) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 8486340043499488362550) (lf 14966972615) (lf 14966972615)) (node (lf 1071985919098699946) (lf 936842188833816618) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14295408773) (lf 954857688331354156) (lf 7305676349792728727578) (lf 14295408773)) (node (lf 1466419) (lf 8633895967397272535068) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 8855301948771138011194) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007699) (lf 8781370829800298774536) (lf 1007699) (lf 1007699))) (node (node (lf 10478020867438799962124) (lf 963870384875814966) (lf 7305676355290286866468) (lf 10478020867438799962124)) (node (lf 12953542831) (lf 837764093523214380) (lf 12953542831) (lf 12953542831)) (node (lf 53332690034767) (lf 9150593972437638709312) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490067) (lf 6051198665889813790732) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1122439) (lf 3391829) (lf 8781623033578455236620) (lf 1122439)) (node (lf 6912598055) (lf 136348770959432) (lf 8560262124484747264048) (lf 6912598055)) (node (lf 99135754527527676485877828) (lf 1008905279020531764) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118569510) (lf 9150666042126304673878) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288604689) (lf 3416479) (lf 8781397859094644441110) (lf 3288604689)) (node (lf 95119232770189) (lf 1080987065200279648) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 963870381587365942) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929839) (lf 5682227753418909384712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429708439) (lf 819754097556504628) (lf 8191327230915257237530) (lf 14429708439)) (node (lf 3557072917) (lf 8633941003393546321948) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 9150539925943575281722) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 864793392365174842) (lf 8560289139485441769508) (lf 1302559)) (node (lf 35738221944865) (lf 954857684640268332) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610245099727) (lf 1053958868151468104) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473693) (lf 7305586270103599759372) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 7674566187574735667212) (lf 286731)) (node (lf 10625756950164884652048) (lf 105557948628999) (lf 8191246172719034187814) (lf 10625756950164884652048)) (node (lf 1613893) (lf 8634085127377715462188) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1117021358502264904) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 7969714097152671875092) (lf 81000833945388945089052676)) (node (lf 401445) (lf 981901273039798283) (lf 8560199086184591867974) (lf 401445)) (node (lf 44535388921925) (lf 8043744285419708792884) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274569) (lf 693631316683603980) (lf 7047274569) (lf 7047274569))) (node (node (lf 82814444134824463330082835) (lf 85771235688476) (lf 7674737329858134196246) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 6715389547731715719196) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 8855392018564662329398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 6124994647185017716744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 981883684142137396) (lf 7674638256163890004000) (lf 1269787)) (node (lf 991287) (lf 9150620974244193681436) (lf 991287) (lf 991287)) (node (lf 52232909840411) (lf 1116998268757803072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3522881) (lf 6494019602851450667020) (lf 1335435)) (node (lf 15101075617) (lf 1035933474257109003) (lf 7453277332776530870314) (lf 15101075617)) (node (lf 118211393151171) (lf 8633895980591412068404) (lf 118211393151171) (lf 118211393151171)) (node (lf 1925347) (lf 1080992560946430028) (lf 1925347) (lf 1925347))) (node (node (lf 385035) (lf 3506539) (lf 7674728321559367811092) (lf 385035)) (node (lf 90068884478223274941366282) (lf 1008923970718318603) (lf 8560289163674697580624) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8855473082258443518004) (lf 6375989323) (lf 6375989323)) (node (lf 109412288167125515646877738) (lf 972867687720615972) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 46732801122309) (lf 819749699509993516) (lf 7674566195271317061658) (lf 46732801122309)) (node (lf 132503030849709) (lf 8486313007608072929308) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217428) (lf 9150593966940080570422) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1085498367919587536) (lf 7453178234893030866952) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6862900449933387776138) (lf 837769595577647158) (lf 8781587015776552484896) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 9150395803058917769260) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253801626) (lf 8486466149786613104704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7969930263337716285448) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 7969876222341210996748) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 119852807815179) (lf 7674737344151785357360) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 7822284277342989189172) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757943185604) (lf 8855491114249139077204) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1433759) (lf 3539315) (lf 7305631311597431685142) (lf 1433759)) (node (lf 26941055131661) (lf 1080983766396960858) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 864791188845625398) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 936845487368699952) (lf 7315742765) (lf 7315742765))) (node (node (lf 117110136283269) (lf 1008900880973791243) (lf 7305703371390492999706) (lf 117110136283269)) (node (lf 12282405043) (lf 837755297430192156) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 981886979388538938) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1008906378532012039) (lf 7453277329477995986980) (lf 86322065875085)) (node (lf 1581239) (lf 9150422824656682041388) (lf 1581239) (lf 1581239)) (node (lf 52232909938719) (lf 8855491103254022799424) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7674521155976508391444) (lf 1122313)) (node (lf 127005875298467) (lf 119856096297036) (lf 7674737355146901635140) (lf 127005875298467)) (node (lf 58829174317131) (lf 1116991671688036404) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407277777063) (lf 9150593986731289870426) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 3539325) (lf 7674611229068567592982) (lf 10805715085)) (node (lf 130304007577765) (lf 1053968763756265483) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 1053942375476953142) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13503521126143398363182) (lf 7231754255613330292744) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805764245) (lf 864790088797028363) (lf 8560027928508030550048) (lf 10805764245)) (node (lf 12148162708) (lf 954848888547246108) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332425) (lf 8855419042361449857082) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040024) (lf 8560036922513145774088) (lf 2040024) (lf 2040024))) (node (node (lf 2080595991) (lf 102259682131979) (lf 7969759143044550311974) (lf 2080595991)) (node (lf 12953452704) (lf 1035922479140896812) (lf 12953452704) (lf 12953452704)) (node (lf 14967038159) (lf 1008923970718318664) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 8781325796003048243212) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 6125057699778824273932) (lf 548899)) (node (lf 123705863954589) (lf 105562176585792) (lf 7969903258232626429990) (lf 123705863954589)) (node (lf 46734412128261) (lf 8855491092258906521644) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709622460577) (lf 1117009263874179148) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743109) (lf 3490145) (lf 7453232284685629177876) (lf 95117487743109)) (node (lf 860197) (lf 1035944469373550603) (lf 8560226107782356140102) (lf 860197)) (node (lf 59928551710733) (lf 8855401024664405458996) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121032777) (lf 972854493178429452) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161191059) (lf 981870490002604060) (lf 8191264178321450680342) (lf 14161191059)) (node (lf 1433771) (lf 8486276978811053899804) (lf 1433771) (lf 1433771)) (node (lf 12544308436063486623764) (lf 8486466144289054965814) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510992464) (lf 7305586267904576503816) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738740763) (lf 1035926877187244043) (lf 7674728328156437577760) (lf 50031738740763)) (node (lf 991297) (lf 6715425585324827770924) (lf 991297) (lf 991297)) (node (lf 12765696388194831515674) (lf 1053947873035124800) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 8191237149027105013768) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3162439) (lf 7674611223571009454092) (lf 1597603)) (node (lf 2617548835) (lf 1080969473014235200) (lf 7674737340853250474026) (lf 2617548835)) (node (lf 1035941177349128326) (lf 837768491569725492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007363) (lf 8265105231896812109908) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 3342703) (lf 8781541973183208931348) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1053959967663112203) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 9150666023434607001652) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 909818392046288934) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408787) (lf 864785690750451723) (lf 8560027925209495666714) (lf 14295408787)) (node (lf 132503030833297) (lf 6863008536317934354460) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 8855491097756464660534) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 8781343808202534502408) (lf 974965) (lf 974965))) (node (node (lf 8043618172539877081226) (lf 100064618414134) (lf 7231871364596804927524) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 819749695282135084) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 8265123235300205346880) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 8191327221019652587528) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 7969885229540465754124) (lf 11074183301)) (node (lf 11611185315) (lf 123154631229512) (lf 7674755358550294872112) (lf 11611185315)) (node (lf 44535120437257) (lf 8486367063997741006900) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757942939812) (lf 8855419057754612645974) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1187857) (lf 3424633) (lf 6125057705276382412822) (lf 1187857)) (node (lf 26941055082509) (lf 1117012562409111563) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 8043645207327418089526) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177963) (lf 936859781019861066) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256632915856606773254) (lf 1053936880133685292) (lf 7969876230037792391194) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 8855274910680699322396) (lf 12550856883) (lf 12550856883)) (node (lf 999917878962176198) (lf 1080966172667084858) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 991349) (lf 7969732104954111623176) (lf 991349) (lf 991349))) (node (node (lf 121506840682645) (lf 1035927976698888203) (lf 7969885242734605287460) (lf 121506840682645)) (node (lf 1532087) (lf 7896071249239915102252) (lf 1532087) (lf 1532087)) (node (lf 123710025195735) (lf 119852807848008) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138699) (lf 3473751) (lf 7231817312605183361044) (lf 1138699)) (node (lf 1035927981061849222) (lf 128649974611979) (lf 8781541999571487998020) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1008905279020564532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 9150639022727563657306) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 136348770959367) (lf 7305703369191469744150) (lf 11879456905)) (node (lf 1062946280693907620) (lf 1117019160485757030) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 963870381587398710) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090831) (lf 8559919828922833928200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14563942551) (lf 98960878764043) (lf 7453232291282698944544) (lf 14563942551)) (node (lf 3691307031) (lf 1116978477548503068) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 9150620990736868098106) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 7305676339897124077576) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 981886979388424203) (lf 7305703377987562766374) (lf 10805829783)) (node (lf 6644342851) (lf 1008900880974053420) (lf 6644342851) (lf 6644342851)) (node (lf 53332690018337) (lf 1117010363385823304) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 7231817308207136849932) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8560027917512914272268) (lf 1204357)) (node (lf 10805813393) (lf 954868679756480523) (lf 7969930279830390702118) (lf 10805813393)) (node (lf 116561454579844) (lf 7084369478396991160372) (lf 116561454579844) (lf 116561454579844)) (node (lf 1013431976446263456) (lf 1008926169741606988) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 702640716170477700) (lf 3359079) (lf 7305676346494193844244) (lf 702640716170477700)) (node (lf 7046832137) (lf 1080980468130512980) (lf 8781623065464292442182) (lf 7046832137)) (node (lf 12249124496039062568972) (lf 8634058110177997701172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712081641) (lf 765696606900404250) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013756563) (lf 1053928081825431563) (lf 8781587010278994346006) (lf 12013756563)) (node (lf 1958063) (lf 6862999529118679597084) (lf 1958063) (lf 1958063)) (node (lf 119311307530437) (lf 8265123229802647207990) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312604388730732592) (lf 8559964864919107715080) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85232590957989897477251082) (lf 1053941278180196404) (lf 7453376406470775062560) (lf 85232590957989897477251082)) (node (lf 11585104750433446281258) (lf 810742496027377708) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 8043735284817523802176) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 7969885227341442498568) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 7305703363693911605260) (lf 4630585349)) (node (lf 11476967587) (lf 5100863495) (lf 7969903260431649685546) (lf 11476967587)) (node (lf 44535120453701) (lf 8043618184630142189620) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638225093) (lf 8265123246295321624660) (lf 15638225093) (lf 15638225093))) (node (node (lf 1433745) (lf 3457393) (lf 8781587009179482718228) (lf 1433745)) (node (lf 129205167022243) (lf 1117010364661170262) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 7822257256844736544822) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690250) (lf 1044926380867649574) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10537312389) (lf 94567328710700) (lf 7969741122048971030554) (lf 10537312389)) (node (lf 1080961229026328720) (lf 7822239228152575868956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 7822284280641524072506) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 7305631303900850290696) (lf 974947) (lf 974947))) (node (node (lf 33537319477275) (lf 100064886882358) (lf 7969741127546529169444) (lf 33537319477275)) (node (lf 4094074925) (lf 8633895976193365557292) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 9150566950839874437184) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8781695088973470040072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3244369) (lf 8781559983183671934988) (lf 73735)) (node (lf 11611185285) (lf 128652189450312) (lf 7969930285327948841008) (lf 11611185285)) (node (lf 57730333810761) (lf 98961147363380) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 8855473100950141190230) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3187075) (lf 6494001593950499291158) (lf 5435957261)) (node (lf 90673421238059478307602444) (lf 1035951068926492768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 8855301946572114755638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177901) (lf 1044949471014486096) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 8781541976481743814682) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 7822284264148849655836) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 1008908577555447866) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 6272640657369000624136) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 1080963975187660854) (lf 8781559996377811468324) (lf 990879889489084564)) (node (lf 1499295) (lf 8633941012189639344172) (lf 1499295) (lf 1499295)) (node (lf 15101321431) (lf 136347495530568) (lf 15101321431) (lf 15101321431)) (node (lf 3277083) (lf 5682272791614206427148) (lf 3277083) (lf 3277083)))) (node (node (node (lf 614411) (lf 3440987) (lf 7969687075554907602964) (lf 614411)) (node (lf 319525) (lf 131950724382796) (lf 8191291225207982391364) (lf 319525)) (node (lf 129206509461699) (lf 1116991671688069172) (lf 129206509461699) (lf 129206509461699)) (node (lf 1044962122311188646) (lf 8855491120846208843872) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14027202705) (lf 810733704162213916) (lf 8191147084731138834454) (lf 14027202705)) (node (lf 1433647) (lf 1080992560946429963) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1053942375476985910) (lf 14698586323) (lf 14698586323)) (node (lf 16175194319) (lf 7231790284410349322248) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563844233) (lf 98965375254580) (lf 8781397864592202580000) (lf 14563844233)) (node (lf 100617327796375) (lf 8855392004271011168284) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 105558217130048) (lf 15101272279) (lf 15101272279)) (node (lf 958573) (lf 8781415865796572561416) (lf 958573) (lf 958573))) (node (node (lf 1302683) (lf 1035930178205564986) (lf 8191147093527231856678) (lf 1302683)) (node (lf 14161584323) (lf 1116987273641558060) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1117012562409111624) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 7969687071156861091852) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 7231844329804901122060) (lf 548869)) (node (lf 1318945) (lf 1116994971229945914) (lf 7674728331454972461094) (lf 1318945)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1080990361923141704) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155085) (lf 3277151) (lf 7305631310497920057364) (lf 1155085)) (node (lf 7046832167) (lf 963886874261880843) (lf 8781623064364780814404) (lf 7046832167)) (node (lf 1053962173398212746) (lf 8634031088580233429044) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584161895) (lf 9150666053121420951658) (lf 7584161895) (lf 7584161895))) (node (node (lf 1812127763) (lf 864776894657298443) (lf 7674728322658879438870) (lf 1812127763)) (node (lf 7449468971) (lf 1117024657037197323) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8265096208204882935862) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 5682272789415183171592) (lf 16040943791) (lf 16040943791))) (node (node (lf 118757323341960) (lf 963869282075574283) (lf 7231916398394055458848) (lf 118757323341960)) (node (lf 8120623157) (lf 8855446047466539712540) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 1035933474257174592) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1958111) (lf 7969786148149640167432) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3350935) (lf 7674593209172499939340) (lf 1335431)) (node (lf 123708011454621) (lf 1008911878707740736) (lf 8781695105466144456742) (lf 123708011454621)) (node (lf 98531217821732469624815622) (lf 8043600170231632674868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913024035) (lf 1053968763756265548) (lf 6913024035) (lf 6913024035))) (node (node (lf 253969) (lf 3391851) (lf 8781442893991406600212) (lf 253969)) (node (lf 58827831877675) (lf 981902372551442443) (lf 8191327260602071187536) (lf 58827831877675)) (node (lf 6376005711) (lf 8855446060660679245876) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609034) (lf 747685507328426016) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 46732801122323) (lf 1116978478823964700) (lf 7231844337501482516506) (lf 46732801122323)) (node (lf 7583834161) (lf 7896017197248293535772) (lf 7583834161) (lf 7583834161)) (node (lf 119311307415701) (lf 8486511180285328752694) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 6272586614173472079880) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407060603027) (lf 1116991671687872523) (lf 7674755349754201849888) (lf 120407060603027)) (node (lf 12550824107) (lf 8486313016404165951532) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 9150539929242110165056) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 8191264170624869285896) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 8781442889593360089100) (lf 9463472261)) (node (lf 15235080355) (lf 117656804573256) (lf 7674728336952530599984) (lf 15235080355)) (node (lf 57729796874311) (lf 9150422829054728552500) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709669) (lf 9150593983432754987092) (lf 15906709669) (lf 15906709669))) (node (node (lf 1302663) (lf 3424627) (lf 6125039690877872898070) (lf 1302663)) (node (lf 8633913991695749628042) (lf 1053962166686400523) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 8633913996089433210934) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 891809491094913072) (lf 1941613) (lf 1941613))) (node (node (lf 14295670933) (lf 963864887586111532) (lf 7453250302382673575962) (lf 14295670933)) (node (lf 3691421747) (lf 8855256896282189807644) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 9150449853951027707962) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 6125057697579801018376) (lf 811091) (lf 811091))) (node (node (lf 10478020865789331144716) (lf 963870385144250422) (lf 7453250307880231714852) (lf 10478020865789331144716)) (node (lf 12953542815) (lf 8486340038001930223660) (lf 12953542815) (lf 12953542815)) (node (lf 53332690001999) (lf 8634112159970596012096) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3424597) (lf 6493929535256949604372) (lf 1237127)) (node (lf 6912663591) (lf 116557561364556) (lf 8781623053369664536624) (lf 6912663591)) (node (lf 99135754527523827993837576) (lf 1035926877187407924) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608643271) (lf 8486511200076538052698) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436088337) (lf 3441021) (lf 6494019608349008805910) (lf 5436088337)) (node (lf 130303739125925) (lf 1117015861950873696) (lf 130303739125925) (lf 130303739125925)) (node (lf 131956429430990) (lf 981884780365283382) (lf 131956429430990) (lf 131956429430990)) (node (lf 13503521126143666995278) (lf 5903588682303826657288) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14429905047) (lf 837768490630152203) (lf 8781650062872800903194) (lf 14429905047)) (node (lf 93091568025196665124454420) (lf 8855301932278463594524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 8855401027962940342330) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 102263641669690) (lf 6494019617145101828134) (lf 2214846491)) (node (lf 4362477601) (lf 963864884029227052) (lf 4362477601) (lf 4362477601)) (node (lf 14967070935) (lf 1080980466318344264) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 7453160222693544607756) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 7969714092754625363980) (lf 548875)) (node (lf 10625756967207516225552) (lf 105562176553024) (lf 8560181054193896308774) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 8855446056262632734764) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 1117024657037197384) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 7453223277486374420500) (lf 81000834017446539126980612)) (node (lf 3288637449) (lf 981901276328181844) (lf 8781560015069509140550) (lf 3288637449)) (node (lf 44535388921869) (lf 8265105214304626065460) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 765688910319009804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 85771235721244) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 1450159) (lf 6862963500321660567580) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 9150539923744552026166) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 6272568599774962565128) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 1008905281637974068) (lf 7969786161343779700768) (lf 32437673631771)) (node (lf 532533) (lf 8855491083462813499420) (lf 532533) (lf 532533)) (node (lf 12765696389844703002698) (lf 963875879145537600) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7231889365801174908940) (lf 1597579)) (node (lf 123708011454609) (lf 1053947873035026443) (lf 7674638261661448142890) (lf 123708011454609)) (node (lf 127007486173379) (lf 8855256909476329340980) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 1117021358502264908) (lf 1859779) (lf 1859779))) (node (node (lf 385031) (lf 3244399) (lf 8781532965983954173972) (lf 385031)) (node (lf 90068884532267570048622602) (lf 1008923973604081750) (lf 8781650092559614853200) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 9150620987438333214772) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245323) (lf 792724801734443046) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10182836931262867980292) (lf 837764092583575563) (lf 7969714100451206758426) (lf 10182836931262867980292)) (node (lf 132504104607919) (lf 8633886960198017777692) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 8634112154473037873206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587504) (lf 7674539163777948139528) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8043492070650799079562) (lf 864791193073483830) (lf 8560262115688654241824) (lf 8043492070650799079562)) (node (lf 4362575931) (lf 6863008545114027376684) (lf 4362575931) (lf 4362575931)) (node (lf 990912328639266970) (lf 8634040102376557953088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 8191291192222633558024) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8781532961585907662860) (lf 10000375941)) (node (lf 1351717) (lf 119856096297032) (lf 7969885249331675054128) (lf 1351717)) (node (lf 57729259986953) (lf 7896071253637961613364) (lf 57729259986953) (lf 57729259986953)) (node (lf 129757943185572) (lf 9150639019429028773972) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1695903) (lf 3252619) (lf 7453205264187376533526) (lf 1695903)) (node (lf 24741897609229) (lf 1080983764853276683) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 864791189114060854) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194637) (lf 936845487771353136) (lf 7584194637) (lf 7584194637))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 7453277323980437848090) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 7822257242551085383708) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1008908577555415098) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 1008906381149601846) (lf 7969786163542802956324) (lf 121506572230805)) (node (lf 1581231) (lf 864785691287486508) (lf 1581231) (lf 1581231)) (node (lf 105784551419033653416149022) (lf 9150639008433912496192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4899086345) (lf 3359063) (lf 6051225691885624573972) (lf 4899086345)) (node (lf 127005875364007) (lf 123151745384459) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 50032947060803) (lf 954862082686812212) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608413863) (lf 8855473103149164445786) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3383707) (lf 8191120063133374562326) (lf 11879456909)) (node (lf 130304007577741) (lf 1080990363466727526) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 1080963973643829302) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13503516619794991923246) (lf 7305541231908302716936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659209) (lf 864790093830291508) (lf 6272640670563140157472) (lf 10134659209)) (node (lf 99517749035156) (lf 963856087936204828) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769429) (lf 9150566947541339553850) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712007896) (lf 8781397851398063046664) (lf 16712007896) (lf 16712007896))) (node (node (lf 6375596059) (lf 102263910137914) (lf 8191120071929467584550) (lf 6375596059)) (node (lf 1597507) (lf 1053936877918814252) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 1035945568885194824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 6051225687487578062860) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 105558217064459) (lf 8191264187117543702566) (lf 12953329823)) (node (lf 11953832472922519257092) (lf 9150638997438796218412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 981902372551442508) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293082253) (lf 3514795) (lf 7674593213570546450452) (lf 95118293082253)) (node (lf 7046733833) (lf 1053958868151468043) (lf 8781587036667273412678) (lf 7046733833)) (node (lf 44535388872717) (lf 9150548929844295155764) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 972854493581082636) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 1008892084880637963) (lf 7969930271034297679894) (lf 10403111059)) (node (lf 16040452267) (lf 8633850931400998748188) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 8634040096878999814198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992432) (lf 7453160220494521352200) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707987) (lf 1035926879670681652) (lf 7969876233336327274528) (lf 50031738707987)) (node (lf 1405189058732671028) (lf 6862999537914772619308) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 104576584825607806998102042) (lf 1080969471202000960) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 8560172030501967134728) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7969759128750899150860) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1116998269764829248) (lf 7969885246033140170794) (lf 2885984291)) (node (lf 1035945575395639430) (lf 837768491838160948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007331) (lf 8634040113371674230868) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 3375473) (lf 7674755343157132083220) (lf 1187979)) (node (lf 129204227498147) (lf 1080981567373705302) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7084387493895012302902) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962027) (lf 909818392448942118) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626131) (lf 864785695783780396) (lf 7231871359099246788634) (lf 99516339626131)) (node (lf 132504104607889) (lf 7084369465202851627036) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 9150639002936354357302) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 6051252706886319079432) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 100064886849590) (lf 7305658340891777351716) (lf 1286173)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 14832853149) (lf 8486484164185122619456) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8560262102494514708488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 8781541968785162420236) (lf 13221666949)) (node (lf 12148056227) (lf 126452897726536) (lf 7969903263730184568880) (lf 12148056227)) (node (lf 57730333745221) (lf 8633941016587685855284) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3449251) (lf 7453223278585886048278) (lf 1140957193)) (node (lf 90673421238059478307651620) (lf 1117012563684425818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941739) (lf 972891876573773904) (lf 1941739) (lf 1941739))) (node (node (lf 10256777031044682629126) (lf 1080958476085461003) (lf 7453376403172240179226) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962176150) (lf 1116994970222919738) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 958549) (lf 8191093033839028895752) (lf 958549) (lf 958549))) (node (node (lf 121506840682637) (lf 1035927979182309430) (lf 7674755351953225105444) (lf 121506840682637)) (node (lf 1532079) (lf 8043645201829859950636) (lf 1532079) (lf 1532079)) (node (lf 15101321435) (lf 126450682921032) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3490135) (lf 7305604288900155785236) (lf 106507)) (node (lf 1035927981531652230) (lf 128652189450316) (lf 7674755369545411149892) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1035926877187440692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 9150666044325327929434) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 774704900767711243) (lf 7453277321781414592534) (lf 14026940553)) (node (lf 1062946280693907596) (lf 1117019159478976523) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 981884780365316150) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 8781280757807751200776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563860617) (lf 98965375221812) (lf 7674593220167616217120) (lf 14563860617)) (node (lf 11437512780695877238806) (lf 1053928081825824796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 8855491099955487916090) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007675) (lf 7453250292487068925960) (lf 1007675) (lf 1007675))) (node (node (lf 1319071) (lf 981886982677020730) (lf 7453277330577507614758) (lf 1319071)) (node (lf 5033746499) (lf 1035922479140929580) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1008926169741606984) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 6494001588452941152268) (lf 1335429)) (node (lf 12953329821) (lf 954868683447631936) (lf 8560226090190170095654) (lf 12953329821)) (node (lf 1630279) (lf 819754093060210740) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 1053962166686400588) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 774698310208405636) (lf 3408231) (lf 8781415872393642328084) (lf 774698310208405636)) (node (lf 860169) (lf 1117009264881107028) (lf 8781650087062056714310) (lf 860169)) (node (lf 12249124497688531337228) (lf 8855419039062914973748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136355549880550) (lf 765696607303057434) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161240211) (lf 1053928084040663068) (lf 8781623039076013375510) (lf 14161240211)) (node (lf 1450033) (lf 7084360458003596869660) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 8486484158687564480566) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 8781325793804024987656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897410068490) (lf 1080962875676033076) (lf 7674737335355692335136) (lf 85232590957989897410068490)) (node (lf 11585104750433446281242) (lf 7822230229749414133804) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733439179) (lf 8265096213702441074752) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 8191246156226359771144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 7453277316283856453644) (lf 1409392645)) (node (lf 12013838499) (lf 9060319304) (lf 7969930282029413957674) (lf 12013838499)) (node (lf 48933166964805) (lf 8264979113515059462196) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638225061) (lf 8486484175180238897236) (lf 15638225061) (lf 15638225061))) (node (node (lf 1695889) (lf 3482023) (lf 8191327227616722354196) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1008926169741606923) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 7896044233139708969014) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690218) (lf 1044926381270302758) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12147990677) (lf 94563100622859) (lf 8191102050933888303130) (lf 12147990677)) (node (lf 8855301943827497320592) (lf 7896026204447548293148) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 8043645209526441345082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 7453205256490795139080) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 954863185621057590) (lf 8191102056431446442020) (lf 15944730714125)) (node (lf 4094074909) (lf 8855256905078282829868) (lf 4094074909) (lf 4094074909)) (node (lf 1008927827197329564) (lf 8486511185782886891584) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3293521) (lf 7969930265536739541004) (lf 188423)) (node (lf 12148056197) (lf 131950455947336) (lf 8560226095687728234544) (lf 12148056197)) (node (lf 48933703852041) (lf 954862082686779444) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 9150621006130030886998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731785) (lf 3219847) (lf 7453232285785140805654) (lf 2214731785)) (node (lf 97318390292645) (lf 1053965465221333003) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 9150449851752004452406) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941677) (lf 1071971068376105040) (lf 1941677) (lf 1941677))) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 7674755346455666966554) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 7896071240443822080028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1080966172667117626) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 6494001586253917896712) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 1080963975456096310) (lf 7969930278730879074340) (lf 990879889489084556)) (node (lf 864793395251757214) (lf 8855301941074556616748) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 123710025162911) (lf 963886874261880904) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326235) (lf 5903633720499123699724) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155211) (lf 3473755) (lf 6051252713483388846100) (lf 1155211)) (node (lf 2617548809) (lf 136348502523980) (lf 8560226106682844512324) (lf 2617548809)) (node (lf 129207314800843) (lf 7896161325630509187124) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071983720075411622) (lf 9150639026026098540640) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7674638256168252833928) (lf 819740903148535836) (lf 8560081966206000955414) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 1080992562758418538) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1080963973643862070) (lf 14295916739) (lf 14295916739)) (node (lf 16175194287) (lf 7305577260705321746440) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942537) (lf 954862086109429812) (lf 6494019613846566944800) (lf 14563942537)) (node (lf 12282290327) (lf 9150539909450900865052) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 954868679756546112) (lf 16711885015) (lf 16711885015)) (node (lf 892989) (lf 7231916385199915925512) (lf 892989) (lf 892989))) (node (node (lf 14966579355) (lf 1053944574500093963) (lf 8560081975002093977638) (lf 14966579355)) (node (lf 15235326147) (lf 8265096202707324796972) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 1035951066443415624) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 6051252709085342334988) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p39291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d6034827484e701a4139427780d209da163c083058d0afe04182be8583020c16042c381060b0a969c08325a50b1604182c4886b01ac21a416b80ce05aa04ec07f0139026e03f809a814301fc05052c781024b1a0d7c081035d06b604081ac836702040d9443780d610da21cc06b087110ce0358432a60b100498252bf80d24afaa00cf01037e3bc29ffc639006d202645f8808a7fb18b436153fb85323d92844d089037606e47e85089a01606fc84453f9808e4bf607592f08fff183497e443b80d610ea3eec7ff0fb93e0e14182891f05212e413884a8faf23743eb53f7820605529fac111006d4fce02592f2a7e307d406952d582be04823dfc08325a902d63df80b496ef06ec5bb53ef804e007c03953ed81fa12e406953eb81fa4fa625d80d29c2f14f470b5399a732023a9eec71309b920d69ee8834a7cf4dd43d2539580ba01f49ca93d88fb31f6441b53b7a76e083a9f2c0fd2701211e46f8846a703020c18580d2890f02142434839866a034a3dec0b52702055a3dcc0b50f721ef446e88cf0f4a20e403880070845122e042848aa5df4bbc27053e380d20c3406953e188aa136a9efc0bf06814f7646e88319062105a9ecc4a300ba0fdc9ec53db80ba4f662248424a7af216426e47c38f8602d29eac05d02ad4f4e3d4885ca7a31ee405a48c591ca23143a553cf8e560d029e6c3e106811e4605a8791041d4f2e1f093c985920ce29e3c7cf0fb54dce00b80b526e61e3a400c889100120ce4678832907f209c41f53c58e460d029ccd39901694f0e11e82608f771eec05a53c1847609829dec05d01ae4ef29dfc0bb06714ef6045807127771ea43d953b989f2170c2c8536b80d24daa40ec8e510394ede3e787ee8fff22c43ff53b58d321daa9d9c55f0c314ec640088890f6d4ebe07782eb06714e8603f80ef05d64e823cec79d10c14eb61868270a7571e0446988e511c51e863d0886aa6d70c349b553a989e217f243dc8e510f5235646b88d48f831f0405a486591ca219240dc13f06d91e8e3d1881a91c323843c053a7897a034a9cbc0eb272d1fee15680b526e61fea3fcc8dd0ff11ea646787a8a74b017c05a938102b94e8e477881a8f63237c3d852d78e961e0496b88c291cf239c3c053a180a2026a9cfc8df0ff54e7611383eca737079c0dd80b5011a4e663dc88dd0f5d4e5e03f804701354e5641f879d816a1e743e153938f7a02d29c8c0b5084a1ef49c7c8cf10714e361fb853d08554e2e083937ea713012c973538780964bc29bed37d01694e161b68260a7074e0405a537fa6fe02d23e7c8cf0f9d4e063e788cf0f794dfe3df930d02a94df63e0880f86521e6e3cd880e8f9723743e5478d80be1e329bdc3e104154de62068652a6ef07b40aa47d991be1f629bac8dd10694dce46f87baa6df1fac10647f58942082c3cac0b50f234dbc3f541b1810206c23c6c107016a1ee43dd87bd0f1a1e443ca87eb0fb21f3c106819b0b86055a3e8c7d111621fd23e3c20b025e1fb446f87c6a6e3020c9b847f78f361fda453c8e5114d4dc618a82c2836b020408b81b4a6df23743dc536d80d20c649b5c23b04e14da60348319047609ca45ec7170f3f1e7c45e5367804200d41305365809a4b9a9b1c0f506794d8604081b4a6bf15cc26c868f26414d762bb876c848f091412387528f431e8446d535b82ce0e029acc75b0d121da29abc19303854d563638784902323944085353827e4d3a9a8c761084214fa9a7c34d06d94d063c085ff2682238a414c241006d1e8e3d18828a69b17f43ab84f51122219c28a534b8afe1db29a4c13f268f0d3c1b653458bf64d0e432934191ca223a99fc21d0282077299ec4fb0af24c1e2de81410a59204e3c0930710254cee1a79339828e0db2463c8c70e954cde3f1886791ae219a43cc87911de1f8299ac69b0ed54cce440889710454cc6431932f91de21e2996c53f2657218c437c8ef10dd4ca646b8812a64f0cdc19780d2a64b0c5415f532386260b02990c7690bf613c646a88d71121139e27380bf09e14c7e3ab856309ea144a98ec01d0066107298dc3ad2633020c11e831505814bb620092eca62f021425f840109154c5698a8fad088e3e7298ad3111f62112c7cd5313898a080c2a985eea62311742228fa0a61f20ec986c8b10fa1199e21a86670ea54c2e1a7836aa61303140658036a60f235c4734241847e09043a9530580d612fc21953038992034a980c1150a194bfe3a68556a5fb12ec97dc1f90bdd4be625184dea5ef00cc1fe83ff029e0da43a9488591ba221297ac341019a08c2979c06501ea01ca978c06500e54bbe41a88dd10b1094e0998253006d4bb604284bf09054b9604283fb25c94bae25c92e980d60fe421a52e780ca03dc03952e5896e120a971c4b908654b8628285070ea20dac96fc25f04ae00da96ec77508e61b2c96dc58f25b31e0443c92d791de238296ac31705854b4e12182bea5a31dd436584730d554b3e3ba86d3259b0b5c965c781101222fc47452c98eea11cc2ca52c7823e06ba5aad2c7075e0eec5aa52c796ce0ed46a252c589fe140401b52c38da20c9438e52c18eee0d2c1d7839ca57f090c1898278a57b1dd42e184f90b1d4aee3678498a5734ae42b4856b1b094ae66c085731b554ade2b4856b19d14ad66d98dc50ace36323b4c7550ed14ace26a84d91c49) (ReplayFast.packedGroup 6 0x1e41f0820b0fde1fb43f8829f05261ea43d89219237201c4045808d0592133c05a830724361c8c19e939901fa484a267c4a1099e484c07e90958e5613aa157d03f227247a40558f65115e409429c830f01ae00e407c83eb212a0abc058830724361ecc3d287a70fae1ec404582a30332041c0b690de855f40fc8f480ab115e0abc812509587d603e489c8f650a720c3c06b8039212a041415780b1060e486c9e687b380e20d0439187252432118490942afa2723d941f580f90a720c3c06b8039279214e406b81f707d603e4187803906720b2404587b30f5e1f3c3fc82af07320f7c1b9937721be4ef40ba9214a79b1e943d387d70f620664151808aa7931e9c3d893c9011514e618780d70072017403c81b7037606fc8ba909501f20fac0fb823102f605b490a90df03da041c9de87a50f521f2c0ab8539242e1e1c306921b242612a41839392a77b01c414f845f068250bc90c539988aa4e6490248af81563d9481f80ef052622bc8dc525b840a0f7a8c5c0ef115f014492d40aba07e47a407a93d1204a44e4055917503ce06ec18788af23154c563d987b50f921fc4097838f041522be06c8041059e0a5411b808b24320c1c3da921b0fe21c8c9e6820a8157409407a8179212a00fc0df830f07d60ce41a082c90e1e05cc86f93bd0f6622bc04580a901560374909872526294ef608287c90f9e4ef2a17c72b242550b636e82f8a7a340fc07a93d0a8530f1c06953eb85da4ff2981c30f040a4faa97ec04701ea496e175809ea4b3081498152558c661b0a916c5f909b5473637a80d2a3174fcc8dc503fa5fa47dc81f8f82a1ef043c0b5503fa5fa47dc9168305229e50a48c5827d239a012c9c4925525e203ac81f81bb24b2039c0f3807900c221149c987eb0f9e0834a0c85f921ee05dc92b5259894e12a492c878724b550ae3d887eca8534bf48fb80f304fa4e1c8e65427a81e0e72a12c3f90865508e1bd8752a6070c74981541f898a507aa10c08b025e1f243d9541f8aa610e2a0ec16f2111506e3e7941986ea4dda97ec28325f908de1678236a76300e406b93b0a82f0d241ce5415892e023297ed13925fa47a2a09c5f904191e5e9868796a82312e4274540fa74623829ebc53d02b94f1e422936e8b8f21149eb45c58b8e17140ab93c703353e9e2538fab0f0e3e9aa06d38920314e16018801d27091f760cc87dd0561502e26392e8a70b04649c254098b761e12a03c3df280b0c743c4540187e210929fdd38922d51bae3758faaa7373bc4a00939b1e014fde4168780a7db00fc0df808aa73700fc04552fda73645d497e93faa7c321dc44d52fd851a46e402583e701ca079c17f92fd204a06ec10587ed0f624e7c166808b000a0ab29edc10703ce1ecc3d787b50f9e1f5c3f881550332082c1b9839907c20f7a9eac0f1013d4e662309398846f010411b93b181164ec415653d1808e4bc29cdd39b204a0b3406d93fb02f242540df8105007e022c3d987c90f9e05cc86f93bda6ee0e1409743ff87fe0ff43a942f185e21e129cdd3f927f54e663249218a72b0f7c18e938d8bba1e2298ac6eb24354c4646588950bf54bde07d84e8a5eb215446552bb89ee4ad620885128f1b07bc3c648ef80ee4e62476c0d92735199e035866691d7015c97b48e989564e52129c14304a5239607193e091c712b49c648df80ee4ef246ec6812629235e07c92f4919f4ae495a48cd83d24fda039c06b00e5232603593ec918f07a49ea48bf894a4f6a45ac45f262101c602e80708d571dcc35546ad8ee61ab2354c7730d511a9e3b986a68b2f1dd42cb45938eea164a2c7c7750b1d066603c8198811f01dc047409180ee0242156c07b0559066e03c819a833f01e40cf442780c6109a212c0630849022e03b808a88ef01f423b442380c6108a215c063085510a60318428833b01e40ce426980c209a20aec05f02b9055e02f815682b3017c0ac415b80be056a0aac05f02a911d603e847488f301f423c408d80ee0232459c4d725750d9e3ac83668a2f1d5c28b451b8eae146a28cc7570a3114563ab8514856301ec158447b80fa11ea1cec777073916563ba85948b231dd42c843a58eee0e921d1c77707450e863bb83a0873f1ddc1cf45138eae144a157c07b055d22ae46b88c69143235c450487391ae21ca40bc8d7102d225e47288c8909f23944274793919e1e4a3e4c8cf0f91211646e93d08f1723743c5482f91ba2112416c82f105920964178824902b20bc40a480d905e20323f4c82f0fd1043644b810c912b225c44a4881912e220243bc89710ed21ae44b886a90ab225c42a47e7912e1f9a452c8bf1155228e45f88a290a722fc4294843917e210a3ccc8ef0f31227647788a4911723bc44e4827904e22d2444c8271115218641388608c53222431448b1911222ca40cc8891031221e45888868fe322c43f8478f91be1e3a3c0c8ed0f01232e47587809193238c3c048c391d21e023a5c8cd0e95226e465874a8f8b23243a5479991861d2a314c89b0c5104363e2810c802f1e6400b47978f2e005a3c9c793002d1e3e3c780168f171e2c00b5377820e017c9bb533f8b7a4cfa9d6c06927594ee63ba93b8a647020c991532581064c92a01c05925e14b8e03592e28907021424140a380fe028a04fc07f013d09c60348270890b02142424489810a122213cc06904f1)) (q (ReplayFast.packedGroup 6 0x27ec1e48a2ca6df1b1c03e8077115a2154539931589ae126a989c07900ee0eec10481c48b2f01e403e807b0f1217042eb85dd079a0f245618ab313aa27ec27c834b074a4ccc2cb52fd8976139406952db8db21e1290dc4c30e19485e27b8594a42b214c3f251dd80fa12bc42251db80fe03b406951d9803a09828ebc6610f8b228c3e2408b841650ac04551c780a602728c1c7b1106d45ae0fc80fb27d1445602f853d11c64c3c0ae50d7807e017c06c90cf119a1f2e3e587aea19f0704045508f8c661af2835c0db0926010c477505d8b76078a828c03d0886109481fd3e700e1406682e865d20a1402e023809c9f57140c2d44fa783f6045c0d64f778b464b1a79fc11d069e06b2780c0f51d6f01349784eb58c5e00da3fec5030b6617542d441f382d6152c0c541cb822207cc0e581ac811f03740218497011d1f761ba91128a731b5c9fe44cf835a06c408f85a8881f0cf406884ea85df14d42e941d78c764ffa0cec19d094e12c4944419da5461294945410b8dbe0be2055c5bd0f09026e20284030ea5024681f80ab01360354048819d1eee037c06b9183206609fc08591c6833b024405587dd207d042e9d0805103ae0bba05ac3ff0839024629c8090814b12e421a4091815640fc05a809b015640fc1878091021606740bc80a48217024475b810a85df1e14177809e81230c3c75a8091033b3bc406e80d91f4a3cfc1f5828b0f763ea2048c091014b02940ce80d904fa50320cec27d27f5029605280d901ce4162052d00b01ba469a048c17307d60c3c11c80a501520354030833905920ab43fe88010f921f3c3db819d020a3c0406e81bf007e133c09887930122444c207936522093c06a0c8fe69d6b042c0238eb49d6f013c75ac0d525e123b637e878891bf13dc2c7409b8a72026a457c4c708691fd61a6836a813740fc04d8f7701561f7613e93f3238d1eee07e93ce8f4f12a482e478d894e2112375c0670402034a2e2c03908aa125c03893bb0119026e04d8539851202aa169c7ad10c21382168c1d70f09026e055903f013602d605a8f2c846f1c143c440b584fa4fcc899409b861e0c1411c807b00c2026c07a80ef01f203f47788f3f1f4a06ec0f3823705163ea405a87bb0f824e7c45882ad05920cec38787230dd508de07a80fd1f4a03e479f830500f601841f0820b0fd6211405ac4a91f4d026e1878305047201ec030809b016a3c5c033820105a23cfc0f3827d05163d447d482d31de206ec11b820b07c20ce41a082c90e461cac1568fab1f4a4e7c25487ba846f01ec3f687eb273e08dc42242d380fe4ebc9d080d307c206dc3fa42d1813608e418280b51e2e0c3c1f5810b06720b2415688010f6e05b49cd410ba316042a05ac30f060a08e403d806103da506414587cd261a3ea49cf80b5046f0ab4164833d0e461cac7d584a91f49026e187830501360b4c1688539046e05bc2e281e727e645aa2e2c305046e4fcc182807b00c245ac847828b020a00fc8ed931501160b2419e83390e461cac1f091dd23ae082c25487948a73021ca0e42d185a60c1403d80610a720b4411b87a7040a171486790d7222a500c9c491052226010c24b84a711d917169f98107060a01ec8b591d928321e342e287cb26dd1e9e16982d100ca1e9c3ebc01b25e11e9e29c830f060a08e403d806101a6128442287bb0fd64e7c15682c90f4e0ce49bd90ce89a318b432642d1810e0b4484442d382e60fac1878305047205e419c82c9055a1ff440087cf0f6e4fb40ced41920d5026e268809b05a606723dac6d50f671bcc36042d3840201941878305047201ec030807f01a612843d981e705a61f0405a81b710021fc410593cb0559026e04d819d84fa4fcc80c409b8a72026c3da92fd03391ed63d9807f00ca0c3c182807b0f4e08143da878d020e1714106941b0fdd1ed613e92fd23b11ece97e827d22d51e9e182807b00c2034c250941b2725026e1828239036e026c9d082c9055a1ff43e79419033914e60f381ed219d13460b984d1036e133c7f3918b0339133e0fb83eb061e0c1411c81ed020e1f741cc83df06e6133c9bb44d187d60c3c2688fe727420672268c30504725064267c7cd06724e7c16482ac85a7019403d807f272e034c16484a10ff50b4602492f0855f0c44391833c8547019c9f8419d84fa435a04dc1b7272e026c79f804f03723c02085c27d1ea102ae81f8eb522723adc8f480ab1eca22bc812803901ae0c3c29c82af22ea079c26784d1060e486c3d380bf01fa484c3d9807111be1e943d582d105a60a8c3eb87f103320674106810b0bee4b6a3d9c46108aa112490c920524120fe433584348f4f0c1c90d81e701ae00e475b8eb50f661e943d387ab0fae1ec43f8808b041a0b2416882d305460cfc0cc819d11c21c94085932f242617dc2c744d1a07e44e48f480ab1eca22bc81282af22ea079c29c80d70072017403c823723721ed407e9213273201c43d287a70f5621143d887f1011a134410647b5a3d240fc89c80ab1eca22bc812853901ae0abc8ba81e70072017403c87b50f4a1e9c3d588450f621fc4250808d041a17c426884e924251ed626781e70a720c3c06b803900ba01e43d9921b06720b249d8808b00221ebc3da87d7108a1fc40cd84b5096608342c49217241217c4102931327b6437a267c1e70a720c3c06b803900ba) (q (ReplayFast.packedGroup 6 0x523e07e84eca91b1974214548b820e1ef2a44c07d095a211289bd139092644da941d2830be617e48cc5283a50617dc8cb548783fa0eac0d6548581f2520e0fb80d2a90307e4069547f898e10e2a3ec72b097213aaa3dc30b05be51e611e82be9f1351e47c4828923fd51e614d828305323db2a36c06728d951de2818ab2a8eb51a40698081075951ce247848d1f9951c63cf88d8a07f40fc211546f89061b12a36c06b0ab5200e26387888ce303ec0768fd288f311e483184af20b110162a484050f1219c421a47f9889210a23d3c58d08e911e625187a68563209c40141958cee09e200ac30f07bd002625786a5060e0374247808d0f5e1fe4417847708f2002400a91dd032a0ac2a35c895119551a6041831501a5519e2db81e0a8cb040c0838fc0a8c7027c36e84eca8c304749b047bd80be1ef2a2fc059006d517631a8752a8b7194c36f80a2a8b3034405f93efa7de09caa2bc1fb022e05aaa2ac54928a7131421c5433897e50ca9c1c1e92706056aa28c1fd07560c541ef544f87564c921a1c0ef013d0cee1a180bd06755136275861aa89351241f6544b8d0e1c5aa17c22d0b7250baa24d3030c3d511e2dd9430a88b13d42b08514a88716e43c254418a0616aaa1fc111035950f612d836aa8771e0441283a0a87313f429554378b6e27eaa1ac0f109d950ce2008434a8631b7c3c2542f8c3e186498183eca83b1d5c461541b8db61ccaa0cc8c30f3e1c72a06c05328070fec20e53ff8d3a1dc29fec74f0ca54fee43588caa7e316d427e852ca7db0d3c1d653e789fa14c29e8c07700f627529e7c25b06dd4f3612d8370a7971b34470889d0d554f260b3855ca76713ec29753b190ce146a9cdd2cb05b54dee46188a50d594bae27d852ca5a30d341b74eb585720eb257bc62d0d792bc62db8ab295db1f9c4654adb911e17ea561c1670af2155a559c1a90b552a564338514945b096c985495189ae1b3c24d491b8c623ad22cec89d11c1165e27e85a8874b246c516859d1106209443f880900ee01ec36386db15e20e9457686d915ee25421d2c59d10fe229436383a515b6165c56185d700fa01ec3558a738dc21e22516c3a515b6165c56185d70b3a21fc452891b0db62bc43c4939b0dc22acc576491b874a2b6c2cb8ac311e716cc3c2459792361e14479937b074a2b6c36f89510772165a479c91b11e62bc49758aed0d921e1436f92d112a1246e9bd88f315e21dd42ce8881074a2b6c2dd85b9123629cc54a86cf0eae232c1d28adb0776165e2cb8a2ca6f723cc57887750b3a4cbc1d28adb14e61b3c9d885bb0b72246c54a875711c20eec1da937aa763167443f88a511e62bc43708ab315da4bac9cd8784a5d729cc4798af10d9e1e1496886d912a14b462ce8883104a21fc404807700f62bde16c8325279228b2559c07d00f61b2435548f38b3a21fc45288f3156629ca479c8f314e520e6196883891e72bdc4fd83a515b617842f1859d10fe1b6c40488f300ea01dc03d85bb0c0a246c398831f264e28b41dd830f01a60cd44a886d305b12bde2ce887f114a29cc3c48ab380f61b8437992d115d922b610393b28dff1bfc37e80d3042a139430d42258dfe034a10ac225042a034a2cec3a515b6167445689fb8db61e124eac32505b1265618e870c915b2bc41d28adb0b3a01f403b807b132a2b0c2eb8a730d9e27542d687890dc227ec4568aec93f707f418e83a515b623cc03a807d00ee01ec38280d30f0a1ac481980f123b6186a4eaca73074a2b6c2eb89fb13aa1e2252cc12b038d27ee57886cf00fa01dc03d8aed0f121b84456c6ab115a215424d84d514b127563578784932b0e9456d859d00f201f490b85930b2a2a542e084f309f22acc2ba85550c2e4bac295459d80f201f42d985b913a90e961d289fb074a4f2c4ca882311022bdc48d877f00ee1f9c03c81c5040e4c4c516859d12a24ebe19983ec95ef01e403e85bd0b6e27524cac3a5132a27ee57886cf14e527565619217152926561d28995145a1dfc03c807b074227ec1ea89d507162bdc9b7c69d0ed526561d2877f279116761d286d314e5166615c86be874b4dbc3c283a5115a21549e643a5a75e4ec4576936f00f201f403d86ab0d5a1b8431087490f1217042cc8ac30b26220c41283a513f60f2451683b9076e0eec4a889951236096c1a785bd06de194c0a480b48b3301e403e807b0b6e16642ce859b12361d4c8a383b5074e27ea9d7d3b115da1dcc03c807d00f64f2c9d793d10f02232c47087e91102227435687470b2a4f245618a2d0b6e4f3a9e8c07900fa01ec3ab87370e722a5435685b5115a2b0c4408594a79f4c4c48d53aba7561da29e4c07900f60e849e453b1a7624f2e9b78784a76301e403e80772762246c2de85b7152a2b0c539921710fe214c9e553b1a76228b498987e510a64f3603e807714e64f2e24d84d314b14ec69d893c9879227ea9dec85310fd4ec69b7807900fa01dc9d883b3076a254448d85bd0b6e2a545618a73242e21fc429931509362bc426686f327770ccc39853b18eee01e403d83a1275f01e403e8823104a22043c087570e722a542ca85b515854e7e1a483a2a6df4dbc36d8af0a73308f4160536f8d8e4dbc9cc8a73262b01f403b9314a7331b1c03e807b10a61b7c36b895115da1dcc35687372732230a9cdc6d912a24e661d983b926f7) (ReplayFast.packedGroup 6 0x41cc03f80831f9206e480154aba9ae247aa51c5bb044e077a794c08501061b34a6c4e8987661ddc3aa899112fa260c4c686d3295526ce23986a691eb11cc2c7486d89ee145240ac51509ee272a1cdc085010216d41cd474b8eee4fea288c81510d90e6e27e85ae821b0304a51839b136600ac0b594cf0eee4d2c49389e315ae0ed41a58193073e208c4128881021a1cd439f87630b222be42e087890e021be45818b090d921e02086d4a3073626cc060802b02d64d2c49383b513c60d2ca678ad703260e7c41187e700fe020c040810d038e3fcc2888fef0e96257c1c2825b13511d2e042808329b51446091824f06ca0dc44d4410da94626cc060802b02d652e49a589e3069605441cd8927076a533c56b8193073e207c40b837710461f9c08681c3070a0304015816b269626a4091836d0ea20304015816b2696020414182890a220fb40b98f288a23048c04083eb1e4205dc780912f0a5e449c2888aa2821b528c4d980c1005605aca5c934b13c60d2c0a8839b124e0ed4a678ad703260e7c40f881706ee020410381c1021a0e144d4828929963be2086c0d9073626cc060802b02d64d2c49381c12946278c1a58151076a533c56b8193073e207c40b837710462204433882511ea1ddc0428075010602040b794e11d123c9c796830504720e144d48147154613dc28c874b021a16441fa804303d612b49b954e1873626cc49394a313c60d2c0a883b5018200ac0b594cf15ae064c1cf881f102e0a241bb54b9936600ac060816b29c24d2ca5c54e1805603040b5934b13c5536e15385391605503e461879f0e2944965848aeb018a02dc03f8081150613b48924e9d8eee020c04083a31d3a503aa6ac6dd05ed53264528820a98f030c05b833c917b22f4461512589ae02247fd507380fe020c0408ff3224a070483954bd8c561d4aa1dc59d0d5126ce1cd89b3298d4fae13391f0a27b14e448f4f318eee0ecca1349b3936644f43c1875529461ddc01580c102d60ed4a6793eb02da05bc0b883ed1e621ecc19994bd03260e344ed892d22c250eaa5ec77713962b244a5834b284d3cc609183ed063e533c3aa94d5297a0ed43aa877703265324798814729b61e04412839f06960d244b24f318326020479854c983260ed44ef8ae506960e1c1cf89a3103e051c43394c915395356a6783b50eee4e342ee85b90dc2187426694e113be2b441a5819329a95386a6d94df918653763cf8718a9ab0ed43bb839f104620943f388810f02071ca6d94d515a1536e04280830d921b3ca6cc53914ed535654e8a7d092a485a9f5c0c1005605aca5193eb29a9535e0c98ac8a9ab535ca6783b50eaa1ddc3c08825073e064ca5e47258afa1c92a1dc2a72875533e0428081299d4fae89e89b3071a4faa3d9c08501061ecaa69d4d315fe1b444aa54d38d921b344ac53eb8f06021403f808322c224b417b82f90666277c9f586c913b526ce1c683951365533e28185e70b614d5606183dea27b0e6ca6394a30056030489e817129ae533c0b585790a96157c3aa8777076a064c3c494d3073e2094a6a87810ebe4d544ef54d7868a0d2c1a4836d12c953563aa881f104a235443387810ed2535454e8a61257629f2a6ac68f0d9e2902a69c193076a1bcc37c838d0eaa1ddc4e189b713b6275c9ac88d3103a21ec44b83a10d46485aa68c38d07262592a67c02b018205ac3cc94bca27b0304015816b0f3252f406080c307be0304015816b227a533611694b6a9531b3c46553558d9e26f289ec0c1005605aca5492eb0736528c040935502e6531c0c98f31871a52fc79880c3005a020414482712279531e1c68902a6ab0304015816b29524bac1cd94a326aa240ca5f819300fe0204a63907ca6ab062c9aa838711fa532e1b893f307d94d561a587550eee0ed40c99354a99301fc04084f70ade1454a63d12f03823ff2a54c0c1005605ac3cc839b294605b4a5b94bd2952051c1c687550eee240c4b283b503260d249aac39f104a4d543c054c18ae626daa54c1230eaa1ddc3c286c7295252fc1a594c729822462a63c7550eee15bca608910a98b20941cf54a98d8e1d543bb838d1206270c1da94a8a9830ed40c9940f073d52f61c689caa96f177430c5161810a020c3669160a47b272c1c58a248f33021404085030b5d0e6ea6094b70eaa00ac06094b102d64cf4a5180c3010a01fc041808107be087ca5e81db03be048c09f85b70f32270c4e889bd139613dc2b7851510d60e6c8b0c53913b51e663aa8777010a020c1a5875f070e260c4be8991131a13dc2b7851510c621ac3cc839b0c421b0c4ce439b8eee021404180810d9611cc91e91610736232aa61ca8f0ade2b02a60c07f01021e0c0ef816d03c152fe4e1856f13a152f603f80810b7608840ef54bb93c628ec1c189a8a96f52c4a5b821f0eda278ca5cc389147552dea58807f0102076c09f876d13c652d61c289a8a9671e8428a54b180fe02040b8817503b552be0e081b91ff552b63cf88c2a95715bca54c4f7152b2a5447354a7a7f6144a392d38d0bba187439283eca94b1bcc39854a3935a0304015816b269652861c68a0aa93f06fc807549d8626090c139549b81f20c341f58338a9330c34a48549780a6027aa4ac16709f614ac2ab8559098a4ba2a13c6cd054e509a124c24904961d4aa49c75304960eb2a48c23b04e5)))) (q (q (ReplayFast.packedGroup 6 0x134c208920706ea441a4a3c945148a299ca5f84d30bf6223c44b8e9b06ea3ae21cbc39701221f74a788777128e2abc54483b3297e244c3ab807f0102231475284f7040e2aa44acc5b703bd244e2af876c918b1d5c03f80811d4a232c103886b03b6048c28a47dd81220e5c40a82a5021a1f741cd935d118a244a3eec0910eee1f7447c891907661db43b5855f12221d5c47c913d2622243426c869d12411f760488397102a0a9408687dd2696231606280c101022aa42f788c48fbb2054086807f005e006ca67894715122924534808908221074276cfe306ea4082048c397018a02dc03f802f00361704048839b299e243c4a38aaf12262a2420e84e914d22924044841109a6412a048c815054a043406280b7010653b49b784ed29a602443ee894b15822b4453682a709ae43b41ba91ea8fbb031405b84ed010a271c4a789591282135c23987dd2425271e1a5808501060a9c4e390eb06ea47a24e3c2a70766163474e4091818a02dc2768085010602045708ac901222bfc53b858d09ae430c1ba913a9387135438a49b78e1a1e22487c085010216dc2d647978f2e3fa42468fe28f2f123c2499106872f0e5c29a80c5018202dc3b587970bde1e2410f82af07d91e5e03f80810b6e53aa1cbc76d0b06205429a80c501820e5c2f782a5021a02043cb891115262a3c2e188c5832643141ba913e8f2f0a941cb87970ed620543b6855f0a6a031406085ef09ea2314487875707661a0429a80c5018217bc3bb85c3149e1e24370869d15a21b4426c940e92ef1c8427748c58eca0d2c08680c3016e01fc0418081125a23141ba913f23de0a9c16694ab23fa1ecc19e48c589ea1d5c3bb80b7010a020c0408541218a43bc43882a7059a2314a5590fd0c420abc362492d9fd60dd48144815818600b413847978696253c47c894512960ed40c984f70b861644a628882872f0a943bb808501020e6c3b5876d0abe1e5c2d685af0b8213cc3a88397129e23e44a28941102a0ed43ab895511e3135c98843978ed61db406280b7010a01fc04184e9072e24445498a67148a022426988f120690e5ea5f83b30eee0e5c3ab855f0eca0d2c3bb80850106295434c8add26a221c4462862329e9243e52a875707661ddca5f8a7110331044a534797873601fc017801b010610743cb8a55129e24645498a7108220224a76902f054e2b8240ac69d12b11e5e3b6855f07360a943bb879711f225144a083b50eae13d44aa88cb10d6144c208893c8f2f1e0c3b6855f07361d941a58777010a01fc04183b3297e1e5c40a874d0ea21b0c1cb8911153202241538e8f29cd0e5e3ab93fb072d1e5ea5f83b30f060e6c3bb80850106299c3ab84f511964b5c4358621288a1b0c3cb4815810202142d885c1297e0ecc3b6839b0eee01fc04188151222022440c8e8f11e30a9ca7948198abe232c44a85fb09a6291240ad4bf0eda157c015802d0eae13d496b88cb0c4221ac3a994450a260d7c09194bf119622544618809010a02041b683710ea2093c2d885c11d4a17ec103849707da0c7c16e47978eee0ecc3ab94bf119622544878a7702560a9c4be94e31d390e5e27a8561288a144c091836d072e04ac487841112190e5e4be841112ed0a961d0877707c2021404089e3125a0ecc8b0879713a220544e5839b13861d5c465886b299e271c15294450b82048c2d685b10b6e1d44481836d02562592152c77722c20ecc3ab88cb10d623c4042807f00ea02042b084f51d4a081c2898515008a048c0ed8903025604940e081b920e63fe41cb82a507e6206400b481580fe020440a890329de26da752d46b0bf926de9a589b69d134feca2249b793a2271c2e18589018a03042f789c3016e00bc00d89bd136e13a420e84d3082249f240ac193269627442c4892d22c20ecc3bb80c5018202042f789c72772170c4408ea511951e5e1d089e308df16143b643a1821a536440a8e89071a240c4e883a108de420c4e5446f9386458447883b30eaa1ddc03f8075010602040c9878111c21fa49979217137a02242378ff31fba071c0e282a5025204943cb88cc87430e6c4e5819322c20ecc3aa87770f022094a7689db054e0e82a7ec22d030953ee27d85dd0aad53e611683eca9ef021404194f48f671b543d954f58a722b82744d4a313a253c4744489b913621ac28954c190d6226a40ad4d92982205289ec08501061b3489e54f38a722a6240ac38d10293a2603f8081043e077c0ed85b7024604fc1c38e88a97f1b4c79448158be20ecc3aa877700fe02048b0890329e252fc4e188cb10d6087c0ef81db0b6e048c40a54f180fe0204a77c5bd29d7087c0ef54c1a9b20ecc3aa877729d60e348b089c311c20e6c99789cb03264ee44e394c100fe02042bc8ffd011226f2a76c085010614e2a75d4d90ade53ac1c680c3005a09c404280830a720ecc3aa877722c2276c3c082a7101a53b434a89b6a9db47c4141827d05ad53ae04280830a720ecc3aa87770d020e348b089db29d3225c46987690e823cc2a73c34b1e6153963a7836aa9c70214040812303720db42fe875129c317042d850838b66420aa6cc38d1259255604280830d9614e44aa54d580fe020c19994d4a94701fc04094a2a9af16e42ba92eaa9971bb445887c0a97341fc0dd8fc4a107021404085d70b5941ce0419073297206ec0df9082a973) (q (ReplayFast.packedGroup 6 0x358c384870107ba35dc6aa857108da357c39f873b0d962062236ca051406034c6a283b916aa0edc5e58215188a025c1a692010a0644943fe44159ace1d543af875b271a063c0c882ab063a0f541ec8d3113be277466e870901a610541dc83bb076e2efc5a38c2f012e085409f81e2882b359c3aa875f0eb60f5467f938d22c21b8439d873d0d9644fc470889d21890aae37085bb0b660aac1ea9161168e337467f8d23077644fa155c6e11ae6357c6b68b550e0244fc6bb4191879a0f24664418f8ebe0e640c783b5032216ec5a383cd16a906460c783af0ebe064467f83cd1b2d06463af8d67031e0ebc72a82ab0efe1d6c39f873d032222a443384150ae24ad220accef079a362a155cd0d079a36920c8d38d0dc240d487583cd136645820c7c3991ace4e3418e85dd0eb61d7c72e818f22c20f741558af315de3a0c382841503222e2a20acd670eb60aac72e8e6f0bba1d0439f873b0eaa064c1cf881f1046209443387e711021e042ca846d1caa392420a8e2888db1d6c39f85b91c9238a424885130ae2381a155cd670ebe1d6c9c6818f22c20f7472e83990e821cfc39d87550e0239cc1558b8f03260e7c40f8823104a219c3f388810f02165423685b91c9a38b424885130ae2382a236c5dd0e7e39547268e2d082b125424881c5115a144a155d38d063a1c243808afb15fe17740c8c5bb042a495430d418f9cba359c9c686e10ebe1d540c78d23227e33fa0c7ce5d1ace4e3418e86e10bba1d6c3a0873f0e761cf43aa83dd23d616e42dd921314f22e0c8f794030e1230245658ad1159e388406986cb01aa1e0447088cb104a2274435839d073e1a9c15582a9031e0644238846d27261e4c20a81290a31302653c87410e76509c60487830d420e6489f8a7d01a608ac30e80f101fa0bdc17d8255058d500e737913f1c5147ae6b3938d0bba500c25e91eaa807359c3aa8e5d271a1b84a018ad1227e29f2a01cd670bba39741ee940323de185aa01cd67271a0c743aa86e114f2034c2ee80fb23de186253cca79227e2b3292ac0d3042a03c49004c09981244fc5fd52139c8244fc709520183be41740889360a3df15f46b34b83970644fc5bc51eb8afa185a72ec3991ace4e342ee85b30f32140ca2087fd098615f472e51619a621c0469a51258ea643b626186b50812121272ed38d063a1774a5b855728da08547d34e558aea535ca5b816d29f5359e3ad875d0ebe346472e90ed1caa175c3c483cd07aa1b843808db11ace39841d785b30eba1d5489286cb1c3144963a0873b0e7a1e044708825113a0e7c353818d08d616b2876c75b0eba39743af8d190e821cfc39d875521da36c41ea8d67075e45842e08787224a18cc8f586c70f022384412932f073a163c150846b0d8947ae31987410e7e423c35f846b0542163c999839ca2c31e24370870122c147a610a8eb8a2c3398470c913f8e761cf423986cb118644f645286a6a24b398496e8e18a1fb208c4408590a1df229443f50ed879a3462875d035271a1b846e487011b9a1a9c2398d96a06b4e3437090c5079a37246dd87010ffa40d46e650c5a71a1b846988d230e021ff469a903588d61a9a817c06700ca08b40c1502980d209cc01680d29fd71be43c44fe38eb61da27eec6d309313ca627d87529d83059c74e4eb98b76186a74ec5030b5250cc2ae4e9b83ee51a256ec3c115b93a3e3c181df03ba013c04f4af98c9e193402c940295c318b415986be95bb1b4c0448ac19186214c24f4aa986a604ec1b74a99a5ea22ca547c6e30c461a9a533c58127e1295602980a294930214041925493af024452a8a67149202444eb8a8f13fa1ddc042807f010614e436f894713b60bdc4b286c9063e1d641d888bc949302445248947070a265a524c9fd0696024452a8a4914ce030c01682710eee5354062808500fe00ac041876304ce14e436f89470e1a0be41af876b0c7e1d4c2798a990dc6188c76091d695330e144ce4a67a9aa277c4a38385134529265338a48951f021404186e10dc62a3c4ed4a6794ce0242547c6d90d8129a63438af894ab024452a8a67928e534252ac6810ed6292604889e3128e52d24fec9ad138e0e144b449c78122251e03f80830dbe096c17c47dd8b061db2048c091135a1f74a504941912e1d1428a48c5860e1ef240ac7730f6628023eec091135a20543b5869d0d3227f449880c5018602dc0428083140a0cf4191826723ee14e48f38a010e1a0e863529200872f218c152c86f0a810246048846f0122528c1d0895f124e02140418a830112536c03f808301023fcc0c9908315ad0246152834b07420214041809112be0e5c1cd8ad715061f7458182a708e63b0c79847dd874202441cb839b15ae257c03f80810fba249c2de814103c11f760c987b3224913b63b1862325ad0e5e1d08091054a04345418aa315d6031406180b7005e006c0168a65083a13a413889c681230a9408680c5016e01fc017801b102a02443ee94f1072e1db4a67855f09d210744628a9314aa2b0453884f70822144c2768863265e163c247879706ea481a462c10d054a20543ee94f1005e006c20e80c5016e13a446283b3128a24f44e38940918b0e5c08682a5102a02443ee94f1005e006c3b6841d018a02dc274855f299e1ddc4a38a49138e250479488c514d9292649e8a4f297e231627b88c4938f) (ReplayFast.packedGroup 6 0x214c24d47498eb21b1c03e807700f61b5c36f86db14ea29ec49f8773077a1674356874913da285e96582d893db0c9450b8f31079227b24cdc6db1342266c36f83231251266e4cd86db1341266e4cd944b2a660e92a25d537114e22e436386e3289554cea9993b5134d54dea9989a70d8e01f45479535a76a0e92a99d533071a0f344b1499b8dae266aa99c39512d954c618682768f731ee4000800f207d54be11d8274aa5b18b436b864eaa571d441c053c180964f02213c3f1084d54a687b818aaa4f03c4050552589860c5c35c870caa47140c2f38554aa43179ca20549f80aa053a897cffd293e44baa8fc5b90a59547607e80f90c39546e22494d8a12718ac33c48dda1262372a8cc0f50681484e1d682df263522d68498fb1116a3eda849d2132125168e08f85a2a01703ac805551789fa16aaa8ac0dd095223baa89c75307fe11d631b803681170fcc2468474808302c405481bb059e010404554c58cd622ba991c2432645169e08f85a726c1397672e82852989544619c86dd0681543e042806706fa091c3a98409006d543615c82f4aa171d341239509861a09caa45c0672916110c2249106aa0f10f47d7550589ee144aa81c865263d51aea358600aa0316940d754ff8c1e1e12a7dc1e901ca1ef2a7ac2610ca553ce06c808aa9e34c3c21554ef930a10844c954eb8a1a1d4a7fec1c103723ff2a71d3f10839536e0f88154a9b3536422a845b25295366936846124e5534618483052471531613f91caa96b070406c808c826300fc0df81308f931f243ed54ab805200642dc841ca9431d342984f3b9e763d0421e8f3ca917019c0328f1328db10f478c4ff7888e3fdaa13c025003216040a754038c5619323cec79d09bd4f8615392c08f431e843b4534d8ea21572995c44b08ae3e3295ad2b524de118c93952b588b2116c94d52558886113c2269284a4271134224844f255147be7d0843f1f2d47ae21f8f80a2c31b743c2513f83d2083a875cfa509263bca862d19308924652849d09308be118494d5093a522118c94a505190764e3c98693930016055a7fbc4411f213bfe315864e9df71d342ac4ef98d3e18ac3294b8383d2448a577c00f085528fe51f9129037e402251fc1c103723fda4f3c1ed2915267e4cf8efb1dc206ec77c499f933e3b9c0df8f20933f07040dc8ee48fa341444e7451793ce145c3e8899f144e13649b78a32933f28fc4f3876b0fa20e3c4cf89cf09b21a744ee4a9b9ada3e324cfc9e70fa235144c784d926de267a51fc9e70ed6145c3e88389144e136434e8a3293cf145c4f389b50712283a4f3cd451706145e3b685830a2e1daa485c6db0c99145e28b87d10d3a297c52884d7147d145e34e86991216048c3b687d10afe2bbc28b8a9109b22a6a28bc76d0abe1f444f384d90a2d2bbe3e88455218926e627a93508a2f2aac56c84f526a24cac28b490b92161db42af87d113721a6434e857f15de13644f38a9a95df01ac034806515562b64210909305123bfa4f3cae315de2adc27a9351265651124dcc90b0eda157c033806514a2290c2bf8181148e081c9a6490b8eda157c033806513720604103821f051244fc5288a43121643ac3ab8973268e0dc44f38777076a1a7412d8a5f12721b44752513f8fa201ac03480290032112422a841d240543ae521812b121535b614492029373031c03380651372290c0c0821f121604ac4b98d4506da3cfc6b680b900d2019400c8f25037e02747754d6d9ada1f424dcc7d100d2019c03283cd137235b478649b9a18a1f441e6806900ca00a400c89b906ea10747b049b9939e134c4dc50c58fa201ac0348065087a3d8c1e68d6c9dfb3bfc21e8efca0a313644ee503589ea144a6b6c6990d3a35b43fe84d913ba099c5774e6f87e2414272ed1b7051e47d26b6c6991ad939264d7832713b938a613d827f1f0d381e035806709f615623fec9cf04ce2b623e8c7fd0ed9057613487d102b936962db81a903b935de2db87849ae70ccc1304d6d936a099c52b4d678dbe096c9fe836a9a8b01a40338c09869a0e023fec57f0ff92f2e0358069171f18ac33e47fd819602e427487fc96ab01a45aa8299052646ca5aac06900ca3d7c1468f4695f701ac032828315e70a247c047fd8ed601a40338afb15e60f341c0834d0ffa2d525c5c76127c24d42446c4f526a217ec437888c8ffb032405c806505121a743fe4b5596aa2e0e507838f12e52d5603480651ece01ac5c1920a95f71dac035806900ca2bec9058f6716aa2e0e22192070c920a4c8dd4b5580d201947b380c700ce0e241c282990526283c4b991f923760f241f5818122ee04fca1f93a1121644ec0dd902695f7019c032837505123c62579c9b5138a2bec579806b00ca0a247cd4afb936a01ac034920b15e7108434c89d292ef032c05c8976959f007c1384acb8f5620ec2248423000f001c0384a798b6e078a424c3f1087e108a419c833109128169848434940718cc36249df8cde52424d9c3fb0905066e08281bf0335168e2d19360915b179c9b04819848e09c20cfc58d033d1ff614183411f091cf60f6810702b9125602f81f10f811246282847188121d4a236c0b9016e0fec02b8036882b046c2a8816a855716240db8399032606c4797419188360154329418f8eb61d7c3aa8d67271a0c740c781910556395420a8d731992))) (q (ReplayFast.packedGroup 6 0x214295852d07f64fd25b2cb652969565eacb8c35075e31220e5c1cb0c31565e1db83b11a755526a318c56a6af4d5caa48a37070e26ba999d3330745565618582c695b721ec56d5593876e0ec46a35591871e3742ac7d34b191d56361c8838719a1562e26c86930e2956262828036ab0f0edc6de558587163152ac1cc8b2b0331341c58c22aad355a4629557f90721cc2a66c4cd0e2948cea669232aafb18ac33f537b89860c5cabe48f791ee1cdc39c86ad21de165247bc8e126f64cbc47b557d858e00d4245557b8d063f8aabcc74d0aa955de3478768aaeb07ec08b81aeaae70e446d05571870e33729bcc24f26f155be95e9331288955b61c18d38aad703ec2775569871630a2ab3c38b185d559634c9092a8071a64a01556389b251aaab0c8a72abf22e438a555d8c464deaaadc4d918d1556607e8340aaaf0e3c1c28cdc9bbf15a42b98ddeaaab52342b18c8e91bb141c3a948b591ba22d2aa8c4f72aa2485aaa9c38d185155469988512aa9f0e0c68d45c781d2171aaa6c4c30e61552e1c68cb6aa5354a40c4539f87624e7aaa4c3912a8f0e0c4f053f7a7ee0fa2aa2c4210cbd22a645588a90d59550e11e8652aa8304aca22553f8eee232aa9ec5631c1950561c89414aa770e0c69b5539872236baa9bc25d0ca554ce6e683831a69546e3aa87571915543602c82faaa1739fc1c88dc0a707017c9c1537b8ee64deaa80c20928d553361d883bf16a52d961df83b716c94c5698a8c33076a2c7aa5acb2f0776315aa4ac56d0ac23602a46c56d0ac23182a42c24306260b1aa3ec2091ba151de2b6856f0ac237d2a31c38b1859512e62c8c2f071632d25a7c3b1077e2d3aa1ac3b1077e0edc5a55415870e336a9e8c7770ee6310a9e5c56f0ac2325a9abc96b134a0e2c4b0531587760ebc58e52d399664ad61c68c2ca4ab15b42b78c6ca467310c1da8b2ea42b307c1c58c6ca40316ec90041f3840607ca565c0e3159545262bc9494a22b07c488a48e981c623a2867c4cd2a353fde1da93569eef1b64a864131820a04c2751c44f1fed3a7e92a92b4833f07bc0cf4e8f89665232746c0dd28292bf607e947c95ef0c3ca424ae18afa5332563c03f219d171606e85c491c7018c471487f8b6e21fa4a6c5b51299022e251808a956b07fca804ab3807e52d254bc6d915c12a3e3648a8e832b0c6c0ca4a2f8b6e51da466c05f119901ce07a80728e930ec43a449ff8dae2bda2d1c1ff0b45255e334950a92ab1b4c4aa48158eee20524a9c1ff1eed24fe18992d2923b48d491984431ef11ac6358891d013d167636b859c925f121c2428035080e2acc162491d803e008416080d1090923de3a3859490ff06a42d648578f0621460d4880b8b561d441d6474980f201ec9cf46b1817a02fc1608035090916762ce86b10db62bf2358c99b0b3a1b6c3ac86b10dbe1dcc3638957118601dc03d880904a20b6a358c3bd0dbe1b6c4ab459d93361d243c1807900fa01ec2ce86b10b82202c36b88510b262b1c43f88531126215c1de88f7125e254c0d485d7127e135c2ff820703be0ba404b8099228e4524260946290af21fc429889310ae1fa42ce807900fa170440588510b262b1c54b891d156a224c2e0859d0e921d64363807900ee135c2ff88c3040e27fc5178e8d1d1e03c47514a978b3a1d243c1807900ee071c091812b152e13f42968a670abe24fc52dc4d70bf521fe2ce807900fa170440588510b262b1c3a486c7242921462ce87490f061b1c03c807d00ee21fc44188530fd24c5424d893f099a214430f8207044e23dc0e2891c945f16743a486c70352175c4979315127d202e36f880a93ff1b6403c807700f61dd43bb8ac713fe06a474f82e91d19202e52d859d145e1d2436386d712a64f44405880910aa4f2c90ad315156b175c49f4a5b8b3a50d2517c3b7126a1b6451746b193362ad490a86b114b550d636b8a2e94b716743a487830d8e01f403b892f262a126c49f84cd14b6185a497c853125d485636b859d11ee1d24363891d145e50d449f9315242a4c4aa1ac7490f061b1c03c807d00ee214430b8619099a081c24d9215038921462ce87490d8e16044288a968d631e0c35881a90b5616b43a88509075a1acc2428adf89861e22358c6d70d6124d61db83bd12691ac62ce86b1127e1d243ac87830d8e01e403e8077158e28bc3ba83b71186232c42988810936485c2668a970b02185a358c59d0e1e1d2436385f109ae4c5442993cb0f121ac456f53cb8eb22b1c5178775076e230a56fc07d00ee01ec3578705247650d48194ab5933616743a486c7156a24fc98a8853079224be3638adf125e1b644ff4adf8eb21ddc1d888c2925f2b7c1d883bd125d2b7e3ac86c711861ddc36b89fe91ef0efc1de891d0db223da55ac99b0b3a1d243c186c700f201f403b8a5b0c2e18642668207044e126c42b87e90dae24741df81c494b716743a486c70b022b7c36b885194b601f403b84d50822126c4288867263e15f455a4adf8dae2a5a53ac76911aa214249fc6d715bd16762ce83b1076e1b1c3a4893f0dbe24d41e4892e93db089c75c494d8352545a2cec6c70e9224fc3ac807d00f6167435586ad0dc21d1c3c485c10ee61b1c36f88c325ba214c4a493150bae25322cec6c70ee61d642ce493f8ee61d6403e807b077a4f2c03e807700f64b2c16c87131186) (q (ReplayFast.packedGroup 6 0x598e31186e30d51149e2938cb3194231b465a8c7d2cc6325a293c75109e659b46e987552cde2fec3b488d30a4e0634b35566f8eea1dcc64e566d8ebe1d7461256658ebe4eaab28d5691951593e3478685195d59361a7814b06d9592e62e8c612cda318aaced59d18b558fe5d483b918ad587e5d583b918b14bee63c92fb18e5551e0fb81dcaa170c2c077833ca5f74ee49648c709ba71a4434a8c6a9b6b32c43478c68979731943478ca68c831b4c63c452790f6225c29383b918ae312c9648c508a4f2ea45ce92c9174506862de96510342069627e894d035217acb2785ae8343594420d84190b7a27ec0d087850c8a19043b7963f0ea6149c2bb964d06ba59dcb3d9309034a4bec3c480c917961c320d0c1a10b7a27ecb288bfb081a1d6499e83c91b72233c6da8dd32c2e36f46e78dd12a8e36626e9c3c913f60f54b374db597f61d64b0d8db91b8236d46c88dc317b23614465847309aa21547ee41a1aca216f40d0835b8f0a19143b541a5acf200dc0d2960c834316f41db875902824cf41ad85c12a160f540d0855f0a5a13ccb328dd32c3e15a42b992dd1bd506862de965102824cf41ad81a1040e542c2e089fb076e2fec3ac83912cce3a920d0c1e303ba525c0d09649817e17baa85c5bd13f60f84b288bfb081a542c3b983d52a260e2cb3a5513ac9639b21adc5bd02824cf4b288419091259cc1ea835b0a5a13cc4fd83b709ce1d64a899664aa8f11cc54c551387c259221add6510b7a27ecb3983d5267a050420d84192a8e0d6ca8983ab2cd5551eb3b83e10912139cb3d821d292e07840d280372c92551ab3dd67703c60774a4b81a5017200daa89c3d72ca214742de83d5028259dc20d802700620d6c31895130f0a192c13b824cace70f54b39567986b60d7401b5677810201fc0f05675872234b2b39c3e12c7959462de96572ca159a63af875d19a5594699e96332ca216f4b295651acd217041ea96510b7a27ec27983c92ce659d495c966f870e59bab3ac7592c2e373c6de92dd1b3159ce3ac83b7072259961c19664acd316f4b349652ace31364961566f99aa333c6698cdd19b659b626b9660acd313fc24485bd13f62fec1e484fb0ea213cc1ea96510eb258cc273966b031a5924b0b96672cca23841c1932f2cd159261c38391282a333466a8ccf19a6337426c84732c9159ae0a085bd03c2583499f801f013d59a66e78dbd25924ee470d56678eea1dcc73a56659a4a346c6808d370b864b726dcc7750ee636e2b31c4d92cc311cc60a565f8eea1dcc690565d871e337ab2dc30b0581596627c8d12aca30f241ea96512c6656dab2bc4fd2ca5595606885eeaca705042985651879258ee1ea963aac370edcb0d564f87f61212b26c35b0c621d4ab25c7591d0238946088e0308e60ef426a92f51fb959262e192a2ac6716f4b194c158b862b6c95e4bfb982a1b2c36686c917f54e2e02f938a9bf7135c2698dfaac63135cb18564789a62fc26e9c5690ae64cf46e95125a24a1b343648c18ac8b591436586cd17f9591660b86d31c5d590e34c876eac830504af9563f8a3a1dba607c6c90d9a303ab1ed5b72c770e1c1c88cd6ac7319f433d9637898e10cab1ac24104c158ce2c19622abd71dd4af5449b89ae022424d563189a6382a70fc4d51c01301e3ba8c071b72387c19284d71d9d58b63408650a24b3a1c3688c169c5b1e241d49124982b58b471686d3182958be1fd8488ac5b1b3c3688bf8ac5714fcb14c87310f9589e3ad93aaa4fb49f494984431f5d58961db83bd17b9588e0a08532ac4321cc9a8561f8ad215cc6f8561d89f2163ab0dc3bd17b15866186872eac2f0edc1de8be0ac2b18dc3a955b7ab6e3712b09c3831b7958462de89faac0f1d34b03560f974a0ee4629560d875a0c54160560b89a617eab04c3551e51581e136867ea7571d549d5444b88ba115c225926ca85f1604a1756058db618ac34b864cac0716d44fd56018b6a13f402c80550a6153d636d94f4ab931b6cae455ff86aa1d4aaa1d5430581579636d95e4a7771b749dd55f98b7657e2afec4f72bf713d472b55f9835e0eb2afbc4112aa157be340876aab83101caf74b1fab822c2c1dc8b1eabeb0edc1df83bd162157ce10f81e2abe30e1c67b55ef8afe1552aa1c6312a8557b625b8486abd713dca5352d7870e2eea5dcc38717710d8e1b192d6abd30ee446555e7871e36f2af2c487091212dc26193bb29e924be29e8fd690af1e0c42b8adf125d578e00f93acabc30e1c5d855df91b2228c32f55dd8eb630aaaedc57318bd57663ab8cdb19a61b3474454a78eae529aaebc1670aad575699383ecaba70e0c6cc55d18716312aae7c05101455736116861890a316dc42855cb89ea1452238c40708e1572634e872cab8f0e1c5da54f5806a0084a7a55c58d9a1b2c5ce449d81121272ae1c0fd067157061e083bb173156fe1db83bd17a556f604482daa73702249cd54f588120feca7a55bb883a194aadcc0510139567eacf8da6ab6f0e0c69655b587063402ad9c387199d56c6625838b184156be31586970c9d553625b954cab5b1a5c84955ab896e1212aaec6cb2ab956a62b285711be14fee9fd851aab4f04ac54a55a589a651aaad1c35528b9568620084bf0909567e1c18d0eab3b0e24618559b83fa06baaccc3b5164152d61c78dce89e317f42788768a7eb) (ReplayFast.packedGroup 6 0x1ac43ac8699180a1dec1de83b72b7e58945d88bd117aa2f6c5e79495068e13d43b286230822226a602c1a10d622f5ca1b85b717f606a4a9083d50eb20e3c6028773180e30340ef94951afe159c6cd4c0d89ae134c6c54c05870a336a5ebc4ed07aa1ac40d08bd70ed52fe62e0855c97ef11cc96485930e8e17045eeca730d4d2f5e340869d0d322fec2738bdd077a0edcadf962517a22f3c96b8bd697bb2fec3ac8bdd0ee6225c45c8bf92aae2fdc6db8c0d1b052fde5fb8dfb0e2a4b0c3718c0497f31d643b988e1113a555c5fc8c0708e6135c547941906462f6a603c385199d2fe63b9889711722fdc26b8e2297ef2fe45f18c0d17ed2fe619292c30e2e13643718dd697bb0cec5ee8775180e39ca5eecbfb0eb254cc5fc8d9517ba58c4b254bf997f6225c45c8bf92c62388e193941897f32fe4b388dd89c3f1044a534dff88e62a3a606c6e32b152fd619287168d630f24276876b2c360f545fa87590d021a7434c8c0d1c3e388c3588773112e22e4a0c871709aa1b8c6ff4e239b220e2467c4e1f9b860e0c1ea8d2a981b1a74273833b181a388c6e08e7d1c020c9470f84d51d9d22de44588b69c3f2fd46068e231cfa0c8c3408e1f28311ac6191832717b113b60d084ed0b6e06a4a1b8bfb0d62546ca898c7d191632a45d68cb3196a135c3b9952107924f2c62d83b903bd544e0d084ed035250dc358951b17f64bec2db95132a420f541e4966d2b0215bca9d85c12a921dccab395b109ae587c0ef85fb0d02594444784f510ca14542898123081a59ec0f080510ca154ee0d485b70b5616b43a888572a85544e1e495830d630f243ac81a109da50dc0d485b72ae25914b0b95132a420f54acf956d0d62373c6cc8db30ee6135c2b081de8d6313b40d481a1286e55c4b2296172a2616dc3ac952107aa567cab695b509ae54ec3b981df0ac2553a0efc897111e06a42db946b0bf6081c2e081df10161ac42d6553baae20f54a9d556daada37424a0c5fb111e21944a05513aae2544aac6c4c10909550e1d683152a8555c627681a90b6e0684a9089fb07aa58ecac683912ae20ef4af055718ade2fec3ac95712b66135c1c394150ee651ac10381dd1762048caec55d18eba1e8498f55c788224c7aae2c5032c71559eab38c58ab5f17042fd558387aa55a2a89c3d52b6d20c611e965a8f171e2c41852bb8c561942712c6db2b5d302e36d865489db13b432081a11cb60f545dc8c0b18fa31b46458ca1196613dc95d4c0b89da06841ea8bb91cb6302c7128c2707160f246284e258c823894a898c1f07160f24624551389ee10445de95eb08e60f24b1f4e2598420f24ae84c0b89da06841ea83c92b052ee6614838d195113b61ea81a12cae13b4712877f077a2ee46058c1717fa2fcc96bc4f708e639fe2b68bbd8822134c73f4bb9877a2ee42b783bd0efe571c1c384f717662ef495dc41109a611cc73fc513093239a642988689c4b0684b2b84ed1c4a39a469283c92c2539a6b228e692576576c2b68e7ea57757ac2088cf11cff0f241c18d8c9cd334041e495d29c4b38941c3839107923352712ce252b8a15bcaf5838708220f241c88ccc9c4b57c4ae287750ade1d644618897070e57ac3cf88d3176a3384206935919f6581467f84d90d1e4b0c1e48cce89db4b5c7348bf50eb24aec7128e03235e39b473f84ed08224b74a8985c11fd54aee7348bf52575595e0d096571a1e0e0c1e48da6acaf0e1c1e49656ab8b0e1ca3bd4770da61b2c5de547799fa1b345da52d7877a4b5c60852bba8ee1d64465886b070e33e467492bb1a391906ae28641175159f627b8590acf707740f080ed013d59ce2399550acd713dc9645543aa860b04b30c01f006a1072734c7750ee639a2b2ec73f294d2fd6b2e86cb0d9a2fd2b2ece230da63032517c5e7145d595e1c88cd0ac9b585c62d83b9175939ee1c68395183913b6b3387591a5a304473d91af1cfe0d1c1de84ecac970c8ca0c55db9a5a15b46785477870e15bc6ef533f82da155a97dc74f0c62583271ace351b3d49563458c66a35f39b427b8e469cb7396c6368ca90ada322a72dce5b24aa576a72dcc650ae2320a71ac5731afd377e683857119d12f2e1c2965c86b701940338188834b0d6ca3b8ddf034929d695491af0bee4ac21adcbcb14ea0d6a6f1c1dd28ae06125e5ce351c8e15ac6f14a758aca15c46f6452780ce01940c3435b9c06158c72d41a59c76159c6f441a18b7a06841ad85268343593499e85270b7a06944fd81a1081a2fec53a96732cde4cfc1e4818d25f6595cb3a8bcb19663284b308c9697970f24b2b8bfb07aa59b4b25966a94eb32646478c75194a32a46538c65179611cc3ae856b09aa29d424c41a58b7a0692b25cdb50d1e592ab3ac4d709b2317299fc5bd02824cfca4b81e0a5f731cc63884f925f559ceb3985730ace325ab39cc6d2c6715a463052fb98f231f4b3992fb2b8a1d5496c4527ac66149ab2bcc9518f6327c6588c6b08e6134c60a5653a772170c56d5623890e2b7e2608ade8a4f59342de96570a4d587e3b488db112a17ec26b8cb10ee6587a293d33d0a4d587e617961f2cc9149e2de96230a4e594ab35d66f0ed24eac469963f10f65944b3592bd08e659ce5ce83b9189559ae5d183b918a159465d083b9189d588e2de855f2c45149e2de89fb03420f241ea85272ca1))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c13955f1829638b2a46c4d30c0138b6554836f06a200da70ece2d1c39394e289950509ea394a96bc6cb25ad38d628383590ea51966a46865918fd04e62de92c5006e04e429642139cb60e4471a41e183c607841099360abd3059caeb855b0a0a10d2aabd5571b4d576e09f8370ab834f242c3559dabb6343a71ace351b1a369c2b68dc49c6b38d42b8856f1b091ee603187b8aaaf0e3c6454f899f120a7c14d828b1ebd553e08981150ea550a665786871969480634c867c9cd71a4c6c64e678b6e16a2720c349068e330a71fc5c3113538f608c85589c5b0e3c1c98dc49c3b32a41ca8c52979713545e54e1189a656726fdcecd2831085610a80d3012e48026fbc50b0b552f2e3679418977b1b3c9d548118d2631b2405ce7b179506a631686d905721afc40881a90b6e1e1c4054811a85218b436c82b90d7e1b0c26184832c1e0fec329864d04b60f54408869d17952046af8862d0db20ae435f86c30986120c20383fb0c9a0f54340865304b6093c01480352c1e4bb4a14808508d61b8438387012bd21d4c1388097068a0bdc18f948f01f21e142de8bcb1bee1db42af8dfb1c2238b438d8c15117223044088895075217ec0ed85c10246570470e83670efe0edc6c78d9b1b522ef46c04e2d89b259d426b8ce1070635f2708d55704b631641c48c2e9bf71dd41a28dfb2aae553c708871b117220441d481db02460d9c1db838519ad38766128389189d38463ac86cf09aa36141db88bc9bf7328c6328c83185231d4b0b8ca69bef1a0420383fb25da37dc3b6855f1c223874aab8e3d1bf61c6c45c88c110ca22542fd85c11c5a57040ed81230a2a0e0c6d44dfb89b237ec6ea4e3d871e335270ecc2707123142708cc810eb238446828e411b3a38fc6fd86cf076e099c75d94189bef399c6fb8e6b1a3a38f470e961784ce104426a9206ab3b10442b6927a97972f2cace561398b60c9c65a560fa85218b436c82b90d7e1b0c261848307f6194c12d83d51cf70e4c73d55e98e0e0f6406954298db235dc15c862d0db21b0c35f84c32bd202142418029078b0f14a1455f18db25022af4c09706620bdaad4c509090938de64a856b18d538cead48de50ad638da6f5cd7f0ad6366a6f0cde10ae215946f54de19c6615ac6f04f13a20e3c4c2249102abc350240d054b5a96a32caaecc3f9086d574e27184e528e956fe1c58bb49b5313dc27a8da8ab6f17747f554b7844252daaa2c6e32a8939ce73988e08dff16ec37f8788ab6b13dc27c8e3aa1df43bc96444758ea618d423a55b3991e15ac63242a5854a2342ad8c5c108d6163aa2ec50528b956be0919444ab3f56dc654558b8df2560e7f5872f26061cb2417c82f0f5d56062f68788aae321bc4684c7389f231cc2c853bda77a1262aaad61b2c1d553e6c8838319f1550e0c681dca927135ca3552fb8282160c2965279a926583276ac6e317d93b2e31187630dc61986133866098e758a42a04c6f898217ba607c4c308e2122a4a0d0ef0d4d226601a850c912711cc24c4857813610ea358c41124f649e4247904c8b17135424c41df863620620e7c64d00b209820d0c1a10d62073c0d4858b03be4b6464141df8b16073c35881a118e616dc4fd8c8903524bec1ea83c92a42308c6268c7f0f0a1d9442b85c103be19662b38c5e83bf31bc26b8b9f064a0ee464387730d9a077c2fd87391122224c439879f0a7e4b0c38c841f0d02196437086791909162e0e785b703521ac42c58c7311325484aaa8c649133162c0e785b718e627ec3588ca5181e1dcc0d483c92a42583c64784f518ea529c2088c648b171ac42c58c731752073c2db89fb19621b443ab81a918f20f24a9084d718ae58fc6498785064a158442b85c1128217ec091889903ba20b410383e88b1731cc0e785b703521ac4a90948d0b6e27ec0d483c92a421e1442b85c11d96162c5ce8bab1742135c27a85fb111e219428984111735162e32087730eae16dc0d483b90b16077c752886b040e07740919445192a135c6384ecb9896316462784d709ea17ec44788650a2610446244c73839e06a496c48578b6e06a442b85ac8b171dcc36695e889db0e2468741cf8b16073c9b784ec9747033c27441cf8b1627ec0d0834f039e1b6caa1458b83421ac45fd934909da59bc1ea858b194a326463a8c83194e13dc3ab83c9174a314cab884d518c9162e1e4966f17f6162c63c8ba9190e32c462b963f09ae0c943ab88972832537c44786810dc21dbc3c4855f2b5d162eb11966f17f62e8c6408c4d173e31bc644832508e6135c2c58ed51d96523c07e80d1067d162e63784d708e631345cf83250772225c4708a992ae2506462f888f265e227422b8bf70b1617ea5d1d66f17f61d5caa78c731746327c62884d729be1b8c9da8c9aaa9f59bc5fd954f2b02312c1c48c20ab0313dc3ab84d725ae31245cd95718772537c96e956d8dc2559e2e08788aa9f2fec63d92d718d5552628292deaa7708f49855533871a2ec23bdc77b0bf5537e19283b929bd544e3bd860095b72b6c2c754958982121aa1bc3230e2d4f2e2828752839f073c1b65345864a22f296cc34f26364c2a73ed2d92cf939ce9978590980f0524602c25f06dd1ac61b086b097af135cb23489b8822134c2b693452a091ac61e486b08ef7225446046b189da1dac5eb85b70352548427681a107aa) (q (ReplayFast.packedGroup 6 0x273c573838d26fd273e315806b00d248023fed4390dc22b8c035806900ca2b64343956715ce50543b5876d144e0f344e787fd0ec64d2c2c18aab12ee294454884211ec6482c33284552a06227aab3c395071a57d45135439a872559c573838d2beb0f344e75567aace145aa50c6df2942194a2ccc6d90b3150e65139415871e0e244c7937f9a8a273a9bdc5c12d6d4bee36a96d4a0a316f497d4b1fabea2c7a81fc6b926f52b1e06c8ac69cab16ccb6d41a78b6e069a37dc6df0df534862da94389a2f16e472a4d0b80be4dfa565c05f20a1231e22a803d00e1000e5658449261a231c0098003207d279e03c89e699b7012c41449d986620cac06948eb8b665c4a2bdc57b0edd20b612d82fa8b23164441689db13b223ac67e8cdb19d933f69c683d1079e12f469780d299b723ac2378d370b22345c3ae856b1a42160468589db13b2336c69a957711a633f443295c69a5f03f41f64d21905a23ac2c889db13b234842f097109a430f44b8a80f72a51336e27184e52e2923ae23797191a6d164641689db13b234bc9c68d172e1e164430d861f0bae178c2f085810b0a34846858d3719da13e43ae971711a655dc69a95d52e3116462c88d2f271a20b44ed89d911d62d16301878891d70f441f6861d2a52178407a97148b23164461694152e351646697938d1a2e16cc69084f90b72342cb878ced2e2e234c2c885850c0634dc3ae8cda8b235c3c2dc8d0b1a5e4e3468b85b31a4213e4676965f10c64cbc67e85bb168a20b430e85c10bc617842c89529090e064c8059721198e1ac40c2930b11d65c8e02b841cae4305bcb8ec16b06a60db2b87cd2f271a20b42af861f0b725c3c3b68d36ae3711bc69b571790ca597e289841119f934be41687870c3618742dc8ced0abe16142be8d0b19fa34dc68b84110eba4c7c43588db19b71da49ac868f1a5e3fac69a482d93b627644168cdb0f1207dc18e971b1a6e597c2c28616acbf03ec9d34cdb93b627642f0965f045e336ab2fd7171a6a5c7469b87550bba345c2eb8d2109f217842f189db13b208841158b4501a60eecb2f819307ae331ab2fcd212cbe17042c8888111965c7e3678cfcae3b182c3b65717ae2e18342f089db13b21e1c57b86db0e615c5e4ed89d90f1223b418e9716845f08bcb8a551f8b02547ab8dc22d2e330e5466d46fd8eee0ed444b42258dfa0892416c22d0b72342c3ab8cfd0b762d142d9965f0c0e081c66d83bb2e3223b469a86cf0f0220b419383e8ae33181ca0289db13b25c5e0fb822b01a52ef63418bbcae2b0f441e780d2ab9b1604ae657138bae186ab88c4bd0f1117f610485fcae1f342c2b28d16ae1b5c3474386cf1c5d5c3636486cb1c615c2e17d82f906560b1ab84c6bf127e19fab83c081010a16bab4fce9f1f265a7c7db570582d21564b528556ae07587c46e570182be0e02075c0eb013d58f631784190c9955a6b1e9568adff1954327862f08391e662db8798adfb13dc28c56fb803200a420e559d84460fb26efcddf2b3957c620d95f0adf34b14b49450189fa14049b0569b843a3a6a37dc63104aa193a378c6f10df60b1a3ccc7992d3600daaaec4732ab9569631895a4adef02e406584e8adeb141420556f39906541464c56f185f20bec19682c6acff097cb3f56ef8c92102ab76c39507263122b75c38f18f95ba61c98c4aadcf579c65056e584c25b8e11d935aadc30e4c62856d18dee5b4439842d7854e0b5ab6fc68b1b0d5b761d78b969bd737ac2b285711b015b6e2ea9440adb3121cb639696adaf1b6ca0444ff883213fc29856d58de21afa3a0c741073d5b0e1c48bc0ad7f020404183acad7b1b3469b55a58db65af297ac13d00b547262698e7f09321d1497a50378da6569216ac6db0ca6015c16a501b810a5b0a16ac6db2d7e56ea165c2cb2462410c16791ce8597406c16582d5206d406e80d82cd239137de05b80c30671069e0d38df6ada7140c3a956c781a25b1ab68c30b06221afab67caf913fd5b3618582bead970a9c1ce4ba381762e8ab2bc62d0c9e595cb64c0590c994efe06693bead8f02fc19c4e8d80863a320e7c74f047e073a966c2a725995b160fe9360a3b300c48ec56c387f600dab60c4890c5e5afe1fd8652ad7b007c01a95baad77055c0058844ad730ccc17d56b7895a0672b2cd6591a39505e1d89416ad6b0c5416356b3ad022eb2b58c6a505595abe2038482ad2b1d441b652cf8eae4b3a6efcddf0ae65a52aa4c8dd2a915ab61d681d10f095aae1c78caeaa371d64a8d56a9a6b65a9e18c8272ad4b131421a56a38a7a279ab50c2a705b5491e7c2924708864932b4fc4411f395a6e2db850b034e5a6cb4ed58d0b5d5a6e2db8e670b5612140d39308abf756d4afd8e42ad33068c2d55697aa9a121ab4acce319d215bc67856258e665894397567fa5be5944b3f5693ac3e1d4a9f5c68d27d55a4636982dcad1f2274354568d87f22812b45c3f92ca15a2664b9687871e36cab42c3950726313ab41c393072a3132b40cc47054e32cab3fc13706d959c6a72864eacb7193c3a7862f0c620dbc09b8036acaf18b436193c30c9d59461a88353006d57c620c95f0ac3f0d5cb0f564780a64f52b1fc203031158ee2a38752ac63140c7335625897a13a2b0fc359006d586e25d84e8a1bb47d429e90dc9e233e0429e8f10ac2f3c7429e8fa0ac1f) (ReplayFast.packedGroup 6 0x57bc5818b091416257c19182a71ee15fae4d497e9871e28eaa5dc2610e9e193a534ca69161141debf497eb07921a04bf593ed0ed652ea51fca3f20ed5f9603f80832fc95fae06180c113ae0f7abf4c0c3005a1a041388b8eafcf0244bf2c6df05ed5f8e06180c101220f7abf0c38f13515f7e05b87d6afbb0d54b5f57db9eba1a947b757d983760832bebc1ed020e14f4471883b261a055a9f6c08301024fb23ecc8e30fb2067abccc6332f315f5628185b0afa700d4019835eafa318b401982b906ba166429c83ad098606ac24155378dbe106ca9b4f7785723ddcbe7c2f92f9b03bc04e57cb8bce1e2245ec7550d0622f2be4c67f260a1af2be3c3851a355f169fc8180af8717dc0f5820eaf83535404857bf845a161ab43c3932d0d554e1c99552af7b089c30c57bb81c6231abdcc5ed11d95ece27297b2af6f4fe40c557b5a7f2060abd9c22b0c3d5ec6457855caf5f1b6431986be8cc31d8c33055c98d3a1b6cae4977d0e5d5eb6b9495310e5d5eae04b82faaf531354a0c57a78cfe5e841bc8752af4b16c47d3855caf470c649b68271048a0daabd0c31910315e7e20385a109155e76aa7803685af0ecc16b52778d4211cc2449276af371b8438a57998e0219e2bcbc04f01455e561a8836aaf271b7c12d8efeaf231b7c3275703ae0600daac1c6f90d2e1b6cac1578f8e021e22bc6c4c90982423abc5c7010cf55e2628196aeaf0f11944209504aa8b1a14aa2549785a21b7ca4b578580ba017c0318f14af0707b40f38f08a31b038c06f918caf0313ecbbfc1670ab15df69818788a6431d742e19320aef7160429948338b6616ec0d744178f060bda075c3f308ee20cc20b4047808e03aa9eac05127a95de6171833a958713ec561577780ae14aa996d03509ea4cb247ac4f911e95dd60b38186a5f718cc97d55258e465492bb9c5bd0a615dc60e081b91fe15dbe11d837f2edb0c64138576b862e0b1abb4c4b9087147fe8ff829b052a0a2c8d951ffaed209f414691feaed3474414191c091ef1dcc47b57678c2e03ec30c57658eae225a7facff5037e06e48034ff59fea07048935077a0ee3f3a838d0711f8d5d8e07b9761a5c6423601092f0a0fb3f5483e81bb2119420683a81bb210941de84381bb20ed41c683881bb21015d7e0259634a8571b44a0c4ab38d4a2972108c0d903822acca158210aebb00ec038575b889a47eabacc249057d5d5e26089b2aeab090c3368272aea709249925751870a2ecaba7c03900e15d363af875d19c95d2e05d80cf09d55d2608d816aae8f16e42c0861eae8b0d2c1cf5743883200daba0c07b00f23fcab9fc4a90966414ab9dc03500665ceab9ec0f507d95cee1af83fea76f07a49db8154ae73012c13086df0c995cde1c4838518a5504e0739412ae6b18ac34c864eae67090c1898270ae6303d41868340ae5f12fc200843aae5b0d3402a836ca45b111491649858dae2612b95c6dd05e916ae2d985d70b555ca618d8276ae4f5c9c667839118415c9e1c5838718955c9618f871cae4316d4a904cfd845a177467e861cae37059c0c4571789461372b89d651006e04cc1b6570f8d021dac5fe869517c55bee31a84310cf95b8e1a696e32d5156feadf8bd0adb7093c3fa56b78f12179cb18c4c1090556be3a885568f8b1f1432f5567a58a14aaab0d54d0dea1af2a8bc5070ab153beab086a6a873016480d53e98bce58c29eec561116639a481a53d7895a129c25a92a481d303a49ee53578cde4ba2900c261268e4c926b6c23b04e12a6e2588848943703dc032820527d10b0e25583f70845092e16182bf04961af250ac117156927760f893d68f972acc3e588cc932703dc304961a930b18b435f47a18de61cba233c4670f4226144c983cd2871264e4c284670f420e3c51b49858726119a4bfc6f30d7d25e62da95168f43119c4bc87a1070a27123d0c7fd08ce145c2e0876d0b061dac3c489770f4225e44bf86e10d0201ac032838f070a26bcab388690f3e273c34e89d30fa22774210871b05323e6a4bfc385136925e623383cd12f20e3c5074979879a119c28b876d0b061dac2e087890f4225e41c78a2092f301a403389770a2e01ac032838f2df625e4789853d153525e62088a148f430e144df83cd071e286a233c7a112fe1f742338961071a26924b9c06700ca5ada3d0c50f08ce019c032802500321e843b593570b0e48023d0c973130a119c4b087650d021e8428b85c10f121b844bb8979081a4c7c4e78869132653bc4518a5184ce19923d0c7fd130a158428789a50f4256ba4bcc06b00d2019c032851712f22942233c985079a25ac1ca89a50a2e1dac3b685830b821e244bb855f12e625fcb7d897908ce4c7c420c8651081119e340806b00d2019c03289791e2614f46b6846692f310444bc55af930a1ff403380650b0e25fcad7818695331b3c54c56d58d721212b5bc21f02820602b2fc1932771042608481030a2957d61a483b1073d559e0338065288a048c0958181043e23faa81c6d70f0952ce221927ea8730e144f054158b6a1e129d4c57327524d629bfc12b0a3548060c48187043e053a573c06b00ce140c2f3855c8ffb559c573936f0ff92b8e27a8ad9a9661da2555c53d00052a462db809c944f1bcc4ff498f8dba0ccc39747fd944e263c3fe8393139e2b9a528cf1306ea14f49014a278ffa))) (q (ReplayFast.packedGroup 6 0x8c9f681d5102a25542ff879903920c7c3aa82d71432242404489e5142d0b5e9f688150a321d5447088c327462024a76891505ae022435142d7a7da241448f838b05ae5b6c4814915a7da29dc4f78ff705ae4b0412787f513791a8e9f68519102a53b43aa88c310120b7412782d927da1fd41c589db054e26b22ffc13f26a62b1491e41c98a4217fc35188fd0392420c48a48fda106252a351d083144907262ff895529da420c28c875503aa008c9f6881511961f9c461880911c24e8c4fb8a6d01121a8c0e481232fca4b0416d89cb049e4b42351c02327da01fc04194ed2fca0f9c81645ffa0f207544aa802327da205428c87550a42225c44780c1016e08c403f808311fa17fc5388a2b29ee27e404482a7205a0f9c80145ff8046075429093ed102a255428c8755112e223c35188fd00fe020c34085ff041228644f28089052240b22ffc8150bfd23f628c89452e1e24dc4a7856f0412523449e46a38046075429093ed102a255428c8755112e223c34086a3128a24dc47c894f0ade082449086008d47008c0ea852127da20544aa85190eaa230c404868111fa246435185ff8bfe2486266941a8bff1d5444b888f010a02042ff946b0b822abcbea94c29233008c9f681d512aa205428c87550a42230c40494ed1212241448f832105ad23f653894f713f2246404496a08d47082450c89e52b79148601183cd0a410756011851915a207543514813a9da2972351c51915da0e5451a41d5928e53b45fd93ed140214642908a310fea4d4c09186a303aa1e6440986911539204e3aa84f50aca2a523ccd3ed126224141d988f88d470d3428194bd2dc5075628c86911571008e03f802b00360204351802303aa053c4ac892a83ab0e6c3518123131a050448a81d514da0efc28c875529da2b243b986cb11fa093c40983bf070e1e644e548fd8736146471288fc8f330d9c1c88349144a0f0c4fb41d5873625f2011c6a30a3200ac00d81d50046053c1cd8ad08047075428c8221043e2484524851929da1a4401141d58d461e640ea89fa924325a44c647998d46048c28c802b0036053c1cd898d130624541df8a6d040e14644a58955011207243f48387139626243aa80c1016e08c41e188150f011a8e35189910f322b1406080b7161208c23ccc7990b6627ea3ccc51929da2bb44d18023045a0e4451a402394fa2bfc365877307362a74103875515ca15bc0118ab909ea0e4451a821f12420efcad3402394fa2bfc365877300460214017801b005a020428187990b6224842e083bf1d492c261e48b0894031ddc3b98a00961301fc04183eb079a5f9a562c07f0102519a557cac50aca15bc5574ac5951215a454949918a321a545274989845a25a24c1d4d512d125f6568851892d30e4451246a38d4624ae4c68519070e272c1c883cd144923f65628689149d1a8e03f808103b614643aa839b1d1253b483e88fd130626748398b09299e1a8c2b289888d471a8c3b9839b1306420ca678991131213d4495896f07765404a53848d12f924aea6a892b054e0f244b4507d87261462744c39b00fe02040ed85190eaa53b457689a315fe248454e83bf0ee641cc584812b0d46420ca678ae51d122ae2568cad10d1e293a83cc5190d2a2432518d34f0a4127969f689e529da251c51882a7126d3fce1538ff29fef27bc1538a769fe7021403f8083010202248198ff308e6064c5004931a7da0f041da894712613e96897907c9613021403f808121122c2489581c11ff12c26042807f0102422483c4aed8d221462524c5190d22268a502c07f010650b24aad4bf12aa5c3a2bdcaed1fed14869f689c68a3357bc2908a050b7a249c3c18a8307362b5c2bd8aeb0a32031405b808500fe00bc0408a65086a10cc27484d3149215e4581847322be4a8482c8457037e49dc29490b6940b57bc541852107362b5c2bd8aeb0a320314042807f005e02045028a650866134c2bc933d25d6249ca768b0308e6457c950905908c606ec7d28179234d281605b94108a431484af78519018a00bc53284351fd61a4c58445218a4228124a0c4730d9625042c74521abde53b45818aa30af61464340923f0df2148291fd4b916122bac06280b7010a00bc0418a65086613bc2b684d90a9248fc95586a5254152e605b86db28221cb22bdc519018a00bc34094b90af610caa5cc519140a41fc29051218b7227ea83fc0c5005e1be49c68432940b1464017801b005a00ac5024a03810a020c50150778e9e19e2837c2d7054e5a3c402444f8d02113ca6c4fffa97241ba534cfff224206fc83f4519853e030c016868129da41dc28c97e104e629a4bee936f1606282cbf791ff2fd2251c1a6881b12be249c153838102de05cc83957e9803600b44d4826129aa5fa2bf7c5192fc21a0401680c304e63e22534c51914d15f964fb82a715915f86340876b2fca28ec05b80c30672251cbf057ed837e4002bf2c3cd20ed29a6340876b14d1146634085190ed61486584869314c9146683b86812fca0c7ca7680c3016e006c01686db2c0a3894206824f2fda0ce4130876b07860d34581895f14160db436682d70246201c3c294bd10ce1484279851915455fb64a394d52bde5faabf2d7df00fe020cbf286db1c4a0bdca76801b010600b4130936f27da2c0c505895f054e0a6c7b857e5afbe53b404197dd2fca) (q (ReplayFast.packedGroup 6 0x13495d5089a93241fe1498fc4854703e4151507d81c65f0a83cc06906fa1d4c1ff811b258a14324fcc31901ee029c7e181e92fbe4d949788a1b1f9a007c7eb83f104e614f432b89f892ab029c7e181e9052a09f414697df1fb23f1c7e58f01063203d415892f11f9a25541b9801f07e209cc32b85a71fa6286c7eb853d13f353c40ad45a792ae0de43a98f011f9a0fc41b9831912aa03d40538fc32fbe07a40328477087a3f44212883b261a056c0aa85a70a7a5194b9883391fae07fc2608838814f029c7ec80f3052a4e1c7e246b393f23f1a053c6b3014e3f3a359c0f313f23f1c8468ace814f029c7ed80f320f21acc7e55079863a0fac9e25073813610d24fcc0f313f1057638994ca801b002c006815c8b8f1c4c2e3505b9fb6034405e84a9096612d42578fd31f9e3f5c7e8843120b618cc97d946f0baa13ba82dc5e7262d400e3368fd9017e02ec05e80b720063b8456482911f95400e33682971fb13fde29e8ea58f0e3f5a744c0fd1fa6128c25284a709523f447e78fd71fb610042a996369ad703d477080fd1fa602f41448fc71d1235ac1394e8981ea3b841448fc7017a3a947e78e8904e53a9607c8fc301ea3b840f4807b00ba03f47e980d50892000c29e975d1fae1e94422830714d93a2601a80bf086935ae25184a5094e3f447e78fd7132e5cba619c0f713f34e1c4fc4b09809627e257fc85d10b21f3cb5d4aeda70e4bc47e2802115cb2b3c568c27d1f8d2b3e337945908692b2603280f501a5285682e8a14958b0a247e34a7782ee29da55cc301060a3f2c9f28fc894fb12c42598a6d1fad29de0b98a7d14ee3f4a53ec167094a128c7e793051fa129de53b80f7031529de0c5816702c6019c25097611f9e12ac2598fd11fb602140698a7186360c447e38a6185063f2a512cab51f8124561ff945e88ef11dc21e8fcd1e023f2c14686491f8911de0738063094601f423b8fcb1492298442e939303d607a47eb8fbf122a252c50b49158e2629b223bc0e707ee128c03280f51e0251cc5128fd708ee07a40f38fbf1f8205dc0408fd524b248b47ed885d271e0b0c21285350cba515c372c37f1f8d11de5128fd71e0251cc7e680e707ee018c251807d14e2109441b938f108e21749c98477122a1b945364a7181ea195c9c392f11f8a007c13e95091f8d2896780947301ce128c2fb84db10ba4e3c5124a6d8f0e3f6a530c4a307ee4e3c2128a358cae0a347e29387017a524439e46e780fa111c7ec843d1f9a3c047e58a490dce3f0c07384a500c607ac4228a3494930bf417f830106063f247e397551fb528d63738fc30bee07ac21e8fcd1e023f2c0738a318fd628ae1f3820e944b0b0c29e85371f7e285e0bb8fd4925f49644974955896228ac7eb48499092285a359c6b30e7b0a0c7e346b3814e3f6c18d866d29220f4e1468fc4814f1acc0b98fbf014e3f2c1418fc702fe3f5425980f31d6e3f3421f884910764e3c986885d0e7a0dcc18c83d28e7b01940ac815b28ca07940f880811fae0c6450d80d31fa613044aa80e8814f1acc2598f011f9a05fc7ea843f109220ec41e938f261a1fdc42e80a71f8e0c2432e837504d200440ac40a79e023f3407980a706e60ac2053c0f30e7a056c7e081e5014e07c404093e31fae0fac26084bb2e623f447e9870f12291bc69f186e994263f1a359ca250a761aca373c449088a3b84359c17f1fa90f4e56792f08563578c97842ad860e0ab415886e886275274b99806906160dfc18986b31f7d0c4e3e988b12e66527432b8243062602ec1e98205068252147eb870f0de21a847ed84b50dcd1ace35983730b4e0d0451a81fd146128d69c0978d11d9169e1b983cb07d60f0c7e185a703d251940aa4a31a6ee3f02515c4ab094a3f447e98085143528960b98fbe90bf22c442f4a1985323b8250bd3651f99284e9f989f984fa3f124fbc65d07e212cc21549ef8dbe3be24f2c09703c5276e2969307287d272e069822511da12ec39849bd937a3e4c224927a937b10f42218fac92fb1dcc4be49ad89f65ec24d1c98307660ee461945458a8a1d4a4cbc54f048d26466d38b690256316a4c4c5b72d31260e1db83bd07622f0a4bec7750eee35aa4b4d473215925664aa90b709263f4a4aac497091a3f424a7c1e90a76056a4a5c4a50bf211142704945804210d249bc1031a1524c62f088ec9257059c2c34921891a2454352885b108e11da48cc057029d2456246971692135274a4c82f8920b0eeca8049038f7a2b2c009842291fb23f48e0829f1e8d23f614982951ed923e60fe83ac9057086430e481584321862409c11d03591e661dc83bb16251a8e224843d1f2d1466229929085af166cbab40238046146416b869514250b5e1ca851883ab148416b402383aa1464a6a80230d2a24f2011c1d529aa1a0436d88150a321a5440989eb0a320754a6a86810db6205404886a326a61e643fa824f00461dd43aa86cd05364b32351c1d529aa1a8c28c801b005a09847128393132d205600d802d27da52ecb5f46a38d1614622ffc4730112416a290c62b0df241fc33c42d78c561be4a5c86788393052c0e441d58a3207543488a6083ab1a5428c41c98b7a59da011c02307362642011c023128e008c9f681d5102a14643aa89550a4217fc3cc81c9063e0b5c49b88f911fa225c4a7882b04120fa216bc5210a32) (ReplayFast.packedGroup 6 0x11ee37089fe815f02b417e803104e202b40578fdb060e3f241ea9484815f02b417e8101006202bc25e84c70992130c7e98fcf1fae3f4423d827906e6173c2e88fbf0a7a277498782c28ba300c405682fd08f60dfc13c45cf88921b9c770447b8e1202be05682fd005600c403780af058e3f2417f8fcb15923b8413983998cda067e14f8fd8815f00ac17e8025015a00cc00e80312cf202bc139811b8ce61d4a057c033073202b417e81010062046c285811f1f7e122c7e08fd1015e195c33b8fcf0fb23a92057c3d504f102b617e8033003a0094015806f1f8e0c041828fcb1f9202b45648ee1015e59e41d5819f242608d613f8fc4833f3f1c1848fdb1d4a3f1c1828fc906123f6c35c8fd10d4202bc1d58fc107320c047e5802b015a009457b8fc315723f4c05980b1020200cc2fb858d033e1f7c425888908f6173c1fb85352c6e3f3a057cfc706023f2c037802b05fa02b45648ee1004a2bdc7e180d315723f4c1828fc906123f6c05980a9006600c416393250d6e0cc41ef835911ba1e1c70087011fae046c85b8fbf15563f3a056cfc706123f6c2618fd1098e3f3c1fb84c91fae009455c8fd3060a3f241808fcb016602c405780ad05fa0404018870505820b1c16f839907563f147e082350b1a067c3ed87df0f26222401d85d11dc217dc54d4ab986123f6c03784bd1571380635b87528be717cc22f938d1c013fde1ab96072c291b9602f80610dca3efa619c4a9096612bc7e98fcf1fa202144644b0985be41fa51ec0fd25e228f4568cb091f8d28f607e92f100424e247e282b1159e0dfc7e7899392aa3efa45fc311274d1eb606f8070800f11242598063060e01ec00381f103d63efc7e1830f0f2a1eb432b88be8f5b0c3c22484b30f5a22fe07c80e3068205d43878fd50a6e17cc97784288f5b19747e3837f2a61001e259830700f61eb4003865d1325001e03d83070966018c07187c3107e21143d28449000d1eb603180e30f8620fc42287a50892195c003c007117d1e561f080e307d63f0c0f5879520f91bbe186833d094a13044238fd127b220f445887ad1f920c1c35286ee9427168cbd347ad89823f449ec883f0f5a112407182df2eba3f12497c3072d61211e32b88471dc224bc4c9d0891f8d24be4fc884780de029c7e197df08ee3f4426093e315923f1c1888846915b029c7e184771fa21304042806f146a3f2c07a93e30e463f1c423c65d1fb50a469c382911f891c469f181e51f8d0a1e07b84bb00de0a1c7e597df27c616266198fc6884b2b2c2114287a7120f4a140c0a7050210947ec808b01ee264c1438184811700840398fcb1492029c7e180e508023f4403e83f91f9a100c019806f1fa6256425187111faa17e422884db147a216c42c8847108a022c0f481e70b123efc7e0941f0aa605acad196c48e235154337873c884b0a0401092f306250a1e2a99760850313140538fc32d4a10cc29a85490aa63f547df82811f8e19dc3378fdb1fb2008c14384250e223f4a212c4a908490a1e03782fd06060a1a388c0f726ca4e1c95d442583d2017c07185f90e22117457f84e08503131421985531f7e153c29a96a500de30cc7e9828101c607947ec866b0cce3f6c18489e71f820ea408e88ac850f2b247e5428198663f4c2548fdb298a3f640f2c281050e3f149f98fca80df24bc7e980e303ca3f0c2128ee104023efc1028fd70bee07f4a32806f1f8e0dd49db83e714263f2a359c54d1f7d07960378fc70d6627e2071c0e301ce079254dc0a71f8527e61448ee0925f109477093891f8a01bc56848e3850a3f1a212c06f1589080e12482c683f3039407081e59f86029c77041638cde09ca037c1e5017603340fc8fbf040607d47eb8fc300de058c13b8d6d1f8a05dc7ea8ff7052a17d47ed8fd9096a3adc3378fcd15363f3a0b1c1f902c63efa0fcc42503f201ba212c0cd04e2007c05d92f100dd07e60fc865711c619b43378fdb1f9e12cc05d8eb71f9a0dcc21289f91fa5109625983f1087a109441d81fd040a4c34a3289dd1fad238e13683cb9fb24234189c29b1f9507e605d80cd27dd01be0668ee100de524483f406f80de08047df406f91d23f643368fdb0cde3f3c25986691dc20f2c0378fd703f20c4a1e5cee1019a09c411d907e862724bc7e1406f9f9e14f47ed865703ca033c05d837302b61f5441f88e31ad610ac7e8806f07de003c0098d0b06060c1c7e58fc9090a0f2c18997a6a0074c3c0ad4ff7819a058c6b682771f8a19b414a8fd8953714dc54d88878ba6221c41d4d6b8a7a10a2497cee1125e41fa4efcacb270601ec0078fc90856195ca4e492f91d23f6477080df019a277ca488fcf0cae19b47ed84b31cde19247e648e9853e3b82121c8dd086508ce10381510301054e1218fc900f608ec7e28fbf1ad60c6429e8fd7040a08cc32b892f11d23fdc7e881531fa603f41478fca9fef02fc12182450c6e00d4b0a85a128de5e7a474cfc51f7e14f47eb8233005a009c00f80d3097613047e98fd102a620de9788ee082a70fdc031803b27b223a441b81530f1d24be11d8fc5005a009c7fb8677200624bc7e74ff78a6a00d485b8ff71f9d35ae1218fc904763f1429a8035005a009c1838fdb1ad649647eb853d1f9e19dc85bc4c7087535ae1838fdb05fe3f2c8018d6aa15b08040b5508d81ea0c3413992f10096)))) (q (q (ReplayFast.packedGroup 6 0xf2c7e544259f8601bc0f581e71fae3f042608a150b4a17ba1e9c3991f9e0004037816b14ee05dc7ea80a71f860a1c7eb81eb0bea14dc1e58fcb03f20f9c10787ef271e21221e5c37f0dd10e660538fc305023f5c0f582ef2ec63f4a177c2791f9603d4576427985c629240538fc301c6000403782791f9e0f9c140820f1fae1fac25382ef260a05ac7e886e529110bbe0538fc307ce083c3f5888505020bbc7eb42e3814e3f0c2fc8a1684f305dc39e80a71f8611dc13c8fd0856307a429d842484f3029c042806500020a347e2823b270e012c01b80bd080e35b4a87818484d3029c7e184771fa205dc7df8269271e09e47e582b11f9a28d414e42b180ca0004026901b04760f4a14ec4a5087a500213cd3f312aa3f12134c1771f7e029c7e184771fa20214037831904d23f2c56480f50562516432b85a684d31fbc0538fc302ee3efc0f484a500c6038c000830307ce28ac9c9820b0bee01e40db8a251fad067e84484c51f96067c21d89972d4d067ea2a8fd508be038c01a83ef07f210047e68fd109465274b078fc91fb61c4c490419583e63f5a01dc03b0f5a3f0c14780f91f95058e07e863301a212dc19e908f05c61b120acc62d0ca5046e08d8fcb1fb2056407b8a1882b312f47e5873d00de047618d866d2051046e7ec84bd01fa1c8427540af861a02bc7e782730cae01bc1cc8fdb186639bc07180df1fa63f0c1f587bb033d02be18681631fb2423447440ad8db20bea054c1eb2911003607e88be800300cc0008fcf032a3f0408e811f001a128425984b109563f6c7eb8fd10b4a1ad4245400d801a3f5c05480e303f23f4c0ac8fca815302b47df80af1f8e02a40f48792815302b47df80af1f8e0dd40068fd714da02b47df80a90202342c0008fcf015e3f1c32e86e1001a3f5c0ca8fc1006601ec03e83a51f923f4426085a509161aec33f40af863202bc77081951f82047c019801d004a00ac018827104e65a4c33483ca815f06547e0811f023a00c43a982730cd2067a006c1951f8217040578373006200347e3831904f2047c08e811b0f1102be0068fc7063202b47df81f100023f3c29e81951f82047c08e80a9020202bc9d2807b00fa3f247e883ab290a1aec3a940af806212fc32b8272801b02bc1418fcb00023f3c1348fdb0cba0c3c0568fbf03e214f40548101097e00349d2426985063f2c0568fbf03e200047e7853d0152040418885d10f7a06547e08033006201ec03e8fc91fa2130c35c82c70356122a0cac269053a3f6c0ca8fc7005601bc18885d10fb60a747ed80ad1f7e07b403c80011f9e017c05484a10986132425e87c31fa23f5c7e9883f07ee14f42e7842284d302b47df81951f8e0dd47e5866703f206547e3826900023f3c012802b00de128425280d31fa603dc37346678fbe0a760ca8fc714c20c3c0008fcf032a3f1c32e80ad1f7e0a741ba84be853b02b47df81951f8e0dd414e44bf80023f3c0568fbf02020094015806f01aa038c0698fd3097612dc7eb91151fa1065618c819500023f3c0188319097e09c41b98a7d04d112fe32b80011f9e02b47df8101004a00ac018806f01aa038c0fc80d31fa63f2c25d84b7275a3f5c7e8837322290a760008fcf096609a60568fbf00f207b408080a91a1508ce1198fc2815f02b41ba8fbe800300040568fbf000a09a477080af00020dcc018866f275a3f6414e8fca84d300041b980ad1f7e007401892f1017a09c40024159804a00ac98140af806610d40008373015a3efc01880d104f200161ba8fc6800300042628fd7015a3efc25081f109723f4c0718101015212fc7e8807d1a15000600e80051fa600049738ee0800300047e58033086a0a147e3866f053a3f62000c0051fa600cc21a8433004a00ac037800101fa232445f938120b5001601984350cae10cc05480e3015e3f5c2a48fd505023b8441b815908be3f2c3e9930d0cce1fdc3d58fc700e200141344837806610cc0ac930d0f5620dc47140af81c600cc21a86570866141c29a80ad1f7e02a408081f1094e4e9403c800d1f823f1c08e80ae906f07e4463829d1f9a4d5c7ec4667806201bc000830d106d05660568fbf020214d40ac4001861e02b47df80a9020200cc012802b00de034c4648ac901aa03e47e98ee11f8607a40aa8d0b261a01e400087ab1f8201c408e811f08c2199c7ec483798663f6c33b82728fbf29c47ed40ad815a1f7c1878fca8fbf02b43ef83191f8d1f7e05680bd003a0a1441b47db959227e23ecc4c11fa11e4e7e180a713f11b9e1428ee08d6b1ad43a945d1804a00ac03780d501c6034c25e8fd2815b02b417ecfc7048709f414182891f8a3f2c9f98ee0815b057c05640af8cea1d4a056c03104e102a60548fdb015e1c0405682fd032b00c413940a9815e02b417e80310dc20c1c1818fc91f9602a41388273211e1b5436c977907860afa054c0ad05fa00c413880af060e3f2435d83031f961b840ca8fcf015a02cc05880a905fa0404018837306b20dfc3a98fbf0a1609cc32b867904863b8451e85a71fa5090e73781551f9a4c3497286490f563f4c7e284492eb9065605780ad0ba23f440ca82431fb506560198031032a19dc35a83590dcd090e17e80ad006209c42e88fd1097e02bc1838fc90d7600cc1ac82428dcf237485b45d1815a11ac01985d11fb619dc45745d1815e) (q (ReplayFast.packedGroup 6 0xc4e7a185f71f710c2e36e83330e650bf637b91cc85df19443a7836e85c71d4460242c3ae5a1fd2158c73f0e762a52156c0550096061a14bc34d26b50a462dc861e850f1b3c70f4279810a1304a40427183fe31ba134c4210cc9091e4de84551f39090e3658473277a23d211ac9312f66034a119c57925d507e620c841b0a5238b20f2c3c10da64e6a0cfc6c92cc5065637186850e29058e36f865282af1b844c24137803a04dcb3d41538db20ae4361411d84b205341b740af8eea1d5c73e40ad8da21b8c311906e80df0c74a41403b8b1a385a003c0e70f1900161d59487289e4d842db89e48003001c0028ee1000200ec0378670807700ec7df8005046501be5628a7d1f9e001477084a709523f5c7ed8677033d000600380b9016e0014770800104863f1c056837905320a4c7e58fc5047601bc0578fcc815b00ec7df800701aa02f40028ee104e209dc9b68fc5051e0a5c7e58fd901fa03e43378fd31f863f3c0a98002814f02b4a42408b817a09c2037c23b122900ee0378167007604747e3403b800e029c07c806f000a022c01d9375000e029c07c8fc301fa3f4c037853501aa001477080010892129474782c308523f6c7e886570cb63f64a928fc9060a1ee40f58194823b00ec9ba8007014e03f47e9806f0a6a02f40028ee12112195c40c85511f9e3a243fc408b831615347e7403b814e01bc1218fc700763f542a3824701164eb201dc007000a3b8405382431f8e1e9407e8fd301aa02e405b800108be00ec4638fc51f9a4dac11d837d1229029e7e5873d00de059c7e58007017a0014770828f1ada3f12037c00100de05ac045c0051dc20dfc56240738ad215bc6cd4007800e001450c4007800a3b847e580731fb2001c1218fc70cde4222003c0731fb2001c84a800700de029c7e480830115029e15080a71fa23f3c0028ee11fa6112400380731fb201bc1218fc712ae04749f186c515663f6a071c30b0681029e003806f010a022e9f182fc800f3f3c04580731fb20344071878302ae058c08d87bb06823f6c7e9870f000e3f1c34b8908800f0b2425080051dc209fc7e282df1f92001c11c80a682c70bf40ab83330f0601cc04584a11fb224243368fdb03ca3f4c0b1823503f20fac7e14235ae664dac17c41f9800a3b8406f878304da39bc7e683c30c925c2a0f2c15700e63f640028ee10dde3f5c0038b091f91055e03980d11fb20cf40028ee104863f1c83f80eb8d2e5262071c07301a23f640028ee101c60abc19e829305123f147e395ad2931038e0028ee10f0a0bb483f40a7855a3f5c35287d88117022c7e380731fb2029c08d8fdb0cba3f3c0718afd1fa5038e053808b1f8e001477080e306160ce416f823481c7038c0398fd9014e046c7ed808b1f8e19747e7865728663f44257807d061200147708fc904721a940758fcd07f24ba421b96a501a25b1c7eb951105921b0449785f310023f5424a86b281d71a9426684af007a11544ac80ea82371c8c1888340814f022c7e3865700e63f6408d87230e560cbc7ed8fd3061219747e7806f18660014770805d014e50cc2628fd11fae01f43ca411b82360c3c19e411b80e6022c7e3832b02363f4c7ec80051dc201740ab8fcf094a211c7eb827f1f8a0b7c7e4807b060a1e520abc65700de029c2628a73098e3f6a053c06b014e034a08dc65700de046c7ed865d1f9e12e446480a7805e10d2045c657000a42247704073800a23a2009c24704e5003e978945912890016002800f017e004c7e58073001e00147ec81e528b23f1a039d3f31d6e4aea009c00f017e00141488fd8801f00147ec8313000a3f64011806f01ea1c42002c1f91fa6038c0538fc300e63efc0f4805f04f23f2c52482691fb600147e7866b298a50cc0458fd11fae52242fb8a30800b01cc7df80050a7a3f5c1348a6c800b029c7e180731f7e07e47e980e304f23f2c52484a503d22b2c007890329f64e0c21e801306e63f342158eb70cae02f413b8004801f09e47e58a4900e63efc0fc8fd3094a029c7e181e901c62b2c1348fdb08ee3f44261807b0016003c7e4815708560c5c35c87cf0cae1c343f788ad1fae17dc5154281894a07a4222853b050e003c481426984f23f2c52481f91fa6038c0538fc300e63efc0f4805f09521c4c1408fcf04d23f544a5853b15fd09a67e781f91fa609a439e4287888a0ac2140c1f91fa612a413c8fcb1492038c0538fc300e63efc0f4805f07ce0a047eb85f705c61fac422807b00160a0c7e493b71f8e0dccb99427981ea4fcc9788fc5004209e45728fce84f301cc4c941f985de07e407b92f100422b3c2c441f9949207e4340811b1fb601cc7df80a71f860a1c7eb84b503d23f3c973853d003e01345658fcd13ee0fc47e3842b0cae277c1b9827480e7285c34080731fa6046c7ed8399050e3f5c25a82790a6a029c7e185f5147a3f2c17187eb110a174a177ca3d1f950b8e0fc8a2a84f3029c7e181eb050e3f5a039c399014e3f0c000806f00e607ac0f38fd71f82154c7e784771fa213042d2848326c20ea4248407380de09e47e580f52fbe0b8c0398fd709821bc2171c0a71f863f4423b82ef1f9d01ce13c8fcb05c601cc2008acf15a10b8e25382791f963c047e682e3073214d47e7843d07e2221c2114399800201bc0b583d31fa6029c1cc8fcf1f8611dc7e8842504f2) (ReplayFast.packedGroup 6 0x32c434289131096329443f8c9d18f2226c20885c12a0a16363c488690dc21e7c1e5408798d2174c62b8577075e310c5b2884b115a1dfc4898ca51332267436e8d7718f202ac64e84d3190e226c27b84110b82170c73f950519261634434886511da0f54429888f07b2127ca468839010e0f9417b94510afe4542484c577109622b44cc899d121232c436e84229213174c2bb8b65109622b44848941942a321a484c84b194a15dc63c84d70efe244c6348693082221fc64e889b2a0a170443487890f3e5e6a43fc84b0ba615dc5b288ad0ef316dca1845779096329463c857709a631a22bbcc6910fe1dbc4898c790aee321c3bc87570ba6315c340869d19621b3c711487f98d231e443f86cf128121fe4898c790aee321c3bc84110afe2424a5347798822212c65285d318ae1de43a2966f27a239fc289846b10ca223cb0586010b82082443f8b2e8aef31e4489884b194a286465884d709ce15dc2c18ed8942b1b7c05545779432212c2738c690aee324c6528c791962135c36789130ba6315c2c18ed70f2a540450a8c9c8aef286448985771096329463c8cb109ae1b3c2e98c5709ce3b5c76c9501267a2cba50cc58327fd279636e80aa92834dbc65848e98d1a27922e9ca35109632945128c9318f223a42e18c9d0792174c65886cf1432292491948e9909632942e98cb109ae29444748cb3144a324c2fd888f10ca1f744a08c8694a323a44898cb2949316dc3c286df0ba6212c6588c790d9e22b450cc8e919662894649884b194a174c65887dd0ed6286464386810eae31a451ec89709b2223ca07956d0bf52346313878a8d131a4c6344665aab618022e9c999133a174cae483cd25a5174e4ce89992b0632ac5128c930ec228643708c6908424dbc65986890ba64d643a388d911a2228c43786650a860f341ba8c2c944b23a45124a3587924f42518c5eb11d928ae10393ae944b4d2c6594a19909632942b38c68942f20fc14e4a15965e13f482843cb8d9e0f2a4fcc26d049927de210932c9097212c2378cb293cb1d942108a5093bf1d5c54a49ddae9243dc29649978b765122152c2a50ed1264e0c98e729313048caa149578b765ef24aac77f2e4a0fb24a5c2211d71251625e806e9283571c634490989ea324a481c57d0ab5212e42588e9879a4ad2471c5b92b99232630289fa918f1a34133920e917f15ac9d54247848e4a42456cba907660f0462181a1165d22262eb8788838704ac0e148878c3e4d940c14885a96a212e1c9839518ad2126a25884919ba0e4469c484987060e1c6e842c385865c4a423d715106f17ac11b45e98bd226223fdc3c101124b2c16e47f98c6618dc16347f782320d7a3edc07b0ff51eee8ec949e8efb4cfc30c4137826e2e6c3be97508f731a1c765479986920ec41b3477d826e2e6c1e6838f179d0b8e1c083190025063636d864e826f4dbc9a5818d179e051c5f295db26161e645e287770eda2fc45f384f5024604dc2af8a950d9e2f8a0c6d5db0ef904de0c682e3026e1b5c3ab8be50eaa2fcc3c285bd0efb1eec58942e38eb22e6c5e7934f0f7106363ac8b9b0eae051c5f241378eb22e6c5f1877d0e721cdc5f787db0fee2fa4353818d026e2c4c0c992d9178904de3ac8b9b0fee2fa439b87390efa1d5c5f28be317de1f6c353818d0b7a052c09b82e32cf51fde3ab8be50b6a1fdc4fd8bf08fef1d545f9875717ca16d43fb93b517d91a9e23986a68fef2fbc38787f70cae1d5c5f287f90b2e501490d47f997de1c3c3c387f78fb62f8c39c87370f1217044a08be90bae2fac2738bd71dbd1f6e3aa8bf3127a24e437095c9276a3b545f841378fb604dc5f447db8eae2f943ac87db173504de5f78be30efa1ce439b8473026e1a9e87786a6826f24e449e875717ca1d645cd87f7178a064c5898137029613fc29892df2be11fde3ac8b9b0fbf0d3c93c47db89fa25e42d7958d028e13fa3ddc7bb08de2faa3ecc1932e891eee3dd87dd17c91eee9a58be709ea1eec5f187570be206dc3b587db0a2a1a64091812b0d3a2fb45cd8bd709ce4d1c1b8934f178a097ca978bb30eee028c13387d90382409a3edc7df17c51f663ed869d17ae1f64a3547df90d61d5c3ec83c90ed62f14a9f87db8d9e1a745f847d9876a0f245e247bd808e06023ddc56126962f9a3dcc3891765056636b8158855b059c9b382ad2c3e5b923d6c8bb114219823d5d6e30fe91e9e9a58da68f4b0a9c9cf4491a5520a2c90e4425892210923d1c4f50eba2b62001c4a500051e562b385c326211e4e33697288f1b178439ec7090f111c463888b11075e2c3a388c3b907662d2a37bc3c1076a2f32378c06b2d151bbe3ab93fa8dd306b40d981ff0b511b9e7c8848f1f1d1b963cb91048d77026c21946b98632496a35ac0ed01411ace258853d08551a6e100831907bd19c625687a68ccf02dc06082308cb70a9c0cf45f3822a56222e9c56b0842577c9ac45d18d5253241ce45cf8dba50522d3c91b0b13096c0b1457b876a15ea2a8c25b1c5906be08881ae8a8f03b4294c04f013912fe04d8436896f096c0fcc78303f24ff41b744ab8a16142496f4495aad2567a1f4d2c10f460fa2248c28b11f911de6c68cf1070631b2212c8fd051209f47ac44238d36562a204c56f2755100648d865087a71b6415c82f88797135c38a439990661e12195c4090911))) (q (ReplayFast.packedGroup 6 0x4bc405b823b00ca02f4a48808b21260fdc33497a706f23efc17380bf27e64fe4b5783d51f810fde164804b25e202f4a48823b01160dcc9f98c2d27f25ebc05883f72ede056a1fbc3f7060e0c0c8bf902d2462435c0be909a87ef0fdc17f9243207246140be90d7213d0fde9339047232205f486b90a682b74fcc059815a8163012c97880bd292219a411d808b0cae03dc05f80b727e6019405880b32ede056e87882ff220102ce9f9830706065dbc87340b1816602c41b9853b02b61f5441f842b08520fbc1fb84452c3e3efc24592a5060e48ea801d00324a60c1c915500385fe0c0c91c4a7d83e214f48018a7c9ff301dc03e8ff8a0fb01e49c54407810a1d4c2038d6ca0df168426096aea0b740c48288281250e125c8325051a4ea125c82b5031a336125c8094fc18d7a3f027f3c08103fa3efc0d745c78952017c03c81ed020e171c68580e7231100ee927924924c6495c92e9151091a00ea7edc3e7276d217e5b3885f0ddb12a418187130dd9109e94b842725013f662ac8efb0ea23f327ebd2910e26493a7eac321064e30627e9c07b00ee01f48194fd18b7214ca7e7d2c50a613f261f88fc89f9b4f2cb814ecb9d9646424ccc07913313f2e7e58389071a36ca7e5cd1b072a334a7e4c06309664e427e3cd6d03093f1654d852e824306c40904d9d89f236727e1c1b7156902be1da80ae9f83521417b4fbf8ea614262858509006d3e9e7d38b37071a2da27d3c389072a2d226b5c03f1ad53e3e31597388f2f0c9c34890fe8dcb1e5c3728fe7092e444a0aac1e902a93d6686b90a2994b32945994f07add63662226d24f2312453481e85f908993b866e88edf871234e276ac4a50952128c9474ecb8502494a752c38d19b92d9e254871309c12d8e08393b6867f03e41f5833e8c2f186407d861696c3527c48c865296bf2d7c9da8b6296bf2d7c9b78b6696bf11bc5b0934b16be1f745ae8b5908421364342846508222d6a74ec56514313a3e0a984c30b313a2606784829cfb0ed41d88b329ce713943984e6fac2e3ee25c1cb8303ce07b48634b8397064302716d7831e4207a47834e238db218ec15b86be959f130cb6a400f959e19bc01a800f017a09ca70bc1fd0752204a6dacce91a4e10846894da587da08a40374ba997524bfa045c08b25e135b603280492f392c3e1d88b0e8b8f12a42e340db807e036c1668d6b820a06fca104c0983ee0fac1878c0907bd32ce65981da99b7076c0f185b72d8932ce53c81b4822b1d4c1b68115122932c603d82ff272532ae03d80772061210606f80d720111a9e27c81930d4d11962b1931f10821192652c38f16d1327636788e099271aec33f4b8b8ace13e42e18b8a95b711ac56d424d856e18ec1264c878de61e2263cc69f2a5931be3cf871a8af70e146684435836606c4aba811f0066033c21a855c83ff07fc0d841c3903e208c43387e7110221b40e185f52cf902be27b81930eee02bc54a85f50af531a61fc88030869315e26b871c846713ec119857914922a6c1fc852a8e831d043b44c438ade21b2619c701211d30b60799386980b13644824bf58986120a597cb2f16ad2fae2b88c1e97d307dca034be78d921b2c63d4bd78d92021a5dec0330042053a5d4d6a51df52d960c984f7169743f4ba24b2f82563592589d31d12312c46bb2888f0eae1044269856d0dde18040e08ac096131d5c3ac8c4c95ff564465a4afd872a5ba257bc5030bce54847d3855695db07f4a0345a99d0251f45c94511a1da16a21b3c51106cd152e74e854b1f4e5102572c6f32f952b463a88202959730a42b98c1e900717b44014ac5823242b2374c6e90b5d2ae63ae84f90b861da4ab8853e956713e4b1588f49557170c2698242953704d40a28036889b079c22649458da22fd207dc0fb1289070e1df81c294fb12c46b5428181ce0a020eac69703a9148634b85208d47111c3514a778afe5dd2074c4a901d122b636a95608d371d34456437f86fe1a6a538c2e12a15268e16489a294db18ccbc54a6181c2463252cc0d72e9d2946199972a949315e4bc0497f8daa25fa2cbc6dd2d71151e2da859683a7074c2a344d18dae13420fdc0772e8106d60fd81b4946b03c48e34a25869a552250cc75b177926f60328cda933b1d5c8e4499989625a8a4a6c6dd2de1250636894de92131b6cadd48ad8a12571243fc5b32bf1212e1df8a588e4b08b439248298daa5b422d2c3572c29066e07691c68263066c3e4813084e31694138468980aa20a2226c0d92fb1091e12389bd089a111421f8f90848f091c344845908a23e6a344d26d08be3e32123c24724dd19963a784be86330c6413b45d3828e08ca2bbd65d0811021e04385d311090f9634480871966212c65283e5190e15bc39d87452cde4f4456c87690246236c44a86650ba6315c4258ca5040e08246d28b2e87cb1c3c0438cb31b6a021c6598755109632942e98c5707ca324c27d8579267a2cbc5b2820918f21b3c26b85772cde4d042e095d728c515de2f385b52a4656842cb43e5810e32cc4258ca50ba6315c2b4875d0ed2236446d879f112a21fc5978c790d9e135c2bb86010e3a4f441f293aa90ff212c6528087196615a42e98c57041219922bbc08719661d744258ca50ad21da446d889509ae4c842fd8c9d0b822532043c5d3109615dc4568b65128231a44848cab010e) (q (ReplayFast.packedGroup 6 0x2341bc81b71fce0612003c05f00ee018c2af804b27f208ec04593f325e202f4a4890930cd21924058837301aa30b40f485f902ba004482d8ecb24ea42d4021954f07ce3f6c89f81070fda1fac8ae87b1108a001c0468ed51f864a7a008d3f900964bc406a823b01160dcc05893f3017a5244849864902ba018c2fc81e900be01dc2548d0b20fa21143e0810100221ebc3f588591002504c89f81b7011e42a4851845116cd023e02593f325e202f4a4890930cd2192406d90390592023c1f3924481b7018c2af804b27f208ec9f992f1017a524403280b72126192406d8261293e105cab340db80c6157c02592f1017a5244032823b0116424c33493f3185a4fe41a68fe7016645142269157059a24ba031c0b100964bc405e9491212619a407b80d527e630b49fc806300be036c07481f102fa415492791a1253a01dc0f483e71fae12a49be82c9059a40e491b41f181d2036c031804b27f208ec04593f325e202f4a4890930cd21924058837301ee035461686992c0a07c48049057207a00040f4973f0e26040c4668d0b160e1f4c65583950f3640e4164832883e303a406d80630162012c97880bd292208ec04590930cd20dcc06a8c2d00ee09c484391a5020612a468581ed03e244a417f91a284e303a406d806300be012c9fc823b01164fcc97880bd2922424c334864901620dcc06a81e902ba42d485490a30952125c02188ef05920b3481c909c82bb07a403b81030f96342c254905081d3036c031804b25e202f4a48823b0116424c334837301ee4fcc61693f9249a414c948919f02fa42c486b82c9059a40e491a40db80964bc405e9491016e08ec045909327f230b49f980d501ee0dcc33480b10c92018c06d80e90cae0574820904b201a418c00083f103d212cc1f38103119a41f468593b70faa3fec03e85f1107e416421586b30a6a09c4830415d80964bc405e9491016e08ec045909327f230b49f980d501ee0dcc33480b10c92018c06d80e90d3201dc0ae908b235a040c2598d0b03da07c4173d12d05fe46aa0aec0770476012c045837325e203dc06a93f303d2057493090a5096624da0aec07702a230b40c2823b0096022c1b992f101ee035405f80bb016e4fe4032815d0966122c16482cd207249020aec1e900be4e0c4228d0b0a6a14f43f5810321760f9c89f85f10b0e17bc2da8fce81d3017c0be925d255646a482f8d6d2a9e12cc1f381e900ee211483e93830fd6458c29e820b254e06dc55a89530815036e252806300be02c402592f1017a524411d808b0cae03549f98c2d27f2093c06d815d05ce10f414e883b107a4e3c98687f10f3622c442e839702fa41948078e951d2e0f9c38980e903d2082c1948cb103c90e5e32b837300022334376901285cf057411d93f90096022c61693f325e2035405e94910cae02c403180db21260dcc826904f200e05f438986992c0a0b9c5838393269e26820aec23b27f2012c0458c2d27e64bc406a80bd2922195c058806301b61294849866906e601dc0ad815d02fa0b9c84281031a1607b40f8912723320bfebd383d50b450b9e252805f03d21f0c685882702061bb4857415d894a017c943919703d2057206dc0db02fa499c8c79043249207a403b843d1f91036e1b980db0002401481d8a171199036e252807702b6461c85081e9126d018e02592f1017a5244849865701ee4fcc61693f901b65dbc03190c91fc243e487d817d20ce19240e090f31d1a460c14e406380964bc405e94912126036cbb7865701ee4fe43248063223a08467f6910b02b7125c021843d07e220d414e406380ca012c97880bd292202dc11d808b2126036c0ad817d0d321924bb7866901ee02fc61693f900c643447f4906d07ce0de4bd38fbf1f9a4b142c385f104225abc372406381b612cc02592f1017a5244849815b0e26019402592f1017a524405b823b0116424c32496050d3202c406d976f00c619a407b80d5017e4fe41bc97a71f7e3f3427992c50b0e17c4b5786e51c62376c7098e2114f61e7470c875d087a54142e6839682b75dbc02592f1017a5244334823b011603dc05f80bb016e30b49fc8065223e445c8698713030a35b41f3837901660ffc3729109087a35f4aea8dda81b74fcc06d90f502ee493a06dc04b25e202f4a488065016e08ec04590930cd24fe40ad82c9278240e41b0834d26a63efc173816f02ee55d48599055246e036c8ad42e79fca0b34874415b8162012c97880f701aa30b49fc976f221e44448668fe5221a05f43899069158e0f9c40787b68163012c97880bd292208ec04590930cd20dcc9f98c2d27f202c480190390592056c17f976f05cd0bfe17f830320ae4a748d290d702fa42d217fd24f231240f40be8f5885cf444418190f482b7157c9f980b12006012c97880bd292208ec04590930cd240e417393f907aa3f04059c23b0096022c616976f06f2101c0c240b180964bc405e9491212619a41fb902d2072261405893f30166056c0bb82fea05b0194025823b25e202f4a4880b70116424c33483f727820d347df93530c9203dc06a80bb27e630b49fc97a7258e40e44c280b1208e0c1c1819143205a48bc8bf922903764f6c746504785fe05f49a742ffa4ce0bfc9215039809608ec04593c1069a4804991840713fd285e50b87d489174aac8d6906302fa435c85e43f78096) (ReplayFast.packedGroup 6 0x2d5413e844d85063d2a220c42f019202e4034806506823e22217c441085e35141c9896a888310bc1c689ae885f4dbc51b44298d921b8c38a44278c66101e380867e87ef189446843f1851e3da2173c1932ca50b0e1d983b516310796173933906a61d440f2814706e20b0c298805909fe00da161c3f105864ce43a787830a4a193214ec29d1f6252cc94a43f185ce0b0c2bc93390fba0d4c3a78751028e4d3c1b8933b26da2b1419486490a621e0c1f683cf07a208a406989cb0d3e4b7c21783978e1219fa1b9c14727990ca69f98c0903010c5e8f882891ef50bfe198822907d9077e3a787510cfa077c83b42e7828e4d3c99d89c68587051c9a783712676149c16180b7021a4e1c0c342c3828e0dc499c87510a5e01641a981e52e85085635e86c3062e5d62108c38d167107c618a8ad08147051c9a7933b13fa028ca178581205d028e99c8751028e085429885b50f0614bc2bc855f2ee607c499d934f13fa1f741a9874f03ca0dc412f8d670c9a028c108868105860b9c1c68cc085cf0b9c1c68cbe85cf1d743b488d310f61d3c3a88ab9257a107c235840a8587332c6ab8d6116ae35a46b78bcd0dee134c3ba85c301121b4c1618e930f290b0e2738ba30e561a5c0b583ed2a5e1ffc496429da19e1a8c7d042818502352426b8d548503134c26c8d5e84e30e3465c4215828e0dc402c933b269e27f499c87dd06a6079420c8211806e26ac1c68a06841b515c3de41f1a676051c9a78cc30fba0e346b841e586a24ce20dcc38f1749066608f967a82bb16f429941558d9e270a08ac8a30cc10406318823b0c9d029e05382f281d315f4415401180223ffa045c08b037e06ec845408b800206e480640638f92066201dc7832be65442008ca69038206e47f7400f8d7a5c2a005c4a9096a12bc951400780ca012c11d92f1011602dc05e80bf2922001c007867500160fe4b0f8fcd0865002e05b80651f1e0d3404d82c2800f08ec025808b25e202f4a4880070cda19cc0088063001602cc1ea803a81b7110428c40b3a7e6017e61683ec8077012c9788065016e0d347df878701764d4c3a992c7258a13cc370876b0df25e64607811512fa019402592f1016e0d347e6935301ee4fcc61693f9049e4d3c091817d0c3a16fc3c286c70076096c02f40b1a50a4a6c21e92a880771874127825b007625f47ea80b10eaa0eec54a80db016500ee01d90fa81b70eec3aa88971172036c6008e131c9a358c15381e481b71d543478c05128a2ffa059cbe51bd2379c191803b0f2d02c638880b116ea2db43aa8a94816302c45be8b791c222e1a058c3270d26499202fc61d00be036c0588b5916b61ac45ae40b1816202cc5e886b117a5036e6dd8dc30b8636c2059c61d016636446cc868f14e902ce04484d520bd02c66c68bcf1b1635f43aa83230ff5017e02f91651a762d640c98d828017012c11d808b0016018a047c08f18920e4c6c6408f871e0e54636406380ca012c11d808b25e202dc05e9491000e19cc3368f8f011e018c1aa80b4811f1064b7c40638476012c97880bd2922001c33693f927e6012c1308f8f0c965e64bb582f680bf4a6495384472561004602592f101ee001c05e94910ce619b411d808b016e30b4032855f00223e3c325805f1fb2018c28496932c7a1dbc47581a480c70194025823b01164bc405b855f017a52440038673017e19b461680111f1e017c7ec864b04c202ec03183ff1f8d018e2af83552c3e0d643b781852c7a527c10a81a480bf0df40b38fbf20f100462af80f7016e01941a68fcd0ea61dbc96281a50f0e1872005c16f269d001e11d804b01164bc405e94910cae03dc06a80bf017602dc9f98c2d27f20194849866901621924031855f2ede3f640038011088a002c108805f21e6432c2fc885e80bf111414e815b271e3f847ef885d0bf22d9a005c4a5088a0dcc140853b14fa10a49c7885d0016136c02f90308017157c2f8800b2022056c941405f96ce136c8c384972009004632b837301aa00448689195235a14ec21f84b314fa279c1734011816e157c7ec865706e6035405f80bb00be00441ea808f0a76253c3ea883f016612cc577938281674a0421f8426811f195c88e8fe9220e01dc21f8fc903ce284c86140118abe18740088537096237b4556843f2706441a02fc3730be217d40058011a2324abc830853b096601dc9c1400b8abe0042003c065009608ec04592f1016e018c2af80bd2922424cbb78fd90c9203dc05f80bb185a001c8cf800b0be217d494980118bde34843b681a48017012c97880f7000e4a5c05e94912126018c2af8669001612bc05992888017019402592f1017a524411d808b21265dbc07b8007221a30b48cf81e927f2414c03b805f016219a41b980d5108a342c83e87eb0206456410690b1036e0de47f3400780964bc405e94910476022c84980632ede4fe49f9864901620dcc07b80d5185a001c7f2900920ae40f4824805f03d217e4b9f845116ce217442c87cf108a002c0aa4007aede001c888800700964fcc97880bd2922424c324960500221c4cbb790f48023001c031804b25e202f4a4890930c920044bb791028023114424b8dda800f018c2af804b0476022c9f992f1017a524403290930cd21924058837301aa30b40a88007234a46248c984a90e26114424b804309ba171c42d91290f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e00c87750eee35340148d3b0ee6354c0648d57106e27ac1e686f30daa108c65c87891aa20f3cb8a826704ee0cdc753916b0e61032600c87770ee6354c0148d3b0eea35340648ae51a961b5437989eb14621e241e8932701961a043d040c9819200643bb80291a761dcc6a987751a9a27ac2d98d4f09ce0a047558229108d03263bb80c881971dd43bb8d4d0e7617042eb8d4f0ad213c2064c7732a06354a05cc5d70c3100a63bb80291a9e11bc05c40298eee00a405cc3951aad00a63bb838f186a1db43b580b9169a08240648bc50d3a17c43bb828109ce096c0148eaa81931ddc5a682090eda0e3c61a83e105921a6434e833b07120c847548cb902f605d41a683db25a252441c040b98eee1dcc6a987751a9a01ae2db950280d3179c2ab40678032214457882b50a11019607c80e2804b1b9c7764019803219840124019885e019400c83ec80cb009403380650eda00a60bd8370803301ac012876b0a2e170405c8789055e009428b85c10f121b84217831f00ce0ccc00c87dd004a01941b5876b0d02145c2e086ed06e2048c3fe8069154a2b3454584d900525112034c02500ca0dac3b586810a2e1704376876d0abe0dc409187fd0b862a1455b886d09b200a66378868803301941b58751017200a400c80690f1101ae012806700ca0dac3b585170b821bb43a887fd017200a400c8a470916170c3c48a4b055e01a629d86e5159e1e1454882f880cf11040124065804a19849a58467004a19849a58d4509ba27142e38ab100ca1dac34e802480cb291c3fe80cb0172019c55b84ef09b21a1403283750192192488d406580d601a4032921f24160d6c7b345f98886481a2e3c9cf0049137601286610a2e17043c4876b0c9225dc0128d450a2e02e4035806900ce273c12d869d055e13744da8a5f14ae24e4133832321b913760128517019214f457d80250a2e01ac034806700ca437414c8f6289b7188caa244b38e761d1456c44a589ea277a0dec25b0dbe59c2064c06b00ce0194a458f130ce64432013c21f07d900960138a63004a1ff40de84b3094a0322259c0252ded06f601296f7004a1ff40138a63037a12962698a7e837b06f40138a6300d601a403284a51ece3e6c1458fb10e4656b47d9865d15e91296035806905260a2414f84a4837b00943fe802714c6032c05c806b00d213bc58284d90d2606f41498289094b46ec90f920b06b7110c3249206837b009c5318b05004a1ff426c80b9019613bc217806900ce019478c8f6706ea0f344f040c98d1e01a403280c7a3f20a247c24025885e1294012822d019100960138a63094a2c14349835b1246032c06380b900d6019401285b3106616e4a5584eb15a62a7c53f82470eea1d5c26a84110d9e18443479419232a06f48a944a5804e0d6c4918a63085e02e40358065003227ec2d985b929562b4c54f8a7f013a12944ad93af0c22184c12344a588221d5c3ba806507821b4c0448add2bd6117c776435b885e16ec11389fb019310bc1f680c9017250c419e402786b6009c2be85f8804f10bc1ad822d00ce01941c685f90302009c2528d451389129626e835b085e08b41c6806500ce060409184a50eba171c4da89bf0d2a2b8a013c42f284e16ec3c283ed0dbe009a1adc4dd085e01a403380650966161c252818906b60a6414483eb23f512ce26e87fd00ce01941c683930b8e26d44b089bf1bbe1a5426d88ff15ce27243a085c10f2e12cc4e9479780d601a43c3957c8e832b9c4e4842f0dda0f241b689ab02460ed40c98c4310c621ac9d188db0e81192e34f864c89bb1374325879708ce0e340a3934f13891e5e2bc8e0689bb192c3fe85690eba14d421780c700ce01940128467071a25cc99d8147035a06049a78207136a1a5427885c10b86137238aca5b2ada0f2a389c293051246fa359c5c30d650d6e03280691ed210bc1ad828307d63e1a376c06b00ce4d32372c0cb00521b6424246b3876a264a358c3b516c9009e06480b900d2019400c8027067a098439384248d471b6435f448b89160a245aa468f80d20194254c299095119d6221919e89b710bc0338065043e136a339c4551e2919862c285f88c9716042fcc42f00ce019411681888b8f0f34217453b885e031c01285b11cce0f240d645378b6a4f9a293c77511cd14661d7974489bb25e44e444db827e06020a5c14b2d2a5dca217c4db1a8a10ba252c4a50ae215ac54244a5948e1594521442f885e0e54252842f0712278226dc42f094a136c1ca89a489674d649d488d3040e2194259818089b70e3c21744a580d2019c26d8d452a561db42c284a489b71dac34e876d09b61e242e085850a2d136e3b6857f0ed6032405c83410eda031c01280190b0616144bb85170b82501c26d84dd029e4c2c324842f00d601941c489b50fa2392492344dd827e119a26dd34708cd12ce091886c894b01ac033846717f2145a217c42f12d60e4c51b846f08834d2c233442f941e10bc51980cb019202e4035806900ce01941a084a5088235144d7838d146e15fc2c28a210ffa13bc28b84d91e2212a61418f6688831104064842f01720d04507806b00d20a2414c91f516aa110c32491f2894b032421780b90682283c0358069094a0a2414c975b23e9129622080c9085e02e41a08a0f146601ac032848b0c92096c49983231efe47ac7c3448b80ca) (ReplayFast.packedGroup 6 0x290ea4e960f0d7d05a60b482e2946f09ccb079618946709ccb078a9680e701cc6d585651b3d289628e8752944356e417b4a1b8e9e286a292c5250f09263e011868110ba2334485430b830e30b40c240fb931e03ec1854a1b87020404b534a198c5e2ea230fc0bf019e08c20aec5b9028208842c0815d0c3e4584b2381e2942f0efc09589de93b30e4464847118e2227641da83c11785284e4bc84c1140d17a628185e8941f06140c4804925cd0a462c0822d0521281e27e85b50dd204442d749fd89fa1d4a4f3c7c110bd27860ba838084b3007c12c836f009e25323ffc9d30ffd04ee0a6813a93b30eec38846778cee156a4e9d7770a59151e2358546939f081406949cb845601ba4e4c5dd0c2d1fee36987fa827704ec01b49c7832631ca4e2c3592e01149e36785268a2b1b3ca49436789ea04ac1b3851484a70d349a7825306d5270e1ca838d19991df627a83c113bd141628284748aeb13ec2dc94d70aea1df24dfc4810d79255e0a38a6691a3089ca5188d112ad24be4978b6c936b0d2c40ac2a710290b1612482c481c71bcc36a80e291530a9c454481588e613e40c993330b29092e2f1881481c7092c07149af89f611d24d5c5c10c2f185c3c441cb8b7213f49f885ab0bae072a4d2c1932591265e0a3934e8a97179c2a547bd8c365d2ca0344778f7a11da012c025132743ac24684971de125de1e697e3108d25ce07e939c92d70d041794961828216f4110858103c6187cb23815c8f7b1ef466683871891256e407838092ab0bd417c80ef0681122e2458d3b07722f124a7c67d2c722516be986ba92731d343a88c928e8303040668740926f07f4aa34933af72211a497cb750aca2dba050c0ef0141006600c8fce925b00647ec492380323efa284c0190a11185e00c8616923700647e24915803236920f2c01903c908ce00c82328d13006434448ff80322a6a156c019055903ee00c80fa91a300644cb45518032154225bc019096d100600c84008957006425545a78032169a13cc01904f117ce00c85f288eb006423a41f9803207e211ac01904690bf600c82fc919b006448a48b1803250e2006c019001901be00c806e913300644e5485f80325a4a42ec0191235216e00c958290a300644ec484780325c52117c019045d20fe00c8cfc907b0064b8942258032089241dc0192d3520e600c965a906b006480d483380322892415c0192cfd0f1600c83c48273006409c46ff80321bfa413c0192ca1203e00c961e90030064aea47ff80324fd23fec0191d351fc600c93808fdb0064a3447d5803250ba3e9c01910711f4600c91da8f97006499342538032094a3e4c01925bd1f0e00c92e081a700640694037803200da3e0c01925891ef61c892148f6f229c44f47af803217749c6857d07b2089427287ae8f6300641a797b90bba15f41eb83d92ba651d43d7c22b0c391eb631c93ca8b33055c2cc47a19b1a0edc63645ad8bae16acad485ac8f3756842d8454b8a962bda3cbc01907ba1bfa3a1c4cf0b591d0600c80cf2e9647a208ac5b302291bb63cf89548dcf0d3435d46e5871e2c82362c74f06a24c944bf468f8c465302341c6332e1119ce1d895988cc3006449892fd2afd092e18a824b0a2e5d4a071c7b501c625fa308c3b32d9517f600c977c8b8f00641e8971513b256722a0c17907d914fe00c87890f1a1b8418e94cd23d114ee01888988a2f5abc837823689bb0804a03448b87660ebc5e744678c661c043624441876a2862217c56f1431108e9d18c9c8323106c0c8853086b71a7c26842818d3e2be2138c5b30daa1e120ebc75302af00640eb41158032175c84186171111028e2d98618805300a41ea8773014604541c48cec822b028c01483d504e20a0437980a300520f540ab876d0ed6157c34083890dc233bc67086d71aee1e1459c85b319d2135c1e582092a25028e01483d50502028c666838d1b1a1dac3408115070a312208ac0a300521dcc6c48ccd071a36343b687011b0e1b841a7836d0246157c05187450e86160c6bf8515022a21a2140c0a305021dcc6c4878913fe1dcc0518d8902ae166ca81428180520f540ab828111121e242e0838906b60e3c60f435b99d21db4014834f06da048c2af80290e8a160c9a48ce3167214549a185fc850300a41ea827187120e5467841578eea028c6c1802907aa0e2467340e38c7258c2064c2a102ad028e1e4802980321ddc0148d3b0eea35340518d4f0192081c47587731aa627ac697884681471ddc0148d3b0146355c1e68270814700643bb80291a761dcc6a980a3079a32e43ba8d4d0daa1bcc4f584230f1220dc6a883cf07a2099c13b93270e623ac450d82991d15028e3bb82810be2139c0148d3b0eea35341e68cb901c6179c05189130be2139c3bb8281005234ec1e68cb901c617043ba8d4d0bce028c6a58787079e35246aa87450e76296c44888730a7e150420f83751d76559413b40a38eee352c2f880291a76355c2b48ed9070e161c0518c3481c71ddc14085f109ce35246aa80c90ee6354c76d85f501c6355c3c486e10e023544341957b28e20f2a071c777005234ec1e68cb91a9235543b98d530e861e24bc786e11aa21dac34080cb8f5a0f2a064c0190eee00a469d87731aa61dd46a689eb106e032cb8a80c91a9e08a43bb84e701c503263bb80c908de355a071c2811d55)) (q (ReplayFast.packedGroup 6 0x157c9f88aa9168233e45dd8d1d198611cc0c982a711ed2aa62b989c2892b0e5424a48498eba1d9c7e54495823a0e34345812f06e62c343b993ab0296051c3aa8cd7199e2ec468a9669166e02240ea8579276630342068ac0825f1dcc3b384952e4e1b2c097875511ce2354461879f0ece3f8c5cb81d510920f2cab688f0823b0e343b389a302821ec408e880a9347169c1b98d3b183a0efc59b47df955232c22d3c5a7196d1ec60d08982817316cc05c40698a0601a23d7c25d003105962ab81652aea1f7ca03458f8f5e03042c747af8bba1ec4a03458f926256dc2ee857d0f5e501c6379073134511de12d836b261631ba0f7c57d0b7652da097c57308ed018e27b886d2a0a59ac239858f008a04140f78063025d381e3e48ded90ba4f2a6f3c7732755378e50287d32f56034a6edc221027e41740ee94572f69370631589229b7736ec2b8856b18fd36ee630856518bd36be638856b18b936a671c856b1bcd369636686c91755368e9fc8f0105f517fe2b585fe985b58f452544b79b5230b208ec4b7128e096c08e93cf09fe106c4134d9d875a23e40d74d97827e078c6c8c1dd28ae5f126b6c5bb044205042c08de29ac704fc9e64d5f89fa5a744bc4d558b6645826a7cef90ca907262698c7a8297052c0e484190291353617c959505f5352e20c88269a8b1b7405e833515a32b4417a4d43a27a21a269dc3bb076e2c6a68ac773176232dc66c86cd2c4d342e3668408885313642144cfd8d96365a604c46b27d120e64a386df0c9e1d3c41c4c078d9633fa586c6cd0d962ed241ccc0710712aa61dd83af1669169e1dd83b9161905563718154823b2aa42d381630e9e04722a8c9470dbe58f437d865508361542202c803080928666048b1e843716cc10d49778c562862487c3c912ed019e487806698d331a4aec4ceb8ad24c82001c0df00052b3e1d98ace81d3177c074433f861e0cfa1f2c77307c907560ea885a8a43148442d43a780f23fe20f8c3a703e12b161bd8ac492431dcca1d45778ade15da3cac7750f291cd6251892085631cd4158400583fa00124f7d60513dd2fde36494ee933b10444ce48338e9a20ca4edc6cb17ed0fa61d783e8832b1b240ca45018a02276a5e4c6d91eed2ede0769496907f15f441f482b8dae595a24dc6d3093512de4a384b68b4f251c2d344db8ec2136a0a4c82b02912d4e5db8d1909aa4b0a58bcb1707820ecc5a94b1797920ed458b4cc78c563ca265bcb3707822ec2658ccb7076a2cda655cdc11b4651146d74c6f8afa17749ca82012b5d284e3a78c6f104d281e5038485019e50fc5094c938ea2385c2d54c738e12211a291c75307fe148cb914c6f886219fa621c4fd0bae2bb42d54c2d9b3a366a0e5c1cb12f92fe61c68bf8981f0ecc1de8c448bdb17b442341998f061d4caa78198981306842ec4c018ee616425ffc7770ee6331a5fcc393185d2fc60a394d697cf177430e434385d60d0a5f2c22d17a754a41008188978f0e547524b1d89765c42585c867206922a64548b0b07662c72559c5c315650e1e1c38590978b08b40c54995932a4e325e1c18b021e06221a3c34719912ebea1a931484475ee41114ba3835e4c6a400d0712ee25fb48914223926602ec11188008bd317a42f3940696cf1d7caee422f92620f44117880096a31d6c5b34b1596a22c541da8bc696a30f041d98b50972f2e5c1c39584972f33641c88c2a934b13dc4d24b879c2e07f4a1f836c96fb2df41d983b117292df65d783bd18352de6073879c82930dac1b88149104d268e10282010ab5260e4c183b9075e2eba4c1ccb707662ec22ecc98313465b745cc421b843617625b7c1932ce52db623597d4846308c40c448a987820ed45cb4691869622a2345c68b0d221a5452f838d19d52d9e3ae875f1a292d762ea857496ab1b7c5aa4b5b82c22862288c5b30a21288651082f496ab0bec04c96fe969b03b417b45478b82151a582ca0727e12bee57d8be30d962fba57dc6cd0da6376209dc41906a204ea106c5bd267a050410f81e3041a0772227c44f1d463e342298f9a81e303c4adc4ad388e60a9c04490328d231a4452f8ad30d2a0e3467741a3ad8a068c2eb940695ef141c3e44af5881a4aea578c77316212bbe5778e0b0d9a2fc2577c6c90da22fba573c57d11a11d163a2851286cf0efc1b34ae38b661ba2569c02310b52b3e1e083bd16392b36bdc8ac712650f161e383c5158f08a44004ab9819a595209cc41902712ade31580230d0258f4326963904da296a11ac3db0b720f742c08234944b190c51245118e9a175c288888894c703bc2944a5f94c60f341ca8a5e956b261429c87050905299ea4e8a6695632f9c0434aa5a94e5a0a54fc62b171e0fe4b1c4a63953e2a94011885b0d021b6c12b8a3704be0d344c7803314c52a963fa8a9f8046216c54f869524a92a7e1e6802310b60e4434a96de95371ddc3b98d42952b1a443458dc895231d3c171490382ce240a545c5072e09296e20c8a5a950b177430d4a5f8d2a297a53fc5e71f5529ee01186810ca219543a6862f0c621e0c47f853094eb365c3698bde925b0fe44964a4b8f82292a088c111263520b636f882c94d3033405d833c94cf09cc18682f494c727143e44a5f8d22362a52dc62b0836279a52bc6230d4d154609d8550949723fca8f45d98bb2186a523c62d1c69) (q (ReplayFast.packedGroup 6 0x3a4c099825f10ba0da412b83cd26d61712322c0b3001e161c04e861507d63e241e697a28c2b0f345e945c58dce19f2165c2df106104a62c38bd2813b0274094820386e201240bcc1792e7a4bc2094c0b3013b003c34f812908da0dac3a8837126161fd43b9970d028617145f281a50c2a1df4322809d058a29541658bf31632300c6088bfd179a0ed4588409d86e2050c985882d05ea027405e82028efb1a7c315945b13de0b141658bf3180630447088bfc8c2b04a43fa85c50c130fac5e945c587c204a41b88143001e1a7c236836b06a20d4c1a2875126161fd431586570b0e05c40bd94f9275a0c3c5c381f12f9a32c419e8091017e20f464984870b8a1bc456080411d4637d45ba8bf31aae37746fe83c1102901060208ea48b8b1a7c315840b0cd61714765446d8fea11b45f284e688db0dac3a8862b0b0e182430a94f90c1e03f4639944c825311b4007825b224a1a7c3b994f9034a161c48e825f04ae096c32481290efa0db40c5818706a6085c0b5477d82460da409986e7048e37d45ba8de90efa2fca373c09b26121aea094d34f069a52f4091813309e60f0c373824716ea37a40948d568dcf0d34373809b26112476a7c8b1c88db003c20793a104be191c12b825b0c921a7c23683c9079a1e14a3d809107d60c3c1e88b871d262f4c19e90f706d2161c05f80d51b821aec3018487123a37d45ba8bf31aae33c46ee8dfd0dee26d248ec91d1d1600945cb8bfd1ac234041538e9488db0f349b5440f84b6103a007c46d001e1daa18bc3171bc138e612b88b09bc33784145844e9bcf0a7c144920f0892487a18bc29f05120c5c91386a5243111b60598de6801f38e43b687f526161a644eb8b53001d056e14c8293051246ca007c36b03e2003a09bc40f0c2a0fb2007c36b1c2e1fd498589d706a209d41a9874f06e21db40a1817b107a0fb4187800f067a03bc07e8d591d5204dc2e28edb1d6211b40ad4edb84fa3d741678eea82b73d3c7ad8ee91e8e3d4c7a6865d02b5171674b846d05260a248b49015237646d489881bb0b893aa67548eab07f63b2e227827d1d633d447ad86a51e913aae753827d1e9e3d4c21e8f4c9d533a2c1fd8e969d4f2e5c7b3404184fa38647928f5d1dd6010479c4ea59e163c8c7a78f512fae3d5a751c29305123a6e8db844923753a5e1498289238646c435291b89c731a6471c4e9586ea3c3a5cbcf61087a3d8a48ec91d1d163d9c78c8f2f1f362e5c7d74e9386da2b140c04e8d9f063e2c3528f7098e703146398789098a5e9a71ccbbb1c71266677b8f1f1e6a3ecc7d18fbb01ba26625ddc76d04ae097c12d830f067a02dc41e803301760fac237864717752fc6237825f0c8e095c12d864907d60c3c19e80b7017602fc41e8bf100662eee517816b0f0a06041b48bbb0b7d3a2e14485f98bf2115422492028bf317e49054e67a04e11548104e499dda3bcc21e8eee9c333bac7b380dd1c3138e61f682572d4e392471c43a1a3ce0e848fb4e498eda0d344f04e3987da09e40bd876c97e32fc421c824684f30fb49a389d70eda2d4c13c4e219efe10f47c04e199e1a3c947b189991ed509e66ac83cf04f21e22227d7db1ec9083e06f820e853b113c14e4e1388aa110c886405780ae01641b84de78eda05f41b84de19f523dec3528fbc9b2f13643bd4d6d9d3e47ba207c0fd081d35763a7840a9ab3514ca3f87889a77222c4314d158b6616b265bd4f9079a2f949f980f506e2050c9784cb1af9a359c36f825b001e5984985976b05f130361538c02801f359c36f825b066210741fd91c72cc24c2c0074b1d963a2fc2603c4d31c612fc6a47956b07d92eee12b863f12452e5e18289988ef71dec38e468fa88a13d43ab876506961a3a13cc17b04520db41b88279172d2d4e1e7876b28fe1c3405f8adf16a60abc1f6817b06da0dc45cbc7510e9e0d4cb7787c896a70f246b386df04b659848e3970a96831314219802f108d2cde188870c961b13d40944ac18f0e5e9a554c12303ca393c09483c91af104a63bb83b513bd0496094812507ed28be3fa934f13470d3412b81712d4e0e024abc4d511ef104423248498822108423242b18ee61b2415847df90ba203c79445ff9ab2170c6ae45e987ba16cc1ea85d711121d0c26184850b5a15a601981ac88ef1d6c3ae8dac85630ac49d541ef8eba15a49d5411d871a0474b8c4165945e17a208ec1ef1cf617fc08e81651cf6047423b85fe82cb15f42ee811502ca1f0c9f697e283df04740f785ff871a17fc4ab88f70b4e212434587de92af1b341ca8bb08fbf1d9c7e589c30ad6379a2ffce7b109223dc2ff811d0ee60e34345875504b6359c1b8836b26161034b30931d0246050c3a887df106a2b8c4ab87b111964eac4358de12dfa340c2b58ce292af351404e894c91ef39ec08e82210b76365a2ffc11d0ee60e3434587670eaa16042dc87af134639ec1b9895717e2051c58684ff0a66122452a85ff112e22e447b93ab1f9615ac4e148f78eba2d44ba68cf503aa2d4a2ffccd3199e2cdc5d88ccd0bfe33523d8c6c9180d1ebe99e8d6c892b1ebca50412f8ece377a08ec38d023a0e5466b411d823a04bc1ca838d0d16333c66884950822333224ac773199e33443658576825f0e3473d812f0b4e28b43ef412f9ac61ec208ec38d0d160474097814706e6052c99d8b0d092a) (ReplayFast.packedGroup 6 0x243a038c44f004a376201ec0df041e1fbc3d48a5900e200f4810421b94ba29044f5893d121a3fcc5274009801e04cc3938203079a42b400483eb0017062413c85868013080c00787230e5603ac199864904361c9c9828785079a0da498d97c127420cbc9cc870f07c2002410b822d0f9616fc262839680133f4c0c485870be2180c2d9800900c20a2471682ab004a0e647738f451e82002c06e879c87330aac71680611fa60e641ba8f171e323c6c2568b7887333f4c0738b3b08f2002c9eb81bb22cd00265c180090732113c79c8eeb1e4a00945bb43999cce0e7c06b820f0fe621841cc838d03762e445bf8b7b170a1044239920481cf018471682ab01ce0c247848f211e82037483e40e79c5a3b9c7728ee31de6039c83e400980123ce47758f0d1e4a03645b140099706399c004839fa2e211548bb400981ae00e410787ef0fe61f3c430839926ee06ec86d90e121ca002486f4399a27244ec89b92f88437003c3248369026603ac9d0872b0e461c9c10182470b0e05c413c83a1043509e60fe8398843702742f8978507d60ccc197939907c24c6c0fd97c104f238b472482ab1e760c2425087cb040a086c1cf899887430fac0078333065e4e6407593a10e561c8c10183e107862e1c0fd8649013a091c030858702e217c44fd86030b6609e47168e490556266479d830909420e7e243800a861303643c842ab860a0c247be427985120272101c69d001d05e614182891d1904de2278299074102ce059828305123e1a059cf69053247ea007c00f040602cc00741299c66398ca9e8e4e813b17e4753400f825204dc0bc8cb7001e1fd41b5837126162f4c3a7835102860244114809d05561bc4328409da6161fd4048836b0e9e1d4434f8c73108d003e0bc8129001e02741e68bd3042e06fc1b480550266095c2738279056333b41c68e0c84f31b9c45a409d825204dc12b825f0c7e191c1e68bd3042e06fc1b483c90f0a024404e41bfae3a061a0bcc1290ed904de12d81788253157c00781bf0fea0dac1b8930b06a2048c0a18137081a09e40488b170de20aac09480291bca2bbc37742ab83be09d42124129837e0dac1a8837102864c2c3fa8279012204dc378800f162e0d4c41a817b0ea2157c34082b10b0e1a7c0948ae308da2fec9d6897d0b220f44b328e87172235e47178e751d460aaa158c681026e06fc1b8930b0fea09e4048840d02f6157c007858507da0c7c34c8bfb16a61e242e0839f1b2e34d47308e4d05623a0a1cfce451cb234a473c82b18eca27da13cc1bf02f30dac1a8874f261605e209bc1bf06e2048c985855f001e09e4158813716e637c46f28aef161a354a09bc1bf2616003c13c8b1706e205ec3fa855f0d020e7c2c38ef9026e1b1c3c1861b0b2223ac2e0897d2cca2e447278d7916ca39d21cfc279037e0dc40bd836b0ea21fd41f6830f2f420cf407e86991ab23a2c7554279837e0dac3a78162837f06fc12d825704f2161ca7c822d061e3a4c19e8369026602dc46642ab89aa0aaa13cc2790ed50b766f38f6c84f319240dfc55f001e06fc13c87670d16161ca7c822d061e3a4c091836904b60cf405f80fd05ba37c43d18de485bb1aec14e42798abe003c12d82791722398c7278587224a13d41168aa91d2509e63b581bf8abe003c34081bf0ece161c6b3864729f208b4187833d26323a4c05d836902662fec1e6878510fe16cc58b897d2cca16420dfc24f0abe003c13c802916e6382c6f88de509ea1d5c12d8bef15de0c8c1e089df11c21e0409193a3101a4d1c1b682dd1aa60d140df839e84f3003c12d82791d0e2e447278587182e53e49d0840f1c5e13542088089209509e6323940317e228bc1f6817b04f1171685683288563539432841d388aa4b8c954417982c61b7cb858053238e5f3405a80bd15a1027649185be808302cc101400f801e080c059800f808202741b8836b06a21fd4007868b0ece05e43be812882f308b40bd81a51f6e0a4c8f14129a9f204a2020c09d06d601041f5800f0ece0dc4114874f0ea21a7c63981d3105a243a020c09d06d60d441b8814326161fd4007817929f21d3c6588091107a5f345f28e1703e22b1418787510ece0f84bd0869f067a04dc32b80bf11d6121c1589425158201041498289071a1c4c86a91b71d3629f2158c40b0cd63a5c76541798fea1d9c094409d801e1a2c3b3825b013a05e430a822d034a3edc158829924c90ac6a4d8289244505e60bc8229079a003c3b3825b0d3e18fc9b682b10cd62d043c44397895616c2158c397121d05e630a809d84b6003c3b3858729f20c3c19e80bf04ae097c1168e9326320da409980b710ba02741e6936b0b8a1c34187833d01fa02fc40a409d84be003c3b38587045a3a4c099825b29f20c3c19e80b710ba1f2407e80bf01760da409193192742157c12b868b0c92191c1e6936b0dce1e142d9887f090e102c279838d013a00946798bb5197633fc1d982b0813b3a2c671974d15b1003e322837106d61d3c98587f5013a003c3b98143037a1944b8680910de205e498583711062081c116817b034a139c45a8b751c1e37a47018ddd0dee1d5ca49483187da0dac1a887f50efb4eb42124645813a06f432294f901664c643be949929f20c3c19e80bf0e1a03f4116881591d6121c18b477d813a06f432294f9061e0cf405b80b3045a)))) (q (q (ReplayFast.packedGroup 6 0x2002082c4431d163cec22f818d1c9207ac105846d007e1fbc3e3938f020a10ac795409182f60cdc013862b012201541b4825704b6531c2534091804e0dac98581e502860c342189723104e359c048430d82f6009c1b58751061a18ac1e2867e885b3d4c13e8f66878b0dac3a8862b08590bce1b5842506a24eb20dec44f06d505ee19b817b06e206f434f952f1f1106f60bd837126da009c0bd836d0e9e0dc419b825f04b60e5c4138431078a1924b7a95cf09ce284c26181bd0452211a0dec0ff03020c74375417b866e0bcc34f81bd072e0cdc179814302f60da40998e07004d05ee34f802726160dac4eb87510e9e209c32883f902f50bce013813302860bcc1b4845327da096c04844538f8611d2179c14326160dac1a88453107a020c03f82f30121114e1b58751004e10c40bdc3ed02f605b42ac442d8f0e114c0b88554878b10c40ef4337879a0cda02bc0570de10cde1e28337004e0ccc1cb8932878b0f341f68229004e0f14be08932878b0fb411481f7004e4fb41a783c5268e4c2c099817b02da16c42ad842d0f91156e2ad8efb0992179445693bb174516c6a08961b0ab5141636693aa897b16fc4fd430d861a2062231c0d1017e0cf222ec1050f8d115e1e080892d210046008899e889f1d4c9e58af681d7113c075846308ae11747c844b1ad3e3a7c9958d6c88b34e3425e8994888728fc4cf84431fea000422c81bb20e9129e46e8505006d11e6a1988af13fd11b625884a71f35118622a84492489117e77e8f0288b725644b490aa88b34214221908688a72b042ae444f81d6113c22c84511f61113e7cb845f24fd0bbe34f864e804f113c177800306e24fcc013444f827e000a207c2050e81003e007828d1f0e4974224924e81d703ac207845308aa3eda207cfad08b64aa2200ce0f1bba135c70142ef8006087c09f8e9283a74a14b4f81d31f6d0046008827f10010536177814d0801000e0f280028017002c9d743f1a60a51fc4ff43a1ae661e4c4c2439fa8a61e221ccc3cf06790aae1ba8f131c260aaa1cbd3ed01210cbe29587830ca50aaea368f1481f302741418e8b1f02491c21e8f7e80e31a7c0de403d82b220d429c40038082000c01e952d01f200f403881330286000c36a832f0452085c15594ed05f90cbe07c803d00e204cc0a180030daa0fb415586f5065e14e471c84d0865f020c1e2947a855703ec04181572d9d09e67dc8289244900f600180f913f61b5401e87f506d60dc4985874f06a60d440a197c1107a09e4114822d042e0bf435e84810b7d09e636a93af07da1c8cb6680fa807b1a7436a82ab0452085cbdf803d00aa04cc13c94ed0c7e0bf435f88ad0fd909e636a872301f6020c11e87f104f220f2155c6d51d260fb402a81330e4603ec041823d28f620f41e2827988fa27fa07cc0f9000654b4001827901f20dac36b835106e2050c1a98159106a30cc34f427981f20dc40a1836b06a20d4c3a8930b000611bc5c386d702b21e1441a89ff0b7e1e1c2d8420384fa3daa0dfc7570ff5035e6f3828b01ad0676982866b13fd03e61e480f8831b3e54a838f9e81f303e400181bd04ae4c9436b862d15f214e207dc6bf0d8202140ab40f981f603e400194ed04ae096c31f8647264a1afc36184c3122903e600180f928f6096c157898481f70fb4a3d800301f61a7c083c701130903ee34c8bba81d74a1493d84611f25039e0738e291eaa0a148e740e7a3f60fc48de400f9eaa477c22491d4801358dca3f83f92c09000e0208009001e000c1b5874f0319000e004800300e31dac7498217045a161c01e4003801e00240018229045a0fac36d96248017535407d40038c2a003c1f693a1066e4ebc98c8369026605c4038846f01ce06fc08386e128fe1c7c005931b03f6067400184c3121d000e00780eb08de4ebc004878515f6180c2d980030d16355c7048e0d1bea2dd46ee8a571bf9067600783ed00e2041c1b481bf28fe00240758055016a0a72083c00f07da01c400480eb020d000e001937b033a128c95641bf801e0fb4038800901d61be4083c6db0e5903ae39494fe81cf0da402a9499016a5812038c0090ed6161a001c0710512487c907922522f6438c29e800281af3d8c2238f6680e33db47bd8f431dea3c74737830501b20dd49c140098082080c00487f506d61d4403894f9034a161cbd080b280e300243fa836b06a642b403883eb031101c600787270f0a1c8c1018b450b0d00f69a781be8013003c101800929f2161c0d280b304761a5cb534009801e03ac004934f268e0db41a985c48013003c3938203026600241f5800b02e22f4c1e18b86801300240b8816d0c2900963a9862f0d1100261b4800f06664c6c0048649065e4e6407593a10e561c8c39382030e1e0f841f5818901ce161c98285f10f0a16cc01e8289004a37645f18d4916d6375415381931e4d00f65c18071007a45d48b8917d200245dc8b783f301ae1cd2073c369001e0ccc98d80090c920cbc9cc80eb27421cac391872704060f840c4858704f2041c14488f30be207ec24384a101ce099c34b8e051aa22fb45b88def1bae2c544da8df8820f17c41f087850c0616cc24384a1020e3d747b783071c31041e5c181fb007a45cc89190c722f245f4800916f020e14f406b88c484f3003c10181890b0e1cac3918727066e0ccc3c286030996) (q (ReplayFast.packedGroup 6 0xe54a9948318eaa3e9c5e3838b072a0e3419187fb199d13a609981470286056463c9661106a13a2065c1370e821f0c31186e3105a2f0460880cb17f91f0e09b87c2905b0c8c3718717117222ec45388a10cb61ee4665419f8f3e067c38b82a70dc635d20cfc809114a0b640cf88308e3f2f046878d01064206fa056c0ad1af634e4728834b0eae1c7a056c0ad17c2372c6a3882d1b9d02b61938389178234cc66580ad1a6d24762b08d2c919b23345b4490d978e23e636886cf2b7d1ed63ab84ec89d320043da447f8de618b44c289ff11f211fc2744829871234b2274c0bd09d220a247cd4792b4a0afa46ec11d19be372c6e887b91b9d23366d38be11a8e36646e8875706461ddc3fd48c5871234da050c88b2a5e0282445c6db2b4a5b0413a80a090af0a8c5c28b7b17022d5c5c68b49172256d4239876110ad0286b61832109da02841c4887f99e2340468d8d251a6e1ace208856316dd02866ba8ccb1ade35846bc826708e602248fb80a1204912de1518dbd1b4e2da46d98d471b8a12dc3ab86b290c30c8c1338089203d215e311869090630224715467d8cfa2ff43678c18905b0c8c05648279caa07f49ca48198e0203ea37bc8890e0217a2201c6330e02508c33f84030a19182e37b8b69076a351a230c78d08c116b62478a6c88c3175c2d98aed0b59077623083e708a5068e30581a303b9113e368844e88c3491c2308e2087d308241f4471f9af630647988e86815f02bc37b871f1a8d02be15188e70f0202bc465471f8e3e2da237ccabd154605ec25245198c6a194a057c8671102209440c8519104e02bc37c882c8a332dfc5c09445171102be413882d015e064c28c8d2c905b395ca228e6c904f38ec721965f1c8d20666b28d69288a35c240acb931af634e43ec8e76862f1d5c6b28e4b1c76390c6f48421062e3a82406c3dd01a520069b883150f791fce2dd836d2cf60d4c0d396c48fdf10f47ba47cf96d236646e28da7162236323e1cd75171a397c7388d331c5626d460947bd8de619723c8c79102291ea66ba8b8d1ce21f6469947a38d861af438394788f2316cc2eb87908f372c0c4938a0b12be2a0c7f98ad68f23182c3de45ab8f02277c41285aa80d3179c2818069280e15740fe831080033fd484080008b57343c7278c0327c235920d3c5d7034e1d442d5477d81b62f845b48cdf1b3236cc6a38dbd136a373a305c60b17d11d067438e311a72399460c8b931cee26d46bd46a78dc61a9a394c7770ee635e2393c2a707d1033e4ca85dd019d1c7e6de8da70df302bc6e246f787760ebc5ab45ab834616aa37ac021003e1c1c38282bf09061b0a375c3150dd31afc360863909051b9e0fe81b08d774c9418a83df006a3a2233ec6d30da238c22ffc5ff1ab519e623e87050d7919d65e4804f07a5197692d87888c8b10fc794463587fe53aa30dc751042a0fec64984832eae033e06794068c2b17742be95e881f703ec0418157137e00da2cdc59b0f1117e61ec87ec8bcb58c43c445659b5215942b88df28b8b17bc4db45b182ae15643a980352601156e44588e08ab3055c01b84710d7a1b0c38382be89bb15f44e4448f8d725e3a034c5e709ba01a21c5c7750eee33041c58d3e88bf4c1434140e38de62b9407142f38de6038e071878881b70bcc06d8be0835f583406681ae81b70bcc06d44539e760b0686284550ce9033606682c111f111467068ddd08e637f2227c3b92689112ebb284479c9e300c6b28d0f27c2369a049c09301a51006a19940b0d790fbe20083ee888758fca94443f8836352a1e2c3c51ac110b604d930910ad027eb3d809f03c110ae2dd9502813f027c05d936088030ecc1dc8d4687df2f341d78be0878b36646808bfd27c238ba1cbce4f181a35921a1c6350cf1078e3a88d5c808f011c0bf81e2866f18d433e40db87762c62058c0b108960cdc93f844524e502c605880db24f6111c937433788a210fc94a42ab85560272194d7cf05e90c5e0c98b7e862315243cd430da5661002179c3c107722da2161c4372d4a56ba158c0330b6a1204374413b86e204ec0ac42af8e0a5602151c7750eee35ba108d575031105ee5578aa315d6158455e417989ae5062020c4c10f11009e020802680af497c141921e804f0f340138d63004e4d2402b414989b233fa02bc027043e0fb41cb80270292008409f95db03020d0c659402780ae53e41f5817900ae009c2be971a82f3015c0bc8027128e20fa0bcc39700ae20fc013413785861bdc5ab410582f204da075c463291d035e114893280af0f34013934b00ad02462168293051246ea02bc17b066e009c048869f2a6204141b8934706da275ca3d874f06a6035ca19805704b614e42318b3705461a7c27380eb0a921e2206bd47b274254c434f825b0f92118c1088e390a722cdc06b82a3862e0ac206bc69f09ce035c6f383171f623ea47d08ef51f7a3db4247865d1c4d0846231869f09a25bd432684870f06152a082c17b01220cdc013810506d20154099825b298e381a082c69f05e502460bd833701220dc49a3836d26d61d3c082867b03be0c442638211030e062c08682a284234d1c1b880270a9a0ca2082c37106da009c1a9835127424dac32b84e70a6a0f841b0864904be096ca638a13107a19ac15783ef017603541148f3f030207cc082820b04222dd2105c99f0512) (ReplayFast.packedGroup 6 0x33e380848f0cfe27fc21887012d6d01ce0738ee101ce01cc0678cdf037e0cd416a40cf81ce182c0398003064e06fc06787292e1a0cd416a8d0f1a66340469687570d0e05e219ac25b0d3e15420dfc14d00e5039e039814d023901ce0018073019e04740738c191a7235ec6e885a91d0e0c8439340e780e6047489280e71b9613a45f040e780e6047489280a1823a20d40df8389096634ca039c0a11dc20284039833506761c440738d471b9637145f08cdf1b321ddc34382670646135ca0c81011d5d039e0508073066a1c4419380e70712343c6998ccb1a5a34043ab86870eee05e219ac6d1106902860508bc681d30e8c90b82a108d614e2050c0730e22000c0508777072a552a050c0a1071a0e546678cd119b210bc66b40e78006028631694ed0c8a0d6a039c0030bba501c05d938d0e0a13ac0744003800601cc0508feb040a039c104c02707bd039e36e80bd065a0c5451040a181420cd401380e6833f1b64380819f1865039e07380a1041201cc001979302763b840d287290b0e06fc36487cf1f4e02b4273830d1dae2412073c209000601cc0738351af261b7c12d89ef2cc25ad417c8329012a471a19ac0270c1508261b98072833f166c3c2413b8e0206741d0957c81cf18cc36c87012f1e30cc479906f25da5e9a050c0730006028431986d90e021afcb9997c880e7009c001819f01ce000c09d820900e63b8419d8335106a0c8c31583690d021a4c33d973306a10da641a8323224a1ca419d8711034a161c768830d28310cd619d86e10f7e0cd4349883505360d460d285871c1a355c1539230866b44943948711106a0c8c38b88b9103a112a104c209023904ee001820908c208249b8811d06761b9c18b8fa7106a0c8c12c83890b22332c09d8d24862f30646bd8b931d0e374473b82a703260c848a1425996d2351c6e7813b1b7908263198701091e16b40ce867e81cf039c001819fafc6216a073c0270006039c09bc1470a6e0e6c315843f13f9039e0cf807301ce449419d8729026e1df43a083270367139c1868ecd28322384349932f1aae37f47018b752cbe37d20cfc02700061e3431581b30f121ae433f8433028e067a0d9c003188616e43c6807301ce1c2c2c08147049614cc4ee888704561e6c069413b854e064c8a140e7814201ce00187010dae117c4ff4003804e000a004ca8f0f6e1ee2001c00900060db409d80730dba096cad2894d04ea402c0d2858701ce0cd4be691c727fa0962039cd55023a01ccafd80cb096e1b74394825b2b4a5b0413a81b3199621fc5a441b3862e06cc1048b8d1cbe39c43598e0884130d2c3ab8623115621f41c48dbd134a2da20d9cd751ad235bc6ab826708e6104421092052bb2482209dc00306da04ec08e860b0e525c3416a8d0f1a5a2d2469c8cdf1a0206cc3ab820929250b5608e970d0e52182c1b4875705a904ee1b680030f220474b8680730e52032cafd8757096e04ec31183511a36332c5a48d391a021a9c69243518c46182c1a8834b084622ac343839e8277182c715813b1d09108e30582670c46475c45586e3073f207c40a435186a235d21b6c37300110da644b889f071223721a8cd7b0ab61ee2159c2752a5e5e52050c0270239000e00480a100060aca18bc3891b310b561c48da680071bcc12d862d13fe0b5400180af279d0ace0a680088367247468d414d84b631e209dc4230f51032e2768da6815f1d3c3de82b312fd02b64148dc48143002412d80cb06d501ce0398d1b0ec234ca039c7630eca397a004c02700e60d4c050813b049e053408e80ad001242b41b485870615002636d8353282a1e6cb6c87c9087e078c004839e815b047405780ac829b01cc362874f0dae04ec1a983510f4622c4325413b814201cc09d814d06e2048c2b085aa829b04743a780af0db6194c21f839b0f3502be3a880af0b6a5c1c21f81470a6d02be08e80af096d04ee3628c78814301cc1a98c9302760da40a6811d0f361f24050819f8b7213fa0a6c13b00e61d3c36286d70f46510c140413b80e60d4c64981b30e9e053408e813b2c8a1e6c3be89310db620d421c8653087e222c18b8856827701cc0a68c93027602820a6c74f0dae186c0ac413b86a6032c08e879b087e1a7c0a640cba9da04ea039c02700e502be09b87410cfa1f0c34380ca80e74ce40578711033e0db4091807308fe047439485ab034a16c47e58389094a343a2d8c3892d7a2f022d5c11d0e52371466f8dcb1b66351c6d3868f1b9d158608e96450e521c440918fcb0712343c696875709ea15842d543e99c8e3594687839707d113a66e784b38d0e20b2039c12300e61c4433e84e91b8a36cc6a384b31b4d13a609180730cfa1c447e583891a1e332c69684b38eae1d2ca2241018dae09d41d0810080e72d44388890d072a01cc54a93ab0eee12cc69e44b7823a06fe69b83891b9d02be0cf9339097a4ce40cf836d024606fc33e80af0f6a12da0dfc36d0266050c99c811d29da1b5c2d8419f804e0db40a381bf014216cc4fd87908143047439496450e221df4b6184ed0eae215c462819f0e821b6cb6c80a0833f0c8447088c327461ea4343819e837f06fc1388790837f1b5c316836d09d21e8c0df86bb12fd06fe1b684e9049e051c41881bf106b5b0c5f041bf9f4e0a8c4668321071213b40df8d0090630db4274824f1062))) (q (ReplayFast.packedGroup 6 0x1e343c2878901a65e5c303860501fd063e0388003069a00940a382bb2602026c0c7833685770d34a5e418f8d0201c4001834d070200940a3817102de0f3419d809b2afa1b843c3818f034a02ca0c7c003079a0d341ee81b1035e0f6ca3c8025028e01c41c08171138a100c0b6861d099a039e5fd897d06761c440c780e70eaa503c2b242818c560854326418f97f625f419d8711031e039e0738316831f1d540c7423d82f61be44ef93ab0eba2a22088d3ab072a04420c7d3ab281e063a038c07126d206ba0f0c6d703c101c600183cd00e20cec1a68381004a05bc34f8f88844b217449142158c8618d20f0d4ed0ab1077e6c98da11b0e36dc96b8dbe81cf039caaf41438e46050a0ccc63303321d4a0dec08300fe02dc061896a835f1fd400141ab805600bc2864199af1e41bc23341118eba366a039d4ed029901ae05d9648804b4d3c001c003069e206c0018a2d00d6000c1a793ed02220eb40cc8503035601cc012930a8333000c1a781110331069e2bc93b2822301ac001834f27da4c2c9a38055047a17cc3a980250c5a04420d1d2c72aea155a0cccd9d268d01ae013806a82cb39747b1827b1f01050e39080ff044901ae001834f27da01ac0b284ab04be096c0a1931b035621743a941578da613d473f41438006059403593ed069e12ac09fc62d0ea504ee37980fa81b73f546e880cd9faa0b12035c06b027e01ca057d389016101ae001834f00d602bc03986df04b618ac1b9954f0a3102be03580032616000c9b6834f0c56095c3a980af027629b2057d60d019a4b1a035c003145a01ac0398147097a01cc001834f1b3a02bca9d81ae815f000c1a780731b3a5cccbcb8143026601ac9f686d50de60af415d8157015e00dc35e93bf2d8e1fc41fd92ed21ee2b2427281991f4e036c6c680db071233c206dc2ab1a022f0474580da83330e547d389c3071a3a2c6678bb101b7022472440af8de61b543988e7309c617e44c2406b80060d3c19d80731b3a051cbcb82a12e6601ac06d8165049e02ba0b2d30b0005036e5b48d991b96374466f886117c102be06d8fd5106a0e246808d0f259e3492035c147072a3f2c5e3838d199e33542d38cd900d63342039d347000501ae3ba8e9c80a336646e784731b79000e0018051015e059400180af1ac60664035811d00e6014400185b713f60cec0d181a51dc2139c186925d064e0b120d1c0730b0e0666001813f00a208840d388eb20ba4f541b5406b800601ac028414d8e0e1c14069414b855e171a073c8a7112e1d5c39b8e4f072e1aa2065c88f11721c52028c02700a102be40d813f043e0dc41a983ed2316336a056c6dd1bc5027e31181bc80c70e24699405180a2000c09f86db00c64f3c12d80af03e220e417a832d0e461972031c00300a227ec2de81d505e604744be964500c6372c6de8d4719be36646d38be11b9e188c27b84730ec61d5c348406380a21b6c001940905e65b640ea811d13f616f40db83611002027c1f7964512fa23849d188c5088e0f1403196c327c20a9c699955d1a49027e3ab8e431c2a393c1cb84731d85018e4be88e1265e239c4338bcd00c6032a039c14b000501a626c964a80a3000c028814b0c5601cc034809f1ba236f46cc8dc51b4e1d5c07386df1b1a02b496b8dce81cf366426b86cf05460fbc5f083231cd6506204fc0031ac6027a056c701091e30cc050d2ed0cfd027e039800300a218ac034814b054604fc1f7881b2bb60d4c12f80a10d02008c0ef86f10c9a1e0c04f40a19dbe19f41c483271a0234b4687875702f1018e3ab8d711ade35e427b92dd0bea018a034c13f0b7650240348ddb2862068c00e83530331014603982a3000604fc056867d07de206caed814b06a601440508dd11b9637146cc8be11b4e1a1c07340a1800604fc056881b00e6052c3a787510cfa3b7c05086d705020852056c6df279e096c3a782ee80e70474001813f00e618cc380848f0cfe4bb42338c33062a0f7c3c1893680e70474001862d0dae05345e3838b10361d44ba986bf0dc20e54039838d176233644c18323117901ce47c8a7480a316ec3f9805103c101a620793948007000c03982d5015a179c5728069280d0b56bdc97c1126602ec56341f98eae539a065c32127ed02b603980030b1e0b5408e80ad12fa07e406585bf22c2591425b8fa7106a1d5c305833529ce34045888cf0866b35846b792d71aad07e60fc80c126a907e60018579028e4ecc2e981f90c861912034c20100d10c7636a94a485ab01cc3de86f3062a261212cc2492d6901ce0138072837f09f48a041bd8dc611cc26b8bf681cf1d5c26b964a819f140c2f397cb063a1c3440184c32f4901ce03980e71dc101ce07380cf037a373c36487290c1609643e7825901ce06f451d80cf00e618ac00186450b1206fc162c32317c1096607381bd019e01cc0018d17104e0d44373937106762f841918258837b0c9c07380cf0e5201cc315860b00065c340de82c52f26096c0b189470d020c3432287b528310b16b8683270e52182c0df8fa707d20e24bb28d011a5a1c7c45c84d7052a1c720dfc33b2e1a1ca430584fb058a139c186922f1d9a225c3c088cb283222e441288550d261c641e28e0d16ea2fcc70186a5093506f6039862b0006345c41383510f3631bc0de40cf80e618ac067800281cf01cc001811d0c66) (q (ReplayFast.packedGroup 6 0x53b46108c29185e063c3b4814b2cd908f6b088a512b4a0f24b5a4111804a03340888e7a844f03b436f9409004903b601280ed044e083408e42278d16033411380ed004a06841c6839317fe51dc0438c29184615bc1a940ed804a08f40668e7b004a1b5c6bb80ec847b1b5c0554227804a1ebc18b868b019a009415d811d071a23442af939d063e2fec1a78b7d04ae0d44600811d044e528c2dd8755112e239ca0c93ab11c222e443384cd0eba4cbc16288eb1a2233d411e8d0286a72df43aa8b9529d2306a1a8cb7d11a2157c2dd8d0d185e33fc5df8cc906920a9c1ce8cef15c2207c2088b0b1a310d3e1e4811c862f10ac01243158dbe3bfc4f796612e765c2c04c841c85fb1ec418b8d3482db18b40b68406827354dc09c42c58b761774542853f08b10aeeb6b8024852f0ec4293423dacd6262443641f7990631d463284112de5044636b80ab0221063e46c879f11a6213c0c7419b858a2eac3698c7a82230564a9686d71aee1bcc08893bb01db0f240114025819a07dc1c680250726308a012c02505fa0e340668bf9047a1a2c1c98beb0726259458d831701da0ed41e48c1a81db0f949d5966d107e0a5a012c2bb03ee569471286db047a0e34066868b0ece0e4c6108b1b12ca30ac3ad8025172a0ccc2cb8a51275e53e418a96b507560f1c10380ed0336554c72d80d30f0a058c278954d0b7e1d34a704025819a0e4c04386cb0ee63894615875b0d160f0404484092aa603341c986cb0e4a0f246128c1b054e009440388672b8e307a012c02505b50aee0fb95a5071a08f40668159069e0e4c31686db18422c6c60f8b9507821b4c37982bb0d7a554c235899c869f0ccc2cb8a3506390aee19a82bb06660d0e1e496cc862f1b24b8f42fd819a2fe41c980cd03ee0564a9686d7071a0e846118c21062e30a42b784d709ce02446d182fc862f1d9c18b869e866f0efc1d88b34862f1e343808c33111226ca15ec6731869027e6148c2f184230ac043809f184d07de11e83170dbe0af42cb94d514a20ccc9d780ed03ee0c5444c42bd819a0af418b86df0ece139c6a7841b06525ccc1c68393185e308416a8da301210cd63798984862f0af40668317065b0e4c1c68aca862f0af41c982fd819a0bf41c68b9485fb08f4066868b05fa0e3458d83c10792306c3bb93ab052e1d6c6178e2518550bf636982d9871a308216ac4d52cea3192162c6cf0da22e7215ec5b9047a0af41488581045a283c9b2816f0a650af64718581045a345c22142bb8c5a22b436b94ed0de639cc42342a5810e32245988c7b194e2bc463542978eaa4eac44b875f1842032c61442819cd212720cac19518c637fc63341958ad613540ca8c9084d717049a8425f97f64eaa12bc387010d094eb6983c906bd085ead985732c6501ce10b822900e508f60668e7a846337ac1c88dba84370adc71185390e06120a0fac50703e908665e4805307a5085637981e107f627fa0face3d0ea5078637985e513fd074e10c822b05f905ae0c5818703ea05aa0d9ceb701e606120d7c6d7288506ae3a2889680471b5c0ac862d2cc24c7401187070dea0afc01e418f91660f2c235847a82f75274135895482db19ac97689fe826f0ca429480bd058d04ce18783408253194432986db0d3d044639092e513fd03363b38002804b0a3416c4023930a27fc15f80d11365000e001935300060f5401181d500061eac01181d500060d34a1e8003079a0f6c1a681af04be524412b89c5070203340888129132e08946fb817b004a05bc059412980060d341c081710b0e289429b4111819a000c01186db132e16fc3c240cd80461b6c0d7802511e6000c1e6834d04be0f6ca4889c504ae0784b6c9797028e08541c0816f02da05c44c7842d28f20f74066812902660444ae18247125e04dc5f98ddd1aae2b4c6fe4137872a37aa099c63f10ba35b410d40cd80461b6c0d780252f2e000c1a6814707b652444e288f3042a0e040b7816d02e2048c0a8825704be263c0f0842d079a1c441ee81330ea6044427983392a3a570c2e0824715f603347048d571bea37f45ba8761138d03364be80cc826718fc42e862f03a6086a088c9310db61d4c48581ab028639cc06940e788224cb2038c75d0549008e001834d00e2008ca2e80e7128e094a073c003069a01c40118297127e06641e6871102ce026c4cb94bd0fea13cc2818007106625f4a6986672e3606042af812313be2a8c4888a1f153a2a4c52287551809026e9c685dd0afa19da011c1af04b606bc0888007127e000c038826d013604dc1e687110dee0d34a5e825f1b82041c279802329a6280433380e70b0e062a088c003069a01c4088809b0d3652f2088c681000601c40d7809b026e0f3438886f7069a52f412b825f0c8e13cc255850b1032161c05b94d31402199c978818b01cf048c11e409b835e096c04d40cd93be044204dc003069a0f740d881af00e20f34388833b031e24fc137800704620094091814702660aec0838281042a13cc98081ab12fa1b1c04d83432f2e1b8438480d301ce0b1452f8317019a06ca073c97d067608ac07f84cd01ce297c18b86931bd236345f98757128108c60d7818f000e000c038826f079a0cec1a683dd0cd219b43a9899703564d3c32382bd0b0e1e241bf806b04610b162c381a512fa1c445fd84e713be091c0888de8857b) (ReplayFast.packedGroup 6 0x30da012cbc9043219d400e80210a6e00943a7959b1d6900960a98e8f0905008e3b3868b019a009407680230c56389404981632f2206f420696ed15fa027c28795370832033c0c28a5b101e217c44282a504da06541ee852309e6147c28e83812d0a14040a8875d0ad601c43b485c111a6185c42784e71c3a134c55585c9093e458c09890b8813f033407680231c4a024c36f96ed0c56058c2069791004a1a2cb41819d2d0a046c1ea809f0e0230cc0b68a97281a26cc9ef80a6833b15c4ae8411b8dbe18ac0b18e252f225b4c1aa811b013d0656524866f26b506163158163083254dc18b8368819f18aca9b8419019e086c52d411b8e025f2a04fd6611a9a014c1a7841d06520bd41fc80970682046c137867e812700940118e2501da0334345876701265bb404f837f030a22143b983d50bb20d4cb42875d117d0616a9694ed02b20cbc3808a5b033a3fda094c39b09fa34842d28a5a819f0e6c27e885e8127008c71280ed004a0334345809f2d062bf41ea85d92dda00f62b8841104e1008e011803d142a024c01e8023267a03b4066868b0ece1a7ca9688850ee6258450c80ce812700f4b088022807b024c0c280ed004a03343b38231007a052c0944093830a056401180250ece024c36f81630e9a1d3c318862f1a9e095c4fd4093830a056401180ed004a03343458213012628640d081af27561cfc3ad839f027a077c1c88c6718ee387c642413d8b6e0f12049c093019a03b40c28159004a1a2c1ea8350812706140ac802301da0094066868b0db65784ad2865307b60dfc139874f26b627141ee836d10ba05ec9b08221126204f404981da830b59840118185004a1d9c0fb82d7032a0f5411e42d78046511c0c2c0cd01da07dc109840d0046009434581851432068401e81af27561d6c13895731909061616b8231044206121a8c3ad06a10b5e1ea85d9035e084c11082d7030b59842be81672e3606140269723005e24b21b6c03d06a317640d7821305af0e7c9d541f7aa5a00943b381f70d3d08f636f869f047a2d54aca82f884af28141ea894d013207440ec92d5006d06564f295a528620f544a68bb727f206520fbc62d0dae0f6c19a86f30d7a1e241ea82d720de50c4bac41cb81324bd20cac1d906a105ee84185d70dfd05560bd8a66826f1b443678bd08047008c0768025019a1a2c09b8155032a0a94177839f07aa2ebc0d78217275506be9e88391153506563b3813718f1055609b802301da0094066868b04be16040d783c706da072c5d782a5073e1d5412b88c3114a1e7c0aa8391010e38dc0ca8dae82ab05542b58d8b1b1235f46c38dff1b0505560fb8db11b5a363c0aa8d8084af072c12b438b872631520d7c1af004507862108c40826f008c0768025019a1a2c1778137078e2ebc0f096030716033e3b388852d0a387406781ee83c3008c01294ed02b2106c20c880f03c218b44fe43c787aa009210bd2b90722085a1bfc395072625ba09bd1210045013e0278136865f53b40ac8a4706fd0bbe2bc832e857f13ec2bc891a84bf16e48a44257975e4eaa10ac39318b107dea9c8086804703340768023073e0854012868b0ece2214118877307aa2ebc9d580cf8d962bf2011c0cf019a00940768023042a095c12f803c819f03340768215004a008c12b82a507aa2ebc34583ad019e07da12bc3d52b4a0f6cbdc894d04ae01fc6a2880c84bf008c012876704bd0a965588391054a33f46e642a58d9e1b246ca42718eaa06ac46987690e76597212bd5a52d51085601280230dbe1d9c066821518f106ae43281aa842b056437982572f96085212bc62d02b2569437982150d7a1e2498e8b1304e204ec8378587009a095a12fc6df02960bba011c02301da033458f80250d161d9c15f8bfb04be00f40fb80cf0b0e0e7c9d587690ee63ab4469808706ca21941c88caa83ef1d541c588cb10d64eac3ad81df07220a945968c67180a07da0efc1df1b8d033e1ea80ce84bf2c7c2f483ad07160e7c118825e878b179c76043ad932a17744018902857f008c07680cd163e1a2c3b383ad078a06941cf82bf27561dcc44243c5804a03b4066868b0ece059c15f8e1d2d0622141c38773025210342bb43ad8046009407680cd0d1617a44988615057e08c41cf838b163e4eaa1cfc75d0eb6276423b438bacde0e446dc42bf819a084e1c98640807b1d9c109402387160094066876702b20f541ed862d0dae10045899661263a008c15f86c3130a00f43c3804d0f0a167ca1195c1030d0e5e1c98b98871700941ea86d711e6008a0b2ce5d02ca3d3a1c3c74d15210dfe20d84190fbd0dceaec962f09950db658293f11a420fec503432f89f62b0c52481672d4a25dc20c832e86d716f4b204369858a296a1add54f16c10d4e3158a4909f615e4218832f0836217a1a8c18b125606021a7d661083a0ff41fc95a3290a5dac33f4317856a279a18ac8a9159e0efc58742c586ae27e215dc4a7006e1d44218855c84af508c0c3404782fa011a11ec69f1a9e014cb7f422782ce061cbbf804d2d19063e50d864e8297059c2be8976825f0d54b69411193f61a7a076c3cd0049027e1c9819a804b00940768a15019a39ec1c980cd0ece00940768111047a089c1c686df0d161e142db83c9062a027a088c38d01da1b7c01280cd0d1605640889409081a04bc1c986df2812))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2378ca5073e03340448aff01b60cec047869f09aa0e5ca93869320890e5e820925f14aa5e5cae7964f14f61a1423390a486c70224368862b09aa0d8ca938e910ff65ea456e824f0d022bd21b1d04107be2954ae7962c866b10442b194a685df135423242cf90de150a093c7750b8605b2034d3970d6a11ea009c12700260f340474013824e0fdc0098a5f00d2049c1e682cd042a216c1b4875b059e0bbc1ea96830bb210bc44281af1a150b3e2b98a5f0eb60b34167888514321dcc28242cf8de60cd43c489ff07ba0f54ba984c10b4217ba10ac395042900662de8018859b0e541cb41b9840e5232009c013024e0fda009c069024e101c1f28bad196a216c6578013079a179c57297cb2c9a2b0c1ea88852d021b84a8d86cd0c462482009c3e5024e01a465a885b195e1a342038a3107b62eb464b84390ace10843b083cd18b60c840098c8b0b0e4a6c9278723067203d4ae187891f3a4a442e082cc802713f41b181b900260b3c149827d067203d47b143e580d2101c09383e5079a140c2f3959111da3facaf493c9027a0f541ee8ae5080a1514409831087cb0e3c0348407024e0f941ed8a3110b610e41e6839f119e5a1c6e58251084206e42c391d507aa351ca3c8335246e0a9c44241b989fa0d8c00981b9236e0f748e5828901a603d47a742338b6a08ca203c069024e101c65a8ca110b632bc1e6840f192e0bbc645842f110a4b5c63e440f8ace170c27c935110e62244b058c7c880f01a4093838f080e216c1e695e71b96103c17787a7085e221496b80cc885f0f54071440f8eb2233cb4385c309f24d44438887b2c3a11ac1ea8d47069204c43118a271109101e09383e5879a56421cdc6d316210bbe2bc82ad05dd01a609383f707ca15cc26c83950eaa1a4c1e683970da20c8c38e88bb11aa1da439d839b00d10f9609383e507ef0f3470e43e58d261c3c09384d9079a0cec06d964d073e1b4427383de86c713f41b143df9d9e37ea1cfc477175908ce119914886c75804b1a401982821f0427f80190a5a203c51241e18d0a0e7a097c7750eee0f946508c470c5a04ba09bc4d9054604dc6d987951b7904de26c83df283104b698885471531049e1e687dd269604dc22c936f08121dac34c936f0052129c1cd86810eda157c223844b024e31245cd840f0da259d4a0c412789ea00a41c78bcf142228346c386d106461d841b184a5294e5064093812d09ae0fda09bc1370eda4d2c3b583cd080e4dbc34c833b089a31646568bab081e356421081e1059f472c149827d1f0247d49fc949d207a0b3c91544078eda4d2c3b5838f26de1a6419d844d1b922f7c6ac842104a2101c9a5876d1ab20a0c14c81b926ce4da424d8f62859b115499641b985060a648db8f4f293a4fe48e282cd202d04de1e6934b07361dac340876d0abe1f74387833b026e108c34c8d59085e06e41c78327191e328c2108ec904d71b443ab844f11961b8443b826a885f0f343ee934b0eda04dc3b586991ab21c3c19d8c531b7e2f646d5842106460944203d1cb03c34d9c9b491f509362bca09bc76b0d323564387833b07361a043b6855f026e0e3c1938407033628f41ea81e0880f1d5c7638461084210ba0f0c7771d92078461d413787362c2409b86991ab213643878681147a101c19184e71d9d101e20384e71da512ae36894ad286d129e3ab875918bd127e33295d90c9908ee3ab8759191107de11d8a42832313f42da86d70c5a27f40fb8191101d126e025817712b5100e14680910bee080a146c40304fa0a4c79c4203851a1c4c101448f8836147420c885e88ff0a0c934447baf2e062a23bc38f17c1119e725812b17191186642838f1b41117e4d1876c88b331941c78d84889b36c41c78c94889731841c78d80888f317c1c78d7e885f31fc1c78d9a885b370c1c78ca68847320c1c78d9e881f0c9c1908baa881331ac1c78d8a846713ec2d28232880f2f6c2108bd4851b1c4c7ab415b851a056a201d16905123cda0adc15b089a3d1a146c28d04fa0a4c7af43ef875e0ec462d43e9832632821f1c76106c50f7e1f3956284df2d3c13743d39cfa311c1df8b5687670f4c5d683b3188d0f4e1de83b117990f1e3bb8a3c873f0e7c214436389ea0d8c25243c589ee285a1dbcda71c8e0edc6f4426b8f1213d413540a78326029cafa43b7980a2dfa1d6cdd1076e32d21cfc8b709b50e6e1ea85d886535e3c2a48426861b0c347408c071c1d0926124832885e70f5417943919c361084715438b81fa034c271833c86db0504bdb836a836709b49ad41878366061a1b4c3950715048601b87c102410d4e4e2803686a31b64055412186b2057c09a83dd02410d3e36e83db07ba1bcc4e288991c461e2407d806a868f0abc423432f8bda1e2218bc5eb0e790b661e883cf113108f611688e3047a0a4216bc349068d013e0278d4c858b22541f1860085630bec30f87d0854b07bcb4242718afa2f9a0c2c3dd0de61ecc1ed81850f1109be59283b51871095e1c982d8847b16045ae8d2126ca110a109ce730e62138c48741f789fa0ac20f6c5b51abd077e0198a8a838718dc16241bd8c7219e20d0c7dd000506562378002830b1b74330416d8d9e23c20b1c62b143504c63ba8b8a82370fcc39a40ed8c562d6a067c1ed20f9033657e8f06814f04ac0e1409f8ad256aa038cb230dfa) (q (ReplayFast.packedGroup 6 0x161c70e801304e6013c0578681019a134c47b404f89ea103481a804f10c60544167403d8002004c01e8e252c0a18ac12a825d02bd00f61e6800126de064404781211c3a004c02d8421007a00d431882550df60d5c11884370046024c29189fd216647540d28365081d00f61e6800100260f545d783db26de016c0c8808f0242387436f8273138a0f740d680cd09a604bc057803d0d02097431f80e7110a1dcc36581ef00a225e42e0960b2622224439c962080a306940288c14825f106420d828082435a14b4440e792fe0b7c1a7403d819a008c32981592d1218bc44281ed08421d8455981a4800300041ab80130df60f3401e80e703661a7a073c3570df6095431886df0d3205541c0963b0ed900f600980010462103437d868106ae0954018801f079a1b7c01e826d03865cd412682b5290e3874047808b032222145d784d90ee61b2423a84f302422a940734121975e06440478e1d0df61a0412a84e70046063a049c0930b0d00f600080130df61a7c3b6801300021bec11880932cc10006000862b079a004c09b8167007a590c70e84e7025e08cc52495372c1210c4090412f819a023c10b804f9626061a01ec013026e000431583cd0afe15e470e808f0116136406684e70d9e0f5471a8baf009e00f4aab8ca5025e2c4201eca5f007a5a0a09bc0010c560f34009813702d2590c70e808f0322033427382cd035e085e7088215ad06555a0d7cbbd2c860c320d2c2212dcd05a609b8001276a161a09bc0010c560f3400986df045654dc3ee8e1d011e022c26c81690252033427386cf03223b6476b8ab713ce568c5d782a5026d06460478e1d042e159cb444169879a004c11587dd0116023c70e80010c5654dc36f855f02d2193434089e7297a568c5d780cd09ce1b3c1bc83dd1026063c3aa9685024e07bc1108191035d063eb44818f0b82170c4bc96e6831f022c26c8d97031e0a0c75d418f89b2365c98887550eb2584a0b4c62b02bf10644f340af8dbe193431782ac80b70da4b558dca80030f3400986df02be00040b396a9070e1d441ac835516c22ebc02d8e1d011e1a7ca8d808b031e193415184d904ba157c0b480cd09ce0fe436793c90b824c4439d8edd1d324d7c34284672c9d016eb54835506b21d440b38a770afe4fe4113830b06c5000600983cd02be1b7c0008e1d011e1a7c0d28587093e016c139808b09b2085405793650921085627388b4815f02bc6a7408b842a2bfa02dc0bd01a213bc0588eb71169000600983cd02be1b7c27383d50eda35642af96a707ba27140d682b100b64fe40bb817f02fa0e1c1c0952b0ca60d144de840b049e11ac0008459088e112c20483df06ce59d4045400180022d7c1c78b2516562cc45938b2308224f72000c001147e10f4045c08b072e44b202dc013079a057c15896a7138a0f546ac805b293e0edc11243df8dca2d7a112c18104ba2714a1885bf06f608921dbc24f0eda157c1e68baf09ce081c46b89e1068a03e425384590052111c22584090a2a2dac1b38c5c80b7004c1e6815f05625a9c4e283d50eda1b7c3298159070e2174b5a817100b60f6c04a834114410ac6b53876b0dbe19246d182b0873f13644464397811652bc83d42b1962627141ea83dd035a0e5c1cf818107b60ac21cfcb130eda05d410580532f9a056a1cbc4e716be02441c78b2b2cea2cc21cac6cf14790ac646b82b086fb0c2c32943638dbe05646a6404f8dbe2d84a4f862d009d07765af81dd0dc90d6e1ad81dd08110d6e07c8d8a86a736246bf8d871b023124364862307c506360c6927c82bf1b7c3ee869f049258f401b88ff02be058c15185250c990cd6b308230861b0fe40c382f30c922e3c1be83fe85e7139c36f80231b460bca166c0130dbe0d6c27380130dbe0b3412e8d4f00460134179c30d23be0a4c7d642cd806e10740af830b1a9d0ab636f865504ba0d4a151c30b031d0a0601b96a7138905a64078169006d092636f825d0836353a0c6c18d0892115493842318dbe18c412a865284571d34a9b87c082bb2d34510414384820922097c777025e2cbc74c40e7aa365064073946b07ce2642073c6ef076e394206dc3ef2b26311a049c63d091d004e00980db012615f4156802281270f3406d876700265a143ae828115fa024c0ae85210f2e5a0c118808f06d2170421080e681270f3406d809323b24d9c00982810ece573c1ee852107b624c411a843b01a61eec272822b11d627ec286975f0482062c130860300b2023c3c4814305390a0606d83cd059a085436896850eba297c3b3808f0ad655dc46c879f15fa1354191871c84430e54b70417b8b72160452587c1083214aa06dc013079a0a042dd83dd08de13744b096892aae033406d86ff02f60bcc04785c12dce2214ae3933111e9036e1e6801308de0e7c06686d305022584aab85bb09ba5a2411080db15fe0a8c44488eb0dc2133404795c729ba21a2151c3cd002611bcb73877505022584aab80cd073e1b4c2dd84dd2d12593406684f5066a023a140c013050217749c68903098e272c2be8167141e09c2140c01307ba0f34151936f07b624c41cf8ca52d12034c11a84e50456555c47580cd05e6014404786d32b8e10441404051910a03340288473071e3282151c013079a2c7c19d846f073e329406d8aff072e1bdc1ea80cd011e0a8c1b14397879a) (ReplayFast.packedGroup 6 0x35f204dc2c90052026c2558b592692122a0b3c00113861db46c641638002270c2378d8c82bf1b44a1b4155835208640ac415182a20004677415182a20e146354151804e362c000838919dd052e0a8814b18c10546000838519c9052e00080271b020e2467240f381e63ada09ec39302670004099413b98da0e3409cc001183d04de39182df130904ce678838518d904be63e83851a0104b608194da8253000473d412784b60486000880a820b08fc3fb40ffa8f61cba073c6db01ce194c9b28f010e61039e9c493f30e61036e00080cd8006202a061c6992f2100f63c9803c8183000408e40a5915e029439640af9d6a1d3c0a940ad854214e2051c4f50ac60a1a04dc3c10955024e2dd84dc811f2514219408b8d9e04b2042c3851a5902062ea80a280cb19aca3f405b894612344724051a67a471a027c3a928c1005600a830f01760d0201ec6b90f1100be29d976c802711c4241400180260654017801326a600041a680c50186030405b808500fe006c04180810cce000c3b6876b25e253b49b7869906821c34814838102e2082c082891e805f009c009c3cd005e00049a58012805f0f34000802f08de004a017c3cd000200bc9b78012805f0f340008013276a0004062802f079a004c21994ed0186030405b8085010240a43b685c5007a52c42db952b0b5d00f6000802f003600f4009841d016e031427792f101860d0403f802b0102199c0a7820b03b900f600087dd00270dfcbf54005a8862422000c00500024ed400140058002000c000800508be1fd2002d34f0003000400994470002001401e857d02ce177404d95af26b500f600281d5000211bc1e68121000a023c045803d042a158c27a86f707aa06945d78775050e033201ec00108de0f3431580130b7216040949537034a05ec06680350462086c26a840d110a26ac12140058026000436f80050afa059c0a5825f03be2d840c3837c800b000423783cd00b6023c346803d079a00042378005042a016c0908761011e108400986df07ba24c40c283db0fa6034c4428e730c461b84066865f1a76571a01ec3cd000211bc002821500b6023c09084210026022c34f8685009e103417780cc800b00042378013046a1b7c34f82490df630b2000c065000a004c02886df02ce058cbc8825d0df6000499e803d079a387410a808f1c6a0aec2e085e7019a226c0d240658026014436f800502ce058cbc8825d0c9a1bec000803d2d520a043a883f9279217041e6808f019a4cf410a8e1d113604f40d24051800a059c000933d007a004c36f80510c561a5c03282311df209741e68e1d042a023c045856d09b238d415d80370b82179c21881a52dea13dc56d406580a21a5c0028001267a00f42068649079a387410a808f011615b401180cd0d9e0f5406d95eb133a30240d240518d0200140b38001267a00f4009869f070e0f341ee97b9027a0f6c71a8e1d042a023c06680ad034a52442b684d30822095412e864909ee5414bc3952b006e218c20f93c9265e56c4b7a403da696001200cd67518d50016002862b00261b7c028864d1dfe097437d803d00022a7c00c813906f202d200cceff0032161a028c3cd007a3874002800100261a5c0478051019a139c03282150b0e3842032c2310b7a050424a4051879a00f400286970322004c000864905e628542c3403da76a00161e6801300020014027840d007a387402d81210ec21b7c24f808f0322108402889fb13ca16dc10a81a50b864cb2028ce1d011e0334269808b09ce1a1494a404f8df65a9c057403d8ed6001634083cd002600040028e1d0242016c047869f084203344f284d311ee0852002c76d26de0f34009800105921de401e82312d4e27140288065000a0c3ca8c82df05d60d04aac83d5017e10e403580d5017627142c1936f19b6048c0b885c52f0a1a8429c846b009e129c01484592b2e112c2238409288a55bc43594a91ba9013e0c6809d08a607ac745846d009e3dcc3f78f78809f08e418287da800b004c000803d04625a9c4e28065079a014436f804f27f205f49c382f7000a076a027c01304620004b5389c500ca097414083cd00a21de436f809305ca013cb56801304625a9c9b784e700022714032825d05020f342c1855f01ce129c01484592b2e12fc238835b0a720d4c225838f18ba049c631404f86f6013ca1840e7a6de139cb5384bf01f1024e9b784e704625a9c4e286df01fe0bdc0498cdb2d6a05c41f8952b05c6078c23e83dd0fd9024e1aa83ab070205c40ed40658dbe194c1c3885d02ee072a028c2312d4e4dbc36f821d02ea27841c3865305a20974140805102660bda028c83b037a07c201ec01300021de42c1855f26de0f3436f840d0c7a19240aa8da3138a00f4028830f0682556404b806b05f218d4150834506aa336c091806508061162032c28d0122080c2fb8423085a146c26a88630bfe31d49d183b10739014617d82f52cc2026414083fd2bfe5ad496d9423009f07640c0403d8dbe2edc17c806505f5000600081d5000200f40b3838700261b7c1ee83d52f7227ec71a81ad0fa6013c5b080510462194cb54825d06161d442df85e702760c449e4405198d25984b5487510b7e179c9e4404f82ce2b0c2bc87870e624bdc507403d8002075401e8013066a00041e6936f0242023c0c8803d00b60f6c3b08421042a))) (q (ReplayFast.packedGroup 6 0x2360f880430046462c420805d009600141658fd3042600443918053108a1fac2f8820f07c2085a029ced526f64a4a025c0110426001436d96970e461e22021c0110046192434b801b042607c400286db1e7a3e7c7c681eb009657b4b4b8489090e3e6c39182cb2316526401a802101a202fc7d18f751dde3d8c10c8339060e010c24b806105925452025c1f100363cf41098f9f03d6004401186491f1a1a5c002870f0be23e6409b807d00961cac39182cb231652647cd8fa31eea3bbc4c98f6301ba0c1c105404b8426006c09b8f990022008c3248f8d1f3e07c479e86db0e1e17c47c080e500963e6c398848d02ea137c7b1885900c20c04054404b8046006c7cc81f11e7a039402586db29fd012e0f8801b1e7a084c7cf80110c923e3430e861909ca16ecadc8eef008602341088f2a80231b6c025858103e20044327864d009a10740298027275e4d9a029c04b0b0a036a022cac50ea5004602585810db60044b7f863103e20114025874f0b02004405a862b0afa199400286310c5e0304025858500a601661b0812080a7012c2c2805914ca014a02cc04b00361b6ca7f829c80a720f46364045804e4ebc1304011803a004436d865500aa012c2be801b03e2060400090ac80231b6ca04804b0b0a18ac02c802300c6014c31785812e4615f43328005065618c400d81f10db60604aba8a3700222e445c28b7b16ea011434681c28097012c109802103e218642dc801b014a302cb91818a814b012c0f8801b00aa062a026d6c90c9d012e3b886db042607c430c85b9003616ec025864d00062c4c0c5404b842607c430c85bb0b721b6cb7f801b0c5e18c431586430ede02942588bc3031600dca4f816914c9006e10981f10db6006c025864f18161d3c02680b50b72160430c404b8db6006c02593f30e661394978401b8d3a006c9f980030429006e00d872125ce039c024874f06de1a7400d872b03e207ba00dc69d042607c430e817d06e2006c7808215a9f2048200dc21303e218740be83712e8e3ae434e8023000a1b6cb6093f9003608bc09042138bc6084c10d86db0bc21f4c46487870e61084e9b780db0436085436d87870425086e10d83cd07925f0210dd36f01b508660138d72842f001406042158bc2178c3e5420d870a34da0f8c22d03e1033600080cc83e307c406d420b80c21e720f8c69d0b0a1dba0e9d6c109960dcc332865282f70e4c596406f8da6239a015c38903c50016002802b13f6183c18e402b8c5a001445694ed02f600ac0e997670ffa01bc4c2402b8c26181c01541d382f60014a7686db0c1a074c398417b83e21a7406d800507d904de7cf84ad1f310016105833303e21c8c0028985003e0d0a002ca2702f60ccca7a862d0db604dc002420b82f607c434e8120826f1c8c4c28137278505ee0bd81f1944e1b6c316944315f107be1f6812083db007401991d9121103fe36a80ff1309078e00080031861077e00083c919961ddc1d88a3c83bb1d5c3ac8c228293134c0a440e990fa207c07441078e020f3c083978e83b718b40a9825504ba5f44240803683b300045fc41cb942a0832096c6231959041e36b81070d065e3449f97590a9e24e2022cb8108422dd200bc04507ea1e3c00b878b0c521f34210812d0a8503eebc480fa819b1db406641c388e64a320dec0011a0e06f41c28c82837b06f40138d9e837b00041c48d06836722e40af41af87320fb2042c085195106b665a83b11af506961d596b483430feca7192ec80b75eec9e9805a811b06ec04640fba5da1552050c6d9004200cc01a97af0d7a03ecb9980a08323140c344418f8ac626e20c6cb610301061e2dc977a80c7061c0318dca830f009c6578001070a34ca031c00100c5061606f93c682f71a74001402b80561db40014169804e05a20bac66d063652420b4c001138500ae9ff802a82cf2d240958d0e8057187411681208037006c0158927150626a4551814f0256116a0b1c039007e3c120a8c3931849052e1c2838d192d02361f984930ce220bc04641258976273a04dcc53194e0c945d240198136009c00c813d0032026c013813a805327fc0434019a76a026c0138163003211bc63240198136009c0b1800102a21dac9a5814b183e319c13387630d0217c43b687dd1ab20f2418c855f094e317c61a834b00522c8410f83ed18ba0064273831f0d9e482c62b877b0a7a22ec40b83768053009c1e48c35069613d43b6855f04ce1d8c4ba8971005205a48eb81671172219437e9445206a1b3c0924169876a00a437087890b8205b462e4167804e0f2c62e416382c64d2c0a5416382a2026c3b5838500021d6434080290eda1f7423783c90abe338c6748cb90762058c0b68ce082c713d43ac80290b82170c3c48ce70dc212ac5d98779167233843678a168137026c0b18001071e0e146664163989200041c48c1e813700040a880291386026c6788ccd064e058c674816903421dac0b38ce30d022ecc3ab86d12832135c670416987760ebc59c93491971059e0008ce902a21b7c6b3825b1b46139c67097350566059a0b1c0010136270c2378cf081370e2400089c31b1a05440b18d8501362f3c36f8d6704b635f427397350566368c0b3c4d70121026e00089c31b1a059c2af85831afe1d5c04d93b51b0d026e19186d102c63614343809b0dc21e242e0877b09ae) (q (ReplayFast.packedGroup 6 0x43c856411b8d0a10a2061c62b018504560ec8cb4809f07f4027411180ee0c22083c757035504060ff843481ff1b3c62b40eb8d9e162a06ec6d113a902861b0801907264dbc099409d81fe54b204dc09d001303040048ca701361a7400540098182026c00480870db203746518633079a1c04619819f2f1e0284b1840dd800203946548c290012021c9a58c8f04ce195c0808c6507e210843878c7509ce0b54905409d81ca32a2004c00117721dac04e809b066a31d40de8c290e1e030434c80dd194609d463282d509ce227c0048267082221942399207263e326498e863d04a6323a070c3c90119027663a809b0dbe505464c8c650d92135423980e1081a027206ecc290d320372070c09b0dbe30a4a0180091945027604d86df0182505464c8893109a4cbc44e8a150792276c59581930119026e088862d18ca02740728ca9269603946548913022a328c647842101ca32a46ac8107194e1a1404d955518a62e943b68583037a09ac19d8ec8813b3194088809d2a5a03841e683a081c3044404e811b0dae04540ac8401174a041c65383231946039465480e105264d2c647842123ea3c047b140e1813a09f408d409d820e329c08a8ca30d0e04449b386d708f207dc08e80eb27e6038404e864905b9047608a811126ce11e45d28107194e0c8c65180e519520004614826723ea1084ac7411b820e329c08a8ca30d0e2e941918111023a474408d800107410476000810701d604540889531023a3c040ac411d822a328c08886d70ca6100400080911852099c8db84491e8d046e5d28107194e0c8c08a8ca32366038613380e08223044408ac0e5276a32a2088c111174a041c653808719461a1c08a808d0cb6229c0d94115820e329c6518687022a314c0888087174a0f0c61487b9114222ec0af411587c20302088c107194e021c0728ca90dc64ed46514107800230a40728ca9266a328c9a58c8f18ca108434e86db2f5a127c46340f18792041a076c2a70d9a179cbe586e107a25b2c2e888210c422294b6986ab10262db2072c0012aa503860008c2881bb1ee465140c180025cdc66b838f185102e64d680b5afa61eb2054c001070a34e2052c1db02a9023604680711a810236000808c806713ec01980ed02c21d4c1619516813f0d7c0a3843f0a5d02361c48cc280e300040138c3f070a330a00dc001003604542c281951015006e11685d70f12027c475808d0792175c2d9807101760294bc7801b1a2902964758071004e175c288809f0b660f2405d874301ee139405e8c93017202341e6870d0a961abc2c087530a165d240c64071811a01c4487409f91d602340388973121d02362eb822d2e2223aa038c5b3286101963cc80011995016e0a68598809722dc3dc401b813e133a002c6db11e60012008c001041a021a002c005003603040088005004e0294043401180b6004434e800300361a5c025800107262d9a029cc35187230dcae38c3a8097004434e800300ca006c3aa91210d02084c0f880050ed2234c046877f00a61bf41df80a9023a0f243bf8865109e09bc15e8071187a104402540a987aa0f345d7408d80221a0400d869d00061dcc9d586cb0002095a029c01100361a5c34e800300ca05ec00886970036008c34e800300ca4484324805300020234002811d2bca54bc0528b2916462c6c239841104ce4812052c393003502361c98b2080cb004434b869d0b760442029c3931649010e1c28ca08037006c00886970d3a014c6ee80430721014e008869d0d2e018c00d800500a610840328e63008700440f8804280cb004434e80030d961a5c03186230036014c210912100b601946508c8b192e11cc27b8411271a144c3708d4280cb004434e80030d2e018c00d80530842000409087252f8d016e008821303e2157c30e87210f11014e008869d000604ca025c6cb11265414266855f0c39010e9c6872104e1006e0f882130022006c025872b0c3a1a5c021869d000a1b6c2be8437087200d401080d1017e074c10c81270671012e02180110d2e1b6c398938d2ed1010e008821303e21c84032857d0c39006e008869d0d2e010c890801b000a014c39187210096114402d80f90d2e05d4ad2960e80b71924b30960f02c9012e00d801100a61c8c36d80052d2e1a5c925804b1f31014e10987888097012c142920880970a3c9b491d28087004410981f10086012c02987210e56023402d80e101be4622046c08d095a12d4947408da51612bc94f405b8046004434b8213011a016c9b4920c811b0a24021405b8be207c4109802300221924021804b00a61c84395805b0d2e4da402e920922e647d4908807d03d60c0c8ee81850fd606dc10780f1064241ac811405b80ba49ac9389245232649d407281eb060647743f583e7041d014e02580430022008c324821303e21b6c38785f1014a014c398817500b64914142920280b729849bd805b011a0a14926408daf761154169405ba412016c90540538096010c00880230c921a5c00285f10e460b2ca4c805329a24824905805b2405014e38781f10022008c324804300961c8c00282cb2316210404685f1042602940f58052814b49c4945805b25250236160919d232646048d2811b233d014e109804b00221c8c02981f10086008c8c58841000a0b2c7e9805d0c921c3c2f8884510b2023416084e1233d) (ReplayFast.packedGroup 6 0x8603c807d2772485c55d801f1541004e0048013005628e2009c00900421db400180130b7a01fa009c55f0002000c019805b002601f42bf806700ea25245468aa7149a055c535407580f201f43ba8095015e22043ac8935119601d436989432bee24ea03ac3831375019e03c807d157e06f452995f714dd016e00089b100060e144b6405180fa01ec366804f8d5a1cdc3c0401380fa01dc03d80510066019c02d801320660e9c3c494052d8a013c018811f1c020b1a009cadf0066014403a81fb009e004a03ac05b00ce00cc81f878880b70814019806700a2016c26094952c6217bc000809e80b701f403b807b20660e9c9b094610b4600c43a9805b00065ad42ce86b7000206aa02dc07700fa01ec81980d1099213143fc805b0749019e028807700fa019c03d9033056a0ae40d283a680cf00cc0d4962280b74064a4e902480a301e403e807b00a2000c02d80670b6e35dc96d82e9228e0554055847080cf016c028809700f201f450a86df066a019c9da8a3300ea0b940ac8da3281a3cb489c827f226501d619a80670c5a1b7c00180750a72070c351847115be1c1c40697d280cf01e403e807b2c465ad48a3405b80a2025c04c807500f201f403d83d500b6019cb11914705ca0b8489980c3229e4afc13d913880cf025c04c83d900ce17ac1eb80d280b73ad41ae83d900b502ae00097d280a307340e8878505e20dc42ce402180060142004c00908de0082028c59d2811008601080378006269a010c3610b3a0084492800900f201f403b878511e616e456a8aa1242e21e442540218042511c004402180422c044ae80510d9a01dc03d83bd04a200dc40282da806f01e49d187a5017100862158009806e002405a80b900fa01e401b8009016a2b540108aa1242e220c412874900a1008601b8009016a01e403b81e5134e16740558925077e00840e287e127460312010c009006e02d456a81e50b3a02ac03c807d00f603842ca92bd0b2613cc55d85f50af200841e486e72ea6452a070c037001202d40f289a711062094062c74901730f2450440b5804e1db49a58583016a262c5538a4d151a0f244fa8749103e219cae38a6a816b1db42c1934b015e4d2c3b68583012a220c4128749079202d2057c09510fa21cc4c38975015e260205ac09510fa21cc4f889f313d202be2e1818f2a69025603c807d242e4af45434009806e2ba40048abe80ff16743c24009a6962ab427c807900fa009c2ca8009110620943a480e080a3009c4d3403780f201dc001803700a2269c1e48a090e92208c3f38033124a212c2ce9415154101460018051133635dc47d807f12520f344b1897b012a0f244b3409580f201f403b807b076a0d2c1d188211046214c3f38951038a28ac4d0407f8006266c6bb88fb0eda157c1e087dd07921dac4c0897512ce1a043ab8777033e1a744d0405180660e1403f807900ee1f741e480510e92208c3f3884b00022702028c7dd00f201dc4f8812b10964cdc028407f870a00044804051a6960f244f489f101e627ca01bc00300f201dc57480090066245c2ce9415037a4d2c095884b155a294c3f1886701e500ce001859d1aed009600086990d3a191c18c84e70121007e00f835100a1007e01b8579003e000402880250db213ec0a194ed006500de03f801f00020144012809f0db21c04501908f0c66388c01b954f0af206840fa407f80020094028809f00fe1c045018e23057d01fe0008051004a027c03f8f29003e1b6400184fb0af2069c0a180f906bd01fe319863b0af20afc0868ba8803f014400080250006007c00e835f09f604fa010c0510db250540e994ed068e0cc403f8095004101fe0008051004a027c36c941500fe2ad204fc003016901fe02886d929da50540e980c5004a00042418037186627fc00184fb0f0e380408c80b8804b4cf42bc84fb00a20094120807f0b6a5c843ff8a7e80ff014415c86d9055e1ba41ec8787034603ec05740338066027a028d35d142a01441e480da804315e427d802113a60afc3c1950c80a3036c001800109f6096436f878500a20be420b824100fe051409a835f013e52f44eb407fa7e615e400181a70c863ca408283eb0305014636f807f0662298c02881a680ff402c03f8579000213ec0ae8a2105ea0254120809f02c204d40c1409f8af213ec01b809f1bd9076e1f48c4683a700d436c863b056e070e35f8bf50d8506ce5eb8114832b3694043418daf722b944d98a26830b09949b940f9821e2ea4aa740bd8a5e02f40a292f281e7158cae540bd8a8214ba01ec22d29fa2f14a2b803c81773c0407983ec807b4fe47d2401588864d947e8814525cd001e2dc824b13ba0a441168a0e80070654001876d002a05f41b880030eda00540be8007268e02ea003c185000e4b4200ac00100061db42bf93b51ab2009c01e876b031a02f4324930b002a056a05ec0271ace0cec27380f881774e1c05e80bb041100f6001876b007a4db498540f981f200620d5c6eb0cb9067e3688a3c831b4dbc0014185869a05dc1c0417b967e2cec59e8849168505d6000838519f5054600081511a35031605f80c50e0a0cba0b4c5671479059627b889b082215b42e0858d0a25055656f8484828f0c9c07f406f877a01ba09ec0010af50296a7680a480570e3c015413786c204f206ec3b901b9049e369849c823b)))) (q (q (ReplayFast.packedGroup 6 0x76204fc0a90afa013c2c0813b0126157c64580050d3e0014021809f0b825e3c03a8011156200ae20884730055027e1e48c47000a019c02181e30d62027c2dd8b328153010c04986810276026c054804f0b0e02540f180430b8613e4057409580020252054c093013615e4021800101520e3461180b5017300041c6896507a22b3205ac0010d3e02d404392d704ad02d600083a1065102a62af8093013615e43408c8b016a019c05c80a8816b15e4645855f016a02e62088c7c816b26a40f180430026218c9d183c90446311c1e987d91665024e2af80430eea0004049857f0af215f40528133010a02d41c28d0f09ee02e469c8d01050e0ec4062c3c900ed030e1de80bf864650aa05cc001026602e42088d00817300040058bc109ee04cc289886910a6340426992d71fba11ac4158d36816b010c049857f0af215f405280508097012c08d40a989b2004c434886510861e7c44784690bf60a642e08a730e35014664581e300020214099807509a64b5c04386d70c5a1344a96804d15f21074b30882b0a72054cbe9945d001628cca3d805109ce015a052c04300020e4c1c680e5183e308c34a825711364b5c2e080870f121bcc0b28114813b00040ea8b668127010c3ba80010ed6013c05280930726307c34a809d0b0208b40028c23022a028e0518256813b013c00080e5012b33ac26982568127029404a876b009e157c021800102660f2466580931a5a161c68080a909a60b9c5a440938266013c0008581000a343c04e80931a71028eae384d501461bb443440a5812a010c3b5804f09f202942c380af80860e341c283c9188e02a459980ab87a6076c5a540a98002072a052c3850ed60e34636804f012a010c2c080051916045404e80938126180c04fc7850dae01d400884d50822090a04ec001013102563b5804f008600042e18095013e0e1404e809a813f010c02785c30002025c04ec58101330c649b6976d2cc24aea04bc00101310256021876b009e170c0008095013a025c04cc0e51a59025e02780430b86027400080970726026204bc097185502760008385071a026c04cc063012f1e341e4862b129d0256021876b009e170c2af8657012a026c2c0822d000a00642108097118e10e424f80bf0dbe06ba04bc68d0086013c2e1809b000a04540008c2303c655ec0ce88d9081a228c26884db0b21025602185c30b82157c0008385072602844f18d2d0d1a160468783c907a20f3c6658349012a2d240d88193037e0d9a04ad447273a0e2c4a54093812a0a2c13e809323c902569128295053e0a6c8df8f6b27e647f2021c097071a0264021876b012e0e1404c8095071a010c9a58c8d18c64ed464d842104ce1db42c2809b0b0632042af898d00021a7464f84d903c2223404383191ab2170411b884724161e2407e89148133009c04a40978002025c69280991a464ed468f868700024ed468f876d1a464d2c2c185851a22341400c8d1d0842136447b8cf6812f000404b80948133000404a936f1a4a025e1c98027184d0256000809519aa0e3c0018c26812b0e241c2800318a1024e13c922527e611fa006c00d0bf90236379809c8113505c150815c80ff07a40f581e721c648948a094570bce06d2020c3d10db20cc4a768847029a0104360407d9012115a03dd3f31a9d01e62b38132808700040218d2480ef00046658385188d01d6000812e80cf02a408a405b822a1b3c63e4051871a0e14a14404f82960542019c3cf062e034a015c02b004e00cca828863265e237c2e0886910a6126426688670056013c4f6805b00a2026a02dd50510d2214c45995eb079206b2028c7571d020f2414b808c809f00cc0159667009d00ce0198e76809f5544a82886910a6013c1e28b9301d62dd2027cb330792076a019c02b0066599c3ab88690a265414afe8ad7000632849bf8b85012639b454c83b1079235ba019c85301d637f2015c02b00060eb4019886910a603ac3d040338a1e5414ac380128057599c28794a7283a57ac01591af10a622cc73b402bacce529ca0e95eb0e8e57f44528e750bba2f72010cc7d166602245d640139916541465040098056016c0138009071a0024000839312c5002601580090026000c01940138fba0082004c009005600842378a2900261f8c43380030fba25b49a58a1d2a82288a015c38f0002000c1c4896280270024009802b120d00de2e192bd09f21d8421085672c5500ce009800900f201dc483896d10962872015c00107122402010c02b00422c1c03e807700661f94429801b1502254457440338056002451c8013124a4c4c00d8ae88057004c4928009147201e403b8ad5077600ac0e2931315d2081c0e38123006e00cc5504037802624940048a3900f20eec3ba8021160e01f43ab9217265e3274540402b80422c1c0048a3900f201f403b807b0fca1f84404932f01ba485c2ca895d154213e400f8aba8043002451c8013124a0eec03c807d000a2ba498987e50fc21fa4452932f00562b543ba80210b2625742e08051190e2c02015c013124a002451c800515d24c4c3f288a50fd20eec03e807b15021b6c0158b010ee61b2c027402b95021f849d1802b14121f944298809001228e40098925077601f403b807b014a18b44ae86d305b64de409340338b725d1c2c081872a3e28d4972861912a60e9a015c749006d) (q (ReplayFast.packedGroup 6 0x1a043b68385002616dc3bc8d770292011c0124013879202841c28001066e004c5a384d902f5004e1e480a10abe0e1400084e70292004c00b8cbd198a212465d40178eb21ddc1a483671a1a0e546794013849e09f41b2809102fa425a004c3610002016400b8001070a01641b0800f0012343c099801f17821d642b6802900c61a341e48ccb0762004c1f6821f02ce1b7c0448d01103e10449d840138026000418f83330046019a014c001070a01641b0800f003e2f044f1802080472f2c680402187a20bfc0194017802e021200fc361003e001c02c401f86c20004010808500b20e1400f8d39077a004c0048d0f02661b6c6bb8b4907363402010c01700b1007e1b0800100b2005c0428013026e1d6434984d90185005e1b083850036003a004c3850b6a00040048b49267a087c1b581411b210026000823d03ca02141df8133070a004c3ac85b509fa002429893f1081a157c68084d315ba2f042e7808b00cd00260f2800900271ddc06240098b6a50c41c280011782094409187591a0201bc99483c900c9001e02180090eda003c1c28013009e13e400b802100121db4009804f001e0e1409d838d000e322c2b18043002e2ccc000803d0246007c4364007802600240008007008600243b6800f070a005c009804f09f2008604d85c300860e341c28b33079202ac03b4017801e00243b68013071a0e1410f88d1002e0db464540178276013c0218c7d1c7e026a009c0090eda003c1c2813b071a010c000801716664cf44688c8b0136396c03a80510822134c96b86810026021c43483a110861e7c234806d05320a2405980ff243a1cac08a401f90c64e8c0db83c900ee0f4c0ed9744802f06dc004876d001e0e341c289a90276010c03a80171916104441f83d10792026c72d81b103b6134c96b916322aa021c0c684e6802f13ec007838d00121db403a81b7070a00041e883c9003e5e840d8807707a6076c5d6802100d23fc4ba2828304fa01f4410400f80121db4000800f009e005400b80230052377c3b68001267a2d2468084fb00860f24bdc801f01c65d4c6658bc100d2121c5698d368053008c004876d0002003c0278015012e005c4f1802902661db40f18001178209441de875913c6010c3ba8d0100de40dc99483c9044607540808065169201a47fe402981ae4eba011c01700121db4007804f072602e200bc0090eda003c0278015012e000400c801707260cb40ec8dd312ca136401484fb0046139c954869f0c92331c9d980bd0226091c2188688805300243b68015014a005e00c804300121db4007804f002a025c3ba800103c6019c3ac869309b2030c5e08d010d9e005c5a4933d1bbe077a00bcd010d9e1dd41df8b11003e343a00ac0090eda003c0278ae7045a001400c80150bbe176c00b8bc503122f0c2a9802909d608b46974029ae8e24641234017845a0fb418780f50fae2b2200ac00515ce08b43b685750c3218743c183ed141e54740b084eb097255e45b0818b26ca01ea007c0090eda010c0008535002e003c11688d1000a00a45a4803d002a187408e8a0e802b003c00280190012005c29a800111a21db40218029169200f409180151a1e03cc431886f09f217049a8802b00c500561168001002900a646884f90a6a00041c9966d1ba6259458d803d02462b643ea8c22801f00243b68043012e003c1c9813b0d2a0252007c04300121db404b85c3002e000409981e3001e00a40178fb505320a4c144926323c24dac910402f81ee4bc49c3804923c20d9485f40298b861db400092a709a63402007c0090eda00044f18133012e005c29a8043157201ac4238125098a00a445a82470c12192400740298eda078c09980011d6e02c40538d011c22343a00bc76d0002005c95b80790109005e29a876d000208b400280190ad6158c687801591c600541484009805e16142c1809326961a042af80430d3a006400483850136005c64a8c7f02ca31c200bc385276a170c00b8c85113631da00bc7650b8613e41338421006e4d442358875114623a433186e10c4600a2004c093005e1a7400c93b50b0a160c9a586810abe010c00081dd0012308c04d8c25185e30ac2e1839e8013002400c93b526960f8402187750002027c0de8db51a26596469389d1139a1d8418c8d5907a20f240388e410762028c2e085cb0b9a1e2437087c50c4e18943118d29029a01cc06a80a90a8602b407488671ca621b4ae38109002d02b60cb80cf276e09948b940a980121d84438887510e6219445180e91ca609a40cb84130309028e3b0932d082233e204fc001013e3464681800102ca33d204fd3b5000213e42e183c9013e34c466482d726a200dc098887108d6188c40e8d35015a505a04fc5c309f2000426c85fb112221cc9a88d0902ca05d2017c0930abe010c04f8385072600bc04b80a3009e161c053c5c3026e1d643ba80010792332c1d880a700ce05b468040a78b8613e434b961100c62d249a896292cbd028e0008393070a278c09b855f0af2343c1e48ccb0762028c69c8223014e2d22051c0011a1e13dc3ba82871a0100be04f8385072616042be81370126157c002869f005718ac00280011a1e010c1e4878d011e00ac3c3957d005e5e9a015d78f1a0234dc17e802a813f024c34080430eea000409d80a90b0215f4116804f013e0e3461180050146) (ReplayFast.packedGroup 6 0x343ee811513520f2403b834b002e13f411e809b00321a7c26c802101e22eb4ba980872d663cc42738ec4801b002c002800f00120044006934b0d3e00540098e5b000e006404d951b071a26a408a86810792008402d807707660f1a00ac01300220034116857d0102001a006c0130022003400d8006801b001400c801d002a0034007801301360024008800b000a0004003865909b20f243408837011e1b5c6bb8315003e008c63f8ba118761d5c3bb819e8047109c32c8023187232145cf877704ce1084759819e804719643ab819b078e014a00fc86910ca1e7c44780cb0bf617043c486e102be2e7200ec01500220f24006800f002600240028001191232545d58c45000e303c1a58019106e023c2138cad003a21a443188a3274623a4064839c803b571c63d401580220f24006800f002600240058005010e4f4400a8115191208ec64a8bab188a13d43b2834b0c22207c34c812d115500560028019001e004c04d8005001a065400883c927a2021c005868100120e3402580150d32013ca8d83b302d100566428c4103f22e9a006c0150022005c00683eb043e1b7c0ae400d80220fb43bc800d0662000408597cd0a52402c00e90ad0301003600883ed06620f24004800f0026002c1c68001003e008412a825d0a12002c00280110012003c00986490c7e00041c683c9003e0f446ac800d270e006402282aa803f26a434c89d6802b007c16f800f0026026c002802309ce005425480c68047007c16f805f0021007e00f8011079202ec11881592d69007e041800f0026026c008815b07d60cc414683d1108e005c2f582030bee003404840178022004c0034015800a003c00c96750391004e01380118006003c0028009071231641c68c5b00161a040088c55002615fc2c18585189e0064626809b0842136447b8c4a802700241c4800f071a1db462d4011801e00241c4838d18b61a64005c00500160a2c004801100260dd414180151f1243fc0b79385002a001400880131f124e1c00a800b05163e2407b8057016e0a0c004837521fe080400280110026099c1c68001215a05dc3b5801924ca018c22296fb24a210544de4015800a002c14580090022004c1ba826705120e34000830f067629a423194c7067e0cf456480d501de03f478e8ef5002a043c0b890f70eda018cb7d80270322001a00ac00b05120a2c7a180090712003c78281630382005479981e708b90056005828b05123ec47a1800906ea3c74131806107120004a2b811703e6062c13c83130a9a07ac2368110802747fc212830f26c50046004800b06ea09f41458005071a003c164801123fe109486c830f02e605bc07a916d06e205dc3b6801327f2424480e82f9038200ec5994013a12245b4538901d01b207046b58b33226a0eac65940118022009c004800b06ea0a24141828b002643fc9f98f1c8027004c7c4817307d9004e3b5800107d60bac1768009001e002c133828905160e3403193f31dea3d0c0098d77000d004e4d48b33037607047998f051c2e515c08b8055135e053a005c00b053e01b47c4801107d645ec47e8299000a00241c68389001e0004001876b079201fc4d4807728f647c400996b323b218b441586d7009a1e140e781d70b3e145a009c3c928f647c4001811507a20fac8bd80df1d7a3afc02e82c905d62144020902b0942021c0d980390552004a005c00b0023000c3b581208017009c0088f6d00120e2400793f92056002c3b6817702fe05f4871917b213207a408180d9038200fc3e3400b80223db400582292e79002e0088f6d27f240ac004800f000e0e349c392f1001601248bd8a79213207045994013a9e623bc08883b502f100460028009071a003c3b5801110220452008c00f00120e241c6876b004e000c62d400b87d647fa002c009071a0e24007800500064dbc62d40058012002c34e838d001e009c4d486db000e0044a0a800480231b6c9d7833304520b62002c00b0d2e000418c80090d3a0e3403182670db6009c0038d77000a004431686f315ca07b45b080e70b0e05aa008c027001e00241c68bad1cb60f2403b834b07a60044b59937101da161c8f6400b8ed6002c0138009071a003c0008133079e0f240ea8277011a018cb59937127d5002600180090272003e1c980128013000c004801b001e0054094400f8002004c2378c308013000400b80090ece004c001936f185d002606d800903c61a543aa80170002009c007809703b20cb436d809d079235dc3b48c1b1636236c46a8777076a2254473801f275e06e412b401f80022e543698256802f00043498017003e009c007809709b200240f18755065a0f2460d877700462e545be80be804700041e48c1b0eee2594010877904ae30ac2208b1a80130e4c004401f81b6005e3ee8003002e1d9c0098693000230740608c2309b215b461081470d9e104445c88c1058a041a00bc76700261a4c00093b5004e30ac9a587dd184a308c21089571841004e000838f070a00243b6876b0d0202849da869d0026336466e85830afe04f4669842112ae333a009c3c90ed61a7405086810eda157c1c2875900024d2c23780131a26346465f8777076228f43678cf480271f74237934b0ed61a749da80a10d020e1400080131a5606f46da895719f1004e1b0800708de1f749a58001276a0c643b5869d0142))) (q (ReplayFast.packedGroup 2 0x316a006c00b00020c64bb682450c6e27f404c40058002002cbb6800f00060c6400280190036026c122863713fa5ccc34087932f9619640cc8009001e000c005800106325db401680210792091431b89fd0036026c002838d276a000c0ca93d1022a546c1d98a3c80170014004838d001e000400580110026) (q (ReplayFast.packedGroup 1 0x316c2bf80050a19001e0028003000d003600580012eda091418c863700061f744fe80070241001600780030016000418c8009071a0e2400680050d32) (ReplayFast.packedGroup 0 0x2c004838d0712003c000800306325db40188035048a58540068007019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39291 : (runProg 6 (evenMask 217) (s39291,get4 s39291 0) p39291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h95 h100 h102 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z6933,(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4408,Z7587,(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1698 65),Z5274,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5689 u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,Z7069,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z974 20),(R Z4547 u102 102),Z7811,(R u20 Z974 20)⟩,⟨Z1914,Z5374,Z1914,Z1914⟩,⟨Z2666,Z5850,Z2666,Z2666⟩⟩,⟨⟨Z387,Z4063,Z7247,Z387⟩,⟨(R u7 Z1135 7),Z4715,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5462 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2862 127),Z6742,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4275,Z7427,(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5027,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u76 Z2281 76),(R Z5589 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6832,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3594,Z6963,(R u65 Z23 65)⟩,⟨(R u76 Z797 76),Z4434,Z7627,(R u76 Z797 76)⟩,⟨Z1773,(R Z5316 u102 102),Z1773,Z1773⟩,⟨Z2507,(R Z5729 u102 102),Z2507,Z2507⟩⟩,⟨⟨(R Z297 u102 102),Z3787,Z7120,(R Z297 u102 102)⟩,⟨Z1023,Z4583,Z7833,Z1023⟩,⟨Z1977,Z5395,Z1977,Z1977⟩,⟨Z2719,Z6265,Z2719,Z2719⟩⟩,⟨⟨Z436,Z4112,Z7293,Z436⟩,⟨(R u20 Z1193 20),(R Z4940 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2169,Z5484,Z2169,Z2169⟩,⟨Z2910,Z6764,Z2910,Z2910⟩⟩,⟨⟨Z628,Z4303,Z7470,Z628⟩,⟨(R Z1471 u31 31),Z5199,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2332,Z5612,Z2332,Z2332⟩,⟨Z3337,Z6867,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z6987,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4472 u100 100) u102 102),Z7681,(R u65 Z847 65)⟩,⟨Z1821,Z5335,Z1821,Z1821⟩,⟨(R u114 Z2592 114),Z5765,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u71 Z324 71),Z3831,Z7175,(R u71 Z324 71)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5423,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2769 u125 125),Z6445,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4212 u102 102),Z7330,(R u76 Z479 76)⟩,⟨(R Z1233 u84 84),Z4959,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2212,Z5514,Z2212,Z2212⟩,⟨(R u57 Z2941 57),Z6788,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,Z4331,Z7499,Z663⟩,⟨(R u62 Z1520 62),Z5220,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z5634,Z2401,Z2401⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,Z7028,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z911 u84 84),(R Z4504 u100 100),Z7726,(R Z911 u84 84)⟩,⟨Z1837,(R Z5354 u100 100),Z1837,Z1837⟩,⟨Z2635,Z5811,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z340 7),Z3873,Z7222,(R u7 Z340 7)⟩,⟨Z1105,Z4660,Z1105,Z1105⟩,⟨Z2055,(R (R Z5443 u100 100) u102 102),Z2055,Z2055⟩,⟨Z2825,Z6713,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z523 76),Z4254,Z7384,(R u76 Z523 76)⟩,⟨Z1288,Z4984,Z1288,Z1288⟩,⟨Z2243,(R Z5540 u102 102),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z6810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4362,Z7561,(R Z703 u94 94)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨(R u127 Z2435 127),(R Z5664 u100 100),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3451,Z6906,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z6939,(R u1 Z11 1)⟩,⟨Z774,Z4415,Z7612,Z774⟩,⟨(R u65 Z1704 65),Z5289,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,(R Z5700 u100 100),Z2485,Z2485⟩⟩,⟨⟨Z267,Z3756,Z7076,Z267⟩,⟨(R u28 (R u20 Z978 20) 28),Z4556,Z7818,(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1922 u102 102),Z5379,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2674,Z5965,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z402 1),Z4072,Z7268,(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),Z4724,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5468,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z2868 127),Z6749,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4280,Z7437,(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5040,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2295,(R Z5594 u100 100),Z2295,Z2295⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6837,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z6968,(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z4443,Z7635,(R u76 Z801 76)⟩,⟨Z1790,Z5320,Z1790,Z1790⟩,⟨(R Z2530 u50 50),(R Z5744 u102 102),(R Z2530 u50 50),(R Z2530 u50 50)⟩⟩,⟨⟨(R u7 Z305 7),Z3805,Z7145,(R u7 Z305 7)⟩,⟨Z1038,Z4592,Z7844,Z1038⟩,⟨(R u7 Z1987 7),Z5401,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2741,Z6307,Z2741,Z2741⟩⟩,⟨⟨Z458,Z4191,Z7300,Z458⟩,⟨Z1206,Z4944,Z1206,Z1206⟩,⟨Z2180,Z5490,Z2180,Z2180⟩,⟨Z2920,Z6768,Z2920,Z2920⟩⟩,⟨⟨Z635,Z4308,Z7479,Z635⟩,⟨(R u95 Z1485 95),Z5204,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2342 u125 125),Z5617,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z6872,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7009,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4480 u100 100),Z7708,(R u65 Z854 65)⟩,⟨Z1825,(R Z5340 u100 100),Z1825,Z1825⟩,⟨(R u114 Z2602 114),Z5780,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z328 71),Z3839,Z7191,(R u71 Z328 71)⟩,⟨Z1076,Z4636,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5428,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2774 62),Z6507,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z483,Z4223,Z7338,Z483⟩,⟨(R u57 Z1242 57),Z4964,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R (R Z5521 u100 100) u102 102),Z2220,Z2220⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4338,Z7508,(R Z678 u46 46)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5231,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2408,Z5644,Z2408,Z2408⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,Z7046,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4520 u102 102),Z7730,Z943⟩,⟨Z1844,(R Z5359 u100 100),Z1844,Z1844⟩,⟨Z2643,Z5819,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z344 7),Z3877,Z7231,(R u7 Z344 7)⟩,⟨Z1112,Z4667,Z1112,Z1112⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5447 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2848,Z6717,Z2848,Z2848⟩⟩,⟨⟨Z535,Z4260,Z7398,Z535⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨Z2248,Z5557,Z2248,Z2248⟩,⟨(R Z3092 u64 64),Z6814,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4375 u100 100),Z7572,(R u7 Z710 7)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5250 u100 100),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2440,(R Z5670 u100 100),Z2440,Z2440⟩,⟨Z3458,Z6912,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z6943,(R u1 Z15 1)⟩,⟨(R Z784 u12 12),(R Z4423 u100 100),Z7617,(R Z784 u12 12)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨Z2493,(R Z5709 u102 102),Z2493,Z2493⟩⟩,⟨⟨Z272,Z3760,Z7093,Z272⟩,⟨(R u20 Z983 20),Z4562,Z7823,(R u20 Z983 20)⟩,⟨Z1930,Z5385,Z1930,Z1930⟩,⟨(R u20 Z2684 20),Z6057,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u65 Z418 65),Z4084,Z7277,(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z4924,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z5473,Z2151,Z2151⟩,⟨Z2884,Z6753,Z2884,Z2884⟩⟩,⟨⟨Z605,Z4288,Z7443,Z605⟩,⟨(R u28 Z1407 28),Z5052,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2318 u46 46),(R Z5601 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,Z6858,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z6975,(R u65 Z31 65)⟩,⟨Z808,Z4456,Z7639,Z808⟩,⟨Z1805,Z5325,Z1805,Z1805⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5750 u102 102),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3823,Z7153,(R u7 Z314 7)⟩,⟨Z1049,Z4602,Z7849,Z1049⟩,⟨(R u7 Z1995 7),Z5412,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2749,Z6407,Z2749,Z2749⟩⟩,⟨⟨(R Z462 u12 12),Z4200,Z7307,(R Z462 u12 12)⟩,⟨Z1222,Z4949,Z1222,Z1222⟩,⟨(R Z2187 u122 122),Z5500,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2928 u128 128),Z6775,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z649,Z4319,Z7489,Z649⟩,⟨(R u62 Z1507 62),Z5209,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2347 u125 125),Z5622,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z6876,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,Z7016,(R u65 Z67 65)⟩,⟨(R u20 Z875 20),(R Z4486 u100 100),Z7716,(R u20 Z875 20)⟩,⟨Z1829,Z5344,Z1829,Z1829⟩,⟨(R (R u114 Z2610 114) u122 122),Z5786,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3858,Z7197,(R u71 Z332 71)⟩,⟨Z1084,Z4640,Z1084,Z1084⟩,⟨Z2032,Z5433,Z2032,Z2032⟩,⟨(R u62 Z2787 62),Z6517,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z493,Z4235,Z7349,Z493⟩,⟨(R u121 Z1270 121),Z4974,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z5527 u100 100),Z2230,Z2230⟩,⟨(R u121 Z2963 121),Z6800,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z687,Z4344,Z7520,Z687⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5236 u102 102),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2425 u63 63),Z5650,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3718,Z7055,(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R Z4528 u102 102),Z7800,(R Z964 u84 84)⟩,⟨Z1877,(R Z5364 u102 102),Z1877,Z1877⟩,⟨Z2651,Z5830,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z3914,Z7237,(R u71 Z364 71)⟩,⟨Z1121,Z4699,Z1121,Z1121⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5452 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2852,Z6725,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z576 76),(R Z4265 u100 100),Z7415,(R u76 Z576 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4997 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2256,Z5570,Z2256,Z2256⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6818,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4383,Z7576,(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5255 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5676 u100 100),Z2454,Z2454⟩,⟨Z3472,Z6919,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,Z6953,(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R Z4428 u102 102),Z7621,(R u76 Z791 76)⟩,⟨(R u114 Z1746 114),Z5310,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2503 u128 128),(R Z5722 u102 102),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z290,Z3764,Z7105,Z290⟩,⟨(R u28 (R u20 Z987 20) 28),Z4576,Z7827,(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z1945 u46 46),Z5390,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u114 Z2694 114),Z6151,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4096,Z7284,(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4935,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2161 u46 46),Z5478,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2902 u64 64),Z6759,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z620,Z4298,Z7465,Z620⟩,⟨Z1447,Z5195,Z1447,Z1447⟩,⟨Z2322,(R Z5606 u102 102),Z2322,Z2322⟩,⟨Z3325,Z6863,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z6981,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4463,Z7672,(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),Z5330,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2550 121),Z5758,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3827,Z7163,(R u71 Z319 71)⟩,⟨Z1058,Z4612,Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z5419 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2761,Z6429,Z2761,Z2761⟩⟩,⟨⟨Z473,(R Z4206 u100 100),Z7326,Z473⟩,⟨(R Z1229 u84 84),(R Z4954 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,Z5506,Z2196,Z2196⟩,⟨(R u57 Z2936 57),Z6780,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z653,(R Z4326 u102 102),Z7495,Z653⟩,⟨(R u62 Z1515 62),Z5214,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z5628,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6881,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z7022,(R u65 Z71 65)⟩,⟨Z907,(R Z4495 u100 100),Z7720,Z907⟩,⟨Z1833,Z5349,Z1833,Z1833⟩,⟨Z2619,Z5798,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),Z3862,Z7213,(R u7 Z336 7)⟩,⟨Z1100,Z4654,Z1100,Z1100⟩,⟨Z2047,Z5438,Z2047,Z2047⟩,⟨(R u126 Z2807 126),Z6675,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4244,Z7378,(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),(R Z4979 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u123 123),(R Z5533 u102 102),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6804,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z696,Z4354,Z7554,Z696⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5240,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2431,(R (R Z5659 u100 100) u102 102),Z2431,Z2431⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,Z7062,(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z4542 u102 102),Z7804,Z969⟩,⟨Z1895,(R Z5369 u102 102),Z1895,Z1895⟩,⟨(R Z2660 u123 123),Z5843,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z4056,Z7243,(R u71 Z368 71)⟩,⟨(R Z1127 u94 94),Z4704,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5457 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2856 127),Z6732,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4270 u102 102),Z7420,(R u76 Z583 76)⟩,⟨(R u95 Z1378 95),(R Z5009 u102 102),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u76 Z2272 76),Z5582,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3181 62),Z6824,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4396,Z7583,(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5264 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5682 u100 100),Z2472,Z2472⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z6934,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4410,Z7605,(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,(R Z5691 u100 100),Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,Z7070,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z4548 u102 102),Z7812,(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1919 u102 102),Z5375,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2671,Z5863,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z4064,Z7265,(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z4716,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5464,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2863,Z6743,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z594 76),Z4276,Z7428,(R u76 Z594 76)⟩,⟨(R u28 Z1395 28),Z5033,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u76 Z2284 76),(R Z5590 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),Z6833,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3595,Z6964,(R u65 Z24 65)⟩,⟨Z798,Z4435,Z7628,Z798⟩,⟨Z1787,Z5317,Z1787,Z1787⟩,⟨(R u57 Z2518 57),(R Z5734 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z298 u102 102),Z3789,Z7121,(R Z298 u102 102)⟩,⟨Z1025,Z4584,Z7834,Z1025⟩,⟨(R u7 Z1981 7),Z5398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,Z6275,Z2729,Z2729⟩⟩,⟨⟨Z440,Z4114,Z7294,Z440⟩,⟨(R u20 Z1195 20),(R Z4941 u102 102),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2171,Z5485,Z2171,Z2171⟩,⟨Z2911,Z6765,Z2911,Z2911⟩⟩,⟨⟨Z629,Z4304,Z7471,Z629⟩,⟨Z1472,Z5200,Z1472,Z1472⟩,⟨Z2334,Z5613,Z2334,Z2334⟩,⟨Z3341,Z6868,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z6988,(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z4474 u100 100),Z7684,(R u65 Z849 65)⟩,⟨Z1822,Z5336,Z1822,Z1822⟩,⟨(R u114 Z2596 114),Z5766,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z325 71),Z3833,Z7183,(R u71 Z325 71)⟩,⟨Z1073,Z4631,Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z5424,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2770 u125 125),Z6469,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z480 76),Z4215,Z7332,(R u76 Z480 76)⟩,⟨(R Z1234 u84 84),Z4961,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2213,Z5517,Z2213,Z2213⟩,⟨(R u57 Z2942 57),Z6791,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4332,Z7500,(R Z675 u46 46)⟩,⟨(R u95 Z1580 95),Z5222,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2402,Z5635,Z2402,Z2402⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,Z7030,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z922 20),(R Z4506 u100 100),Z7727,(R u20 Z922 20)⟩,⟨Z1838,(R Z5355 u100 100),Z1838,Z1838⟩,⟨Z2637,Z5812,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z341 7),Z3874,Z7225,(R u7 Z341 7)⟩,⟨Z1106,Z4662,Z1106,Z1106⟩,⟨Z2064,(R Z5444 u100 100),Z2064,Z2064⟩,⟨Z2826,Z6714,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z525 76),Z4255,Z7388,(R u76 Z525 76)⟩,⟨(R u28 Z1291 28),Z4986,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2244,Z5548,Z2244,Z2244⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4364,Z7562,(R Z704 u94 94)⟩,⟨(R u28 Z1618 28),(R (R Z5247 u100 100) u102 102),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u127 Z2437 127),(R Z5665 u100 100),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3454,Z6909,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,Z6940,(R u1 Z12 1)⟩,⟨(R Z779 u12 12),Z4416,Z7613,(R Z779 u12 12)⟩,⟨Z1706,Z5290,Z1706,Z1706⟩,⟨Z2487,(R Z5702 u100 100),Z2487,Z2487⟩⟩,⟨⟨Z268,Z3757,Z7077,Z268⟩,⟨(R u28 (R u20 Z979 20) 28),Z4558,Z7820,(R u28 (R u20 Z979 20) 28)⟩,⟨Z1923,Z5380,Z1923,Z1923⟩,⟨(R u20 Z2675 20),Z5979,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4074 u100 100),Z7271,(R u1 Z405 1)⟩,⟨(R u71 Z1158 71),Z4921,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5469,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z2869 127),Z6750,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4283,Z7438,(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1401 28),Z5048,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2308,(R Z5595 u100 100),Z2308,Z2308⟩,⟨Z3317,Z6838,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,Z6969,(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z4444,Z7636,(R u76 Z802 76)⟩,⟨Z1791,Z5322,Z1791,Z1791⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5745 u102 102),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3806,Z7146,(R u7 Z306 7)⟩,⟨Z1041,Z4594,Z7845,Z1041⟩,⟨(R u7 Z1990 7),Z5408,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2743,Z6331,Z2743,Z2743⟩⟩,⟨⟨Z459,Z4192,Z7301,Z459⟩,⟨Z1210,Z4945,Z1210,Z1210⟩,⟨(R Z2183 u122 122),Z5491,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2923,Z6772,Z2923,Z2923⟩⟩,⟨⟨Z644,Z4314,Z7480,Z644⟩,⟨(R u95 Z1487 95),Z5205,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2344 u125 125),Z5618,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z6873,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,Z7011,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z4482 u100 100),Z7712,(R u65 Z856 65)⟩,⟨Z1826,(R Z5341 u102 102),Z1826,Z1826⟩,⟨(R u114 Z2605 114),Z5781,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z329 71),Z3840,Z7194,(R u71 Z329 71)⟩,⟨Z1077,Z4637,Z1077,Z1077⟩,⟨Z2024,Z5429,Z2024,Z2024⟩,⟨(R u62 Z2780 62),Z6509,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z485,Z4224,Z7339,Z485⟩,⟨(R u57 Z1248 57),Z4966,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z5523 u100 100),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z6795,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,Z4340,Z7515,Z679⟩,⟨(R u95 Z1585 95),Z5232,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2412,Z5645,Z2412,Z2412⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,Z7047,(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R Z4523 u102 102),Z7797,Z954⟩,⟨Z1871,(R Z5360 u100 100),Z1871,Z1871⟩,⟨Z2645,Z5820,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z361 71),Z3878,Z7232,(R u71 Z361 71)⟩,⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5449 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2849 u63 63),Z6718,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z545,Z4262,Z7405,Z545⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4991 u100 100) u102 102),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2250,Z5562,Z2250,Z2250⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z6815,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4376 u100 100),Z7573,(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),(R Z5251 u100 100),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u127 Z2441 127),(R Z5672 u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3469,Z6914,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z6945,(R u1 Z16 1)⟩,⟨(R u76 Z785 76),(R Z4424 u100 100),Z7618,(R u76 Z785 76)⟩,⟨Z1727,Z5305,Z1727,Z1727⟩,⟨Z2495,(R Z5714 u102 102),Z2495,Z2495⟩⟩,⟨⟨Z284,Z3761,Z7100,Z284⟩,⟨(R u28 (R u20 Z984 20) 28),Z4564,Z7824,(R u28 (R u20 Z984 20) 28)⟩,⟨Z1931,Z5386,Z1931,Z1931⟩,⟨(R u20 Z2685 20),Z6081,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4088,Z7278,(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z4925 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u46 46),Z5474,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2888,Z6756,Z2888,Z2888⟩⟩,⟨⟨Z609,Z4294,Z7461,Z609⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5054,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2319 u46 46),(R Z5603 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,Z6859,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z6976,(R u65 Z32 65)⟩,⟨Z811,Z4458,Z7662,Z811⟩,⟨(R Z1813 u100 100),Z5327,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2544 121),Z5753,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3824,Z7154,(R u7 Z316 7)⟩,⟨Z1053,Z4603,Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z5413,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2755,Z6421,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z469 76),Z4202,Z7314,(R u76 Z469 76)⟩,⟨Z1223,Z4950,Z1223,Z1223⟩,⟨(R Z2188 u122 122),Z5501,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2930 u128 128),Z6777,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z650,Z4320,Z7490,Z650⟩,⟨(R u62 Z1509 62),(R Z5210 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z5623,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z6877,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,Z7017,(R u65 Z68 65)⟩,⟨Z895,(R Z4487 u100 100),Z7717,Z895⟩,⟨Z1830,Z5345,Z1830,Z1830⟩,⟨(R (R u114 Z2611 114) u122 122),Z5789,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3859,Z7198,(R u71 Z333 71)⟩,⟨Z1086,Z4642,Z1086,Z1086⟩,⟨Z2041,Z5434,Z2041,Z2041⟩,⟨(R u62 Z2792 62),Z6635,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z506,Z4239,Z7372,Z506⟩,⟨(R u121 Z1271 121),Z4975,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z5528 u100 100),Z2233,Z2233⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6801,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z689,Z4350,Z7546,Z689⟩,⟨(R u95 Z1591 95),Z5237,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2426 u63 63),(R (R Z5654 u100 100) u102 102),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3719,Z7056,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R Z4535 u102 102),Z7801,(R Z966 u84 84)⟩,⟨Z1879,(R Z5365 u102 102),Z1879,Z1879⟩,⟨Z2652,Z5832,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),Z3955,Z7240,(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),Z4700,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5454 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2853 127),Z6726,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4266 u100 100),Z7416,(R u76 Z577 76)⟩,⟨Z1341,(R Z4998 u100 100),Z1341,Z1341⟩,⟨Z2259,Z5578,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6821,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4387,Z7580,(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5256 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R Z5677 u100 100),Z2459,Z2459⟩,⟨Z3475,Z6920,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z6955,(R u65 Z20 65)⟩,⟨Z794,Z4430,Z7622,Z794⟩,⟨(R u114 Z1758 114),Z5313,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2504 u128 128),(R Z5723 u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z294,Z3773,Z7107,Z294⟩,⟨(R u28 (R u20 Z988 20) 28),Z4578,Z7828,(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z1948 u46 46),Z5392,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2697,Z6213,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z428 65),Z4103,Z7285,(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z4937,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),Z5479,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2903 u64 64),Z6761,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z621,Z4299,Z7467,Z621⟩,⟨Z1455,(R Z5196 u100 100),Z1455,Z1455⟩,⟨Z2323,Z5608,Z2323,Z2323⟩,⟨Z3326,Z6864,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z6984,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4464,Z7673,(R u65 Z840 65)⟩,⟨Z1817,Z5331,Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z5759,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3828,Z7164,(R u71 Z320 71)⟩,⟨Z1064,Z4615,Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z5420 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2764,Z6431,Z2764,Z2764⟩⟩,⟨⟨Z476,(R Z4207 u100 100),Z7327,Z476⟩,⟨(R Z1230 u84 84),(R Z4955 u102 102),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2198,(R Z5509 u100 100),Z2198,Z2198⟩,⟨(R u57 Z2938 57),Z6785,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z654,(R Z4327 u102 102),Z7496,Z654⟩,⟨(R u62 Z1516 62),Z5215,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),Z5629,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z6882,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3690,Z7023,Z87⟩,⟨(R u114 Z908 114),(R Z4499 u100 100),Z7722,(R u114 Z908 114)⟩,⟨Z1834,Z5350,Z1834,Z1834⟩,⟨Z2623,Z5800,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z3863,Z7215,(R u7 Z337 7)⟩,⟨Z1101,Z4655,Z1101,Z1101⟩,⟨Z2052,Z5439,Z2052,Z2052⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6679,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4246,Z7379,(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),(R Z4980 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u123 123),(R Z5534 u102 102),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4356,Z7555,(R Z699 u94 94)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5242,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2432,(R (R Z5660 u100 100) u102 102),Z2432,Z2432⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,Z7063,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z971 20),(R Z4543 u102 102),Z7808,(R u20 Z971 20)⟩,⟨Z1897,(R Z5370 u102 102),Z1897,Z1897⟩,⟨(R Z2661 u123 123),Z5845,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z369 71),Z4059,Z7244,(R u71 Z369 71)⟩,⟨(R Z1128 u94 94),Z4710,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5459 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2858,Z6733,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z585 76),(R Z4271 u102 102),Z7421,(R u76 Z585 76)⟩,⟨(R u95 Z1379 95),(R Z5010 u102 102),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2274,Z5584,Z2274,Z2274⟩,⟨(R u62 Z3183 62),Z6827,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4403,Z7584,(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5265 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5684 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,Z6927,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,Z6935,(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4412,Z7606,(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,(R Z5698 u100 100),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,Z7074,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z976 20),Z4554,Z7813,(R u20 Z976 20)⟩,⟨(R Z1920 u102 102),Z5377,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2672,Z5866,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z392 1),Z4068,Z7266,(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z4722,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5465,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2865 127),Z6746,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4278,Z7433,(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5034,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u76 Z2287 76),(R Z5591 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6834,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,Z6965,(R u65 Z25 65)⟩,⟨Z799,Z4440,Z7630,Z799⟩,⟨Z1788,Z5318,Z1788,Z1788⟩,⟨(R u57 Z2521 57),(R Z5736 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3801,Z7123,(R u7 Z302 7)⟩,⟨Z1028,Z4590,Z7836,Z1028⟩,⟨(R u7 Z1984 7),Z5399,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z6281,Z2735,Z2735⟩⟩,⟨⟨Z447,Z4115,Z7295,Z447⟩,⟨Z1197,Z4942,Z1197,Z1197⟩,⟨Z2173,Z5486,Z2173,Z2173⟩,⟨Z2914,Z6766,Z2914,Z2914⟩⟩,⟨⟨Z631,Z4306,Z7473,Z631⟩,⟨(R Z1473 u31 31),Z5201,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2336,Z5614,Z2336,Z2336⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z6990,(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4476 u100 100),Z7705,(R u65 Z851 65)⟩,⟨Z1823,Z5337,Z1823,Z1823⟩,⟨(R u114 Z2598 114),Z5770,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z326 71),Z3835,Z7185,(R u71 Z326 71)⟩,⟨Z1074,Z4632,Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z5426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2771 u125 125),Z6473,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4216,Z7336,(R u76 Z481 76)⟩,⟨Z1235,Z4962,Z1235,Z1235⟩,⟨Z2217,Z5518,Z2217,Z2217⟩,⟨(R u57 Z2943 57),Z6792,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4334,Z7505,(R Z676 u46 46)⟩,⟨(R u95 Z1581 95),(R Z5223 u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2403,Z5636,Z2403,Z2403⟩,⟨Z3408,Z6887,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,Z7033,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z924 20),(R Z4508 u100 100),Z7728,(R u20 Z924 20)⟩,⟨Z1839,(R Z5356 u100 100),Z1839,Z1839⟩,⟨Z2638,Z5814,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z342 7),Z3875,Z7226,(R u7 Z342 7)⟩,⟨Z1108,Z4664,Z1108,Z1108⟩,⟨Z2076,(R Z5445 u100 100),Z2076,Z2076⟩,⟨Z2829,Z6715,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z526 76),Z4256,Z7392,(R u76 Z526 76)⟩,⟨(R u28 Z1302 28),Z4987,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z5549,Z2245,Z2245⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4372,Z7564,Z705⟩,⟨Z1620,(R Z5248 u100 100),Z1620,Z1620⟩,⟨Z2438,(R Z5668 u100 100),Z2438,Z2438⟩,⟨Z3455,Z6910,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z6941,(R u1 Z13 1)⟩,⟨(R Z780 u12 12),(R Z4421 u100 100),Z7615,(R Z780 u12 12)⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨Z2489,(R Z5703 u100 100),Z2489,Z2489⟩⟩,⟨⟨Z269,Z3758,Z7078,Z269⟩,⟨(R u28 (R u20 Z981 20) 28),Z4559,Z7821,(R u28 (R u20 Z981 20) 28)⟩,⟨Z1925,Z5382,Z1925,Z1925⟩,⟨(R u20 Z2676 20),Z6039,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z410,(R Z4076 u100 100),Z7273,Z410⟩,⟨(R u71 Z1161 71),Z4922,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,Z5470,Z2131,Z2131⟩,⟨Z2874,Z6751,Z2874,Z2874⟩⟩,⟨⟨Z599,Z4284,Z7439,Z599⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5049,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2310,(R Z5596 u100 100),Z2310,Z2310⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z6971,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),Z4451,Z7637,(R u76 Z803 76)⟩,⟨Z1802,Z5323,Z1802,Z1802⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z5747 u102 102),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3808,Z7147,(R u7 Z309 7)⟩,⟨Z1046,Z4595,Z7846,Z1046⟩,⟨(R u7 Z1992 7),Z5409,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2744,Z6387,Z2744,Z2744⟩⟩,⟨⟨Z460,Z4196,Z7302,Z460⟩,⟨Z1212,Z4947,Z1212,Z1212⟩,⟨(R Z2185 u122 122),Z5492,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2925 u128 128),Z6773,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z646,Z4316,Z7482,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),Z5206,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z5620,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z6874,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z7012,(R u65 Z65 65)⟩,⟨Z859,(R Z4483 u100 100),Z7713,Z859⟩,⟨Z1827,Z5342,Z1827,Z1827⟩,⟨(R (R u114 Z2607 114) u122 122),Z5783,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3841,Z7195,(R u71 Z330 71)⟩,⟨Z1079,Z4638,Z1079,Z1079⟩,⟨Z2030,(R Z5431 u100 100),Z2030,Z2030⟩,⟨(R u62 Z2781 62),Z6513,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z486,Z4227,Z7346,Z486⟩,⟨(R u121 Z1265 121),(R Z4967 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z5524 u100 100),Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,Z4341,Z7516,Z683⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5233,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2414,Z5647,Z2414,Z2414⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7048,Z141⟩,⟨Z958,(R Z4524 u102 102),Z7798,Z958⟩,⟨Z1874,(R Z5361 u100 100),Z1874,Z1874⟩,⟨Z2646,Z5821,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z362 71),Z3879,Z7233,(R u71 Z362 71)⟩,⟨Z1115,Z4695,Z1115,Z1115⟩,⟨(R Z2080 u102 102),(R Z5450 u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2850 u63 63),Z6723,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z573 76),Z4263,Z7409,(R u76 Z573 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4992 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2253,Z5563,Z2253,Z2253⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z6816,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4379 u102 102),Z7574,(R u7 Z716 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5253 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2444 127),(R Z5673 u100 100),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3470,Z6916,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z6946,(R u1 Z17 1)⟩,⟨Z788,(R Z4426 u102 102),Z7619,Z788⟩,⟨Z1730,Z5307,Z1730,Z1730⟩,⟨Z2498,(R Z5715 u102 102),Z2498,Z2498⟩⟩,⟨⟨Z285,Z3762,Z7101,Z285⟩,⟨(R u28 (R u20 Z985 20) 28),Z4571,Z7825,(R u28 (R u20 Z985 20) 28)⟩,⟨Z1934,Z5387,Z1934,Z1934⟩,⟨(R u20 Z2686 20),Z6085,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u65 Z422 65),Z4092,Z7280,(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4932,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2159 u46 46),Z5476,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2899 u64 64),Z6757,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z615,Z4295,Z7463,Z615⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5193,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R Z2320 u46 46),(R Z5604 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,Z6860,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z6977,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4460,Z7668,(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),(R Z5328 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2547 121),Z5754,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3825,Z7157,(R u7 Z317 7)⟩,⟨Z1054,Z4607,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5415,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,Z6425,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z470 76),Z4203,Z7318,(R u76 Z470 76)⟩,⟨Z1224,Z4952,Z1224,Z1224⟩,⟨Z2189,Z5503,Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z6778,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z651,(R Z4322 u100 100),Z7493,Z651⟩,⟨(R u62 Z1510 62),(R Z5211 u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z5625,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,Z6878,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7018,(R u65 Z69 65)⟩,⟨(R u114 Z897 114),(R Z4488 u100 100),Z7718,(R u114 Z897 114)⟩,⟨Z1831,Z5347,Z1831,Z1831⟩,⟨(R (R u114 Z2612 114) u122 122),Z5793,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z334,Z3860,Z7202,Z334⟩,⟨Z1088,Z4643,Z1088,Z1088⟩,⟨Z2042,Z5435,Z2042,Z2042⟩,⟨(R u126 Z2800 126),Z6653,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4240,Z7373,(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z4976,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u123 123),(R Z5529 u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6802,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z691,Z4351,Z7548,Z691⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5238,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2428,(R (R Z5655 u100 100) u102 102),Z2428,Z2428⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z194,Z3721,Z7060,Z194⟩,⟨(R Z967 u84 84),(R Z4539 u102 102),Z7802,(R Z967 u84 84)⟩,⟨Z1893,(R Z5366 u102 102),Z1893,Z1893⟩,⟨Z2655,Z5833,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),Z3966,Z7241,(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),Z4702,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5455 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2854,Z6729,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z579 76),(R Z4267 u100 100),Z7417,(R u76 Z579 76)⟩,⟨(R u28 Z1349 28),(R Z5000 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,Z5579,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6822,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4391,Z7581,(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),(R Z5261 u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2461,(R Z5678 u100 100),Z2461,Z2461⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z6957,(R u65 Z21 65)⟩,⟨(R u76 Z795 76),Z4431,Z7623,(R u76 Z795 76)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5314,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2505 u128 128),(R Z5725 u102 102),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z295 u102 102),Z3784,Z7111,(R Z295 u102 102)⟩,⟨(R u20 Z989 20),Z4580,Z7829,(R u20 Z989 20)⟩,⟨(R Z1949 u46 46),Z5393,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u114 Z2703 114),Z6245,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4107,Z7286,(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4938,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2164,Z5481,Z2164,Z2164⟩,⟨(R Z2904 u64 64),Z6762,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z623,Z4300,Z7468,Z623⟩,⟨(R Z1469 u31 31),(R Z5197 u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2325,Z5609,Z2325,Z2325⟩,⟨Z3328,Z6865,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6985,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z4469 u100 100) u102 102),Z7674,(R u65 Z843 65)⟩,⟨Z1819,Z5332,Z1819,Z1819⟩,⟨(R u114 Z2589 114),Z5761,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 Z321 71),Z3829,Z7166,(R u71 Z321 71)⟩,⟨Z1067,Z4616,Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z5421,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2766 u125 125),Z6441,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4208 u100 100),Z7328,(R u76 Z477 76)⟩,⟨(R Z1231 u84 84),Z4956,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2207,Z5511,Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z6786,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z655,(R Z4328 u102 102),Z7497,Z655⟩,⟨(R u62 Z1518 62),Z5218,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2393 126),Z5630,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6883,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,Z7026,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z909 114),(R Z4500 u100 100),Z7723,(R u114 Z909 114)⟩,⟨Z1835,(R (R Z5352 u100 100) u102 102),Z1835,Z1835⟩,⟨Z2632,Z5808,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3866,Z7216,(R u7 Z338 7)⟩,⟨Z1102,Z4656,Z1102,Z1102⟩,⟨Z2053,Z5440,Z2053,Z2053⟩,⟨(R u126 Z2813 126),Z6683,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z519,Z4247,Z7382,Z519⟩,⟨(R u121 Z1280 121),Z4981,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u123 123),(R Z5535 u102 102),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3021 57),Z6806,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4358,Z7556,(R Z701 u94 94)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5243,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2433 127),(R (R Z5661 u100 100) u102 102),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3446,Z6901,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,Z7064,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4544 u102 102),Z7809,(R u28 (R u20 Z972 20) 28)⟩,⟨Z1909,(R Z5371 u102 102),Z1909,Z1909⟩,⟨(R Z2663 u123 123),Z5847,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z370 71),Z4060,Z7245,(R u71 Z370 71)⟩,⟨Z1129,Z4711,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5460 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z2859 127),Z6740,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4272 u102 102),Z7422,(R u76 Z587 76)⟩,⟨Z1381,Z5018,Z1381,Z1381⟩,⟨(R u76 Z2275 76),(R (R Z5587 u100 100) u102 102),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3188 62),Z6828,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4404,Z7585,(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1694 65),(R Z5266 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5685 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,Z6938,(R u1 Z7 1)⟩,⟨Z758,Z4414,Z7607,Z758⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z5699 u100 100),Z2484,Z2484⟩⟩,⟨⟨Z247,Z3754,Z7075,Z247⟩,⟨(R u20 Z977 20),Z4555,Z7814,(R u20 Z977 20)⟩,⟨(R Z1921 u102 102),Z5378,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u20 Z2673 20),Z5869,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u1 Z398 1),Z4071,Z7267,(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z4723,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2866 127),Z6748,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4279,Z7436,(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5039,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2289 u100 100),(R Z5593 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6835,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,Z6966,(R u65 Z26 65)⟩,⟨Z800,Z4442,Z7632,Z800⟩,⟨Z1789,Z5319,Z1789,Z1789⟩,⟨(R u57 Z2522 57),(R Z5743 u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3803,Z7127,(R u7 Z304 7)⟩,⟨Z1032,Z4591,Z7843,Z1032⟩,⟨(R u7 Z1986 7),Z5400,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2740,Z6299,Z2740,Z2740⟩⟩,⟨⟨Z450,Z4116,Z7299,Z450⟩,⟨(R u20 Z1200 20),Z4943,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2177,Z5489,Z2177,Z2177⟩,⟨Z2917,Z6767,Z2917,Z2917⟩⟩,⟨⟨Z632,Z4307,Z7474,Z632⟩,⟨(R u95 Z1484 95),Z5203,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2339,Z5615,Z2339,Z2339⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,Z6991,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z4478 u100 100),Z7707,(R u65 Z853 65)⟩,⟨Z1824,Z5338,Z1824,Z1824⟩,⟨(R u114 Z2599 114),Z5772,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z327 71),Z3837,Z7189,(R u71 Z327 71)⟩,⟨Z1075,Z4635,Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z5427,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2772,Z6505,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z482 76),Z4220,Z7337,(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),Z4963,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z5519,Z2219,Z2219⟩,⟨(R u57 Z2945 57),Z6793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4336,Z7506,(R Z677 u46 46)⟩,⟨(R u95 Z1582 95),Z5230,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2406,Z5643,Z2406,Z2406⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,Z7042,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),(R Z4516 u102 102),Z7729,(R u20 Z926 20)⟩,⟨Z1842,(R Z5358 u100 100),Z1842,Z1842⟩,⟨Z2642,Z5818,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z343 7),Z3876,Z7227,(R u7 Z343 7)⟩,⟨Z1109,Z4666,Z1109,Z1109⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5446 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2846 u63 63),Z6716,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4259,Z7396,(R u76 Z529 76)⟩,⟨Z1313,Z4988,Z1313,Z1313⟩,⟨Z2247,Z5556,Z2247,Z2247⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R Z4374 u100 100),Z7567,(R u7 Z707 7)⟩,⟨(R u28 Z1623 28),(R Z5249 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u127 Z2439 127),(R Z5669 u100 100),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3456,Z6911,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z6942,(R u1 Z14 1)⟩,⟨(R Z783 u12 12),(R Z4422 u100 100),Z7616,(R Z783 u12 12)⟩,⟨Z1717,Z5295,Z1717,Z1717⟩,⟨Z2491,(R Z5705 u100 100),Z2491,Z2491⟩⟩,⟨⟨Z270,Z3759,Z7089,Z270⟩,⟨(R u20 Z982 20),Z4560,Z7822,(R u20 Z982 20)⟩,⟨Z1928,Z5383,Z1928,Z1928⟩,⟨Z2683,Z6053,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),(R Z4080 u102 102),Z7274,(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4923,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2136,Z5471,Z2136,Z2136⟩,⟨Z2878,Z6752,Z2878,Z2878⟩⟩,⟨⟨Z602,Z4286,Z7440,Z602⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5051,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R Z2316 u46 46),(R Z5599 u102 102),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6974,(R u65 Z30 65)⟩,⟨Z804,Z4455,Z7638,Z804⟩,⟨Z1803,Z5324,Z1803,Z1803⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5748 u102 102),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3821,Z7151,(R u7 Z312 7)⟩,⟨Z1047,Z4596,Z7847,Z1047⟩,⟨(R u7 Z1993 7),Z5410,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2748,Z6405,Z2748,Z2748⟩⟩,⟨⟨(R Z461 u12 12),Z4199,Z7303,(R Z461 u12 12)⟩,⟨Z1217,Z4948,Z1217,Z1217⟩,⟨(R Z2186 u122 122),Z5499,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2926 u128 128),Z6774,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z647,Z4318,Z7484,Z647⟩,⟨(R u62 Z1504 62),Z5208,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2346 u125 125),Z5621,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z6875,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7015,(R u65 Z66 65)⟩,⟨Z864,(R Z4484 u100 100),Z7714,Z864⟩,⟨Z1828,Z5343,Z1828,Z1828⟩,⟨(R (R u114 Z2608 114) u122 122),Z5784,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3854,Z7196,(R u71 Z331 71)⟩,⟨Z1082,Z4639,Z1082,Z1082⟩,⟨Z2031,(R Z5432 u102 102),Z2031,Z2031⟩,⟨(R u62 Z2786 62),Z6515,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z491,Z4228,Z7347,Z491⟩,⟨(R u121 Z1268 121),Z4969,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z5525 u100 100),Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,Z4342,Z7518,Z685⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5235 u100 100),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2423,Z5648,Z2423,Z2423⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3716,Z7054,(R u20 Z160 20)⟩,⟨Z961,(R Z4527 u102 102),Z7799,Z961⟩,⟨Z1876,(R Z5363 u102 102),Z1876,Z1876⟩,⟨Z2649,Z5829,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z363 71),Z3881,Z7235,(R u71 Z363 71)⟩,⟨Z1118,Z4698,Z1118,Z1118⟩,⟨(R Z2081 u100 100),(R Z5451 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2851 u63 63),Z6724,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4264,Z7411,(R u76 Z574 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4993 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2254,Z5564,Z2254,Z2254⟩,⟨(R (R (R Z3121 u92 92) u122 122) u123 123),Z6817,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R (R Z3121 u92 92) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4380 u102 102),Z7575,(R u7 Z720 7)⟩,⟨Z1659,(R Z5254 u100 100),Z1659,Z1659⟩,⟨Z2449,(R Z5675 u100 100),Z2449,Z2449⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z6952,(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R Z4427 u102 102),Z7620,(R u76 Z790 76)⟩,⟨(R Z1735 u50 50),Z5308,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2501 u128 128),(R Z5717 u102 102),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z287,Z3763,Z7102,Z287⟩,⟨(R u20 Z986 20),Z4575,Z7826,(R u20 Z986 20)⟩,⟨Z1937,Z5388,Z1937,Z1937⟩,⟨(R u114 Z2693 114),Z6087,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z424 65),Z4095,Z7283,(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z4933,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,Z5477,Z2160,Z2160⟩,⟨(R Z2900 u64 64),Z6758,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z618,Z4296,Z7464,Z618⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5194,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2321,(R Z5605 u102 102),Z2321,Z2321⟩,⟨Z3323,Z6861,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z6978,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4462,Z7669,(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),(R Z5329 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2548 121),Z5757,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3826,Z7158,(R u71 Z318 71)⟩,⟨Z1056,Z4610,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z5418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2758,Z6427,Z2758,Z2758⟩⟩,⟨⟨Z472,Z4204,Z7324,Z472⟩,⟨Z1228,Z4953,Z1228,Z1228⟩,⟨Z2194,Z5504,Z2194,Z2194⟩,⟨(R u57 Z2935 57),Z6779,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z652,(R Z4324 u100 100),Z7494,Z652⟩,⟨(R u62 Z1513 62),Z5213,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2384 126),Z5627,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z6879,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,Z7021,(R u65 Z70 65)⟩,⟨(R u114 Z899 114),(R Z4494 u100 100),Z7719,(R u114 Z899 114)⟩,⟨Z1832,Z5348,Z1832,Z1832⟩,⟨Z2613,Z5794,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3861,Z7209,(R u7 Z335 7)⟩,⟨Z1098,Z4644,Z1098,Z1098⟩,⟨Z2044,Z5436,Z2044,Z2044⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6673,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4243,Z7377,(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2238 u123 123),(R Z5530 u100 100),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6803,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z693,Z4352,Z7552,Z693⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5239,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2430 127),(R (R Z5658 u100 100) u102 102),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,Z7061,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),(R Z4540 u102 102),Z7803,(R Z968 u84 84)⟩,⟨Z1894,(R Z5368 u102 102),Z1894,Z1894⟩,⟨Z2658,Z5835,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z4055,Z7242,(R u71 Z367 71)⟩,⟨(R Z1126 u94 94),Z4703,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5456 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,Z6730,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z581 76),(R Z4268 u100 100),Z7418,(R u76 Z581 76)⟩,⟨(R Z1367 u31 31),(R Z5008 u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2271,Z5581,Z2271,Z2271⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6823,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4392,Z7582,(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1672 1),(R Z5263 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z5680 u100 100),Z2463,Z2463⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z6960,(R u65 Z22 65)⟩,⟨(R u76 Z796 76),Z4432,Z7625,(R u76 Z796 76)⟩,⟨Z1765,(R Z5315 u100 100),Z1765,Z1765⟩,⟨(R Z2506 u128 128),(R Z5728 u102 102),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z296 u102 102),Z3786,Z7117,(R Z296 u102 102)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4582,Z7831,(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z1950 u46 46),Z5394,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6247,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z431 65),Z4108,Z7289,(R u65 Z431 65)⟩,⟨Z1182,Z4939,Z1182,Z1182⟩,⟨Z2167,Z5483,Z2167,Z2167⟩,⟨Z2908,Z6763,Z2908,Z2908⟩⟩,⟨⟨Z625,Z4302,Z7469,Z625⟩,⟨(R Z1470 u31 31),Z5198,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2326,Z5610,Z2326,Z2326⟩,⟨Z3335,Z6866,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z6986,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4470 u100 100) u102 102),Z7678,(R u65 Z845 65)⟩,⟨Z1820,Z5333,Z1820,Z1820⟩,⟨(R u114 Z2590 114),Z5763,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z322 71),Z3830,Z7167,(R u71 Z322 71)⟩,⟨Z1070,Z4623,Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z5422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2767 u125 125),Z6443,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4211 u102 102),Z7329,(R u76 Z478 76)⟩,⟨Z1232,Z4957,Z1232,Z1232⟩,⟨Z2210,Z5513,Z2210,Z2210⟩,⟨(R u57 Z2940 57),Z6787,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,Z4330,Z7498,Z657⟩,⟨(R u62 Z1519 62),Z5219,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2396 u102 102),Z5633,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,Z7027,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z910 114),(R Z4502 u100 100),Z7725,(R u114 Z910 114)⟩,⟨Z1836,(R Z5353 u100 100),Z1836,Z1836⟩,⟨Z2634,Z5809,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z339 7),Z3868,Z7221,(R u7 Z339 7)⟩,⟨Z1103,Z4659,Z1103,Z1103⟩,⟨Z2054,Z5441,Z2054,Z2054⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6685,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4248,Z7383,(R u76 Z522 76)⟩,⟨Z1282,Z4982,Z1282,Z1282⟩,⟨Z2242,(R Z5539 u102 102),Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z6807,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4360,Z7557,(R Z702 u94 94)⟩,⟨(R u95 Z1600 95),Z5244,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2434,(R Z5663 u100 100),Z2434,Z2434⟩,⟨Z3449,Z6902,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,Z7068,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z973 20),(R Z4546 u102 102),Z7810,(R u20 Z973 20)⟩,⟨Z1911,Z5373,Z1911,Z1911⟩,⟨(R Z2665 u123 123),Z5848,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z386,Z4062,Z7246,Z386⟩,⟨(R u7 Z1132 7),Z4712,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5461 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2860 127),Z6741,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z590 76),Z4274,Z7423,(R u76 Z590 76)⟩,⟨(R u95 Z1384 95),Z5019,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u76 Z2278 76),(R Z5588 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3192 62),Z6831,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4407,Z7586,(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5270,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5688 u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3522,Z6932,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39291 ok39291)
