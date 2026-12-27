import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s39507 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408249) (lf 7305586267904576503816) (lf 155653)) (node (lf 125905692598437) (lf 810733703289798684) (lf 125905692598437) (lf 125905692598437)) (node (lf 99739700883462732043010058) (lf 1026919677798596660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549855972) (lf 1080992560946430042) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 352267) (lf 1080956278606266408) (lf 6272586616372495335436) (lf 352267)) (node (lf 1351106279510458404) (lf 9150666010240467468316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750363153) (lf 1008908579568877626) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057660081) (lf 1103463281961631756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 1026926277217255488) (lf 7969885235038023893014) (lf 12013707411)) (node (lf 134152566751396) (lf 9150539916047970631720) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 8855473088855513284672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 1103489671180615706) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 136348502523994) (lf 7674737344151785357360) (lf 10537312397)) (node (lf 13624713411) (lf 8486466138791496826924) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 8634085144969901506636) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 1130522265537675312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 756690508365234204) (lf 7453232278088559411208) (lf 1204359)) (node (lf 6912598055) (lf 9150449837458353291292) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 8855473082258443518004) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 9150639026026098540640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 837768490630152203) (lf 7305766414088694906892) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 7822230227550390878248) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 1026926274868215872) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056403) (lf 1130514566540247052) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 117653516124171) (lf 7674593222366639472676) (lf 117110136283283)) (node (lf 991297) (lf 9150611973642008690728) (lf 991297) (lf 991297)) (node (lf 14564384981) (lf 1080980466318344264) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 1130514568150859812) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 123154363039840) (lf 8781650082664010203198) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 9150666019036560490540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 116556688998484) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 1130534361105285182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 1008892084880637963) (lf 7969849198544423469064) (lf 2483134469)) (node (lf 3288670217) (lf 9150503880653881835548) (lf 3288670217) (lf 3288670217)) (node (lf 1062963875027697804) (lf 954865381221662778) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8855504637150434525356) (lf 1117021358905032810) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695889) (lf 1116991672963498036) (lf 7969849205141493235732) (lf 1695889)) (node (lf 62126769446953) (lf 837761898123837480) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972254741) (lf 8412670166292385923136) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1130514567077117972) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659209) (lf 1035940071326973963) (lf 7674638259462424887334) (lf 10134659209)) (node (lf 105015911211163) (lf 9150395803058917769260) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 1026943867054456904) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 1130514568285077542) (lf 3309863) (lf 3309863))) (node (node (lf 1843345) (lf 1080992560946429963) (lf 1843345) (lf 1843345)) (node (lf 56630687899719) (lf 9150449850652492824628) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 1053958869493825620) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 1130522267014070342) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 837761893560287243) (lf 6124985642184786214924) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1116978477548650524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 8486457139288823463994) (lf 14966989007) (lf 14966989007)) (node (lf 131957436268774) (lf 1103486371437723656) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11879456909) (lf 102263037575179) (lf 8191102048734865047574) (lf 11879456909)) (node (lf 1080961228892078224) (lf 92365017120808) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 1035933474257322048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16779215084) (lf 1103489670912180246) (lf 16779215084) (lf 16779215084))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194763) (lf 8191246172719034187814) (lf 85232590831888008332066826)) (node (lf 12886466746) (lf 963864884029227052) (lf 12886466746) (lf 12886466746)) (node (lf 69825364418591) (lf 8265096220299510841420) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 1103496269324222506) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275619) (lf 756690507761254428) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 7896161325630509187124) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1053959969005453398) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162479) (lf 1103512764549021776) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 6125012661583527231496) (lf 286731)) (node (lf 99517413499013) (lf 9150422815860589019164) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455107) (lf 1116991671688183860) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549839528) (lf 131949851967578) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1400971) (lf 92368037462056) (lf 8781343810401557757964) (lf 1400971)) (node (lf 97318390292621) (lf 7084324435803647606824) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 9150620990736868098106) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1103472078054785036) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1053947875249963072) (lf 8191327228716233981974) (lf 14161207443)) (node (lf 417831) (lf 1008898681950912552) (lf 417831) (lf 417831)) (node (lf 53332287348821) (lf 1053947874377547840) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1130517866014703642) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 8456454155) (lf 7674728344649111994430) (lf 4228112411)) (node (lf 14161600707) (lf 1035922479141044268) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150611993433217990732) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 1130534360165761072) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 864776899422322716) (lf 8781397851398063046664) (lf 1335435)) (node (lf 126455112851590) (lf 1008892084880998428) (lf 126455112851590) (lf 126455112851590)) (node (lf 44535388872717) (lf 1053941277307781172) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1117015861346893920) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046286980775231620) (lf 98960878764039) (lf 8781532961585907662860) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 8412526037910170271784) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1116998268757803072) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1103503963892465676) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 126450682888203) (lf 7969786163542802956324) (lf 14295408773)) (node (lf 8120606761) (lf 9150620980841263448104) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930389) (lf 1008923970718318664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 1103503965503078436) (lf 3326231) (lf 3326231))) (node (node (lf 1302685) (lf 1080989263955099748) (lf 7969930296323065118788) (lf 1302685)) (node (lf 125908377182403) (lf 8633913994989921583156) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 8855446078252865290324) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 1103496271069052996) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 1035913685262712860) (lf 7969876220142187741192) (lf 13221568645)) (node (lf 97318121824393) (lf 8412670146501176623132) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 1035930175722291258) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 1103464381204840456) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 864793387331960843) (lf 7969885233938512265236) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 7896071247040891846696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070630109332) (lf 9150539929242110165056) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974935) (lf 1130525562193559572) (lf 974935) (lf 974935))) (node (node (lf 14563860617) (lf 116557561413716) (lf 7231979452087373643814) (lf 14563860617)) (node (lf 9224227823600260169882) (lf 7896044227642150830124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 696397) (lf 1117015860944044104) (lf 696397) (lf 696397)) (node (lf 3244331) (lf 1130522264866586662) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 128652189614186) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 963869282075738164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012120989734) (lf 1008923970718351446) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506533) (lf 1130534361642156102) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40134926016521) (lf 92368037019688) (lf 7231790286609372577804) (lf 40134926016521)) (node (lf 129205167038635) (lf 8855446047466539712540) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 8265105217603160948794) (lf 16040714443) (lf 16040714443)) (node (lf 131407344877774) (lf 1103490769484300296) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14026940553) (lf 918839886428602432) (lf 7969786155846221561878) (lf 14026940553)) (node (lf 434227) (lf 1053934678895558696) (lf 434227) (lf 434227)) (node (lf 135804250415303) (lf 105561572720704) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563509310) (lf 1130514567211335702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102814874558611) (lf 117656200593419) (lf 8191327237512327004198) (lf 102814874558611)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 9150539935839179931724) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424567) (lf 1130525563669954602) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 8486457135990288580660) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 1035951066443415642) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342703) (lf 1103512765085892696) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 7674584199774221926408) (lf 548899)) (node (lf 6641602578041397330052) (lf 7822284264148849655836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 927853687049044106) (lf 8634085131775761973300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545429098538) (lf 8855464099248444571744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 7010528436916257636364) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8486276985408123666472) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 1053944575842664506) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 1130496974353940492) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509573) (lf 1116998268757737483) (lf 8191120065332397817882) (lf 46731190509573)) (node (lf 4228276263) (lf 92367433187368) (lf 4228276263) (lf 4228276263)) (node (lf 66526963769431) (lf 112156226453576) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 1130494776941264932) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 7969885257028256448574) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8855446056262632734764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 8486466160781729382484) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 1103492972131467326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 7305703361494888349704) (lf 1597603)) (node (lf 2751782949) (lf 1116978477548503068) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 7822284280641524072506) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 1035953267077333092) (lf 15906726093) (lf 15906726093))) (node (node (lf 385035) (lf 954862086109429812) (lf 8191264172823892541452) (lf 385035)) (node (lf 7449468967) (lf 9150395800859894513704) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8265060184905422045248) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 1103472078591655956) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 136348502523976) (lf 8191246171619522560036) (lf 117110136348821)) (node (lf 34638576050203) (lf 9150666016837537234984) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570708) (lf 1080981565829988424) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326235) (lf 1130496976098770982) (lf 3326235) (lf 3326235))) (node (node (lf 1843359) (lf 125352782102539) (lf 8191291226307494019142) (lf 1843359)) (node (lf 125908377182341) (lf 7822284277342989189172) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 8855464092651374805076) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 1103503967650562116) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1080949679992307723) (lf 8191246156226359771144) (lf 11074183301)) (node (lf 11879653541) (lf 954848891365916700) (lf 11879653541) (lf 11879653541)) (node (lf 5302214727) (lf 102263037689914) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 1103472077786349576) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 102263641817146) (lf 7305604289999667413014) (lf 1140957193)) (node (lf 132503030833321) (lf 8486367057400671240232) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721043) (lf 8412679173491640680512) (lf 52232775721043) (lf 52232775721043)) (node (lf 2039929) (lf 1130493676490096662) (lf 2039929) (lf 2039929))) (node (node (lf 118757323341960) (lf 1080980467862077524) (lf 8191210143922015158310) (lf 118757323341960)) (node (lf 8523358271) (lf 864785691287486508) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1080990361923141704) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 1130500274902138922) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 6641584557038233780252) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1035926877187407924) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 117656200626262) (lf 16577847527) (lf 16577847527)) (node (lf 3424615) (lf 1130522267282505802) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205152082650513412) (lf 92365016858635) (lf 7969660049559096819724) (lf 9740205152082650513412)) (node (lf 1053944578930204810) (lf 9150611967044938924060) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8781650092566125297862) (lf 1053944574500356154) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723713584) (lf 1103496267042521096) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1204243) (lf 963875879145439243) (lf 7674701301061115166742) (lf 1204243)) (node (lf 12148170915) (lf 7822338313941447966760) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 8855446067257749012544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 1130525562327777302) (lf 3227907) (lf 3227907))) (node (node (lf 837755303000948874) (lf 123154631229530) (lf 7969849217236121141290) (lf 837755303000948874)) (node (lf 12953567408) (lf 9150503889449974857772) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926440472734) (lf 1008918473160212556) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 1130511270421233712) (lf 3391803) (lf 3391803))) (node (node (lf 95119098552483) (lf 7527082315773431414812) (lf 95119098552483) (lf 95119098552483)) (node (lf 12101460473106039095364) (lf 963869282344288308) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15504023721) (lf 123153758814298) (lf 15504023721) (lf 15504023721)) (node (lf 3457393) (lf 5460866824533992112136) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 6494001586253917896712) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8412580074508629049372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576127045770) (lf 8486529193584326639668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407546245323) (lf 8855473106447699329120) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 1053936880133685292) (lf 8191120057635816423436) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 6862999535715749363752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 954868679756546112) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 1103489670241091596) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 105562445430848) (lf 6494001601647080685604) (lf 12147925139)) (node (lf 532533) (lf 9150593959243499175976) (lf 532533) (lf 532533)) (node (lf 66526426865737) (lf 1008922871206674504) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 1103489671851704356) (lf 3260687) (lf 3260687))) (node (node (lf 1564831) (lf 1080987063388209163) (lf 7969930293024530235454) (lf 1564831)) (node (lf 46734412161093) (lf 1026915281496997932) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1026937269984641108) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 1103500668712976446) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 963856087935844363) (lf 8781442887394336833544) (lf 1409359877)) (node (lf 2751782921) (lf 8265060165114212745244) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323589) (lf 8412580091001303466042) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 9150666049822886068324) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 1035926877187244043) (lf 7969669061156398088212) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 837761895707918376) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 918839885556187200) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 1130507970007253012) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 112159246467148) (lf 7010555472807673069606) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 810742495758942252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 126450683035720) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 1130507971215212582) (lf 3309861) (lf 3309861))) (node (node (lf 12953297041) (lf 1117019160485757030) (lf 8191327260602071187536) (lf 12953297041)) (node (lf 1026937276495052932) (lf 8412580087702768582708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 8855473099850629562452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277151) (lf 1130514570432561222) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1116978478823964700) (lf 8781650052977196253192) (lf 188423)) (node (lf 1400875) (lf 963856090620674076) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 918836587021303866) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 1103475376321282056) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957257) (lf 1053944576715079738) (lf 6494001593950499291158) (lf 5435957257)) (node (lf 132503030800529) (lf 864783495888109608) (lf 132503030800529) (lf 132503030800529)) (node (lf 48934106488855) (lf 9150548936441364922432) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 1103478675795738646) (lf 2056427) (lf 2056427))) (node (node (lf 50029725442067) (lf 117656804606038) (lf 7969876236634862157862) (lf 50029725442067)) (node (lf 8523341871) (lf 8633941012189639344172) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001951) (lf 1117024657037197384) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211569) (lf 1130511270018580522) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 756690505345335324) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442438) (lf 918833286070501428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 8855464093750886432854) (lf 16577781927) (lf 16577781927)) (node (lf 3391851) (lf 1103500669920936016) (lf 3391851) (lf 3391851)))) (node (node (node (lf 756683911430455428) (lf 1035920280117379083) (lf 7010438364923710062604) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1035913684658733084) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 8412724206189379584058) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 1103503963624030216) (lf 16175194289) (lf 16175194289))) (node (node (lf 3422773267) (lf 105562445135936) (lf 7305793441184017317910) (lf 3422773267)) (node (lf 1482805) (lf 954855486019764264) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 8634103152771341254720) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1130496975293464602) (lf 3350935) (lf 3350935))) (node (node (lf 1946378253) (lf 128651921014874) (lf 7453340386469849055280) (lf 1946378253)) (node (lf 5570601027) (lf 8486457131592242069548) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 1117004865827717196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 1130514568956166192) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 8486313007608072929308) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 8855401024664405458996) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081637) (lf 1053968763756265562) (lf 16712081637) (lf 16712081637)) (node (lf 3424627) (lf 6124994647185017716744) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 7674521149379438624776) (lf 286725)) (node (lf 99517145063557) (lf 7084387479601361141788) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 1035926877187555380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131956832239784) (lf 1117021358502264922) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 614411) (lf 1116985075625295912) (lf 7010456379322219577356) (lf 614411)) (node (lf 1351106279510458380) (lf 1080949680932519964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843385361) (lf 1026922978078392378) (lf 62127843385361) (lf 62127843385361)) (node (lf 16174948529) (lf 1130484879725854732) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 8191246163922941165590) (lf 14161191059)) (node (lf 134152566751380) (lf 8412679160297501147176) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 9150620994035402981440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 1130511268944838682) (lf 3227913) (lf 3227913))) (node (node (lf 86321998758028) (lf 136347495645195) (lf 8191246178216592326704) (lf 86321998758028)) (node (lf 14161584323) (lf 8855401020266358947884) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 8855446073854818779212) (lf 15101272273) (lf 15101272273)) (node (lf 3195205) (lf 1103503966308384816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 756690501989793803) (lf 7674593206973476683784) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 864776898818342940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996997) (lf 9150620987438333214772) (lf 5167996997) (lf 5167996997)) (node (lf 9224444023324234498250) (lf 1053965466563592288) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7526974222789667537028) (lf 864790093561856052) (lf 7453340366678639755276) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 7896017203845363302440) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 1035933474257174592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056371) (lf 1103496267310956556) (lf 2056371) (lf 2056371))) (node (node (lf 12147990677) (lf 123154362794056) (lf 7969741127546529169444) (lf 12147990677)) (node (lf 991273) (lf 1026913082473742376) (lf 991273) (lf 991273)) (node (lf 136904298930391) (lf 1117009263874179144) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211543) (lf 1103496268921569316) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 123153758814219) (lf 7674737355146901635140) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 7084387492795500675124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 8412724220483030745172) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178833) (lf 1103490773510832196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 1008892087766876188) (lf 8781505937789120135176) (lf 4630814725)) (node (lf 97318121824421) (lf 918820094346887196) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062962225558880396) (lf 963872580610621498) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1103458883646619656) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 98965107228724) (lf 8781505944386189901844) (lf 1302667)) (node (lf 62126769446929) (lf 864783492264230952) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 8486457142587358347328) (lf 5704818709) (lf 5704818709)) (node (lf 1040503) (lf 1103496267847827476) (lf 1040503) (lf 1040503))) (node (node (lf 14563860629) (lf 1117004867103031372) (lf 7969786164642314584102) (lf 14563860629)) (node (lf 1126004372998078634) (lf 810742499382820908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794709) (lf 1035951066443415624) (lf 794709) (lf 794709)) (node (lf 3326247) (lf 1103496269055787046) (lf 3326247) (lf 3326247))) (node (node (lf 1843393) (lf 1117021359777448042) (lf 1843393) (lf 1843393)) (node (lf 56630687883331) (lf 864790092957876276) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012121219142) (lf 9150666041026793046100) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 1103503967784779846) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 864783496492089384) (lf 6272559594774731063308) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8412724189696705167388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 8855392020763685584954) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317913796814) (lf 1130507969201946632) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940557) (lf 102263910547514) (lf 8781397859094644441110) (lf 14026940557)) (node (lf 1080969475564863632) (lf 1008898681950765096) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748167) (lf 1053947873035239488) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826438225983) (lf 1130511268676403222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 1080981567373705302) (lf 8781541983078813581350) (lf 85232590957989897477251082)) (node (lf 105565935583390) (lf 1035922479140896812) (lf 105565935583390) (lf 105565935583390)) (node (lf 105785658228184424664121374) (lf 8412670172889455689804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 1130517867088445482) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 7084324429206577840156) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 954862083089530932) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 1080981566769725526) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244399) (lf 1130534362313244752) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 6125057697579801018376) (lf 548875)) (node (lf 125906229502117) (lf 837755301054070812) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 98964502954036) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 136347898544218) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 810742494416699403) (lf 7969732107153134878732) (lf 1663115)) (node (lf 130304007577771) (lf 774711499716657192) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 1035930177333149754) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 1130493675819008012) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 1080969472745799744) (lf 8781650060673777647638) (lf 12013756563)) (node (lf 516135) (lf 1053934678895706152) (lf 516135) (lf 516135)) (node (lf 48934106603593) (lf 9150666030031676768320) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 1130525562596212762) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 9329164378) (lf 7969876249829001691198) (lf 6375596059)) (node (lf 15235342531) (lf 1116987273641672748) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1035940072937799756) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 1130511271360757822) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 864776894657298443) (lf 6494019600652427411464) (lf 1597579)) (node (lf 126455045701766) (lf 1026906483658915868) (lf 126455045701766) (lf 126455045701766)) (node (lf 12248998395249496195084) (lf 9150666023434607001652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444022773874507946) (lf 8634112179761805312100) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253969) (lf 98965106786356) (lf 7453376395475658784780) (lf 253969)) (node (lf 4228243499) (lf 8486313014205142695976) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 105561572573248) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1130525561656688652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670933) (lf 128651921014856) (lf 7231979450987862016036) (lf 14295670933)) (node (lf 8120705065) (lf 1035920281728499752) (lf 8120705065) (lf 8120705065)) (node (lf 15101272277) (lf 1026938369496236104) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 1130525563267301412) (lf 3195163) (lf 3195163))) (node (node (lf 12953313437) (lf 1080989262411497483) (lf 8191327254005001420868) (lf 12953313437)) (node (lf 125908377247941) (lf 9150422829054728552500) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 9150593983432754987092) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408215) (lf 1130517868833275972) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 8191237149027105013768) (lf 10000375941)) (node (lf 11879653543) (lf 8486457122796149047324) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 1053944574500208698) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 1130485978969063432) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 864793392365174842) (lf 7674755343157132083220) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 864783493472190504) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098995421161226388) (lf 954868682575216704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 1130534358286712852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220745) (lf 1008922873824018516) (lf 7305766428382346068006) (lf 1220745)) (node (lf 1564735) (lf 8486340038001930223660) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 123153758814280) (lf 696349) (lf 696349)) (node (lf 3309867) (lf 1130525563401519142) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 131950456062064) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 98962086887476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911075) (lf 1035945568885227606) (lf 16040911075) (lf 16040911075)) (node (lf 3539301) (lf 1103496271471706186) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740061023700435124228) (lf 92368305455144) (lf 7305577262904345001996) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 9150593952646429409308) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 963872583295090746) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 1130512367248523272) (lf 1974385) (lf 1974385))) (node (node (lf 1450129) (lf 954868683179196480) (lf 8191147084731138834454) (lf 1450129)) (node (lf 3959857203) (lf 1080956277062434856) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 8412724209487914467392) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 1103496267982045206) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 117657073336406) (lf 8781623047872106397734) (lf 6862900449933387776138)) (node (lf 4362592305) (lf 7896125292435443646508) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926440472734) (lf 954875279644983372) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 1130534359763107882) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275589) (lf 774704906270769180) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1053965465221333082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 1130534362850115672) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7969732104954111623176) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 7896071240443822080028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8634004080183119200394) (lf 8855446060660679245876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545428901930) (lf 9150612004428334268512) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 7305676342096147333132) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 8633850937998068514856) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353741) (lf 1080966173606936634) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1130500272888872972) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1116998270033264704) (lf 8781415875692177211418) (lf 46732801187861)) (node (lf 4228177943) (lf 8412724196293774934056) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882121) (lf 1117004865827602504) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 1103478676735262756) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 1035951066443415563) (lf 8191246185913173721150) (lf 10551960982613777399830)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 9150548947436481200212) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 1130514569895690302) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7453277314084833198088) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 85770363273244) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 7896071256936496496698) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 8855491123045232099428) (lf 15906726061) (lf 15906726061))) (node (node (lf 385031) (lf 963869285364187188) (lf 8781559983183671934988) (lf 385031)) (node (lf 7449600047) (lf 810740300359565352) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 8412634137495366893632) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 1130494775867523092) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 136348770959432) (lf 7969930278730879074340) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 1080956278002286632) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087579) (lf 1117010363385823304) (lf 6376087579) (lf 6376087579)) (node (lf 3522847) (lf 1103478676869480486) (lf 3522847) (lf 3522847))) (node (node (lf 1286289) (lf 1053968763756265483) (lf 8191327255104513048646) (lf 1286289)) (node (lf 1026937276964839618) (lf 7896071253637961613364) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676901) (lf 9150611997831264501844) (lf 15906676901) (lf 15906676901)) (node (lf 3473755) (lf 1130525565414785092) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1116978477548142599) (lf 7969930263337716285448) (lf 13221666949)) (node (lf 11342749833) (lf 8265105201110486532124) (lf 11342749833) (lf 11342749833)) (node (lf 6375989323) (lf 918836584605384762) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 1130493675550572552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 102260621656075) (lf 6125057705276382412822) (lf 3288473613)) (node (lf 132504104607917) (lf 8633941009990616088616) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106587159) (lf 8486466149786613104704) (lf 48934106587159) (lf 48934106587159)) (node (lf 206716307161176) (lf 1103473178237517846) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 8781505954281794551846) (lf 1269787)) (node (lf 8523341883) (lf 7822284272944942678060) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034775) (lf 126452293746760) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 1103486373719425066) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 7084306414808068325404) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 1080962874132201524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 8412724221582542372950) (lf 16040911047) (lf 16040911047)) (node (lf 3457383) (lf 1103503968053215306) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205152083120300038) (lf 1008898684568207400) (lf 8191020978444014092300) (lf 9740205152083120300038)) (node (lf 8633913990596238000266) (lf 1026906485403975708) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1080966172667232314) (lf 1712209) (lf 1712209)) (node (lf 202317723467824) (lf 1130517864806744072) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1543675923) (lf 963875882702389312) (lf 7969849206241004863510) (lf 1543675923)) (node (lf 12148170899) (lf 918826689000734760) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 9150593972437638709312) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 1130534358420930582) (lf 3252619) (lf 3252619))) (node (node (lf 837756402512576650) (lf 126452897726554) (lf 8781505956480817807402) (lf 837756402512576650)) (node (lf 1597507) (lf 954857685043019820) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1035940071327088716) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440955) (lf 1103490772168654896) (lf 3440955) (lf 3440955))) (node (node (lf 99517145063587) (lf 7822230220953321111580) (lf 99517145063587) (lf 99517145063587)) (node (lf 12101460473106039078920) (lf 8265105214304626065460) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16712081639) (lf 1035953265466703962) (lf 16712081639) (lf 16712081639)) (node (lf 3482023) (lf 6124949611188743929864) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 7010510420318724866056) (lf 1335429)) (node (lf 8412526040113757855876) (lf 8486367050803601473564) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 8855464075059188760628) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 9150621011627589025888) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 8781415867995595816972) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 7084360464600666636328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670284) (lf 963875879145504832) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023635) (lf 1130511268005314572) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 116557292929096) (lf 7010510435711887654948) (lf 14295408787)) (node (lf 434217) (lf 1008898683964227624) (lf 434217) (lf 434217)) (node (lf 66526963769417) (lf 1026937269984591944) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 1130511269615927332) (lf 3293455) (lf 3293455))) (node (node (lf 1826975) (lf 1117015861950873696) (lf 8781587032269226901566) (lf 1826975)) (node (lf 55530505183301) (lf 8855473077860397006892) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1053958868151517268) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 1130522266477199422) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 85767946993675) (lf 7231979435594699227144) (lf 2483101701)) (node (lf 3288670245) (lf 8412634117704157593628) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 8486367067296275890234) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1080989263351119972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 1080962874132037643) (lf 7305658332095684329492) (lf 1187979)) (node (lf 62125695672361) (lf 8264979106917989695528) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 7896161332227578953792) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1103489670777962516) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 112156226453515) (lf 7231916401692590342182) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 7896017206044386557996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794715) (lf 128649974726728) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 1103489671985922086) (lf 3162407) (lf 3162407))) (node (node (lf 15100780689) (lf 1117019159478976523) (lf 8781623070961850581072) (lf 15100780689)) (node (lf 8412670172895966150788) (lf 8486367063997741006900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1035944470984310868) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1103496271203270726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 85770362912779) (lf 5534689831825006821388) (lf 319495)) (node (lf 58827831877675) (lf 1008892084881145884) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 954865381624414266) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 1130496974085505032) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436219409) (lf 1080966172666970123) (lf 7010510428015306260502) (lf 5436219409)) (node (lf 132504104607889) (lf 918826688061177896) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 963875881829974080) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056379) (lf 1130500273559961622) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 117653784674315) (lf 8191237165519779430438) (lf 50031738724379)) (node (lf 8523341855) (lf 9150449846254446313516) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451415) (lf 131949851967560) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 1103490771766001706) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 8264898035527627112476) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 8265060178308352278580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1026938371241181270) (lf 15503777959) (lf 15503777959)) (node (lf 3441003) (lf 1130522267685158992) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 1035920282600914984) (lf 7305586270103599759372) (lf 1138699)) (node (lf 26941055131661) (lf 8855491083462813499420) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 8486511182484352008250) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 1130525561388253192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570256915) (lf 1008911878707740736) (lf 7674728322658879438870) (lf 5570256915)) (node (lf 3557072917) (lf 8265096200508301541416) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 8855464081656258527296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 1130500273828397082) (lf 3482023) (lf 3482023))) (node (node (lf 10537361557) (lf 128649974726667) (lf 7305793455477668479024) (lf 10537361557)) (node (lf 5033746499) (lf 8855392013067104190508) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 112158642487372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 1103496269726875696) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 8633886960198017777692) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 9150548929844295155764) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175112361) (lf 1080990361923141722) (lf 16175112361) (lf 16175112361)) (node (lf 3473779) (lf 6493929528659879837704) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 7969669054559328321544) (lf 548869)) (node (lf 125906229469349) (lf 8264979100320919928860) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291233317385855918090) (lf 1053941275965472820) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136354878750888) (lf 128651317035098) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1155211) (lf 1116985074618007563) (lf 7453178237092054122508) (lf 1155211)) (node (lf 1351104630041640972) (lf 1116978477951549468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192721) (lf 8634112156672061128762) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919390896) (lf 1130485979237498892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 7969930271034297679894) (lf 10403111059)) (node (lf 1098977826827436180) (lf 8486466136592473571368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 1035933475868033088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 1130512368456482842) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 136348770959450) (lf 7969930285327948841008) (lf 1302559)) (node (lf 15235326147) (lf 963864886713696300) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 9150593979034708475980) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293509) (lf 1130525564072607792) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 810733703893778460) (lf 7969741112153366380552) (lf 1597575)) (node (lf 92370185240710) (lf 954848888547246108) (lf 92370185240710) (lf 92370185240710)) (node (lf 42336231399437) (lf 1035926878798266420) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 9150666047623862812768) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046280383705464964) (lf 864790088797028363) (lf 7969849200743446724620) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 810740297943646248) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898653840) (lf 1053947873035092032) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 1130517865075179532) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 125353386082376) (lf 8191102056431446442020) (lf 14295474325)) (node (lf 4362510377) (lf 8634112146776456478760) (lf 4362510377) (lf 4362510377)) (node (lf 15101272279) (lf 116556688949320) (lf 15101272279) (lf 15101272279)) (node (lf 3227927) (lf 1130517866685792292) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1035953267681312868) (lf 7969885260326791331908) (lf 14966579351)) (node (lf 117111747289283) (lf 837768491569725492) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 8486511196778003169364) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211601) (lf 1130512371275055172) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 1026906486007955484) (lf 7305793433487435923464) (lf 9463472261)) (node (lf 92919941079177) (lf 954848888949997596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027648652) (lf 102260621770810) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856929895) (lf 1130480481410842632) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 98964502642699) (lf 7305793440084505690132) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 7527136365566029725736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 8634031095177303195712) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 1130517865612050452) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237129) (lf 112158642372619) (lf 8191147093527231856678) (lf 1237129)) (node (lf 1126004372998078618) (lf 7084387488397454164012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794701) (lf 1053965465221333064) (lf 794701) (lf 794701)) (node (lf 3162411) (lf 1130517866820010022) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880251736208) (lf 128651921178730) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98530627489893313900199942) (lf 918833285130944564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 1080980467258097748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 1130525565549002822) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 864783491727163403) (lf 6493920523659648335884) (lf 1630343)) (node (lf 102815948431523) (lf 8486511165991677591580) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 954865384040333370) (lf 13893198023) (lf 13893198023)) (node (lf 131957436268750) (lf 1103489669972656136) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1187977) (lf 105562176553024) (lf 7010555464011580047382) (lf 1187977)) (node (lf 1080969475564830864) (lf 1026913080728682536) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 122610110881991) (lf 1080969471202115648) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563640414) (lf 1103490770423824406) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 1117010364392734806) (lf 7969930279830390702118) (lf 85232590957989897410068490)) (node (lf 12886466718) (lf 1116987273641525292) (lf 12886466718) (lf 12886466718)) (node (lf 105785658223678075989245982) (lf 8486457149184428113996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 1103500667370799146) (lf 3473717) (lf 3473717))) (node (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 8265096207105371308084) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 1117010363788755030) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 1103503968992739416) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 6493992579054663139336) (lf 286739)) (node (lf 125905692565637) (lf 864776895194464284) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 8412724202890844700724) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 8486529217773582450784) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 837764092583575563) (lf 7453232280287582666764) (lf 1155085)) (node (lf 95119232770189) (lf 774711500924616744) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 8855491099955487916090) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023669) (lf 1103473177566429196) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1080969473014235200) (lf 7010528444612839030810) (lf 14161240211)) (node (lf 516119) (lf 1080956277062582312) (lf 516119) (lf 516119)) (node (lf 66526426882133) (lf 1116998269160849472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1130534358689366042) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 8781532989073698357310) (lf 4228112407)) (node (lf 14161633475) (lf 8412724198492798189612) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 963886874530332756) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1103490773108179006) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 864776899690758172) (lf 7010555456314998652936) (lf 1335443)) (node (lf 1384489) (lf 1035913683047874588) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 1116991672091082804) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 8855473108646722584676) (lf 16175177963) (lf 16175177963))) (node (node (lf 385041) (lf 98960878764043) (lf 8191246158425383026700) (lf 385041)) (node (lf 7449468971) (lf 8633886966795087544360) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 7822338327135587500096) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 1130534357749841932) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 128652189450312) (lf 7674737337554715590692) (lf 99516339626117)) (node (lf 1405189058732654632) (lf 8855491090059883266088) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 16711885013) (lf 1035945568885194824) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 1103512761596231716) (lf 3244315) (lf 3244315))) (node (node (lf 15100797085) (lf 1117018061242564708) (lf 8781623064364780814404) (lf 15100797085)) (node (lf 117111747289221) (lf 864790089333997620) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 1008922873220038740) (lf 15369789637) (lf 15369789637)) (node (lf 3424599) (lf 1103500669115629636) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1053928081825431563) (lf 7674737322161552801800) (lf 11074117765)) (node (lf 11342766217) (lf 8855392004271011168284) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 1080966172667084858) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 1103466580228128776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321723526) (lf 918836583665713163) (lf 7969930269934786052116) (lf 927828394321723526)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098997070629994644) (lf 963875879414054976) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130775) (lf 1130488178931875862) (lf 16712130775) (lf 16712130775))) (node (node (lf 1777813) (lf 1035944471588290644) (lf 7674701309857208188966) (lf 1777813)) (node (lf 4362592315) (lf 8633913990591875072044) (lf 4362592315) (lf 4362592315)) (node (lf 630813) (lf 1117018059967332424) (lf 630813) (lf 630813)) (node (lf 3375405) (lf 1103512761730449446) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 131949851967499) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1008905279020531764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007367) (lf 1053959967663145046) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 1130517869235929162) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 954855489039663144) (lf 7453151215494289850380) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 1008892086894460956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 1008908577555562554) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 1103492968507588616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1712273) (lf 963875879145439239) (lf 7231979443291280621590) (lf 1712273)) (node (lf 483379) (lf 1116985074618269736) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 8486511185782886891584) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 1130517865746268182) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 123154362794074) (lf 7969786166841337839658) (lf 711654513434574986)) (node (lf 175926223028272) (lf 8412634126500250615852) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269340830) (lf 963882476483821644) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277113) (lf 1130507971886301232) (lf 3277113) (lf 3277113))) (node (node (lf 88253503491431971867082756) (lf 7084360458003596869660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 9150539922645040398388) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128805) (lf 1080987063388209242) (lf 16175128805) (lf 16175128805)) (node (lf 3408241) (lf 1103512765488545886) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 8191093033839028895752) (lf 1106053)) (node (lf 8412490009117514285188) (lf 864776896402423836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053955576194228362) (lf 9150593965840568942644) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1630361895557480490) (lf 1026943868799320160) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 1035922481355735084) (lf 7453250294686092181516) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 1116994970625966138) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 1103486371706159116) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 105562176995392) (lf 7453340374375221149722) (lf 10182981059645083369476)) (node (lf 7986470951) (lf 8634085125178692206632) (lf 7986470951) (lf 7986470951)) (node (lf 53332287332425) (lf 963886874261880904) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 1130500274499485732) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 1053965465221333003) (lf 8781541996272953114686) (lf 1302683)) (node (lf 46734143692867) (lf 1008900882987483180) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 963886876946251860) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 1103496270666399806) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 7674638242969750470664) (lf 1089541)) (node (lf 3288670247) (lf 7822338307344378200092) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 864793389076840506) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 9150639028225121796196) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 1008905281637974068) (lf 8781650055176219508748) (lf 647199)) (node (lf 1450033) (lf 7084387486198430908456) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8633995066380284166208) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1130496974890811412) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 9060728904) (lf 8191327236412815376420) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 1116985075021316136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107521051) (lf 117656200593480) (lf 6107521051) (lf 6107521051)) (node (lf 3178789) (lf 1130500274633703462) (lf 3178789) (lf 3178789))) (node (node (lf 1581213) (lf 1080990363466727526) (lf 8781623065464292442182) (lf 1581213)) (node (lf 954875284410613892) (lf 864790090541957172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 1026937271729553492) (lf 15369543845) (lf 15369543845)) (node (lf 3178845) (lf 1103512763743715396) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 8191291192222633558024) (lf 13221798021)) (node (lf 11879653513) (lf 8855401011470265925660) (lf 11879653513) (lf 11879653513)) (node (lf 7449731147) (lf 8486421110491804434490) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567638062) (lf 1103473177297993736) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5435957261) (lf 102263910252602) (lf 7010501420816051503126) (lf 5435957261)) (node (lf 132503030833297) (lf 8855301938875533361192) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 8634040102376557953088) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 1130494776001740822) (lf 16712130777) (lf 16712130777))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 69823216705583) (lf 864785692495446060) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1080992560946430024) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 1130507971483648042) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 756690504137375772) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1116991671688036404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 9150593984532266614870) (lf 16040911015) (lf 16040911015)) (node (lf 3539303) (lf 1130525565817438282) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11342520453) (lf 1026913083077722152) (lf 8781316788803793485836) (lf 11342520453)) (node (lf 1053944578863022218) (lf 8634112140179386712092) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434569) (lf 1116994970223067194) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194349) (lf 1103500665089097736) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 105562176700480) (lf 8191210135125922136086) (lf 1812111379)) (node (lf 12550824099) (lf 8412634124301227360296) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1008911878103760960) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 1130493676758532122) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 126450683035659) (lf 7969930282029413957674) (lf 1286173)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1053954470105006156) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 1130512369932877872) (lf 3473723) (lf 3473723))) (node (node (lf 125905424130211) (lf 810733700873879580) (lf 125905424130211) (lf 125905424130211)) (node (lf 1663051) (lf 8412679166894570913844) (lf 1663051) (lf 1663051)) (node (lf 16175128745) (lf 1117018059967332442) (lf 16175128745) (lf 16175128745)) (node (lf 3359091) (lf 7231790284410349322248) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 9060286475) (lf 7231871349203642138632) (lf 1597573)) (node (lf 1368103) (lf 8633941003393546321948) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 9150611980239078457396) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 1035951068054077536) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 94567060717612) (lf 7969786150348663422988) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 810740296735686696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322190992) (lf 105559156654144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 1103490769752735756) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 117653516124167) (lf 7231871364596804927524) (lf 99516339626131)) (node (lf 991285) (lf 8486529186987256873000) (lf 991285) (lf 991285)) (node (lf 123709622509781) (lf 1035944469373550664) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 1103490771363348516) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1117015860944044043) (lf 8191327250706466537534) (lf 10671579287)) (node (lf 55531042054213) (lf 1035922480751755308) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 1080980466318393428) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 1130525565012131902) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 85771235835932) (lf 7305766411889671651336) (lf 4630585349)) (node (lf 26940786647049) (lf 8486421093999130017820) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 8633941019886220738618) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1117018060370149476) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 1116991672695062580) (lf 7969741118750436147220) (lf 1187975)) (node (lf 62126769446957) (lf 8633913988392851816488) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933445) (lf 954868680159297600) (lf 5704933445) (lf 5704933445)) (node (lf 991351) (lf 1103490770289606676) (lf 991351) (lf 991351))) (node (node (lf 963857191810515078) (lf 112159514902604) (lf 7305703377987562766374) (lf 963857191810515078)) (node (lf 105015911276715) (lf 8264952087519248678956) (lf 105015911276715) (lf 105015911276715)) (node (lf 745557) (lf 136347495645256) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 1103490771497566246) (lf 3211559) (lf 3211559))) (node (node (lf 15101075613) (lf 126452897923174) (lf 8781650092559614853200) (lf 15101075613)) (node (lf 1026937276964839556) (lf 8633941016587685855284) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 8855491114249139077204) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 1130517868967493702) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 85771236130844) (lf 5682263784414951669772) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1026906483659063324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8265096210403906191418) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 1103478674856214536) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 1116994971229945914) (lf 7305658333195195957270) (lf 9731940489)) (node (lf 864788446778294416) (lf 954855485617012776) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232641372183) (lf 1008911876090445888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 1103486372377247766) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 7674737338654227218470) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 864785694911365164) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451359) (lf 136347898544200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 1130512369530224682) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 8855193845887406506012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8486421107193269551156) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 8855473100950141190230) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457387) (lf 1103503968455868496) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 1053934680841994280) (lf 7453160222693544607756) (lf 106507)) (node (lf 24741897609229) (lf 9150638988642703196188) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 8855446063959214129210) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177937) (lf 1103512759717183496) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 8191237156723686408214) (lf 10134659219)) (node (lf 1387137825643986964) (lf 8412670153098246389800) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 9150611986836148224064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 1103486372645683226) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 128652189450330) (lf 7674728336952530599984) (lf 10537361549)) (node (lf 5570617411) (lf 9150539918246993887276) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179345) (lf 8412724216084984234060) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473729) (lf 1130517867491098672) (lf 3473729) (lf 3473729))) (node (node (lf 99517413531813) (lf 8855247889082935050268) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979639883) (lf 963869284760207412) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711983273) (lf 1117019159478976602) (lf 16711983273) (lf 16711983273)) (node (lf 3252619) (lf 7010438362724686807048) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548871) (lf 3473785) (lf 8191029983444245594120) (lf 548871)) (node (lf 125905424130181) (lf 8855274910680699322396) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291233317385788735498) (lf 1080962874132348980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549855912) (lf 1117024657037197402) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1269899) (lf 1116985075893731368) (lf 8191048000041778364428) (lf 1269899)) (node (lf 97318390292645) (lf 6641602578033813061672) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 8855473085556978401338) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 1130488178260787212) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1053947873035026439) (lf 8191291199919214952470) (lf 12013723795)) (node (lf 134152566636692) (lf 9150548923247225389096) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777753) (lf 9150639008433912496192) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1130514567479771162) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 9060728922) (lf 7305793463174249873470) (lf 2080595991)) (node (lf 13624729795) (lf 1008900880974168108) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1008918475173527628) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1103512762401538096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 810733698323546123) (lf 8191102041038283653128) (lf 1204363)) (node (lf 1035920284480454790) (lf 85767947354140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996941) (lf 9150639001836842729524) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 1080987064327864416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 864790093830291508) (lf 8191210129628363997196) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 8264952085320225423400) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1080969471201968192) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1103500665357533196) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 126452897726536) (lf 7969759141945038684196) (lf 12147925125)) (node (lf 8120705077) (lf 8855473075661373751336) (lf 8120705077) (lf 8120705077)) (node (lf 16711885015) (lf 117653784674376) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 1103500666968145956) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1035953265466703883) (lf 8781541999571487998020) (lf 14966841503)) (node (lf 125907840311491) (lf 8264979113515059462196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 8634085149367948017748) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 1103492972534120516) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 7674728314962298044424) (lf 11074084997)) (node (lf 11342766245) (lf 8265096193911231774748) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1008908577555415098) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 1103463281693196296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 864793392096739386) (lf 7969876226739257507860) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 7822284270745919422504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070630109380) (lf 8855392024062220468288) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974951) (lf 1103500665894404116) (lf 974951) (lf 974951))) (node (node (lf 1777815) (lf 963886877550231636) (lf 8781442903887011250214) (lf 1777815)) (node (lf 1126002723126591642) (lf 837764093523214380) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794653) (lf 1080987063388209224) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 1103500667102363686) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 128651317035019) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 954862082686779444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 1117009264277127252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1103512763877933126) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122313) (lf 92363808899079) (lf 7010429357724455305228) (lf 1122313)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 963872580879171642) (lf 14966972619) (lf 14966972619)) (node (lf 131957436235982) (lf 1130511267736879112) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456905) (lf 105562444988480) (lf 7305703369191469744150) (lf 11879456905)) (node (lf 1466419) (lf 1035920280117641256) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1116998268757950528) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640382) (lf 1130512368188047382) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87421711769747) (lf 117656804900950) (lf 8191291208715307974694) (lf 87421711769747)) (node (lf 12819316894) (lf 94566456295468) (lf 12819316894) (lf 12819316894)) (node (lf 123710025162959) (lf 8855392030659290234956) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 1130522265135022122) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 8855211860285916020764) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 8412670159695316156468) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 1026943867054456922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 1130525566756962392) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 7305649318299359805448) (lf 548883)) (node (lf 125906229436549) (lf 7527136358968959959068) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053955576194228418) (lf 8486511179185817124916) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545429098570) (lf 8634103170363527299168) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 864785695515344940) (lf 8191102043237306908684) (lf 42334217805837)) (node (lf 130303739125901) (lf 8264916056523206393896) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 9150639005135377612858) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056437) (lf 1130494775330652172) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 7674611231267590848538) (lf 1220629)) (node (lf 319511) (lf 1116985074618417192) (lf 319511) (lf 319511)) (node (lf 53332287348809) (lf 963882476215304264) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 1103473179177041956) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1026943867054456843) (lf 7674737351848366751806) (lf 6375596055)) (node (lf 15235375299) (lf 8486511174787770613804) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 8265105231896812109908) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 1130512370872401982) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 85770967253020) (lf 7231916385199915925512) (lf 1597587)) (node (lf 26940786663461) (lf 1080949679992668188) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 864793387868880954) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726117) (lf 9150621013826612281444) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 98965375221812) (lf 8781541968785162420236) (lf 647185)) (node (lf 4228243495) (lf 8855247895680004816936) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 918839883140268096) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1130485979774369812) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 131950455947336) (lf 7969885242734605287460) (lf 117108525670533)) (node (lf 1531963) (lf 1053934680238014504) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1053959967663112264) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 1130534359360454692) (lf 3277083) (lf 3277083))) (node (node (lf 1581215) (lf 125353386295396) (lf 7969930297422576746566) (lf 1581215)) (node (lf 125907840311429) (lf 7527136372163099492404) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 8634103163766457532500) (lf 15369789605) (lf 15369789605)) (node (lf 3473751) (lf 1130522266879852612) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221601413) (lf 1053928084040663068) (lf 7969885227341442498568) (lf 13221601413)) (node (lf 97318121808009) (lf 9150539909450900865052) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449747535) (lf 1116994970222919738) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 963872580610506763) (lf 8191327227616722354196) (lf 1187857)) (node (lf 97318390276241) (lf 8412580081105698816040) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1103472078725873686) (lf 16577781975) (lf 16577781975))) (node (node (lf 1777801) (lf 1035944469373550603) (lf 7969849215037097885734) (lf 1777801)) (node (lf 69823350956091) (lf 837764097147093036) (lf 69823350956091) (lf 69823350956091)) (node (lf 12839366270349736509468) (lf 1053968763756265544) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3391789) (lf 1130534359494672422) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 136348502573176) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1026919677798449204) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 1117010363385856086) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 1103500669518282826) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605864921497911300) (lf 963862688294420520) (lf 7674512144379207122956) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 8855464061865049227292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040845519) (lf 1035930175722438714) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713616) (lf 1130514566271811592) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14027202705) (lf 963875882433953856) (lf 7305766419586253045782) (lf 14027202705)) (node (lf 12550840499) (lf 92367433039912) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 8634085138372831739968) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 1103500666028621846) (lf 3195139) (lf 3195139))) (node (node (lf 837756402579759242) (lf 123151745499147) (lf 7231979454286396899370) (lf 837756402579759242)) (node (lf 12953575601) (lf 8633995055385167888428) (lf 12953575601) (lf 12953575601)) (node (lf 123160269275294) (lf 8265105227498765598796) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 1103489672657010736) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 810733699665920028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 954862085505450036) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999717) (lf 1117015860944044122) (lf 16711999717) (lf 16711999717)) (node (lf 3441009) (lf 1130534363252768862) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 6272640657369000624136) (lf 1138821)) (node (lf 8412526037914533249156) (lf 8265006121918684200988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1053954476615417994) (lf 1008905281033994292) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13355938164155175485482) (lf 8634112177562782056544) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017453136398098442) (lf 1035922479140667403) (lf 7969759128750899150860) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 774711503340535848) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 918839882200711232) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 1130507969470382092) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 105561572507659) (lf 7969849208440028119066) (lf 10537312403)) (node (lf 11437512784544167936022) (lf 8855446054063609479208) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 66526963769429) (lf 116554273030216) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 1130507971080994852) (lf 3244303) (lf 3244303))) (node (node (lf 1302679) (lf 1080987064931844192) (lf 7969903271426765963326) (lf 1302679)) (node (lf 55530236715075) (lf 9150611975841031946284) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772475619) (lf 1008922871206723668) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 1130517868430622782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 963856091224653852) (lf 7969786148149640167432) (lf 872488965)) (node (lf 26940786663433) (lf 918820091930968092) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8265006138411358617658) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 1053967665586847844) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 1035926879402246196) (lf 7305586274501646270484) (lf 647215)) (node (lf 62126769446959) (lf 837761894499958824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 9150503900445091135552) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 1130500273425743892) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 954875280517398604) (lf 6494019617145101828134) (lf 1237015)) (node (lf 1414164371814563866) (lf 7084360466799689891884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 123151745499208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 1103486373450989606) (lf 3195173) (lf 3195173))) (node (node (lf 1843357) (lf 1080990361923141643) (lf 8781650087062056714310) (lf 1843357)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 8634112170965712289876) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244383) (lf 1130534361507938372) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 1116978477548142603) (lf 8191327221019652587528) (lf 73735)) (node (lf 792726454291169416) (lf 9150548916650155622428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 8633995063081749282874) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 1130494775062216712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473609) (lf 1053944576446644282) (lf 7231862349700968775702) (lf 3288473609)) (node (lf 132504104607913) (lf 9150449844055423057960) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232775720983) (lf 8855401031261475225664) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437720) (lf 1130496975025029142) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 32437539397651) (lf 116557293273172) (lf 7674728331454972461094) (lf 32437539397651)) (node (lf 69823216705567) (lf 8265006130714777223212) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 128651317035080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 1103489672254357546) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 7822176177757792567324) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 98964502806580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 8486529212276024311894) (lf 16577781959) (lf 16577781959)) (node (lf 3359083) (lf 1130534361910591562) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11342585993) (lf 1035920282332479528) (lf 6272568601973985820684) (lf 11342585993)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 102263037837370) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 1130522262853320712) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812127763) (lf 105559156588555) (lf 8781505945485701529622) (lf 1812127763)) (node (lf 12550824083) (lf 9150503887250951602216) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 8486529200181396406336) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 1130494776270176282) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 126453166162010) (lf 7231979457584931782704) (lf 15944730714125)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 1080976068271882316) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 1103492971191943216) (lf 3522875) (lf 3522875))) (node (node (lf 99517413499043) (lf 8264952078723155656732) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 8486466143189543338036) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711999657) (lf 125352782102618) (lf 16711999657) (lf 16711999657)) (node (lf 3391859) (lf 7305577260705321746440) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138823) (lf 126452897726475) (lf 7305658325498614562824) (lf 1138823)) (node (lf 6912548903) (lf 8855301932278463594524) (lf 6912548903) (lf 6912548903)) (node (lf 5436448843) (lf 1026919679543509044) (lf 5436448843) (lf 5436448843)) (node (lf 131407411765419) (lf 8855491120846208843872) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 94566456066059) (lf 7231979437793722482700) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 7527082322370501181480) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080978823360118928) (lf 1008911876090298432) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056419) (lf 1130512367516958732) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 117656804573256) (lf 7305658340891777351716) (lf 117108525670547)) (node (lf 532521) (lf 8634103139577201721384) (lf 532521) (lf 532521)) (node (lf 136903762043093) (lf 1053958868151468104) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 1130512369127571492) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 1117015862219309152) (lf 8781623061066245931070) (lf 12819095707)) (node (lf 55531042086981) (lf 1053936879261270060) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 1117009263874228308) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 1103512763341062206) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 1008892087498440732) (lf 7674701293364533772296) (lf 1409392645)) (node (lf 2751766537) (lf 8855355975473992138780) (lf 2751766537) (lf 2751766537)) (node (lf 1062963875027697860) (lf 9150449853951027707962) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906480301) (lf 1080990362862747750) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 1116991671687872523) (lf 7010555462912068419604) (lf 1302673)) (node (lf 62125695672337) (lf 8855274917277769089064) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385237) (lf 8265096213702441074752) (lf 5973385237) (lf 5973385237)) (node (lf 8523800679) (lf 1130512368053829652) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237141) (lf 1008918473160097803) (lf 7453277330577507614758) (lf 1237141)) (node (lf 105015911276699) (lf 8633886968994110799916) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 8456454216) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 1130512369261789222) (lf 3227943) (lf 3227943))) (node (node (lf 1581201) (lf 126452293746699) (lf 8781650096957661364312) (lf 1581201)) (node (lf 1630279) (lf 8855301945472603127860) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 9150639019429028773972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 1103500669249847366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 774711497837576203) (lf 6051198665889813790732) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1053928081825939484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 8412670162993851039802) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913796814) (lf 1130500272620437512) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187981) (lf 102263642112058) (lf 7969741119849947774998) (lf 1187981)) (node (lf 1080969475564863656) (lf 963862685005971496) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 103367511432038939215151174) (lf 1026926274868363328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 1130507970141470742) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 1008923970718318603) (lf 7969885243834116915238) (lf 85231410240267290920763402)) (node (lf 105565935583390) (lf 954857684640268332) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364418639) (lf 954875277229064268) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 1130514568553513002) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 9150341751067296202780) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9150503893848021368884) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 1035945570495938646) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539307) (lf 1130525566220091472) (lf 3539307) (lf 3539307)))) (node (node (node (lf 221195) (lf 1053934681110429736) (lf 8781325796003048243212) (lf 221195)) (node (lf 26941055082509) (lf 1053928083168247836) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 9150593969139103825978) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177905) (lf 1130534357481406472) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 1008911878976176192) (lf 7674737329858134196246) (lf 10403094675)) (node (lf 99517816152213) (lf 8855392010868080934952) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1026926276613275712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 1130507970409906202) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 131950724382810) (lf 7969876242132420296752) (lf 86322065875085)) (node (lf 13356277955) (lf 954857687458938924) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 8486511192379956658252) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 1103500667773452336) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 9150395794262824747036) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979607107) (lf 1008905279020679220) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081577) (lf 126452293746778) (lf 16712081577) (lf 16712081577)) (node (lf 3375481) (lf 7231799291609604079624) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p39507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6436d8eff1df60dc49a9c36b18794d462498684a69709e41258efaa6931b042ab86e8a68f09ec9a44e419c824d1c9a5933724be4d3e1878edea69b3e4c22a8fa0a4c7021c931534ba66e3ce49a582471e2d4d2e9a5819524754d2e99b808704ee1b6436d802d04e63d5413c824b1ed94d260ca92931d2d4d1e72092571dfd4d160e38272a67f065407f81729c834cfc36c8353069a3424720934386960dc4121934186163bda720c6a30db23bd49058c2903d238dc2fe831d1c814cfe36c8353069a342404386db267b06540da816ea4bf067492f533b810e1b6c01b80391d2e3ae407f817f02e14ce60cc8362a53f021c0cf929f02dd4cde0cf926ca66b0bb41a98334a667037c95253318db24cbe23186770cc9203e408880f24594cb677c860d1e0d47968f28e4ea657174c33453298db219a42fa8664a64f118c066532588de15ba991c37b00254b6e06e92daa4a702fc061925285931b6433086690cd6111c164532184be02e494087468e8b20243a2531f8db23d7c9068f5ca63b1ff4381531b8db239bc9068e6aa523016c11b9290a63318347a053178db2115422c8f41241a3cfa3b7c8110edd4c561c08444a627035c06992a724e23912988c0cb06cd4c3e36c808b241a105474f84311f794c363a392b5058d4c2e26b8dcca6133d042df8fb8a60f202c3865305a4b60b1a981c6d91dee3c1c2df920d1e094c060a28e4ea5ff47343e052fd9f7a4b9c7ef52fb8b4a49d634592750f814be632486451c094bde07192f5809a0282979c1451cb54bc6040805b039a4b1c12f873d25df202c3a352ed88be0332975c1451cdd4ba602d92c6a5cf11ac96052e58c8e37fa971c15d190d4b8638988090e154b7e02780a4a5bb034c13f82c6a5b7021402280a0a5b31b6c36c8c8b0c8e3212376c0370dee01bc11186ff00221bb43c383c6a4e3117493852d788aa11647dc52ab8f221be605c86f90e391bde39d87410dda1bdc37f878f25554b5638b80b8a5a74a9c15386db25523be47ae8f631cb611643368dfb190e0574379c0b90e261c5c37686f30dfe1e2c955d2ab00dd4b4605c83c70e2e4b3e3fe878aa59b0a3413852cb8e821eec3c752c980b6017479f52c7839a088a938c0850db249c2962c37b09ba0f32961c02d04e94b0627a8572a57f3de49068f74a57b18341bd8537080d497e043925ea57748347e251ed808e47b2164c2c901714ae60238078a56f1c3495ac80b0eb14ace04592b188ba0332957c7fd0e494ab639287fd0e2d0b2638d82c90ebb1bdc3ae52ab800a0f1a954c07f01023be2953c0db01ae39ca952c0850302494a951c06b254302e492cd2590dfd1cbe3f2872ea53f06d41b1529d8332033278dcf1b1ca60f8478f529b8db61b640e98274a53316ec1e65297859a01e294ac22d044949de93b873aa52705f493d5291807201aa947c8090e754a2e93f928aa51b202c395528b8dba1b6c36c829b053e4a2604481d104e94a1e7f79285889249ba941c8090f0d4a064058714a4ff066436d836f06c549f60228078a4f71b6c93cc08702dd49de40486fe8e3f202c38f527590221fd2939c08904e149c62188414a4cb0664932526fa3be3f8a8ffc08b23fd49b636d8366a4d71bdc3a0526990261f6640687d8a4cf1d0405c86f70e35499636d8362a4bf1b6c92f52638db61b64138421ba3be3fba109c2130036086a930c08724bf04140b9525d858a496e05c875724b3202438952578db649560cc8366a4a7012c05052518db2115c229924f9f9248347eb524d8db6031c1b35243a48601e2925c6db249302fc1b3524780c649160e78224894b129437347f180c6073c11346fb8df61fc2921c6dd0d3e1a3c02380490b71490635b86e7239f473c369523f803a00c410851e18092478291ec473087d48ee36d9239810e05ca91bc46b0ae51dae36d86d90cd2032c1b146fd8dfa1daa91ac6b10a3e1b5a919c1d503ae1aaa918c52d243d48be35886e08d731ae4369522d8d6e1ba23b0c80d0ec148ae36283c109bd48a636686ad0a4e1b5a913c6c30dd1489609186ad05de0c0a911c6b10962148409284c8a4431ac4177812b0605487e35686d68ff31fe4345521d88c2486e07680cc8ec720143b142db85b6033290cc6750dc1485e31d83ab087d48561d080130f02202437552138dca1296337880f10221faa24dc49b01821292908c347241f02240e8826e8a070e1c281520d811611941c38418a4171acc18043478db60d1a904c7e50e4d175e1ea85cd0bae1aaa903c2ef0601481606280c90065480e032846507a5480604586d91cf647fe2338418a3fb1b342b451fb88de03328fcc19b0ad547de05e80c7038947d62c091f388c2128a8f8c6d90db632428f7c6090c061b2c36b424f80be039c1278078a3db017c1298078a3d703ac17151e98f0e479e40487a28a07022c232841089fb140c34d84fca3cb39bc29b8e7aa3b7022c1c091daa3c7117c2b6c06506fe0f522b4c56d019615a28f0c05f01d201e28efc19b0b024776230856ea3b710b422e8410a3b3117c1e951d7841e07ec01951d58d421a4c37051d390021f0e40687c2a3a318fc37051cf8ffe4736408880ea39712cc25a8032a3930bb41a68332a38f074c11551c18a1e11e48e051c5a38a14442898c9ea38b326c28d8ccea3870c841918ac90a222b328e0c3c107e1) (ReplayFast.packedGroup 6 0x4e0c9db86e3061a3bc29dbc19526de4d649549257277a061402b80b90e321f943bc8197276e0d741868ed706623b329c1c19727063bca9dbc057032a4dbc92b9359277a0dac9db53818196030c02b86d91faa483420c8fc506e60e049c053cb8db2116c9e553cd8dc603dc29b81610a8e158a9e5c45903364aea9e4d20d1fa94ede9ac92a9030a4a660cd8eff1f423d547ce8197276e3b7c05c80f70e2a202c39587992532183429b8161278f15342025299830a4edc05c87170ffa1e2c94c52d7a5ae3f242288fd6a78b3e740d28edea7871c4c05c53c1a4e23e4a9dfd37d26dd4ef69c982a51ea94dbe0cb936ea7774aa477c81cd24cd4ee62e98f74a76f1b6422984571f2648347c753b5a76a0ac41598f38a76b3d3c1578fa0a5774aec7ea5381a7023eca9d9c5371ef14ebe34184a2a7473d547af86e30a6e37fa9b8c60d18e14dbe0cd93a3032a061406180570db21b6c7668ed51de201fc9d7936f27663b5c13a803103a23b4411993b51de60ac49db926701ae03449b88edaa76f032c06385bb0b7e0f5477353b5a7460654766819b1de2030c06586d90db64ecc76b82751daa0744768823326de4ebc03f818500ae19a433285bb2772499c15793b4a4cf499c11153b3a746066c778936f1daa4ebc0ca8ecd00fe061406580570db20aa49d98ef30cd219942dd93b704461d043dd871b01724ee606b80d91db619ec77653b7846e4e8476d53b3a7463b54154819b1de24dbc0ca8ecd0db24ecc77485370c1a381437193b5a4ae3b7a9d9d3af0196030c02b86d9241a10647738373070216fc77183e1078e1e3c3dd8741276308e411153af81861b6436d81c7039a09d476b53ad8c1a3d529d1c30f27451fde40687f70d154eae0e68331275309dc12e53a78db60d341a88c76a74b1b6c674835318694e8e92b830d1e714e86065939f8db24d7a9cec057046600ec035539ba63a1d6a950d2a100e54e6626785750ad14e5e2dd8668a72b3dac9aa8f2ea7270aac1508f6ca723032c36c845108aa3f147f7938f8bce19a29c6c60d1fa94e2e1598f6aa7130c347c94f1b8196030c02b80670db23c8490684191e3e0dcc1c084dd1e360f1294cc0cb018e030c36c8f93241a10647c7803106e6137494c822aa70f13746355385861a3d529c1c30d1f414e061f083c6a6ff16ec113537d81964dee36c93798baa19a2928c45b24a14dde3f28778a6eb1a0c170537384ee0b729b8d3611d094dbe36c845308ae3ba49068ee6a6db3db41898edaa4cb499461e5281802602e494086ee8e971eec3a5536b8cf2198278ac6d90db63c549448f50a6d34da4786535583a24d529b4c3311ed54d9e0e8829aa6cb1dec3c853638cf20b929b0c0850db21b6c1448270a6bf19e4332535da5c202e29adcf5106623db29acc08925354d5e07082dca6ab1b6436d8089050e09ca9a9c05701a20244036934ba63a1c3a9a3c08104b94d0e4098771901a1dc299fc19f06c54bd6073807898531ea4388c77b0e210a46070829105b922662ed83d88df30214070829125e91bd637c87a88d1f1a3c35183028daf1d2c00987bb0de90c0677886e31de505be0b7830106a61b5c44c868f0d461b64181831b18514cde34b86a124b314140a384fa97530f944e2c0b924b201b236bc6db0dae021c99f46d78602052c727816f138a22641168239047e1b5a4e2c6d906a6271236bd3371de905be36b816f1d9a04fc5d4524d8cf619920b7c6d90db62364926819502dd49360bd8ba98db61b6434786a3249a0c0c5d4524d8636226236bc30d06030c0444c868f0d461b6c9268eff010e065436b817301fe0c0a926c22d249a49b40cf81a31d9a0c3c99bd2451ded0c0634786a306021b5e44c868f0d2e1b64191831b180a309c36b852f162b14ec60848998d1e1a8c36c86db113221fc58a8ad3266e06540b980ff06320c0c55653378db2226459786db157a2c54569834f26723bfa58ac6db266e2c5492a8efe962b1b6444c8b0b10fe1b6c0ca816f037a14ec58a53378db21b6c44c8abd06a62cba401c805100547c638d80b89c833bfc92f8ede8f631ec43df8818913339045a69257113247c259fc6d90db609d244cc899266e4d0c36c86db032a05cc949802d01fe09d434786a30dba1b6414d8b5906060c6459f53439eda1b6436d8369032a05cc0b79293005a03fc0ba8e971d7201f4069803f01221c344058759058a0a8413a8f54a66f4cdc932c36924ca4d5a99bc3710db21b6c99b533d8cda323299bd265187947c65a6925706e247c244cc6dd0db20224042829b113147c65a68efb24ae3bfc36c86db26a6495c9328efe969b390493f8b4d23e23bfc99b82cd24c94cde8f88eff169a1b641a98b9ea4cb1b641a683531a1147c692f80870db64cf45a686d924ca34241a991f0a4cb2d341a691f19dbe0c3c1258f38969b1a3c35186d90db647c45a682cd187a499499b925f06a23b7c18783191e722ea41218300a66f4d5c77f4e419c824cdc72093470db6092c9a181a306cd4d0e766830f1ded390672093551dfe1b6436d88d904ee4d5c61e82711df24d0c1858ef526963bda9abc35123e14d568f8868f0d461b6436d925f26aa30f41a88edf06320c3c5d48f39048e0c029aac6d90db6236499e53479c82495c9aa827724c647c436c86db06e230f41a88f6d268e3d529aace4124ae)) (q (ReplayFast.packedGroup 6 0x13743718dd0815b4efc350819b0d2e065c1df850503323a6c06c80d101ae4dbc9ac937f27664f0419893c7035614dc0568f84a78f0a4436b93839d5649c47ef46d78db64e0a148cead24e23f8a0d5cfd71faa1b8c9ef40ada6de4d6474d80d101b2066c9bf819927820cc40cb93b301ee4efc056819525520dec29b8fef1d56183436b8f2b04861be40d58290a7833e747cb8e970a6e4f029d9d3e91d0a49c4776537f9ed23a447b1853724e23d7a94cc67b1d263e1493893b29e37092c58546d780ae00ec0e586d704c53a6e9b7819501961b6474d8f1b1e0a48349c793dc9e373a6c94c819526de4d6495481850196015c9e981970332066c9d4937f01721c5438c880b0fca1cac3a387990f7250049c793c702c24fec78d53c78db25004906940327fe4fdc07b816506623e4c30693c6a7ff3bcc9ff8fa0a8073d5498f8ed71ed24f347b554019dce3d747c793ff81ee4ff61988164a7f705840b180f706623b7a9fcc00500d94fde76f8ee927eb4edc9c5538d8dc64e329f5c71d01714f4e74d9299032a4dbc9ac92a9030a032c02b86d9032e06640cd937d27524af49bf833101721c54405872b27a648349f4854101ee057a9f4cef10a6e3ba29f2cfef0a6e493a9e9c30d1dcd4f1677984551dd14e1e9ac8f5d271e4e1a9d4d3a905560ab47c7938f1f414ea69ac8f551eba4e3c9c053918ffa1bc29c3d31f08aa3daa929d38124a54dfe06586d926fe49447e2939127914dfe36c8665271e19ec7e2844d1f79493e36c924ea6fb1b647c78f9d241a14dc7c952bda63e14dc7b44e9b832a4dbc9ac92a9030a015c9df93d31d363c3477c93f5055a02e2922c60d1f253c6e07b8ed69d37491474d93bf077e4dbc9ac86970db21a840cc819b26fa3d547d08f1b1dbe141426e8f930c1a14dc6e652539eaa0ab47d052459d364f4c9df819526de4d64954818500ae04dc0d193c51eaa3e8415680b90e2a202c3cc8f1b257a3e4a78dc19526de4d6495493d3030a015c74d93bf1f423d5415680b90196031c06186d91dc710649bf83811f153b2626e81389d374f4c9df9299032a4dbc9ac92a9030a031c02b938101721c5438b871910161ff43f2872b0e8e1e2c3dc8ee327ea065c0cd83011d363b240af93f7001a03d407b825d1d5e09dc92293331da209f47424ec98336065c9b79359032a032c06180570db24da419893871ec63b5c7b48f5f07ca137420c837307890c0695486db1d9231dc0b280f706013b269b483311dae3da437184dd0ac93a6e0ba819526de4d6495493d3030a015c9df938101724fd40cd81971dc61c5c3fe878b0e2a202c3a3872b2532031c0ad93f71d36494c9228ec9275209dc12e8f1b03963b429d4c0cb017e030c36e86d90142029c00e804f083210fa764c6a10d2e0efc28286db1d923ab49c18e84a4a71a8434b83bf0a0a1b6c04681771d923b2c9c18eae9d37031c0c2936f032a4d64954929927a64efc9c0805701724fd40cb819b27ee4f8c77187170ffa1e2c38a880b0e8e032c06186dd0db249149fc93e927524fac78d827724a63a6c9f284409e3706549b793592552097413081cb1e5e3cac3068f1aa7f300dc77193f907ce0f940a68fdaa7f306549b7935925524f4c0c28057277e4e044e253f78d421a5c1df85050db63dac76b93831ed149161219244a7eb4f4c9df936f032a032c06380c30db24f7420c937f07023c0a9f9c41b08294fc601d806ca7df0f9403653ed8836121a9d4ced71d0a3b4492981cb27514fae06580bf01861b6420a80a31d4214dc75553e9a6de4d649df938127a606549548185018e014c02593e31d354f961c084189dc706549b7935925524f4c0c28057277e4e0405c87190fca1ee477193dd27ca3dac9c38f5ea7cb4efc77193dd032a4dbc9ac92a927a6061402b938101721c54405874706624fa412e827727c94fa69b79299018e071c9f3c24b04494f969b79299017e092c9ba53e380ae02e438b87fd0f161c4c40486ff007a0f841ba83c727c301bc2dd822d04514f5e02b801b006a4f5a764cef11d923aac07b817702bd4f7e35085510d2e0efc28286db18ee31ac29b84dd1dd14f769b79359032a4f6e0b7932d1e194f667508ead0a6e4e2e3068406a70f06140cb819b1dae3da426e86e30a6e15929c0c2ab27153b8e9e993bf032a4dbc9ac92a9030a032c06380c300ae1b641fa8415083210b47718f6b1eb20acc9bf80b89dc700c49e993bf032a4dbc9ac92a9030a031c02b82ab01724e049bf8fb71e061b8c19881970aa20efc34b86db0d4214149c38ee2a6ff1c5c3fe878b0e26202437f83730062015c01e83e100de0f1c116937ea70306549b7935925524f4c0c28057055602e438b87fd0f161c4c40486ff018e066c7d99381007a0f842dd93d780de08b411353d59e0600f41f0806ca7a74efc22c845703363fba9e8c4cf279f03dc09c537d833606647ce5299a5324df492b8f6ca6fb4dbc9ac92991ea2065477d833101961b6436d937d1eea48347bc938f1f124f2e306853518e14e3e36c938ea76f0aac198800f002205941ff8262a6fb065494c8efb26de4d647a8833126fa3e241df86970db61a840cb819b1db614147c2938389ba1b8c6355299a6de4df494c46f380ae1bca94cc19526de4d64954818500ae495c9de929924ae4e0c9db845527954ede0cd819724ae) (q (ReplayFast.packedGroup 6 0x2b47af8f3128723d74973943b86263b5aa1cc0ad00ae0dec2df83cd27f6133c7b184610ae54a1629994011fae4a147b5808925363d3c1a593b5031201fc056805701721c4c40486ff28663e2411b92cd1f924b9ca1bc3131de54b3605692cd07ce0f947f58fe3286b11842be856ea59b022402b86d90db601bc01b803b1d5a4b3479754338e26202437f8f6b01124a6c7a7939d2729500636c846f26f211bc9bf940b280250c6995942fa8523ee422493311f7950a6228844b284f4cc47e6540b854a0abc79a5401a6fe11bc0c4807f00ae1b6405c87170ffa1e2c39f940128164e5e9cb9404a81711bc995c6d92655501602b86d90db63cfc7ae8f75011209d411b81c704455006056846f0ae6133c02b86d91d360dec9cb83cca7073d8c2be8f669d374cc474d537f88de4e7a299d4050a6650049bf8fb324da3e727d9d38300fe06241988fb2a707034406c93829f673fbc15694290db248347e284590116015c05c87130e2e20243fe870b0dfe1e2ca13940b1f0a3ecc6468fdf24e21174a0d8eaa991b1b7436c86db08e619b43428c930c9e32327d9c05701721c5c3fe878b0e2a202c3a386f3078e08b411e801106ea3cac12e8fb3039e16d402a82770429502e36c920d28523fbc7e28459055a015c05c871310121bfc38b87fd0f16509c031871510161d1c3d180ad28223f7ca05942da7fe50ae2dd824b0451502e156808b0db20dcc008841704c6106ca0586470911509e7f78fc508b2015c7a585bf27f20f1a9bfd4050a663fbc36c9401241a3f1422c808b00fe3da494d8f4b056216fc9bf926d1f3a0624a13537fa6fe5002a13c08b25363d2ca1486d9241a3f14a1386f3046e3e12a14c6d9241a3f141f083e51f66476c7ef54278db248347e2808b015a1edca0883e51fbd50967a58fef0d3e1a5c36c86db1f8a508e2f594218b7e3212936c0ad24d90fe6a04809107f205660ac8012a83709eca0d540fa81e19b432a941f8116015c36c83e527da1914a0f53ed87ca022c02b86d927d9507e24684890aa6106c1e28373082d50763228d56a7db4ffc1e583730aa64fb420b541ba7e65022a0cc0c105c9505e93f8f38a823022c36c9410a82b0e04a09c0e10889504622e80ef27674ecc20c540f80ae0f9404586d90ab615541e2848706e6106c20b4fa1a4ae3e82a06c0571e9e3f247c48fb7046e00f41f0806ea8171b6c628537f811602b436c86db019e035c06880d926fe09d401180cd08ba3df49b08ea4a81300dc04a47798e321f943bc8fd7055a062c19886e306ba0da4a04836b1ef1502622f940901821a0c12582e4a8133f5c34f86970db617ac9848c8aa80f0c2c7a05405815a1b64299940101164834234841508323f1420d837307023ecc1f094031fbe4efe04584690db2106401293bf0cc9500e22580d90db21994334866b0b7612248f493fea80314cc29a8fd4a7f7112402b837b27f54ffe02b93fb87ca0f1a96fc27725bd1ede02b86d90db64a6c13a8f4b03a20abc3db8f2aa7cb035c0688e92835706ac05c53df8f4612229eec1cd278f08dc933537d8db21b6c044827500464df29dfc6d901164efc20a537d8dba1b6436d808904e209d406681d126f9007e011801f04e94ece01280cca64701fc05686dd0db21b6c1988f6901124a6c138936f04ea3d2c7ea81c703a20abc795823300764c8c7ef846327654c8e02b86d901b2112493380b90b761c54334880b08da1bbc9918fc4a77f125c06653b38cca033433d937d81c60a7a9b7c6db01121b6413a803108d2106295ec08b0199491606f80cc9d37015c36c86db1ebe3f34044929b01b209d41f28f4103a20abc79087b7817208cc01d81ab8e2e4c7403740ad8db2032c0ca8e9b01ae034406c80ad1df63a1c7849271249a4f72056ce9b01b2034406b936f01961b6436d8199033602b498781ab25321edc9228f9d1faa3fbc1989370a48b1edc0d58e9b01a2036406580ad261e066436c86db257a31c463b937d0dc649129bec1ab0db64af463b80cb26de3a6c06b80d9015a4a640cb8ef31fc64df463384d70aae3fac2c18c6ca6fb06140ca936f26b24aa40d5819703321edc0658e9b01ae0364056929927fe1cb43fe87251de603dc02b930b899e04e295ec7b701964dbc74d80d701b202b494c81ab01a24c3c0cd8199032e1a5c36c86a106623b7c7d08f930c1a4af427f930b1f354af60cc80cb26de3a6c06b80d90f6e0cc47cb9359277e4d6a3dbc0cb26de02b49ac80c71eba2264065936f1d36035c06c80ad25324d647b581991eaa066c7b486e3032e3b5c07b81ab015e061402b84cf0aca1edc3fe872502714a6636c8665271e3dd433d8fbc83573a6c06880d9019602b4987819b0332065c06b936f26b21a5c36d86a126fa4af49d9833103564f9494c8fd50dc64f1c27f8fd109ae31aa9e3c0ad01963a6c06b80d101b24c3c94c8fcd1ef24efe05f8583275d4a66056819b01964dbc74d80d701a203640d593e526b24af40cc937d06621b6436d860d035e49920d5c6d90cca4e3c94c8fbc815b066c0cc81971d360364068936f26b21a5c36c86db0d420efc28293bf015a4f046e6833118e2319c63b93d30c1a1b8c0d593c71de14f4e7f784dd1de537363508697077e141436c8f9d1dbe3e847cb8e9709ba49c49228dcca7831a8434b83bf0a0a3d5476b8f691ed6) (ReplayFast.packedGroup 6 0x1b64389871710121ff43d1878b090e0f141e5841b06e6103c9844b2d87ca05641df9453273e3e8422c86970d3e17ac29980ad0ade15d42b984cf00fe015c1bd83c50f0e1e2c40487fd0f461c5c246848707f62cb4648c15d01720ac4a0b4b2d8cd61b6436d8c910c92315a593cb27165a193c5995459964a2c9c3238b2aa8af49fc7cb545382b214cc23392570a6a3e4aa26c7170ffa1e2c38988090f460f9402b837b27f60f142df84cf1e6a15a4336944ca5a749fc7c94c878b7e323479a4c578db64b6464343f998aa01fc02b83f91ef23d0411b866d2609315615382b11e69019e02b80671ea23cc411b85bf25a51e9636e808d0842110436c86db18ae31643278c5482bf00dc1bd842101261c3c38687fd10161e2c3d28f5882b314cc0568159019e034406c9453010a057c148945523be154497e83f786263d12148c46108d63ef20afc53302b2034406c9453010a035ca2194230662033c056869f0d2e1b6436d83bf07ee15bca2a939f02be0a442f59271082a3d1421a857f0b7e3ebc624545580c603321fbc53308ce0fdaa29d1df1d49057e9cf91df1f9a3f8c306815ea887477c7be5423a3be2af675293611ec51e0e7b593611d590fde0ac80d901a2035c29986d90db6118423793831f9a3df475293611ec60cc4306815f1896035c06c8f7d0db21b6c034824b1579057e1df869f0d2e1b6436d94231e89056629986d902be0fd4906846702b20fdc3c19451284f1b642279379249d1e0e04586d90a66119c20c8381241a3e941b9841508363cfca13939f1eea514411b803d00ae0fac037870110161e0c29e83a0a84f1b6490683f5249e113ca2843f782b214cc0af84670db2116422583f726f2504e8ef93d09f5f0f9c1f08faea7a30c2c7a243f7a4de14ca0acc533015a057c233856f0aea15cc267808b0db210641c08373082a106c90681590556062403f805701721c4c38b88090ffa1c2c3d1878b07ee3e9401e8fab1eea4f44987827b01294f461f584869f57022c36c84190702009420a86dd2822504c06643f780ae3d641e283e707c23ebc2be8faa82bf14cc056815f088e4f441fb8fb925ce235c9c78fd7089e510a46bcee906263d021fbc53302b2057c9e880ad088e15bc19886d90db6115422483f707fa315c46b88d9284e3f8c24a80cca8a3477c7de54278db2199433484930ba63ef29e8c3bf08a2112ca1392d682bf056415581890a6601fc056805701721c5c3fe872502be14d47dc92e708d64f44774542d815a4efc2b984cf00ae4f3ca1652fda5fa3bb2a25c0570b76499c11b93b8a85b3f249738ef2a77f11ac2378fc882bf0564155807f0312015c05c87170ffa1e2c38a880b066214cc0568535277e15cc2b784cf1fa2057c1e24fd187ce0f947e8857d1f99057e395807f001e15040af53bf82b20aac03f818900ae02e49df853528961c4c40487a30a6611847e683e5285a3de4336853f091150b61f2806300fe062402b80b90e2e1ff43c5871310121bfca16944f80ae4fe2a26c5750919512e9df83bf02b20aac03f818900ae14d47a09309039a08e493353bf8a661b649df944b1fae11bc9bc53bfa77e501aa25c06302b20aac03f818900ae02e438b87fd0f161c5440587470e561c4c40487a30dfe0cc429980ad0db21b6c9db939907ca4fec7ac83c50b76106c1fd8421099e4f5c46c82610ae609dc060846f014a3ab29dfc159055601fc0c4805701721c5c3fe878b0e2a202c3a3872b0e2620243d183310a664edc9df9398a8930f9c7f553bf815a015c1f28f59078a0fec26782630ae607342378f4ea73302b402b86d9270615cc2b784cf078a0f341f385bb0cd23f8c2be8feaa70711842378fe29eb3015c1f283c52732121a0acc1890a6601fc36c86db02b2022c233841900623d6413a9285815a0fd498f845908963dac9df8f629eb3119c04586d9083200c436d8275015a119c2b7857501161b6420c838106e6105420d83f500ae4c7c7ac938307c21e1c3c588090ffa1e8c38b848701723d8c9df938082b314cc9428159089e1154a21d1df1f99056694282b3031214cc03f80ad00ae02e4389871710121ff43d1878b0e4a05649ac8f5f28563d74973846b27a23b5aa15d35900ae0dec9c1846128563d8c7a8866d07ca12349cc83c4a70702b402b85730ade133c1e283e707ca4e0aa15d35900c611847b1942b27f5056694282b300fe062402b80b90e2e1ff43928533015a50e40ac9443288a14d47dc92e7288f0c4c7745445815a015c79f92e708d63b549e8d3d10ae5510e159807f0312015c05c87170ffa1cfc38988090dfe0efc1fc8f4126123de411b8223000601aa1fcc07f00ae02e41fc93c71e6951067a4857d1e894f1e044871310121bfc02b86d90db609d40e88f11007608f403543f986f6022402b80b90e2e1ff43c580ad0db21b6c2df93fb079a133c2b9846104ea3df40e393c682b3022403f8057017214cc05686d90db64d549b0827104ea09dc01181c702b250fc1fc8fb8a87f11ac745c0eb01990fe638a880b0dde1c4c404870b00fe015c78f8e9f00760fe20acc07f00ae02e438a880b0dde1c4c404870b1d1600eca1e8f411d1e0dec0ac543d80ae16fc11992669d171c5440586ef0e262024385807f00ae3c84745837b006e05660ac8090a8730acc03f818900ae02e438b87fd0f16)))) (q (q (ReplayFast.packedGroup 6 0x1fc02b86d9018a111c62a8f9d1f1e062c906846d1f264ed47d080b90e261c54404880b0e161e64991800527563d549d8c60d083e10129d5c6d90db64d841388e9704ee108404a5323a71610047aa842126c23a5a7f3c6d9241a3e4c0ac807f00ae1b741b98005001e0ddc03781611f1608cc0ba8f170b6a015437c8441076d3156223830102b201fc02b86d90db6062499193b501721c5438c880b0fca1cac3cc87b91e3e483462a93ab27663f9c9d88331271631dc3718fd4a76311cc36e93b10dc6158c23c84011af64c7c9b08440a7633f547b4840126c210847554fe78602015c0ac9323088e01fc0c493b501724ecc78f871510161cac38c87e50f721b649068c5527560fbc38b87fd0e7e03241b980111fce133c1eb85bb27613f9e0c484470626159477881471fcd4ece38a880b0e8e1cac0c4807f249e50cc9db93b898ab0624223807f1e963d047a786e30ac615e49e68c54a7571b64906871510161e640ac93ab27724ecc3718d3ea767062422380c502b201fc9d953b98e2a202c3cc872b0312111c06080c502b201fc927943308020cc420d841d0842058c7db8ead02ea013c05153b38f6e3f549c58f688acb1b8c2b253ab8e26202437f8057000a08e40374f1f818a056434f86970db21b6c7e28f3f1f9217ac3718c771c0a37fc19886451eba38249aa827105a23c7c1198b10a647062422380c500fe1b6436d846908da3ee479f82af01721c4c38a880910161c2c39587470f323f5c2008005276e4b667ae936104e23a7c13b80949faf0abc06080c500fe106c20e84211f4a3a7c9b0804f1eba4eac05243c3831201fc02b8005276e01bc7ae823326aa3c7a180c15900fe015c34f86970db20efc22583e506024e7c9da85eb07863e7479c8fa1031616fc05c8dff1bf21c4c38b864710121ff43d1878b091a155c3c843c386024e7c9da83e5089601fc05680570db2062405c87170ffa1e2c3c880eb07863ace04593b287871c5c3fe878b0e2a202c3cc8697077e1a7c2f5844b02b201fc1e193ff1d664c242df84011e934e2c2108ed19e624d847474eb382b20f9436d94331d370cc462243c386f60f0c7ea8fd7190f1b8c6ff4791877e0f141e5837306f651049848fd686030f9422583bf02b201fc02b869f0d2e1b641808f9d1e72062c3c88fa1276a17ac2df80b91bfe37e438987170c8e20243fe87a30f1612342ab83ca8f23112c0ac807f00ae1b642348f9306f61e4429993fa8f231e243c5880b0ffa1e6438b84010172108415487119d2e4d847aa430187ca112c03f805703121c449da80b90e261c5c40487fd0dfe1e2c3c88301027e01b4002803927fe3b2c2df8eb2860301fc0c4805701721c643f287b90e2a202c39580c502b2054c36c86db06024f4c3db935504ea137476881c7287a3b523c8c7170ffa1e2c38988090dfe0f94225871d80ae1c72388c189089601fc02b87110f2202e41578f4b09ba135462aced5028e3d223c8c71108d2062406483e50896056402b86d90db61c4c38a87171012202c3fe86ff0f461cac3c5840f27fe16ec330866b091a01b40008c451a7e155c991471188d2062406283e5089601fc02b86d90db6272405c82ab055e3a6c798837b26c209c41e28e8f04ee1e4421087112811272602b87150e2e202c3fe872b0f16103c1e245338b764daa207c18902b201fc007837b02ca0cc474d41598a66056420780d701b2193493f9442881f495c4e48c8726b2103ca2981590db23e3c7b6920d271e4ef49a68c5493932724299815928ad321e93692d90c86103c0ac86d91f1e321c906934ca5b305647d0926d02b2514c20792d3a6563e3a4e4c40f28a605644e492d31f42113c96c92571eda0a9c62a52d9a4fe0564a29840f13924b4c7d0844f27523152969c0ad0db64e3c1b38f8ea55b149428049c982b227247d0844f24ae321e9da8c55881e14cc05694530ae6133c0ac807f00ae312e7c792e71dbe03dc0c38b2d81724ab409c49c9881e514c36c939f139219a42e993b905463cfa4e4c15928a64e7c20786d924da3e3c4e4920d08923e4a4e4c40f0a6602b4a29857302b201fc02b8f391f1e3db411b92e709ca3b7c7cd818707de4a82207c53302b2103c92b864c8e3b01b400283c48c9b477c7cb440f8c9a14cc05694530ade15d42b984cf02b201fc02b844b07ca103c9ac945b1f42495c7aa8f6d055a19b424687a70f521ff43bd878b0e3a0f2c05c815d1919103e1f2844b0c9a14cc05694530ade15d42b984cf02b201fc02b89c91f423154596815d017251342074b2d8d2e0efc34f85eb190e4b624e4c3e500ae516a326c53302b2515c05694531f560564969815900ae514c29980ad0ae6133c2b78575165a0f94a2d8fa1089601fc36c86db06f60f143c3878b10121ff43d18717091a121c21083fb0c9a02e40ae8c4a8c9b4d6436c82ad0c9a3a444e480e128a9516e22586d90cca19a433591e98b7647a2596c1590a662cb4a2bd1df28ad324622c83bf015a15cc267856f00ae32441b9837b28824c247e883caa8831b64a0bc08b0831324622c80ad0ae6133c2b78057078a0f341f385bf28812cb60ac9453273e3e8459685bf282d2cb602b94530a6602b42b984cf0ade15d40ac83bf273e3e841f28b2d081e116434b869f0bd601fc64892d988b24b648f4c3cb23d21232207c459077e) (ReplayFast.packedGroup 6 0x155c63347038e0649bc0c4938d08d63e3a937c70302f24d649b5925302b201fc02b86d901721c54405879924de4c8e7aa8f8f1f4248349d88f92a4df05e49ac936b24a601fc02b80b90e321f943dc871510161cac38181590db21b6c9d98a5f24de0cc46388c770c1a193c63785db1f8a119c7dc526f9ed211ac7ae4a5fa6b201fc36d86e318ee158c1988579263e4f349378f668e074dac0bc935902b201fc02b86d90db60f949e28189271a3d547d084671f260dec306932318e21e6c0aa87fd02be297c3818e9703023ae401c806ca78b05e49ac936b24a6056403f805701724f1438a880b0f324f847ce8fa108ce3e4c1bd9322a7c305e49ac936b24a601fc02b80b90e2e1ff43c5871510161cac38988090dfe4f141f2806302b24fe41988165001e00049f093fea7f34d647b4846727e31c5c3fe878b0e2620243d19359286650ac7af53c587ca4dac0bc806300fe015c05c871310121bfc9e293f90b76092c11381cf27e23c5a9fcc057279302e438b87fd0f161c4c40486ff07ca4fe49ff53c580fe015c05c83e502b21b6c74d87190fca1ee40ac94330dc64eb62bb8562a71b06240c58f9c8acb015c2b2536b82f24c5e36c85d526d549be0a38ed692ef015c03945658dfe01ca207c1590db62724198855718ed0c0638b87fd0f161c54405872b27f64ffc2078f9282f349fc18081791f2e03bc0ac80ad0db215943c88fa112ee3e3c032920d249b3e4c0668fdb8db202249d6897c92ef3e8479c869f0d2e0efc2df85eb12e625dc06647918db249322b2c30102f23e5c79c81590d3e1a5c36c845f08c63e3c2f58fa10b7e37e46ff86470d0637ea0bcc30102b202b436c8179088e15949cf879128a2483497393c524de0c4c98b4791815a0efc22c92d728223f8a2b2c4470db215949288fef08b211549e4945c8acb111c9cf417983120c0403f805702f215949cf93b501721c5c3fe878b0e4a1e44648944502f20c042b2818900fe015c056939f276a02e438b87fd0f161c943c88c910aa20c4c8ef92fc8f2302b42b984cf0ade015c7f1942d0afa51243c8456582b21a7c34b86d90db60314230846b08de119c9c182911e8a3f342f585bf1bf231bc6ff860d069e191ca1c8ce11bf60b4c1384179860205640568565273e05e47a58f451e9e1b8c07789870de7262c0664179831201fc02b83010aca4e7c9da80b902b21b6436d8179077e48343798fdb066231c49c68c769fb701940568fdb28bf3f7c7b492d981de3d227edc06502b202b4a2f46f3831201fc02b80b90e2a202c3cc87470e56056436d8fe32866493c0778331039a4edc20088d502c6097420d808f02ea09dc0538eac82f34ed40ac80ad0d3e1a5c36c86db0bd651740bc85bf12e637e46378dff06621b8c3238f69277237ea0bcc71510161d1c395818902b201fca198331039a058c0b2825d01ea09dc765817926663ab22b2c1890602056403f80570db61bcc9da80b90e26202437f85651e3e117c7ef8f451fc61b8c63b83311ec64d549ce8f248acb062403f805701721c643f287b902b21a7c34b83bf0bd63f6c7a58f4f0dc615946ff83c11a7d3f6e0ac86db1fb63f9e2df8c6f06a637fa7edc18900fe015c05c871510161e643a3872b02b23fbc7f1943308ba1de47ebc331276e3f060b18c4b8a9a1002379c189060201fc02b846908c611b47e68fdf1e8a3ef41bd82af01721c5c3fe878b07864b141e38eed07ce051c7ed43c38db214ca180c6f307863ce4180815900fe02b402b8fc10ae615bc9cf84cf0aea4ed47d08c4b0d3e1a5c36c83bf07ca3c842df85eb0f0e37fc6fc88090c8e1e8c2464fc182b201fc235846f08ce3e3c7d08f930b7e0dec9fd93230f123d66405879887870f0c379c4470896113c224939f249d0f0e0c4830102b201fc05680570db21bcc2b984cf273e4ed405c87150e2e202c3fe872b0e8e1e643c587251e420f0ca16944500ca4834973831327ee50e40758f49811203321e1c0ad0ae6133c9cf807f0312015c05c87170ffa1e2c790871510161e643a3872b0e2620243d186ff0ade15d436c8f3f1f920c4c77384e71f820fbc243841b07863ee474fc08b08290f0e0ac807f078610849c58e9f26c23d72790c05707ca1e42379c1890602056403f805708d611bc23393b501721c4c38a87171012202c3fe87a30f321e2c3798f3f1e823d3c1bd8f491eb11bce03f818900ae02e438a880b0f321d1c38988090e16119c23580c502b21b6436d86f307ca4efc7dc8fd7080a1004306800525b11bce03f818900ae02e438a880b0f321d1c395871310121bfc237846b08ce05643798fb91fae0f0c20046f380fe062402b80b90e2a202c395871310121bfc0ac86f3066231560b2800100d91bce03f818900ae02e438b87fd0f1650cca1c85bf26aa1bcc9fd82331e410c06239815900fe015c36c830118aa518ca308f9d1e723e3c0c58065241a3e4c9cf93b51f4202e438987150e2e202440587fd0dfe1cac3cc872526460dcc0078fe707de0f4c7cd84cf09d604e476f54638db2113422492baa8c331541808159015a4e7ca2e806506163d2c7a7945f8dc6262c745545d8d3e1a5c36c86db1f8a3f242f586e31bfe31dc70289870c8a0cc470493b91eb9514e02b80b90e26202437f806f0006499a9dcc6d90db6022413893ab85aa033262ac30102b2)) (q (ReplayFast.packedGroup 6 0x3d54233866d1d373e4c3068e00881f05640bc806726b20c0492b84730dba1a144e4925307ca01fc02b80b90e261c5438b880910161ff437f87a30e561d1c3c5840f18ae0cc47d0866d091a15142444c5782b201fc02b86db02ca31cc000800d00de0aec12e49c98db21b6c9ad8f8918e231dc3dbc64718e5103e23986dd0d0a1b647aa8f511ed619b47048e010dc6193c7b493fb08ce3d7a180c0ad0db611bc3db80ad0db60d9c18043559f0a137476d430188d211bc03380c1019203141f2817902b201fc02b86d906aa4e4c05c87130e2a0c04404880b0b761bfc3d1872b0cc24f5c335848d0912106c2078fd51f3a10841988eab02c605d4051440f8e2e1ff43c583e502b2015c2078f9306f63f041e2435588d211bc033935907ca05e40ac807f00ae1b647aa8f691ea20a944e44067877e11cc0bc81590d3e1a5c36e83550d0a17ac03381891f420fe4336926d1ed90fe636c8e091c02193c6fd4067815a1b6c1b3817906aa0fe4033825900fe015c05c83bf0d2e1a7c2f584730dba1a141f2815925324a9474d8f4b1e723d3c2338331289a4c2462b52a5877e1a5c34f85eb0db63cd49ad8f890b7e31ba94cc25902f20fe40ac897d1d363ce49e28f4e9d3701fc02b80b90e2a202c395871310121bfc0ac8153046e514c03785bf00023e849b4816492fb3db49e28f8887f3495c9da40678dba05e436c80c50db6054c23983e506aa019c138827503a20a7c13b8031077e01fc02b80b90e26202437f87a312fa3a6c23883f91e9e08dc9664e9b87ca0efc36c8417083610d4244866d2819019e1df86970d3e17ac36e868500ce3daa4becf351e2a3e240e4943c86ab02b436d846f06aa1ede1b3938c86ab02b436d836708de03141f2815900fe1b6c1aa8f9d0f6e3a6a1aac469018a0f940bc807f00ae1b6436d897d06aa09d40e892991e723db478b82a3046e00ec0d5529987ca05e40ac807f00ae1b64a0589c981721c4c18089c9101216ec3d186610cd612347e0c5571a7d25f623480c1018a0f940bc807f00ae1b649c980b90e260c0440485bb0f461984335848d0912103c20d8f391f263db4210841d046e4c1474b92df1f150d56060817900fe015c36c8f511eaa3cc415282370172514c38985bb1012198437f87570cd601bc1638037007209dc74892a51d6905e60ac80ad0db20ad40bc806326b20d5422387031f824e1c94c93991f4211547d580ef019a262c328897ca73349440ac80ad0db64c8c198945111aa50fa7e0c703088e0efc2288fab28221e4496b4fab9f563f32381c4470896113c224924f271e3eac7dc435586aa1c0c0c4927f28ae4e32381d27f0e060d540bc935900c60ad40ac807f015a015c1489299275202e438b87fd0e4a49349d88fc11dc549367cb8fa101de50449264fc18db63f02771cf6b1eaa3d8c37180ef0de50a461488ee327324ecc9e693c526454f367cb845f1f1d4f1636d83310dc631da9d9cee31fc6117c7e453999ec6117c7ae4ee388c611b47de4703a4fe1c0a625c0b91eb21c52381c35502f24d640ac807f015a015c381939f24a602e438a871710161ff43cc878b18963b8c9d98fb30ade3eac9f88fd106f64dac9cc4ee380fe015c0bc935906aa1c0c9cf92530172018c0ac80ad0db63b8c7e0c33118ee235437180cd01de3f8a381c35502f24d6403f80570e061de492980b91f823e5c2308f9c9f831c54405879906aa1de40bc935902b201fc9fc8fb308c2119c9c1936b1f991de623784631fbd1c0e1aa817926b2056403f80ad00ae1c0c92980b90e2a202c3cc877918973d547cb8fa128224dac7c9477980fe015c05c871510161e64395835502f2018c0ac86db1dc60cc463b93e302ca058c3718fb7001e3f8c8ed8c4b0ef13b8e38c87e50f721c54405879906aa05e49ac815900fe02b4a198f630dc650442b18f5f06f61514200470380fe11a42318fcd1f2e3d8c1bd82ab066202e438a880b0e561e647e0435582f2018c0ac807f015a1b6c38183550312061c93f80eb271a3b7c066857309ea021404588d51f1e3a5c7c9815502bd0d5693f870302f2018c0ac807f015a015c36c8355275202e438b87fd0e4a3b8c9bd93b11f423e747c7920d287e3f6c7c953b1a6b2018c0ac80ad0db21b6c9918573285a3eac9b8833118e22354306943f1f714dc626780571eba13d49e78ed6a6471b6436d8fc51ed23fbc906833126e23f52771c07f00ae1c0c0bc8355275202e438a880b0f324d640ac86d91dc64ec49914ee38e064e7a1aac70302f24d640ac807f015a015c1f283551dc6494c05c871510161e649d98f551f424dac7d58f92a7671c5c3fe878b0e2a202c3cc872b02f24d640ac807f015a015c7d98573099e3eac1e293f1001e4ff27d9c15900fe3fbc7b48fb326d63f52771c3e502f24d649d98ee31f394ece1f280ad00ae15cc2b784cf0aea516a771c1590db63a6e74d8f6886ab1c0c0bc935900c6056403f80570db20d5492980b90e2a202c3cc93b11eaa3e849b58f9301163b8a9d8c70302f24d64031815902a602b436d80eb019a23544c586e326d10d56381847302f2018c0ac80ad0dba0d5407580cd010a022c74b84411f26108449e435582f21c0c36c86690b76018c0ac807f015a015c36d80eb019a022c46a898b06020d5405c4703a4fe1c0a9b5c37b271549be36d8c7718da) (q (ReplayFast.packedGroup 6 0x103e207827098ab3dac7d985bf274501ce34b869f077e17ac36e86d91e8a1a147f185bf00e637ea4bfc06712fe297e0c4864d271925fe4bf8a5f02f24e4c180815900fe015c36d80b90e2a202c395874718aa3ce419888d502ca058c006817504ba09dc13d82791d1e4bdc7884c558e2e1ff439f846300ae1b6411b92c70b76197e33b865e94bf05e403381590db63e5c1988371274e30d24bfc6d9265e0c0403386d90db63d147b18f97055e02241388189081f09dc8f44301a4ae019c0bc8f7d02b201fc02b8f6d0312103c7c482b301721c54405872b0e8e1e641808f7501f225fc9ac93f51ea125fe22f8159015a3cd478a8f8512fa158e9be8f50860305e47b6818900fe015c2078f89056602e438b87fd0f161c54405879900ce3df40ac80ad0ac64d647a8830112fa0f9c7d994351f01158e7c48f7d25321184648440f82f2019c9988f7c80cf02b436c8067088e112c2249463284e49b4207920d25ce235c7c9440f889e112c224924f088e056436c86db1f1e3ee4045841926de4a141c083311f4a0fac62240f98db24afa033d25708e605e436e80f90d0a019c0ac807f015a015c36d856314be103c9ac925318ae062405c87170ffa1c944bf866d139231cc991833126e215ca4bfc0f9081e4d64929807f00ae0564033847302f21b74342856318ae062405c871510161e643a3872b0e26202437f81530db63152207ca5f0ac611cc0bc86dd01f21a140338159015a25fc2078189030e3c849c6440f81f24ed42b1847302f21b74342806702b201fc02b86d90db6103c7d08f3918ae19b49528237011216ec982926704ee4d12207c0f9276a01fc02b80b90e2e1ff4392871310121d5c2b1847302f21b74342806702b21b6c207866d13923824639834f059608dca228f4a881f103c04480f9276a01fc02b80b90e26202437f815900ce11cc0bc86dd0d0a158c4bf806514be493c7a782371c0201bc1f783eb1fd63edc1bf83d309d650da700c07f00ae02e438a880b0f321cac0ac8035000a000401b840102c247a4756841b02ea09dc054440f81f24ed403f805701721c5c3fe87250e2a202c3cc87470e561b640ac806708e605e436e86850ac625fc9068a5f015a103c2b99445285a50e427a831327ed297e2b1847302f21b7407c868500ce0564700935924a6315c0c48a5e98af1b647d08f8f1eaa19b49068e9a94bf01fc02b80b90e321f943dc871510161e643a3872b0e26202437f935908e605e436e80f90d0a019c0ac81530db64b04235932314be31569278f6b26d24edc62a8c56a5831b6c7e48f5d0cda0cc46394e018ac611cc0bc86dd01f21a14033815912fe11ac9c686d902b2019c07c847302f21b74342856312fe48349da80c500fe015c36d92c11f423ce47c9866d046e3804982860d04ee09c47aa52c182b2019c07c847302f21b74342897f08d6031436c86db081e09c413b91e91e9e27247a551e980fe015c0ac8237274e4972207c07f00ae02e438a880b0f321d1c395847302f21b7407c868500ce05640a986db264627249278f6b26d24edc2078c5598e611ec20049c98cda1b8c704497f8d3e1a5c7e485eb2549158e23981790dba03e4342806702b21b647b68f751f122724044929b1e6a315478a8f850dc625fc2b14f15815a15cc27a936c8ac7062403f8057056602e438d87bb0fce1c643f287b902b21b8c2b1865708fe34fa62ac17901124a6c79a8259056606240ac807f00ae1b6436d846b04ea3c547c281c704661b8c933897f9c0a191470440f9815a1b6c1b3806702f2056403f805712fe03e49ac937b277a11bc234846d271a3ee47c78f5d01721c54405872b0e8e1e649db841f080103e6033897f015a315407c8189030e4e347c78f21a5823b7a07cc06712fe3154969806712fe190c0bc815900fe015c36c86db054a02e438a880b0e563c841988c7118ee059400680fb01f247a4637858d0d7e4b7e2e192cd8fee1f3a8f4c5d328963cfa790c17900fe015c033897f054a02e438b87fd0e7e315436c932b272d31560bc815900fe015c36c846f08da4e3479f8f8f055e08dc05c87130e2e20243fe87570e7e31542dd86610cd64e9c1654c559e7e015c963940492ff05e47ba846d2655019e92b806680e74b946fc406788e605e436e8c550d0a019c1f28159015a015c0399359139225fc0c4938d1f4215cc2b7866d254a133c2ba91e892ff3154039935924a605640bc84730dba1a144e4806707ca01fc02b86d901721c4c38a880910161e8c3cc8f211f423d54336936b12fe12249f98f929e433154039935924a601fc02b80b90e2a202c3a3872b0e2620243d186ff02b205e423986dd0d0a272403383e5015a3c841988c569e433dac3368e09091a1b8c2ba856f1ed101ce23981790dba31543428067077e056403f80570d3e1a5c9da85eb00e602e40c48fa1254a3db2039c3bf0d2e1a7c2f584730dba1a141f280ad0e261c5c40487fd0dfe1e2c79084cf0ae64a6403992a58cda0fe2039c05700e63d3a94cc3bf0d2e1a7c2f58f6d1e6a3e247c28fc18dc616fc6ff4c5580ce0f940bc815926f64ca4570824104723cd2039c23700e5103e0ac86db18890c0603f805702f24e4c05c871510161cac38988090dfe09640ac935b18a9019e239817902b21b7436c806726b20c0492b86851392103c0c4938d1f42) (ReplayFast.packedGroup 6 0x1b6400780b90b761c4c33088090cd64f7a007c05701064aac9fd400da4ae003406c80d702b2003c07a8067288625f47c2406781ea02b40ac800d01ae034406c800f00ce1b6412e941100e63e847c9860d1e3601fc0ac800d015e03d400780731f420364056825d00c649349e680d701a2019ca088f9326d61e6c3fe878b0c9a37341bd8f9d00ae01a41e2814709aa3e6a039c0f50662056412e86db00e5097607a80ad02b2003406b80d101b2003c03380cf0db2097474b8fa1010a49c47c9860d12f24bb4148cf391f421a7c34b86d90bd63e3c2df8df884bb02b400680cf0db6056407a833111aa234406c800f01ae034403380cd0db631dc36c8c710d3e1a5c22f85eb18de193c10dc30b1e9d03d60568159001a035c06880d9001e019c36c80f527ca510c7b68f891ea202147c2929b0dc64a6470289871eea117c12e8b110436478c6ff8f710c8a38242fd83d91a7e37dc1f6839d1f0214846d0421b801a035c07a8f6d001e3e2406c94431f0a1b8c0ac80ad01a2019c9f280851ea24a6c94c8f7504ba2c4422f80cf0bea128c24f8d3f0b0610ec7c083ed1ee103d60568159001a035c06880d9001e019c3c194230e2203d403193591ed23b8c371845f05224f047b49337028e374426a8f6681eb00340688ed101b2508c0078783015a056406780f504365174032945f0dc61bca12ec00d02b201a469f421b8d3e1a5c1df85bf0bd625cc6ff86e328bd03d60568159001a035c06880d9001e019c34f86970db2117c2f58f1f0b7e37e46ff86470d060fe2033c6d90db63df47cb8fe3157a0cc49e28c711fbe18347e684671f55003e056806708c61e4400680d901ae003c7b683310db6056406793e5010a23440664067801a036406880d702b21b6c7be8f97157a0cc4033807380e6092c55c4073801a056436d80691889019e9e88f96801b49b400681590db21b6c039825d24a203d4033833118e231dc328821a80cf003412e925100ce1b649a68fa11f3a483422c945084bb4cc412e427386e205e212ec00d088e019c05686d91f2e4dec7a2825d1f7a48347e6845306264bf212ec00d088e4dec033845728263f7a0bcd3a7274901ce006807324a203d410d845908aa477c0b1c6d9257503d6006925100ce1b647f18fdf08b21154a28920d1f9901ce00680731eaa03d498f83f508a650047b440f5a50a50a2039c44726de50c2007c5631ef90036936830100ce05e40ac807f015a015c36c8a5f00e64d649de80b90e2a202c39587470f3209cc2078899001a3e5c7d08f8f241a3e4c7ed860d2716101400780110836058412f817504ee09ec74b80e3014d003614893bd14be01fc36c86db066231c446a816502c61edc00680f501ee05d412e827704f609e4987897f27ee4f14306932325ce3ee244cc40f04e6019c52f807f00ae0c040bc807326b24ef405c871510161e6438988090e16056436c88991f2e3e849b58f93011649c422e941b1d2d2266207827300ce297c03f8057060205e40399359277a02e438b87fd0f161c5440587990e8e1cac0ac80ad0db21b6c1988c7118ee23540b28163001e003407a817504ba09dc13d82790f6e22644bf93c50c9e3ecc1e684cf0ae525fe7658ead1e5e014462b48998db6056419888d518ee01fc060846108ba3ecc9ec86e301423b2c0288f2e8f6f1b6c63b86d918e21b7434287b71fc5103e139806714be01fc02b830102f201cc9ac93bd01721c4c404875702b2103c7b5473f80c62262207cf55277a1b641b8836b0482338c6748647059509ce0338a5f00fe015c180817900e64d649de80b90e2a202c3a3872b0db2103c39f82731f2d1cfe033815900fe1b6c19888d502ca058c00680f502ea097413b827b04f24cc47628ea51e4a4dec02880c10141103e9ac86d91ec609ce231937880e7019c52f830102b201fc02b86d912fe4ed405c87130e2a1c5c404880b0ffa1bfc39587470f321cfc0398273081e3e5c7c78f391f42483411b8f93258e4e2c2dd837723c63e2a207c15900ce096414893b514be01fc36c86db066231c40b2800d04ba09ec987840f13174c647a7440f80ce297c03f8159066205940008057046e01aa139c07300ce05e405682731f2e4f349be8f5484e701cc0338179015a09cc79f8f311e8a117c9be427380ce297c03f805712fe4ed4180817902b208dc139840f00e625fc0338159015a3dac98f8f5d05220fd4032943926461b8c4c5921a84e71b7436c8f630d0a3f8c13985bb25f20fe2139c08901721c4c40487570db21b6c93381c7274e09cc13b82c4881f022418086d90db6103a039c06714be01fc02b897f276a02e438b87fd0e7e1c5440587470e561c4c40486ff060205e40ac83bf00e6315463983311e723e8411b85bf258d31ce34b869f0bd605e40ac807f0db21b6c6388c7711aa05940b18c6f001a03d40ba864f04ba3b2ca06827704f6014c7568c5781c6028262ac69712fe1a7c1df85eb276a019c52f830102b201fc02b86d90db6315479c8f551f4208dc04485bf1bf2499c6ff81c70c8e09cc13b930498ab019c4bf8a5f00fe015c9da80b9060231549e38f3098ab05640bc806712fe01cc34b869f077e17ac0568c5526fa1b6c7f38f6a98ab05640bc806712fe01cc34b869f077e17ac52f807f00ae4ed405c871510161e6418086d90db60314230845d18aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1198315062212b497d498b84ba02b44b98573099e15bc1df8073276a1a5c350898b24be4ab24c5c3bf25ae003402b8f0d1dee3c1c1e185bf06f64d541e68ef50f1e072411987bb0e82088a4b9c69700e61a7c1df85eb276a097400680ad00ae1b64034897307ea022c20c802f06e60e0491d8f031e1a3c2c98183e108b21b8c1e389bf0f161ff438b80b901a205649388e8692e701cc12e80ad12e60c0434b869f077e17ac00680ad1e123c3477b8f0b078603bc37185bf011226f4066497380e6003403493b504ba02b418080d9077e4b5c0068f0d1dee3c1c2df800e86031b6c18043c3801a4f6a12ec25d07860324039935912e61c9e006816f015a3c24786941126590f0e006825d12f2031403980ad0db21b6c1e1898b24be05cc01682750e4e4834a088fbc93173c2422f8f0492f30314006816f015a1b6436d84612706119c7848fcd02e6183401682751ec50f0e34b80730d3e0efc2f5825d001a02b435083c328223f8c7848f451fbe16fc92f86e31dda141426e8dde878700340348073276a031405686d90db60f0c92f8173005a14ce13a87268787111c062800d02de1b6436d8f0d1dee3c1c996808326aa4d8413a8ef51d0e071c068943c84bb03240628073001a02b436d853304ba01a44c5935927020f0c4bc498b801a14cc12e806900e64ed44c5425d81920314006816f015a4efca1f846704ba18347dc498b818a02b436c86db12f2497c0b9802d04ea1c9c906897f9e7e25f61898ee68e4f00340b786ed0e4e183446b497981b2111c062800d02de015c36c86db1e0a3c34906932d1e0e4d549b0827101063bd47438277017200ec21092e1012903d61f280d9088e031402b800f01ea3b040408039138914ce0398533012e03244b9c6db018a02b41e1c173005a4f9a04bc6db0db203140568173005a09d492f800d02de025c23383c311a306347798ee90f23183476b43c3a70200340b783c30de6262c2df943687870364223800f11ad025e92f8697077e1a7c2f586db0db203140568173005a09d49c0802f24f605d41f280d908e6111c006816f00ae1a8403484710a0a105c20d877907864f0404080b90e26202438587a30912121c2ba926f04b6025c3c886450f734a4c75647919bfe155c6e547799e960c4c77843c3a7020364006816f00ae0f0c379808101721c4c38b88090ffa1e8c3c5941f0e4f3bcc1898f4e8de73dac2df8f3087874e0406c80570dda02041e146eda8763cc2299c0d9088e00340b780571e1a0acc299935925524cb423380691e1602e437187130e2e1c6440487fd0fca1e8c3c587b9283e4eb2299c00d1e1a0acc1f283bf01b2111c0b7869f0d2e17ac77b85bf0a664cb42338f0b07fe321a299c00d00ae4d549b08ef51d0e08cc37643ff801a3c3477b85bf077e1a5c34f85eb05660364239844700ae01a42388f0b0dc626fc1e1c0b90e261c5c40487fd0f461e2c9f64073801a02b436d840f02b201cc77f8f97010e05cc0108e8b001a390477f933b00ae111c234846f08da3e4c7ce8f8f06f61bca039c6d926be01cc207800d0d2e1b6c350846f08da14cc1e18f090ef2497c1ff8eec8a670034237806908da111c06480c5081e056402b825d1e0a0204155925f01723b9c38988090dfe23441898f3e87870034237846d08d201cc34b86db0d420f0c7838fd524be3ba41ffc50509ba37441a98c6687870f0c9ac800d08de01a422380c9018a103c0ac80ad00ae1b6c1ff925f02e600b4078822b0b764fec007878d05561f947b48ed70e4e3b221ffc3c326b200342378069088e103c0ac86d91df20aac1ff43c3801a11a41e1800d08de01a422380c5015a1b6436d853302e600b413a8791055623561578f308f23103c0ac86d907fd14ce006846f00d2111c20781590db23bdc15783ff8a66003a039c40f02b2003405686db00e63bfc7cb808702e60084745800d1c823bfc99d816f00ae111c234846f08da3e4c7ce87911f1d0c06043817300423a2a039c6d9081e0564039935e82b3003405680d101b23a949498f0880e70034237806908da11a422380c9018a05641558081081e02b402b86db01721c4c38b88090ffa1bfc392830111a201cc784877924be05cc1ff8eec91a3003405680570db63c140b9802d01fe3afc44cc0390f6f4a540354073801a02b402b86db00e63c1c7ea925f02e63ba41ffc0f11d910c060ac8081055600342378069088e015c05c871510161bbc2368469018a103c1ff870306023f321ffc081001a05bc05680570db63c1479f8fb902e607341ff80f101fe004c01c8ebe8e070034237806908d2111c03983c39e0e3d0492f944682b3103c00680ad078605649ac8f631df21c0c04387b701d651523dbc00d1df2497c76b86db010e02b40b980ff1d6a00e40b7805708d211bc23680f51ed209743c8c3ff0de70f9426e806d0ca30f142b1d2830dfd103e231879087f3003405686d90db63bfc7aa80af810e02ba0acd39f07860034062846908de11b40ac825d01ea01a415783008787034406c8abc8603020c223800d00ae02e438b87fd0f1601cc78487790786497c9628eec84bb003405686d90db63c140578f5c82b3003405686d90db63bdc0578f3081eb003405686d90db63c1c7af80afa58605ca039c00d02de0fec0334069831a0644778925f1e15019e04183e500ae) (ReplayFast.packedGroup 6 0x1a423385730ade510420a8301099e0dcc1c0841b24be139c77d8f051e1a3ebc2c083c51e121e1c8f383f681f31b64906808b07ea003405680570d2e1b7436d86a102b2493c07c8f05263e035c92f8173010200bc20c8417088e1174233841b01723ef434281630a0a1c4c33689c90dc620246f187a30aa6122a0acc6d9241a022c05680570d2e1b6c350825d02b249ec0b98311005e03c407f8419082e111c22e8467083614141aa83a307fe02e4040807d09590ffe02b87130e2e20243fe87a30e4a0fdc7768ec91fbd0fde1f283c38cda12221d1c0571ed63b2c7f1808100722ea21aac175001a05bc7c28edb06aa3adc7a88f891efa1b8c36b803901020f9412d9353170a027c7494159801a02b402b8efb1d9a4aa478680d708b202e438987170e3620243fe87bb0f461e2c3f3815928820dcc1c08f0307c20f1426784dd0ae63c2a12ec00d00ae497c77d92a91e1a035c22c80b90e261c5c38d88090ffa1eec37f87a30f161f9c0ac944107024f520acc00d1e1a116477d80d70dba11742338f090d0a3c2ca0789c881eb11a49bd40978db2019c9068073001a02b402b8097015602d403484670ae6510418084cf06e60e0492f84e71e063bec7828ef71f5e00f411b865100dd025e36c8067241a003404b8f051e7e497c4be409780e6019ca0580f50db2022c05686db02b2497c0b9802f0832025c22e83f71dd90566a0580f507ea003402b8f0d1df63bdc981845901ae08dc9dd815928820e0478183e128a61bdc004822282b30034786845907ea4c0c77b86d9241a1a5c34f85eb08ba119c0ac8f0907fe25d207ac6d9241a0034056805708d24dbca20802f070248ec7818efb1e0a3bdc9548ef9007a0f8406b823700de1bfc40487130e7602e4963844b0b76197c7844067801a05bc033825d26b20f0c92f88d100ce09749ac83c30db6021c056817301fe00b40398311270203d402b83a31d823d7c01c80810e0602e4223942724a23f348ef8fd48e07018c377c0570e26202437f87b68747019c12e935907861b6c04380ad02e603fc078802f005a01cc188925f270203d402b80830dde0e8c05c46ef801a05bc9ac853300c6015c38988090dfe1bbc30688991d691bbe38b87fd0e4a018c02b8fc90272133c2ed83d68747114c22a928682bf0c4c76640f580ce01cc006816f04ba4d641e1925f062223441e186db010e02b40b980ff27020efc96b8057074603d47af8ec1010200e405c871310121bfc03683e51fa225e42b740f58db6021c056817301e2497c9c0800d02de015c041853301721c5c3fe872501ea4c2c2b940f5a702015c04180b90e26202437f800d02de1b6c04380ad02e603fc93d817508c225e407a815f0c1a1ee21d1c3c30db6021c056817301e2497c1df92d7001a05bc02b83a3010602e438b87fd0e4a14cc377860d27a604e2377c0571d923da2299c7911de50e8e02b8f5f1dd23f5404084dd16590976033825d010e497c36d80ad02e600b436c86db0a650976006934082b3022400680570db21b6c13a81c724ce088c03486f707ca25e2033c06726f60564033825d24be1b6433485d312fd0976006932b1e090566033937b00ce0564039825c8603003405686970d420c040344311815a4a4c9f2425d8db6021c0568173004200b492f83bf0d2e1b6435086690cca033413a85bb019e19dc12e83018ae64ab42b7425da816003403488d700ae020c228800f1ec63d149ee8f7c82b3019c0068f0726f601cc0068efb001a3bdc11b837b001a05bc36c8665265219dc78483e528060fec570406780e6003405680570db21b6c06280c9088e118c237846d02b201a412e8173005a03fc13a82c900ce3dd47dc8ebf010600e405c871310121bfc948806b252a3cfa033c0730db60314056825d02e600b406480670baa08aa164d393277a3d4207ac15900ae3ad47b1803927dd019e36d86d9018a02b4039825d02e600b413a80ff24be0034237806908c60564223805728161bb404080b90e26202437f80f500ce3de47a092911d8103d60ac8f451d8a4a447be406786f6111c039940b001a11bc034846302b2015c36d86d9018a02b412e8173005a09d492f80ff0dda020405c87170ffa1e2c34b86a108da141493d816f07ca03d43818067078a16ec9d3817908420d54164825b252606f49378eaa84bb0034237806908c6056423684470182031402b8efb1e0e3c2478282a50106019c007841b083a10842dd8f031d0e013c052827706d60b22039c00d02de02b402b86d90db601cc12e8eff1c823e840438173267600bc1808081055a18347c9920d08323e3c223845d08ce05647cb8f9d07ca063c4e2430187f2097603980ad0dba1b6412e831126b20c0439383c308e6022c20a8419282a5152188c25d001a02b436c86db06220e8c045920d08323c14017817287470c4403993b504ba02b418083a2895b4a4c74843a3801a05bc05680570db21b6c7828f0d1dee3c1c1e1806501061154044935526c209c49dc943f1dea3a1c06680691e16072411980d1059e1b8c93383158c8a2cca188c073276a097400680ad00ae1b6436d89730ae6133c4c583f50116105420c841b006200bc1b9838124763c0c7868ef7260600f41f08459079a1e1c3c4878f1012202c3dd87810dde1d041d183a104ea00340b7858b00ae4aa477c81cd258e)) (q (ReplayFast.packedGroup 6 0x21c36d819502e600b459f807902b2025e04b8e4082b3497c12a825c817300bc00c83b880f3019c0ca927b01d6054c0b780791f263d5430681b526c63e8203cc6db010e06540b98019004203ac92f807904b902b602f807880e7011c127406780ce00347278eff028a0c34766406780ce00340568e63049a02b403380731eda4d647aa8f930dba1b640af8fa10c1a02e478b829904f208ec54940b9801a398c0728063257101ce0068e6304e6092403180e50dba4d64039927d053902b603380ad049a02e2056c35500ce02e40ac814502be0c4405683f9a7123ba2188c30d1de5057e03185d504510566188837081730d54198831100ce4d6400686db1cbe02e41b8815906d630d20acc00d02b2479205cc00d1cbe39bc36e8e7f0172477c342815e8623019c031831126b20d541fc824904e61b74039829d008a4bd2039c24901d6018c1708073003608921fcc331001a1b6436d8e6f279639fa1aac06726b2003472d8145270a3b5a039c24901d6018c039822886234c5c0334301832e0332139c249248d09c6091868e82c711b49c7406780ce3bdc1858efe80cf019c79c800d1cc605149a740ad8db21b6c19880ac82bf003436c86db1cb639cc198860d267903e623585ea80cf019ca0340b9801a396c8f293c51cf5019e033853504e501ce2fa807880d31c6405c406780ce01a477f8ef7032e057a034c06901f2019a034c0691e8201cca23406980ce066c03440ad8c1a4992034c07302c601a41df806701861b6436d80ad04ea0d5412e40ad815a1bb20b1d3a100cd01a6033806901f3065c1884097861e3ce2034c06703361a5c034806701964e7c34f85eb017e031c0b1840e80d3019c0348f41032e511a034c067033601cc03380cb273e025c0349361061a1052039c19700cd01a60398f6880cf003436c86db00ce022413a806906aa393a034c6db00ce1b640448275001a01a41aa8e6280d301fc03486db00ce1b640448275004609c413b936126aa062407c83a306020d56073802300360d52180c00d060239ba1d1c0ef25d90c060068e7f08aa395c02d83f881f3062403f80690db6019c36c808904ea008c07c83010902235c9b080890db21b6c138827704ea1a5c34f85eb2592071c12c83ff07461b7422083131dda3a1477384210f4a16fc1a98d8a87ff01fc7798fe30f064e547e480f708310c0636d80670db2022413a802326aa4d84138827700d201fc0c483ff01ce1a5c34f85eb060203321ffd2d72592003473783f90902103a07cc06925ae4b2436d80670db2022413a802304e209dc9b0935501f212040a283fe890303bc23080cc81f301a436d80670db2022413a80f9081f1a5c34f85eb001a395c73f8e6b23ca3f0473d40698db6019c36c808904ea0034240846f08da01a477f8e4f1dee03e40af406980ce1204236846f0dba4d8420784410db61b64044827504b2003434b86a100d2398c7c98f970e223e747c780f9084214dc76f850509ba35b2240c6db0db2022413a802327721992034c07f00d2103c36c806701121b6c138827704ea4d849aa92c926fe50bc1ff80f911ae4dfc9cf80c1259201fc9b0840f0db61b640448275038e008c00d827104ee4d5420a80f7090214dc94b817889033f7c7e28f2b1d5610661bd80410842035404a801327221c3a20ac6dd08821b6c9f48eed1d0a108462983531af50ffe00683f91cdd03e601680230d2e1a8407c813c87f3003472b8e731ca63914157804108420354148d35d0129019e34f86970db21b6c033806927b606240c3938d1f263ce47aa8fa11dbe4b9c30685eb1f1e0a442df815d190901a61fc8eff26fe01a21fcd37f2719019e033831104370c2c1d140ad815a4c8c9e2821a87ef0d4450143a3861a3b5212ec00d1cae0c4c725409786621a5c3508505012e14dc12e8fee86ab095403c4311a69e3ce204bc1790386025a056d3e90a6e0c4c7a54097a4de1de2033c09700ce4f6c0a280ac8603058c238425d8c1a50920b1c2550d06490c30140ad801a1a7c34b86d90db6395c7318e6f1cfe0cc43068c7123ca4b9c2f594211cd5019e9cf800d260211bc00680ad00ce051473d40ad801a4baa033c46d2592111c04b80672552058c40587150f1202e40a2853708da4b242378447081e003436d8e631ce639ac198837b18ee02b463681470b0902b62ab80ac82c7111c0a287990e8e1cac29b800d1fae398a07cc14909f502b624083c4812f003497940739ed61a7c34b8f5d0bd61bcc9d1406780ce0aac1548f3880cf23547aa400da4da003405680570db21b6c03980671dfe3db4720808724be05cc188802d005e03c404b8f93241a106420b8f8f088e11a422e846708360fe413a92531f423e74040818f07fe02e204bc00d00ce390477f86db010e02b40b98021005a01cc188933b02de020c04b8f3926b23d54164860d1f4202ac07c818f1f3a0566237937a81f3015c37780b88157111c228938f1f1d025e041800d00ce390477f86db010e02b40b980ff1d7249ec0ba807306224cec7b692910e02202c3868097031e3e7432692931d2e1084049409780e6019c7b6800d1c823bfc36d8087015a05cc07f8eb906224a4437f88090e421c4c151808301e2015c05c8139088e114c26785731f39019e039800d015a015c36c80670116483404b9359059203d407c80ab016a) (q (ReplayFast.packedGroup 6 0x82c1834eab840a0c1a752c9bf0d6e24a4369884b0a0e1464289894f12c23a6e25884c89d2f26fc749c6b70da5212e42589749d1f38243704e8b875616e2743c6151365212e2a0853d10953a1628c89289097212c4a74e7f8d661b8273dc9b30c27191c3094e778b22188a3d0c7250f41212e092884a9ce71acc6ef42738d5e09ca737c12f099539ae2ca85930065399e34c85b89cc7253c0ddc53d12e906b60dd81ad0199397e09883049cb704942644e57857a0a0a729c53f12e9186630c86e09c9f1abc37043398ede0ce2725d22f129d391613483429c830bbc1a14e098c6218ec4d989a70c2b020c04086149c0b04c41834e0190061f6a6fdc2cd06e137e604180810c6a18b44d389b30c2b162c30a4de383d222e26efc6330dc137361a0929e8013016c3c792cf24d64b5400482229b97020c22a87669b1702149224c9180320842646d2cd0b89321e74f9315282d32161e38c778ac601ba639c19b243931c635986af042d31be2cb862298cf00f41f083c70ac601b262bd0b30b7e42aa62ac0450145314e33d84630cc5311631f8442986b09449ba4ba98cf20b8a5a6c10b05de05aa549c0e700922a4a404c213042a0bc418147c78c5e20222f1c27903961f1a12ec59f04b917762ee85e30d552cfe1c583890d552cce22f83d4957b12c42634ab986de4ce2549c2550159297e23683d4939319fc37047fd80c21ff24e2c7090e3212324c5c6310c510b2615481cd0102016c8f8874b059125fe33c82e08603018418046818d021b824bec2930dc125e60d391fa92e7165c31449078c6e1b8246bc0fd0279235601c806a91a3068c0309326913316ec1ea4811808e02b2406c3830771202e23786669013164431448058c5a18a23fec1a301991fee23583d28ff316ec33347f585d60cca3f9c4f507a51fa633e86e08fcf0dfc27283d28fcb00c41db47e187de25da3eec6ad0dc11f5e3b393de8fa707343a282c98592098a3e8d31d00dd1f36236856c8f8f0a84986825e8f8b16d41dc47bf81ba02b23dec32f06d20d7a3ddd31d12ed1ee698e806a8f6f16d410947b581c610ec05247ad8b6a0e161bf83b887070e141c186aa852b028414a86e08f5303b424e47a58b661b823cfd2cb078d1e661f29166852301f4148479780b6499a2ebc0650bad003e228800e8def017437b4795856a32323c9c08327151e46041936a8f17114c962478781d60b921d1c06507451e0e22593fe8f0301f4a04477f85524bc2037c05700dd01ae02b806a80e3015c038406d80ae01b204ac07d0129097e040825e82c301fc0b0416580fe05921e4c05d07910f1e02e83c68807020c20143c580ba0f121e6c05d07990f2e02e83ca8447016c111413980b204e2200c083080110160418404812701f404942638102098a203c083080d098604082608ef720143fc4779900a1f423bbc8050f591da640287688edb20143e2474f901a1d3a009c7fd00251d9e40493c28dd72024375475590121f823a9c8090f2d064e3bf81928e8f1dfc3bb47418efe1d9a39fc77f0ea91cee3df87bc8e731efc3ca47378fe61f72399c7f30fa51cae3f987928e4f1fcc3e346f190221bc2392c8110fad1c8640887cc8e371dec3f447198ef61ea238bc7bb0fcd1c563dd87388e271f943b6471190161cda345c7fb0d151bc63fa868a8a9f1ed42a741938e66064a009c6f100251bae37580128e1f117c39f470d8d9a48d2381c06523b11bce07691f48823022c20840a9810a02a2052c08501490c163598304844b018c11244138116104a20bc08b082d189636c86248457018c115422780c6089a114c063045109d6044827484db0224136426f811209ba1a2c6db0689132635884c88c531b6431443d580ca0f5209ec0610279028e04280a28143021405040a7810a029a2dcc6af0b71133635884cc898f1ac426344cb8d62132a313c6d90c4d18ae36c862a8c471b6431143038d660c0a183c6b3060d0d2636d834886871b6c1a1416d810e05b20b5c08702d505c6043817087af01941eb43d980ca0f621e9c06507a51bbe1fa80788ddb003498d46d78d66481a347c3872405197e07491ec8ca3018c8e3464d801a39fa29ac00d1cf514ce0068e76895b00347394419801a39ba20ac00d1cd5103e0068e6687ff003472f43fd801a396a1fcc00d1cad0f6e0068e5286af00347224355801a393a188c00d1cc50b26197835e84e718ec370425d8b3a00ca127c6310dc1086e3f9875282f7035c94841798c7e0a620b9d2b50e8d05be2c184a282c701941ed40ab81da127a04bc235047240ca048c00d1c960c3c72b4079a4fe00fa033c77b0f3d00fe033925f07f2019c0a9816f00f2021c00686db01060654949927b02e605d40bd802d004205e47208e631eda3a5c75c805901ca034c01f809726b23d54306827b1f4202440b180ab0e1e03341158f8f0ffa11bc2dd878b258a3e7204bc06702f2054c04b417980ce497c03c8371032a4a4c93d817b02a605bc0bc83fd07f6086c9ac82c9061a1b749ac829b01061b6c76d8eaf1d0a3b5c1b5803f01a609ec1278b5d168a0d5c148421b80ce497c10d424fa6b21b6402e89071dce058c299407980ce054c03c825d169a0924127425d80f2018c03380870db606540b9802d0449093e03c9359001a39bc72d93170c1a39fa0acc0870342120203cc06702a6) (ReplayFast.packedGroup 6 0x15c47f585ff0f5e459c81391610d0645141208fd68f5f269406380c90ae23fac2fc85ff0b76141c7f78f250d0614b43d74fef80ca017c82a91b104723f5a7f5c5bb019202f403280630946199c8b391b10b7e46f24d2c0c9018e14b42938571019202f40318061004a00547e284a30be617e4493894d134a0ee41ce915b061e43f27e2c06300c23f127f3c52d1fa13f8e032806300c2440c18791609fbf087c4934fdb8c7a082c725ce4b24153f5e43783c110d13f561e08875873a4552436c06310da090411f911890db018c02f90190476402a3d7c025002a0ee402f8fd50f5e25344d28877073a08d411c902e8f5f017c3d785bf078221bc11a823920711ebe7eb886f10da21d4254839d24560fc439587ae9faf019402f8235047240c27eac06500be21a44938235047240e42df90309fa3246c2a189229f9b150c4a34fc990e6150c4364fc5a2ce0c3c8834f25819202f4792478d8036089238ec7050f1a0f9438e4fc186d608d41654fbd85461e5a7dcc6f704453ede1ba83df07893ece0e48faf8562088a7d5c4870fa31f443d34fa5a40a0f527cec5db1dcd3e6e0e9828b04de18b41704f97818219a27c9c38108213e2e91982248f3b100c32987170f39059629b81649f130e3c3554f8583a609ba7c0c6b323a13df60318227005203327bcc6db0dc13dd61ce8f718b16168a7b6c39b0b453dae0cc8f488f43191c2c587a10c1d3da6179812106093d9e322858d0c1d3d8e31f809f053525ce045808912e53d7e31e86e09ebb1db43f74f55810a022431e820b05393d460a583069e9f18348a34f4b861a446a7a2d0f70616438a7a0d0f71e7f0c3c8a94f399182044c42c4f35a1ae0c3c88e4f3183ca16aa797c47b0cdd3cae87a830f22a13c9633b84a292e314bc90f45238a4637e241ec83d036a3c942a081c312e13c960e188429e4347343734f17811602243e380850056005c3188f169e3f0d4c4a0483d836a151c29d883c9e3718a4315862d0ccd3c2e31b8f0a9e2f0ee422147658e4e1d9278ac51d1d353c4632b871723e13c2e045808509261102779c58b0b4900de01b806a906b20d4779802701863c2c09e45cb8b961aaa785d22910b215044c24f098e6e1dd248cc34d06a6246277ac1fd053920d601380c31dea04f478485211de63c2c29e88349e171504784c02701863bd409e85251de620f42a389709deb030c013813d1de604fc74d8ef51292152c41e4f03a18205dc8524ef59de63bd40e18ef30a8214ec4214eff8946110277ac5411de93bee01380170d661ac409a4ef5864220b2779c085010e04fc0c14ef183a6089a776c6350dc12bf60e78243044d2bc602780a483b72bf4578839b15b907660ec81db0d553ba604082a123e13b9e0e78247044d3b8e22a837b0b7e0f3276fc5bf079503de07b8b2c9db7020c22987669daf049c1834ed5833e0d040b54ed18d7e1b9a766c0eb253910ce21986e09d7f03ac0cd80cc9d7311b41ec4e8f8d06117c24f480f901e1ffa743c58b0b51203602a880c8843108420e90689d0b19c437d88069cf703b406f906e98ef112c1f28c7707951c2e29b84008127179c115400788aa183415680d50842024c38587450ea6100c20280070022372c0ae82629cc7183432a4e09a41a140c31886249bc7042c91c4b2d80b22cb24dfc0c10cc905ce15082c502e64d1a4ddc5b90c7618f405449b78542072c13c825e936719b416549a7833a041409e499389ca25d623583d8850711941414961833e0d041af494f868209b24a0c25b0c8e45ca494c30d21bd22e62c485a4912f171443cc7210f81212e0918302903f04ac181474d8d3a0c0a215c6470dcd06ee0dd8975085614ec4c9442b909626ec4ba85291d710ef631686e085070e1c1ea41bb83760a0c44b41bb8856212c4dd86ad077a269c31e86e103761a84263894e877b24a442589bb0d5a020c03e874d0dc218fc31c8633128226dc4d9839b07790a0e494842b0506269c3a688b900fa020426386a91d7e1ecc10d8e8f1bc60a123a6c42b12521a8440f84c7073a253a141c84b13761ab44df808300fa02042fc85fd136e21e415d82830e9a1c9473d8e84917338244a74751898e1a6c90f442b885606ec4a783ab134e1d4444b863f0726212c4dd86ad0dc2207e36c89b30b1618543d0c5a30eda1f6a3a8c42b12c2398c0298393021e207c03d83ab074a269c3a888b9024200cc1788e8f0e9a1e8439286d91d0d3a3e03e8081050a394e0ef920a8f43212c4dd86ad0e9a1c94747475180fa02040f482850ea21d8c3b682fd0d1216a2215ce5312810ef623d86150f4210aa1d9c3b3003a0ef2764c43109353ade21a83bc9d4b038c0524e4b8d4e16e24b0c9611cc538262a489411c9618c4704863b13661f6c4d3858b0eda3a5e1ce85a29d0b184c75b4df98d9a487a4b0c4c90d36212c90f89ba9097212c742894f1bf2141c26484b11252144c4b04e859d0a37e66fc88011d2d37e675289a70fb23a1c76487d91bf21b64725c9750a7a392a765c2ef068d3b2675286d10c013afe4df807f0106129c258897512c214e62ad85389d4b212c75288011ca6250475f87d91cf6393a75fcebf12ea0eac75c4ec5869e0cda73dc9bf0106020431a862f1cf626da760c20b06093afe35084cb1cc53ae629e894e9d6f26cc75ac6d90dc13abe17783029d5b)))) (q (q (ReplayFast.packedGroup 6 0x15542ab8d8c9a2b144428d8d14897312e435552d380aa0ee2966c0db0fad4b2e1918ad2a58f06540b652c588d21a125d5cbab06462a62961c6451b754b061e085c28c2f163432786169aab191c8e74d4f9a9e355295fc64724814aee18c8cfca5731cdc40b86e6a56b0ebc10685b8a55b2a040898dc2a557192476852a9875e111294fce21064e33ba94dc31d1c414a6670086b8a52f145428b8d4ca52b0e74743529385a60dc2948c1d304e949ee28a85170a1234ca93ccbbf064230aa915d3430dcd481645183211179480628a851717a93fde1908bd49f5703647d5479d88aa1e727e0c6bf1fed1c7606c871c854b0a947e049b381b626ca63bc0d918ed003e06c800ea38f18cc8e3505980824162883c05b220d05960c581649dbf116476f4e8f81de3a3a61ac0ef186914e625785388f2b190c3ca479388aa1e4a3c8c4510f211e2e02e878a9e1b01549154f0788924812782c1a123d13be60d383648f0303443c0400d801a480277bc07f0db2020c783920d1e0a020477c93591dee4dbc786869f0d2e49ea0b8c6db02e200bc36c92790196505c0cf803ea50f1b6401280c9282e4a1692b803e9cef18bc73b51bf834247d2860c5cf237d1efe28f90c0808b01143df527d8a76151449d428f8c3610dc147927d014a006c137527f8b7e3ee293ec0c104de00c4209527b8b7e17ac0dd47e788d61f9a937c1e9050949b6294921ea4cf1fb4338526583ca22e292fc02d0032085a929c0d71f71494617783448487090c923524f81c6029a926c4690c3e198a7dcc32d1f71445e0288134946f14f42a58549146d3c0e7819116928723044d688591286044c1cf8ebaa48b353ca0e8d529a9f19243238d4ea4870d1c1439210a46f0e7c1ce8adaa46b13b491b4c559eba19c206ec0dd18a948ae12882870b6a074410a521d81aa113c14843838d560e0c90dc59b0065473e35b91cf0dc9481e1bf8702a40b0ddc20e8400a4070d1c1b351f78ba6297a8fac10d247147a6233856ea3cf18c42ce840d0c45479607591d985ba321417251c983460d928e3c2690531225e2c488b90c92225a8dfc6990d221a7c352824b2466089a8dbc7110e79459e02780a0928f459c4a58511128d459e28b850d12b93ebe2df8faea1fb018487e83e107ca43ea8b0c6930d1a14125a6c1c91699456e2be856aa2a34d1c3a58ee8a28b018403284fd0192031c2b7511b873a142c8d2510b8d4a132a883c07d0546034c9f550fd80c2017c7ff90c587ba400a85dc63b0c01416613f8094a0971bd4245500984b647227fbc6490b853fd632483511da13fce354869d0a093f9e1e0915e9fbf035c11b82a30ece2cb437f800100d53f467dd83eb1f453f260e687969f8b0aa49744fbd87be40c2642c6390dc12d361178fbc93531ac435783b892a31bbc20c491f87ca441a48dc0bd0cfe182431e82e0915716242d147c5804a00543e247af80160f323d5c63f013e111207bc18701ed1c4e0f485aa852b1c4c48f85070f5e0a542fb85ff0bfa14b429388ab08fe252c4ae898d132212a41ce85892456168c3e187aa9157009400a83b900ca018c0308951135226d44b1839d078243e41879154852b247c2968713052a247c3d7806500c6009400a8fc9063e23ec475847f0a4e242c47785f30bf224141dc89010782087c43a482f863e21a2389cfe7123d0cb6008800319090a5648f852d052a053448f4295852a247c3d78025002a3f447ef83b90bfa17bc2fc85270e2611fc19689508e270194031805f12ba21cc4c883c1217608e47fb432d8a86265a14ac3690f5e0a540da832d1fa200343d786ad00ca018c1f283eb21fa4552196c03901b21b440328061004a005411c806b0e0a1c4c196830f1f8a0ee441783e507d643e2417c91b022620ba14ac91f0d5a031c7fa891b0a4e06d4417811311560c0c18386a3169a412c05e806300be00548048177052a3fca825c0c9018e018402f830f0ae2401a7fac91f0a4e3fd406480c700ca018c02f8025002a15c4828902720960ee42fe85ef0bf216d4333901520b208c42df88769feb1ebc06480c700ca017c1ee857120a13f7e0328fdf07ca0fac8624fdf80ca017c7fb83dd1fe93f162fe8fdf1f8a21ca87ed0fd0dc1440e37f9283078943f601280150b620ee27ebcf5f042d247e48f806300c23f5c7f7d1091fd70c3c8b44fc58bf221a423f8880923f01940308feb123e21cc7eb84fd10de143c434491f8f5e3f5c90f806100ca13f406486cb0bfe199c48f8fc51fde0fbc49789270c9224d248fc91f07c63f8a86fc151024647da7f5c7af00ca018c0308fd709fa43f486f91611fd6438287ec06100ca13f402f823920a23f141f1891e9fbf17bc2fc8fdf214a11fc10f89b498cf0dd463350c18d9a430286fc06500c6017c1f183ef203d435e86b85090a2a247a86bc9230a1625727efc5ef1fbd4306032806109621402852c21f132140ce4c8821f10e53f16032806100be415c80384d920a11ebe3d7806300c2017c7eb8fc5200e0c3c8134fc58f5e3f1490f4fef80ca01848df91b709b2442a7f5c4d9123d3f163d78fd700c2019427e80c9017a1b2c7f58fef0bfe128c7e24fef90de21a443b83c11fc53fae06480bd00c608e41209167275e45127ebc0c9018e37e42b849a5819202f4251863709391ebe29389a50192031c032806300be) (q (ReplayFast.packedGroup 6 0x365aa17c3a70b714dae190936aa85b16540fa85b8a553483427d409d8c760274954542b8d861b9aa14cdad0a363492a13c2bb0501509618d8b00a723509465f5201a4022f5460a851517d94806a1392012721509e5e6851917c9509628d8c98a843150c29e8cdca83f0c6418d8ad6a4f70c9c1948ac69dff021404580bb018a3bfa68ad42124f63454a0f4d9d8a763672a10d427284a5082a13cd8f1b56144c68c54258a1a1464694542380c2017c0a854219a92142c6ea541f9b26143c691541d824a506e2969409a81213229d2c1b315e2060a9a9cc090a222fc29a0c58d0c8a1842262c4c505de473e0988302a37b46f4605855317f91316a0284c51dd946f62ab855517e142a69a98bc09ddb35dc9f84d83a74a2f0a6bbc5450a762f626bac545196d35c617a82f7006535be0438085030535b69a084429a231abc77644c5898a488c2b444c59ae242a41d58d6f239e35d4727849b0a7615142624939a446373a262c3b107520eac35786db1af235dc49c893d1a22360c323847f1ada155c28791bd23721984262858f0d9650741c14d75a1520eac6ba8d6ea153507c8e78d6f1c9e50148548d750c8e506c2ab86c10dca205c37d85450cde11fc688541ba7fe506c2a28d6ca83f14ec6b751cf9ade393ca02853b1aea42a432394210a8a473c288941ea843155c2a2941fa44635b2854c5451aed36062ab8ccc9adf35bc6b8d4051af535be36d8e4f1b0235bc6f6864721520eac6b88d3708f6507c9858deea83f19bc3f788031d26144c9118dc8a1530c74a008dee884f109c21190a89adf35bc18e83ab0db64ffc985c5b10fb9360e1d883a90d5e1b6c258930b0a3e3a6c08f8d830d9a00cc17a86aa9b0716542c78fa49adf360418e8e4f280a360c323853f27fe506c6b7855b0d8212bc372881505d21dec2c685ef1afd37ae15e86709b0714fc6c14d819b0237aaa0ec2f70d553606a028d80a83712c428f84c6a82b19243375413863a4fe2a08c55b0dc950062969400a81f366ca0754058d5e50126cdc5430a76366aa07d3bd1b4d0e0e36d803305ea0e0aa06c3c11f81502e23f86bf0c92155c90954098d3648c2a03c381082d4c2e258930a9b0314fc6c054058c763de2a01c74f10012c5658a8c049aeb151429d8d74a80304942664a8f83d2079c5474cf5863233d2985c51f26154ffe9ff853f0a7636129ffcdef0a8a35e29fecdf50a76384a9fcc31919e54fde2ad85551ba94fd618c8ce6a7e74fcc6f7854114d54fce29d854714c14fc65ed93ef8a7e2ffa9f6c53b18054fa6605853b182d4f9e1378346a7cb300429d8c0ca7c70c845e14d879b0e27dc2a08bfe9b0f14ec2a389f49af7361c29d85451af537c609284ca9b0f361c29f8df099634f8c658853f19b94f8e29d8545195d4f868e986d2a7bf285429d8a16a7bb1ac49e7c6371ef116a63b1876d05fa4f3c2d453db8726132a9ecc54710a94f5e679854714414f560948032a7a71b3c35553d18a5616129e7c393021e132a9c3d3871482151453553878a9a151c6c24a3ba70e15142a38a3aa70f35f42a68a62a4d349a45ed854d13ed49a62a2854713e10e3e31a838e9da3193c9c392691da14f365b9853b16e92916522853b0a82291a522cd970a8e29129e5ccbd0a7632fa9e3c53f19594f166cf853b1b554f0e31b87dca78318e47bc4e4f8c6a393a9ddc54b27754efe2f585f504494ef629e85431bd54eee29e854314b54ede29e93b6a773193c35f86e4a76f15245ec53b1a75e4ec49d9c5430a7a37ba9d8c5430a7a0c9c66e53af8a7a150c5ff53ad8a7a15242a18d70a75314f42a18df0a74f0c9c67a53a586562aca9d1c6cd0d554e862a48a40952f079c54b539f8aae1b929ccc2e90d8e1bc29cbc21f078244f29cac58d0c9e4b029c9c2d706e14e4628d8bc6a71f0b5c342538d8926161216cc2d90199358e2a68d62a717152451d4a0f8a92283a7c4c38d1f114e261938b56871f00c400e838ea70f1634327860ea70b03bc16e538388d203321c7c38f070216e42fd8210a7030ed42dc4a35a7024e0c51a8545148d4e0e2a3854d1ac14e062a485430a9628e29bfca4f0a9a35a29beccad0a9a28429bdd31717da0c646645317863a4c5a3b2c76505f94de61948acca6ab0c9c9aa537581c6028a9b8c5a323a63a4a9b7c4730b094db619089eca6d70c8c54d5369864a2bda9b0c32915894b1622e92c4a6bf4d64373535d88ba104a9adc64f1da24d661a58370a6ab0c9458c5353863e2ac227ec13f09f94d3e36585eaa69b0304a0b53458d0a0b443025299a5323d9a9a0d41708ba111295dc31d25754cf606583649cdf0eb4737533b8fb61db47b85205a40a0c6499bc31d121d4cc60168274a603032c980532fa4522fca996c32b15414cae193832915b14ca600e821699f70c8467d5323859a0a7a98fc4b700654c6e1908bbaa6331b0c1a886e6a62f0c845d8531586422ee2987c321176d4c360d480cc9c9f1b6c727530b8d9a13ea984c2310b894c0e234930184ea00c4a0b52e5a5ca2f8a97ec5170a32352a97dc5170a32351297cc5170a32351a97bc64924814bd607684a2a5e711a433252f187be170a976c7d925d71fb433752e988fe19ba973c6bf0c921b92972c53b17c94b866de86491b6d3546323864f1aa10a4606a8290a5af191c3278e189b73191c3278db89b1b) (ReplayFast.packedGroup 6 0x373e3b5803e991f11bc3344c3f80b63f7a00fc09f2656501c00f4c2d86a630fa54cc5571b9d007e31a801f0532011435789510dc1007e31a86af003e032c6164337864e0cac54c4099869e1ba49a18336803f021404c932b003e4c32644cc8f0c9e32229aad355290d4cae31a941e985b0d8c01f86e0930f26844c3855312cd2cd6616932b166a0c946865429830606a491c52fd9b8e480419392011b8e52349aa83250a2a2bb26aecd5d25fa50a2a4cd48d1991525e04f8440a92b048c1835493869e48ac19b5391a4020c646e3cdc71952332428a8cf29b8f4e4428c8517193d35766ae8dc70a2a38a2a48c34f0665523e1a98c30a91b2c041928bec8ed31da440a548b83664c326c1c14d030530b66c18c2ca9132acc18c8ad8a6f30c8c5595355a6aa4de46795487982a2a9c1958bb6a83f1abc75a50a9a6d6507c854536b863a4daaa42c6af286d520e18e88c2a86f18cc75a53f98c8e484a9f8c441190e10248ff53e590261f0c7b84be186322f8287dcc990a2632ea217c42f0dc13ffe87d8fff07ca43e29eec0bf06c94e9e0f481e715294e2634e921ea62b0dfc1eb52eb8b16183a759c4691d654ba629e8ce2977b0c8418e8bbca5835204905529f8642338a255c4ab09523332742c6471d0a3a4a94dc321198d24e61cf8938a39f14f45f64e5b8c8a4b025f7cccb06322fba6aacba103d230aa608c7c325d51bc637888bc97cb06dc17b4939873a344a378c319121d131624a848f01990bde17b84c512721bc47098be5098a0bdc37889391c2630446068327036a33aa608d1cf05ee24e42628b871b452f96177831d181924e65f282ef12720bdc2628c1097cb24e417b84c517ca304618e93e497cb473c17b84c528c52f8e2a18cc093030c7498a493985ee1bc426293fc85ef1bc449c82ef13020bdc94d8c1085ef24e43548be505ee141c72d42f797c60c7417b4be385ee2f944c0893905de355460b42f78de2260449c86a917ca266c4cf82f705ea2f8c9ff4be597ca0c744c0893905de5112737c1e90eca3a1a4c0c1b5130224e41778d778a7650d24c0c6f112722f9435482f705ea14ec9ff898513022f8e7378033074a37c249cc1b517c624e4378929f1aee488c9748be312724e249748be3274e07a419391c50d6e36329d3d2e917c624e49d353538d9e1aac90dc59924354ba6378893927f22f8a6bbc1b517ca2f8c49c832725d12f8e49c943717c6473c6084be3a86e2f8c49c948326a650dc49c948317c635dc6aad22317fe2fcc2ad8d5518264f749f85353a4464d4aa41d1cf286f212c49c9444a6a72fcc2898bcc9aef35dc49c91cf182d36761d284ca9aef24e49d44be392721bc45f18c148f6300c410a44e18f6213825f1d1cf17c924e629d8d77244624e4a1f884b063a2f8c28b8c051d2620043e18f75179535de49c884b0de2367418e9353180a302c8de8d55180e4f746bb4d9d9272212c18e9460927314ec5f286f112722f94378884b1716380c6e79483181207a42ab86c10b161ac41748d9d286e4ffc9e78e069273133c49c4d9d902620546ce87f6a9071bc4705548183e6080c019547f86422b2aa3ec321158d51ee18e8ab2a7c70c749f15477985a0c64686533ba67632da5f2cbe528ed51e631b8444a8ef1bc49e254759c26150c6d95473a4ea22e2a37d3f9182950d6190831d1769309e18c8c26a7eb0c64615533b86322f7a8e9d3f5181145461908cc49e434ceca344de7854245426e4c0db0cda0a9c9824d9784b20a026c6c6d323a63bca5f2c6f127652a5e0f48a968de313146c686f117ca50746d14be58de236342628b878a7a379a3afcf210fd51bc66c686f1277a50746d346f1a4521bc4a0e8d5e8de3363491294350de214f43af941d1b1d1d7e6c686db278648942c594350de214f4257855b0ebe5074a378da88ebf363491294350de214f4a0e8be48de32ffc5c38dc903d21b0417486f1283a365a378c58b09521bc43e0875f1d0e130c17e546fa8e62054a1b5435a83a4ea69d48daca79b2e1c29e8b74a5d3337429e8cbea5af1aa4a35496d8a7a25b2713d2d7286a389a6c6d229098a3634a0e94629b1b3634a0e8d9a9b1b50746c64d9d894e16a26c6d2e928ea150c36d8d5f279a36349e186c303d251bc6ce5475a83a50faa39c2e90d921dea9f4c5431b814ba636d93e9244a46f497493c31aed4ba629d8c05180e50dc32388170df64ba45e553e9a7d20bbc1818131287d51c628f8e9aa8df191c372946da5fe3bca54bca9716852dce29d854316e551ae092852d099136062aa8d80a5734ae4a34c58b0c21519e2a18d1aa8cb1cfc3e54d9d8a863672a31c54328c551862a19460a8c714ec6cc54618a762f8aa2fc53b176951762c686c70c8a516e10f85c4a8af1904370456f89fe1404235856ea8a70c645665451818215c23bec6fb0ef948f61fa923ca89b0bbc425544b857a0aec5655449857619c2a23c3f5072610faa22cbe50a7a2ffaa21c55725cd2a361608a8ca87f14ec2a18da0a87b0d941a2543b8d7e34b2a1cc7210fd550d63228e1c898b1314a028d5e9b0b50d46c254378c8e1b0c37254358a8615146b44d859b5615246c2543388ce104a9d6c31919b1357e9d68d5ea76f0c6465452e5a76e4b92a18c18301be02926b0c6470cdd0ed600d80310769357e6b085450a76357a6b0cd610a7e))) (q (ReplayFast.packedGroup 6 0x25b2439c69d107f207ca094587907e0c3481988b5129626444cb88730be226343df899b1246144c35d86d310021f0c2c3883f00ca018c85b85eb0d3a2684407830f09ba207c43a45878b0e1a9c72985a4a16f1efc4cd864324822682819c7bf063a266a4a5c94b0f7e266c18e88b5292a40cc183494b83be20fc3df899b0d76265c439830f063a22d4102898d0b1216943e087270e42201c2e384d90d7123ee43c85c6907f1efc4cd8fd5107e252c28387bf13361aec4cb8873019202f40a68eab060e26340ef88fb132217d449184a30da643f483dc80107264d8247dc3c1124520fe4a587bf13360c7419088b511f6265c43980c7017a01940308021002a05340da90b71d5e0c1c41f816b03fa4344050817720f540ce09591629297018402f81512066252c86b812321c5435e3df899b0042005445a8135064e06d447d503380c2017c0a887bf133604ac7eac31d11691efe3df8fd527ed25b64b6894a9fab3f5414a899710e6019403184dd09ae457c29685fd10eb252c491806500c6009400a898d077221d27eac30f0f7f265c43980c9017a0194030805f004a00542ff85fd0f7e248c25190ff20020fac1f790f9220214b41dc47bf932e21cc2ff80c9017a128c49185f7132217f4012801521fa0f041dc87bf12b9265e191899b045a0194031831b116a48a4491895d132e1a74365881f132240cc4a583c121ae1b548af49978646266c914895d132e248c116806500c6009400a92310be617e44a583b9132240cc7ea898ca90f51a40ef825905313c9620e92ea932f265ca4c85d1290e2634032806300c2017c01280150646266c14a922924623c9449183b912ba252c1ce8fff061e13748aa5487a93217bca435499932e032433350a5856a0dc24cbc997214a521e191899aa14b019403190a5269e1b2c353921f063622d429694139096458e4a590e38a9620fa852c2951342019403180611322192485290e322c613749fbd22912b94eee31e910b0b71251e267894712a614244cd53b59ef20d9a44bc6bf112d1c76225871c93670a9c4d95381813e3112522d3bb14894ad631f92b4a607187c9814e8b8c763a2a82cc0d320b1250e35789428fa70aa43e9479f8b7e1e7c7d7536987d600f403640f780fe03da9b0c7c30b554bf60fe920aa5f703b4993528b83be16aa8b6c52b09910db615e836ca11707f436b4defa5f6347c28d8da6901f203c7494caf8196199200fc5fb003d24f6042808b08851ed61908cb08bcb4e04657854919790b5629e854912790a46a09930e84e31794355401f8c6a007c0da827122da082c2f6829d053e3bc416a908b0f6a0ebc05686d7041618d414f932b083617b413b86af065637bc01694bb0d0619e414180cb088e119c73f923906c614d41ed93b525920d5c256835503160104148508b803e18d4138916d04160a7c7ed86d724160c1c33c85ad05e204c48458e77065549ee20b803ea4a304946b7516d836a42a26f7c4410d024a2c01f4d75832a48e254cd3f7153237ba3dac6350d5e3de43da4d0da94a34325efc4b707211ed631a829d0b7216542c88274865709d414e427184e20cac1c7c131060e0c0c35494b0865709c400f863506560eac221838f0c6a0eac221844508ba51048b6432b836e06d419593551aea15145ef432b865606dc9aa432b8f6a0cac1938545153d1ed62a2936084e317b41384337841e1ed2138c271066d44a6928819928790cde0da8337036e4bf219bc1b5003e521c19b86350926110422283a72252510468843378d5e18d47bc81b526560cdca4c9369294d0cde59a927b066e15249b053698a922f7e9b48bdea94f152465b5361a6c22ebaa43c1b526aa529c0da948726a94f1e12d8280a1f743ec286851919354e0629e93c6a58b2a7428d8aa6a2db18d435787e9088944a616e92c4a24f0ea425984ca89731b3c25c508b8c6a16e4029908aa13b022ca5c5097834e0d12845c635296e4e0213dc27b22da427413e912884f709ec13c827f212d09ee845827b224d52f61a78334a97718d435786830dc2510474f83a708890b7606082dc992300b464854b9870200caa1fd43f188e146462e543f8a2e50faa5bc3810b7152d69888668a96703cc09c42718c6a1abc13886e0a96316d426554af88da141200fc1b5003d52b6306825ea957510401f54a98262393e2658e4b8d520c0a556c52b0999007e7278aad003e021431a86af2152392c02687b5250e1b82a53c543293152961a68c94a9470c8c563854315992ab60188aad003a18d400f85930b72084442586a31cfd460681a917d07c24602556c6350d5e027c55686e10db2105ca50c361007d2ab600f86350b2616e410590a8866f0c9c19b832b155a193c555401f9c9e007aa4fcaed1602145458c401f8bda007a3dad1d716fa1ed2616c351185952765be884aa937526c6644337866e0d3c9204ac195820d3456c549b8a8633caa46cb07064a3362a43c54324f54cb61948ac8a4f749ec9968bb0a87f146c62053a9a87e4ea29abc1090d55373e05f83628f6b0474181401f803e4d5c3da4af1823a00ca3dac01f0c6a1abc3da8381086a2bc406094410dc12df617882f300651ed600f86350d5e2df43da868496fb373c37047b5809e1ed25b2cb65172614545be401f8b6a007a986c46109393f7e81884dd1ff52ad61a883531569) (q (ReplayFast.packedGroup 6 0xa9c92d89b282e7072c13c817294b700bc1db4a478eca1c4a51cc5bb0392088a514c30b21a5247e187891e940b18cc3ee49f7863e0c6c5db49e5834a47724e7c1d304492696232838702c5266e00580110f2d20de31788368e4f0c8418e8bae8d13112424445c396fa00cc08c83028b6f1b6431887dc884f11ec1cd841f8cde3d742d140a993b6285c2e180a90d12107c53585ff14d229943248427056a0b344f28727147218ec3188a6314ce16dc933472794ca109c15a86490e4e299c3178a630b1219c43f687c3200e168a393c41b14ca109c166866b0c1617f4320442786e20d2c9558817134a273a20fc68914ca276c2e180a9142e1c9c53484270c5e18ec5338a3913360ad41b8834b25563b4440b86fb083e50524cdc6490ce21fb43ec8f6707f6296a213c68914ca276c50b85c30152298c2c4872714d219243688c55084e3f3431986310f86279451c85a303d20e7c4fb8a47100704ac18347278c7218d431689e514c6299c32785b71026266a344c9db0bea276c2f889db142e170c0548a290bee109c3188a390c6627945358a6914c61adc1cd847b100619cc15a837106961c9c369937110021a243e187710e2616ac4fb82790dae0ccc50247278bee29ac3938f2490071fb43f787c310061c4c369872713ed3f8e34e920a9f9b1adc3f688130ce23f34373442794d629a453186b714ce191c213863f13ca16dc378c7ed102619c47e6842a8b6f1f0c3ec8ef328d207a412d89f70dae2812213ca6914ce191c5358a630d6e28e432082cd06e20d2c2158813102e1f0c3ec86fb0de102a650b80a91fde27dc2fb8fe28153285c0ef8a65015229a431a8c5514c502a653281df0cd6192485b834b132e4aac53188130c7a18bc103863b0b6e1f645338661147202a42138f66a16f285c12883709fdf077c1028a631fde29ac2fb8a650bfe29a44cb825126b13fbe7f786b7040a298c0ef8e931b1a200453387c30c6216ac51c9007873628a27f7c7271451315645c87c1239a266c53489a1932e3f3462a499b85ae18b49ad8a668b87285c4ed899b1fde27dc35985c304a2268453493930d0a495c3f449a193b6077c1028a631342210c53249a193b6081453181df04a2170c0fe81f31452268453586b7214a291c803864714ce165c85b8624a00f26848038a6aa16f488413650a5873a1464819d3e10b5531563248c551171210e44b830b132d170e321820514c6077c51485c314ca17dc53586b7035e17dc53588430b0e4bec39386d31b1a200453387c30cba16ac6c583930736111451c47278a0e14642898a4714a604ac74d45c38b8629a416b939313420d2c8198a6a8b871afc2c488b90f821c842e187c30fda1c9c403866f0ce20f8c15a86b9134229aa7f7c99b1fde285a819c5890d6e1b9c9208813102a1f0c3bc92f10b4d3fbe7f78fe2a00f1adc9af8813102a205c3e188030df616ac36983e90cdd3fbe4ed82510d5a0dc492b86e09337285c4ed899b14d60c744fb8feb860e04ac5224fe3863a29aa7eac733102d3f361a590a49e4b0c744fb499b9336273e2fe8a629337266c2fb8a650b121afc32489cf056a19c43f787eb0ef247342e28c2386164aaa4e7c5f714ca269440b93592555269632485890e4e1ccc37d85a31f8219bc1ee8a28934317dc53283710696265c4cdc5ff14d1265e95592ff1171264618e8aaa931b036c226925c92db162c3938737290e16924b3c76f0669183e976860e92bb47fc954495980aa42724a3c2a324a5248ea44831b063e2f0a47acd030632308a459cc7308be13ea458c195010e03b495843c381b60f0a0d5c057035521d6228837b078920fe30f8664906f164431247998a7623d22e4c21f0b911bc63378f251ee1136e3cc86f109b6141c06480c70ae2161c18e88369043151c41048379186155c41f47998de20c7445946f18de225942c384db0a5a3f32378c5870f321bc40da93d88f33136c2c382950a5a155c4ae44db80c2017c0a8883709b6259c3cc858710ea144491889ce90eb0324063857100c6018445a8fee906f25b426dc0c9018e15c42c384db106e155c14a894700c244240318fea906f008400a84db026a161c3cc88b310ea20dc4584875852a259441bc327036a23ba26dc4db12b204942a0883689b722d414a80c9018e15c42c3806309b621d449184d91fd5248e030898d2211136e360858700ca018c0308511236645a488484db1245263628789309163487c45849878b0e243c14a86cd11de155c48a47bf88b207243cf47998f7e0c743cc416b836a05aa418c5430a8e20c24b6c58712bb150c4ab494b8c16198a26fc4a909bd1efe2c387bf1166230c2ab80c9018e15c43cc8511107f20fc4074923907e48b418784e0923f0c348a548b5916a161a439c06500c6018487b90db0b7e43ba3ccc7bf0b0e21cc4d28799116b261c2ab855512b122c64e7855712c91e6606480c70ae2161c031805f052a273c4b2893110ea22c41878799204d22c6030805f123e401a439c0c9018e15c42c38873139e25942ab868d018e018c030883f276a3caa43ac5571fc521ce94387dc907f018c0308825861a0c2c87047bf8b0e1b343df882524464f62412c7bf063a161c911854710491efe36685870f7e150c4a947bf863a161c2a188b08b0f1efc4cd8fd50b0e2574032806110e620fc35485010a42) (ReplayFast.packedGroup 6 0xe5635886ad0d661ca20c6c6ad0d661ac45f681c3031905de09c80f312aa001c35686df0d661a140bb88bd072a0dc40df81af07a325e4066846d1ba90e5625f800701e604e40bb871f0d5a1acc5e086b117da0f441ca865687a3001c079813902ee1acc35688bd0dbe1a14321895507a11c7e35686b30d622fb40e0818c8caf3dfc1b58f9882ef03cc35886ad02ee195c5278f910386151c6d546578d621ab435981b526f505de08980f30d5a14f49d981b714c104e607986ad0d6205da079c31d01e60c8435986b102722ec210ec8b90b8a077c10e82568adf0f9478e41398a7a2ed208acc0b0a822802079cbab000e1a3434980f3029e051427f856f0a0103ce00386df06e2364c32186850d5e1ab425f83690c1208b430081c301e6051c7ec8f7f1cea036c74a40f38b7608b40798f7b1cba3b6401c830f18ee3ccc2ed8f7281e716ec116834b0d6604e47388eeb00724edc46a80f30e021c7c18e93af022904e615384bf01b6113c33689b30eb61d5c98e92af0eaa235432b8e490272203a74ac8d5273626ca2b7c1c306e2066427284f50add3756346869324b1364e5d5800706e206641a584bf0d2a1acc92094831b26021c04492029b27001c1b881bf07a3066406684bf0d1a1a4c06483d11fd225e497843d1800e1abc35686df028e053c6c98e7d0d0a3f847c38039048218042dd83d118ee3f1a6c9c0c90d1a1a4c4bc94ae9b1f17ac3004bab800e0dc41a584bf0dbe2eac7ec8d8f0d0a190c92081b50d621acc5fe8d95022629626c7c6b3038606d46c7831d18cf2fe423f8bc897571ab435881c30a611ca65f683958a4a06362a18c14827303cc0c7813882ef364c0bb81b70a863752003c6ad000e06341b783950e522eaca46832726592eae17d825104963b3c1878f0e8e531ab43598728872b06341b780070d5a1acc0a383950e532fec38ec32117650e5625f86ad0d660bec79382512151063600384bf0d5e1acc0c68147032e0e5417d8f2704a2497c09e470587ca3efa1cacf990d5a1acc5fd832306162a8c1258f46831b1ab4359818d17f60c8c121824b15450636356831d04860c6c1258b06800f001c1258255097e043c0c68f4702a20c2c7cc836f23910636003824b028e0634121ced31e6e0c3c76e4195809e11020c6c19906de0d92003c6ad0d6642a435786ad000e05ae33c8608800f12fc41e82430072001c7ec8f3925521abc35686b30c0a18242dd82d305b6084c1e88f271f7e08fc63b4007897e090c01c93f5107a0dbc07582b50d5e1a4434686ad0d621a4c0b58147036a06bc302860927ee16ec16985eb0a0a4efc4e7945508ce006c018844701420ee40038195031a1ca490493650e0a0e547dd8e951f450e5638e83cb079a0e547d44195a76a3b9477080d918cd05ae41e86af0d221a34356819502d64fdc5d54ed3861a0c2c76953f78d5e1ab4a0a4243907a0dbc35786ad27ee053c121819502d6504ca0ac0650c0a18241e882daa8271abc348868d0d5a2eae2f5860482d706541b78695139e08941a1802d02d5090e73086950d5a1acc1a28e4d2826273c1218e591ca20cc417d8baaa8270c2c72a53f7907a1abc34686ad0d2639d49548f39028a140427f846b05b618229fac6ad0d621acc9fa942517d94fd618e86b10d660c8c550456f8d1a1a4c2b753b781b2035c7bd53b59dd61a0c76c53939e461a0c78953718d5a1acc8544b13954e30340f28b3c951f2a3c5c681e3162549d6341860894db49d42d140a9815229b225fc4bf26c306d40e186b114894d7e0e181450a0234529adc31d276d4d661f683ef1f514a5e15882a31f0d12fe25f8f909f3f1bfc0354ba5974a27bc0ad8bca9f231ab435886b326f53d4e1158256831b0634a594efd8d5a1acc9fa4e9581b24da20bbc6ad0d664a5a003cefd1ea63a547cf8f951f2205dc00352ff8ace12442c252fb8d5a1ac43598d2317aa044c518529797f61ab43588d930226295a900c1b5148929ae53581131b55384e79c92a90d1a1a4c45980cc96cb1acc35686b124021abc5b281e91b664a5c709449d8d5e1a4435886df0112005c0158085011602ec0628629077235b424e52f188da13ea976c6af0d620e12958c53d1a793ce634686930336065c27f4955821e1ab435886b31ade3ce44aa52a98d1a1a4c03080650a0149fe062856a9b1f1ac43598a5317e6044c6c74a6381b6298a933d46d085549762cb8624a4b709a41358214a4a71b1ca2d5247859e0a7a4b6c2b512d93e2e7c585eaa45b491c11281d52415484e0f28ef2a25b40441f3912c8fcb006c3f251ff85e2482a8eec3eb22fd458e1d584c6a12f11bc75f4f5d8342425a374cf25047a3d72270c6c109c21ba2284c4a90d824d242ab850909c1452e7ba851927c1442678a851d00a6131a87ec35305da0cca87bc6490d7e484a874c65918dd30ee68283531875438e30f826ea1c3116493f50db88be0f6286bc0ed0b09434e0d28572935b2c8455881e9152923060f181e51839226e4d6889b03d22302496c60d12594346066802904493c9601d8f2480db00ec03650b7a1d23fec1f390e6a00f00ac1db4fef87ce450a7e6c1d904d93e4e2338f929ebb4e6c1624f25847a01aa1aac17106a93b4637084390d0203bc24f4c55817e032c24f4a67821204f252dc01914b50cd6176833494cb020403f908094c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2a036c46720da4fec9b2870907ca52c4143806d20bd531677882272987418c0e394ad855a52b212fd4b128b616ec3c68ff107ca530c830824b15fa3bc47be822705c2417c831846f08ce071c13b803b20ea41b4156860d04be1d2498e823f00dd530e2dd85bf2983202c83a54bf8c3e3e5aa5dcf4920c552e62ed9060a96f47dc83a54b181b25262a57c2391f71529683a906d070e47da61ac287186919ee33d84a283b3076413a545ba8b6529483354a7819602fc25154a5832e4fdaa4dc0d729331e347f8545b8346516c82d548d80620f52a44c0d71e49521e2ed8226a90700ec82f546d845a1e347f88225039e5092a2dc199061a419aa27c0d71f3f092c8324797850e0b82001c7970ece000c7cf543b834604f2a19cafd284b08fc82f541581d60c020b0c1610a9a1002a09c22d049a092c12385d51fe2419482f941320d6496c333541380761754239846d0ada504c834860b07d6442c37f87450ea626dc831924d20da109422483770805504e2368662a7ef0c3482d53e7861641829f0c24d01594f7e141906c9907320c24f52cd8cda4b329abc13d020e4d5a9a3c1cb055208cc11147bd854209e437487bd268d496626784dd24b14efe0c7905b028a4ed692d8ff0a75f1754328534b834e15ca996c60b04e94bee02f80e701994bc61f283e720de15f4838528189aa4a0296cc3e51cf5158e2b18976a57b0a8c154906525b2418a3f1d2bd20d910ce15180db08de11a4839843320d905260a490708867020c225805d0ab210cc96792d5031e1f8a92dc55900ba419406d823d007601bc37f928324b641841518f9320ea11bc234907320da3b6c43a818f0316133c82d89a720b9496e2ac906501b608f401d806f0e121c64383875d0dfe4a0c92d85bb24be41d4237846920e641b443a92af89ba4aa626a905b2503051c838525fa0ca08f406d82a71a1a19b477882c704f2418a92dc44701b64fec836846920ea19b4005c00b0919496609e905a8f1b051482d830f20c209340a2905b061e4184072878ca4130c3c830424981ca09228adc60b136e418a219c8750fc61364219510b81b201ba2acc3e507c63fc4219c14f20e1002e1f284590f064fec1e5800b20da15642199072849309243c6c78d0159432e1bb8efd20d13f260408fc8a10308bc11b905f1fe2412432f906ea0933e4c7f8902981ca47b27c9c0db056208dc744c3e521c1320e21690688fc7051482d433d8546016c3cb91f1260a071c0e6871704ee418c329894f04da182c19e93e68faf0c3c82d47a38626416a3aace831d021b82219c44b08661f8c3aa92cf0f460f1c1e1837508363e4c834443388ce022c0318185054e19b406d844b0ca6182c21983c7259e1e9c24685751e0a41740c4818720ce416c06681bf239110ce7418e8106e60dd4a19843320d1002e00582a70cda036c225805d27d61f5c38c8c829a1b419415380db045a0f9487090610cda112c123905f007601bc38487190786320e2a2848c987730ec0a28ff09877068c1f383e520e241bc273846122b530e6039823120bd174622780d9048219b44e289768b9717442e54c2d985a41241f291a8985b0f741f0905296bb30ec1a68c8a969f33fc1a68c82968b0d441a98c3889d30d4461d44e389d2138c35544f389e62d141a98b5c89e70d441a68b4e89db13b427992328fa330b468644299e463c642148e88884b1f44865842520dd1f46214841d20d91a2606c87d10d111c163828fd8a02f4e7493b8fb29f23513c3c14f87809604d275bc04f0d5e1ac475b4f37847225da795c05302691a2620e86889e371ab435884911a293bfe16982d126e13bf602480ac9deb3bc457e829c9dbb04d47234ed9809e4bb2731c2ad1cc520964128f2a9da70d1c0cf83429d9f1a9c30e92029d97165c9a74c6598ca0d346654e9598d60d3466d4dab8d8250ea6b2c01b129300c41dc490d8db21f7247cc54b0a9a3592474c4b127a5232e0988d6e91230c84486408f811e2242416c1231add0b5631d82d4811f20b448488f911d2232c12d808e926f02140448ef4811f022c0428089010e023c84a908107f6056c46c42d5875624f20abc2d5129214fc49b415582aa055c9404d938c763bfa5f6c0c50116022478d4baba02e18348144a6b8112021c76549b383fa52524aac6390fb9203e1d5910b1d151e8650f8a232556286a3c0ccbf0a8e28423add3e11ee11ca6222844107260fd43d0471fa7be151c2a08cdc87a3022404587c6872b0a74051c0e1014506362ca81f91d1505de36b8eaf00a2496a09cc5eb0d1e188a088c6af0d221a3435686090c0203ce12585ea800f05dc09c80f3000e12fc35686b1022206346e18113150206d477e8d0a831b12fc00380f3027205dc08882fb0d5e1ab40c681470a4a18241e8871f036a0c641ca471f8d5a1ac497d847f14d50f467918eeb048e0c3c7a143958d5a1ac4a4d418d897e001c079813902ee044417d89551fb23dfc79c92a91e4e19b47f4818d072a0f441b88f9926e20c2c1238f46872b1ab435881b3037e33240898a20831b04e425f800701e605dc18c811192aa1ab435886b317da30ac0c680cf038206cc0df80e501be30544ff8bc1072a04447ec8f7f1cea3a9c23f847d057a0b040378657a6961e020c6c6b30d5a30ac45e818d17820e547ec8f7f1e72195c33683d11fd1) (ReplayFast.packedGroup 6 0x84013833d98e641ba0a4c021004e516c06794b1019a118483740f1805a0cf4830822501e2526c7cf40f1855e41740a48dcd20c60204059905b031e058483584dd002603c459641498292419a29bc5bb0f5d00262df90810012266c1e642af8166416c90482af005a08aa157c02d044a0abc83285370166416c0c3807f02c241ac02c80130baa41d41268459048e3fc43b3905f0dfe3c9229bc02d293615720b0c161067a52e220bc45f20dd0cf605987d682cb19ac33694c082c302cc82d802d045648220a4d3f70167041482e802f0292105c83580b303161fcc83940b3804e0084a2d8149019a39ec0b29075282a4194336844f02c2033c2ef906701664184082905d00fe0cf420b906b029200bc44c441782ca41d40b080270042516c0a480cd0166418400980cf0f1a39ec16dc55921c23fc20b2d45b0bbe419c0828109020e3a0c740853702ca3b3c35541658292105c333866b28b6041408385df20ce14dc2e5906d02c2009c01080cd019e417400980f106ce0d94197836905b641941658759251a059483984f72695105e7408e8328b6041408381090bbe419c29b85cb20da16ec2ee841720d5172e30f92028a6f05240848107005e3a0c74086690b7617748358417282e41b220bc161004e0084a2d8149019a033c0599061002611443c68e7b0ab23ee47f8416182920424083802f1d063a040b085d720d50586013945b029202cc830816120ea420483292fb0e5d0586083810902923a0c74080b320c2172c3338679046a41920a4c0b320c2016c082905d00fe004c07884470bc2052420b906b0bd2058220bc149045a02cc83085e1082e418c22380c100b6041482e807f002611ac232846d20e641b483a818b0a6e4fac033879321961cbe11c8ff0829302cc83085e1082e418c223805b020a417403f8013029241ac235846508da41cc8369075031614dc30693eb1572019c58587311d5617f4602831d1c050526468906f016641842f0841720c6111c02d810520ba01fc00980f10292058683a846f08d241cc836818b0a6e0dec03493eb0e5e019c0b04149839a111c082905d00263ebc2df87431f924d940c5814920e60dec233906c91a3178420b9063088e03042ef906701664184082905d0026009c22f88d108c241ac83a90730b7e062c7e445e181664184082905d29621784837907508be118422e906b20e641b42df85370f1a3fc406b9065028e41c41f391e51a7117a68409065047230e47f84417888e02cc830810520ba004c20b818b20e611bc23584610f1a41d4835906f1fe216fc2ac94ae882f111c06085df20ce02cc830805b020a417403f80131d063a0403491f125aa4fac397926b0e2e4b3c03385e920ea30ec232845d20d641bc2df814900223ebc116908120ca105c30586530cd60dbc1724417805e00b413791d1082d052622383c70f060f8c0a48ff09877041482e807f0026111c059906100b601a439793eb00ce17a483a92d5259e177c83380f1005a41b455c8275065e0594839846b20d616fc1bd8c3b078d2ae68369075088e01fc009805b27d6019c96a92cf23e21c5c3058e770e6214dc839846b08c241ac83785bf06f6194c1e3847b08051cc6223802f0032101c202837708360edc83445e9888e03c4016846d08de11a4835907320da14dc0b2837b0e611786010802728b6033ca5880cd08c641ba2efc0b327cd09c61258d0c81670424083802d1d063a0411580b320d617842f486aa81673a047418109020e00b411580b120ea0894082905d002602cc1268ff1289e177c0c5907308c241bc1388d0c8e63101c197932c8bbf3a0474180b1049a3fc483a845900ba08b403f8730816700b411285df004e0084a2d80cd019e3a047418109020e00b411580b120ea116402e8225045a041482e807f002602cc398d2a300761cb6123905e8167009c010945b019a062c8398e7b1d7e3432009c013016641d237ac5d50455177e1268ff08abb09c48324013854e419400982af805a09c61258224816f176c11540b3802600b411585d5002502c62ef827080274184157906705464194013801300423b32009d06105464194157906715720ac483a846920da11b4835837b08de41cc010855d20de0aa483182a320ca0abc83380b7016602c4078802f0032009c1978d710682417429b81650e5a1cc403384071e0e182c834924320be0724009803b15263fc22aec2b120ea516c23192bc89c7133c2bc907109d61e348358ff107ca21d20ebd4c51d063a04276907303aa075c271907103a600c400d83d520ea418c156808129620304232906d0c5618342ae93e11fe115762bc844f00ae0fbc9228d571a7612342ae86f4a98b00c41eb54338c1a418a9e4c44f08b21154837906b20da022c1d147e18fc241c28f2c78d1fe2418411c90610b761e347f883e708b209847d98fc51f23417c61a906284c31d0c94793650dfe0f1c002807080db0f94a5882ad00da0644833836f04c208b4870824b20c109867418e8123c901b61f294b108b2017415680810ece1bfc03682610b7e418457e905f007650cc037426181020ab422c805d29624f22036c05d29624fac9b287670dfe0f942dd8f90801f092c17082770c8643041df8e831d02119c12f906d27f61e249778f59298a17640369063055a18343c8800f04c20cbc0ae905d237e)) (q (ReplayFast.packedGroup 6 0x41bc1f294b1065a1bdc83a8faf20c23a0c74083f508e2272400741ef80d206ac22380c9018a1e347f8945b1d060524341848108ba41d4170907320da07bc01e803b20d2417c2da82930fba18220f7c2770d060a2c83081ef20be30d4831860d0efd07be7d991b703dd0a2e1bd92af079a1e249778225139e530a0f7c2771d063ecc0e4873d03de4bbc2d08609295a1f74145906283570324062878d1fe2516c11682510496417c830803b035641d47d98743251e4d9437f825f20de120422e907320da1e2c9548ee284bf0f9488541ab8f1a3fc401d801328b60524237906f20e6496463b40698f1a3fc4009945b082e4184034822d04a2417c01d81ab20d616fc1ae9075029219e45d4906f07ca097c88590730dfe4a0c19f846920da496443a433f8b7e41d42dd8e831d02377c33141ab8b7606ac837868308be3a3c8f190db09460a0c2218523217506ae3c68ff100d2094482f803b045a105c83085bb0ac6111c235846508da41cc836907505621094834837f07ae06ac1f7907109d61f5a0d5c08329621e347f8801328b63a0c740910b03561bfc0c7818b03224a0c82d905d20ce13e427884e309d648e419f84c91f561aac20d85ad0765109623983eb084a1a241bb910b0c8a1bfc3a984028ac716eca2d84ec86bb105c830831586160dbc833406980d23a0c74091d8850f0fbc2bc89c5221501a620b90610b760a1c33586790d060b4c83a906f056216fc83594b128b64f241b4878d1fe2015c276828308d641b4839808306de419c371819100d24fac9bb871b06ba1954731832f0c1649cc831428785c2105c830856320de09dc2dd878d1fe2180c2d0831520d616fc1f290750bae417c14386670cc211a43e345d78466072401d910b03de1c5438343158b76180c20b906128b60a0c276846b062a11b483a4315a0e6190c73b836f20ce1b8c10f8315165d13b603284ed0199158e2dd945b029241d42df906b08be0e8c276c02b07a9105e2dd824b15fa3bc420b906f0d060b8414e863d0c05105e2dd824b1de2418ca2d84ed20ea3df420b906b0f1a3fc486083e500da41cc12f8467100a41b4306878d1fe22bf482f824b047e2ba2276c24b0cf225fc77a86330cc1105e0858416886709e41634163a0d641840b1905f086641d47c9949882c70a8c02e94b1088e004ca2d904920ea11a4237906d20e6020c1bd855902c6063c82d878d25023fc42b1887488670ad421993b487870ad483a846920da11bc839855906f6020c02e94b1088e004ca2d81cf03a6417c83182a1277e058e96a92cf24b20f12085c10b08da092c0eb9486821703aca2d810a80df516c235806f01d6042a037c46b1d063a04832806f02c613b4115406f806201bc116822680df0dfc834803d070e41b44c9907107de11aca5883c300dd173e0e387bd20c5122682f80c120ca1224331924d22b51226832905f019e030433584890836104ca5f915a8b970754115455d846e526c3dd43c786fe526c246866d296d0596834803d07de08dc0b2868927bd0f0e38487190dfe1d4c224856d20d2108401e868906ee0f0c201866b129641d21c5c5910b710cf601d82a72936438403790610dfe018c3a2945b136e52ea16dc5d30ada47dc3318601071618bc2dc42af8baa3df20acc0ed02b105260a484731cf6419433b846328b60564a1180cd0112418c15790610baa199a157c23520e2526c33b846305b64a3c37f878d055d0b6e3fc8fc4855f3fc44bb83ed07ce41a4835827186fe47da0acc67708c605ba0a4c67708c603bc0a485bb0f1a17542e98ff120c241ac24f84a302b209862c1907082c33b44834415984720f9c0ac9069085a41b4228837b078e09849b28fc50e12418c0388c352905056601e837528b608e4187807120b61bfc0309283016200841e3414988c603bc62986771d063a04127849e8217092c7be40f180ae1944773906320be0204155803b254500a63a2864328b6042c831860d01e241ac2ed8f9d20be26dc832824b044e00a40eb83a320dd042e22a80890ca2018c941945b1d063a042dd85db0b9e1764835837b079a0f1c267935720b61e2c8398559067903c61bd875308aa1e44306853f080502ce91c905c816303bc9934021802600a400b802b011641b4228906b0ba63e92009d45b004e0084017816120d60abc82e8013088e115c228844b20e641b48378411098a3c12009c021004e516c0789073002641d423780cd1cf6058483580b120c215640138021002641d40789073212e4194059878d1fe2251c2dd880b0cea1d52059c01320ea02c483080f120e60084013878d212e3fc411b90648027052411680f120e60084157905d021641940ac906f0b9602cc82d80b120c2004c0b0906b0b7e0c4c83380270f1a3afc1b780eb0ab23fc423382dd05ca3b7c119906d0cd61e3c82f8717050e50cc329414981e241cc01082af20ba042c832815920de058483580b120c20524009878d05b5042e0b0906b0162418407890730042009c3c68c731fe23e4c83740b1855e4174086810b005a3a0c740827120ea02c411542718b961574078907302920584835802d0bae3fc41f282710b760f2c9b28709044a058483583e5045a25da138c5d71fe20584835802d04e2089a2ebc02d049a08922e5c16120d602cc82d84d920e2133c07890730afe15a22aec0f120e6) (q (ReplayFast.packedGroup 6 0x41bc23690750cda0a9201ac00320de0084004906b001e002c83082a30f1a3fc411b949b00ae516c04081cd1f923ba496a85bb0e961c5c98e802920d20dfc1418a5f20da41d4306866d14c6098c32a8369069e0b248334029807a0fac885400382920024835878d1fe2003c0059061046e526c00185bb23c641a401e80290f721e6a014c00920d6117c00185bb07aa0dcc014906d20ea516c0328f4920c618340108e831d02100c20d87e9093d000e014906d20ea0024835845f28b601940018f4920c618340059061039a008400782a30f1a3fc411b80131f8a1cf43a192ef1eb21c6c1318653065e19ac24f841b080a05740594003805241b40418003001e002c83082a3293600a483680830f1a3fc402b8021001241ac11b85bb23c641a401e92a280070084007800b20c20a8c3c68ff1046e526c02b80028053516c004906b00ca4aca010c029004241ba014c03520e6002c83080690f46419c004906b00ca113c224907520da022c4bc4021a8b600248358065004241d422a8028804300d4839800b20c201a43d19067001241ac032802112f100d6004906b00ca516c01a4069801241ac032801328b604f427a9073006b1134229906f00534acc83640098026516c01480b5006a0024267813c8053002c830802920de01b400782a30f1a3fc411b949b1f720f9c838806900164822036c5bf00e1002601a806100121144036906c801300a4837800f00164184151949b001201c60a4907480db00a4837945b256500d600587d720c100a61df800f00164184151878d1fe208dca4d945b1f26058c1f2844b20ea3ee42dd802920c60224066806120b601c440e80348053002c830878d1fe2003c11b82a30896526c1f28fb90b763e4c83a83bf02c60734014906700da01c482d87fd010e022c82e906d06f619a42ae860b0e921e6c131815d080d01c67418e81031e41cc90c880a80db002c830808108961e347f883e5001e0a8c11b949b006b015c9504029a7ce002e031800f0f1a3fc4a2d800b20de4acc836803520d609040144035801641bc031945b08be033401585db166500a6005906f00c6003ca2d83f5005241cc2308f49019a418c0a490750c1a00d40a4907508c2003c3c68ff109464bc419e872d10d500d60a49063293619ac33e85e30c4e417c123887e8053002c837800f0f1a3fc401483e7029241c483a8035031e01a60a3905a806b0a9c1bd84510106526c3c68ff100ae004ca2d92d5259e00d492c83cc806b0a9ca4d878d1fe2015c6e586ff0b763b9c792905e8053002c837800f2936052483a878d1fe200a42b2400b801e0ad43c68ff100d241ac03685bb0baa41d468682a70cda002c120949b0f1a3fc412f8035000a00f401d878320d2417c3c785b5039e1d7410a8277058d002e336844b0f1a3fc41f2949b0dfe1c249418719001501b6034906b001e0ad43c68ff128b63b9c82f803b047a097c383875d24be01b411383c31ef901b6034906b001e0ad4773905f0f1a3fc411e803b04be1c1c3ae925f20ea526ca09866b00e201b48314071854210ca036c063001e0ad43c68ff128b6496c7a440698bb601a40eb822a80d3176ca2d846d09d9003e832800f00da41bc03490610bb6042a034c78d1fe208e4832800f00ca01a4a2d807120be07bc8318fc50e7a4bbc13087e300e2417c0f7906320ca01a47e2873d25de09840b0800f00ca516c1fa80cd10f617342e9862b20ea183443f4261839a0584832800f08ca11b4185906d20ea419ca56836f26e507be0b0806d20de419400780650f1a3fc4a2d8f490f2e3c34232866b20d241b40d5c03d07d61a22038c06d20de4194007806500d21e347f8945b00e10586036906f20ca003c03280690f1a3fc4a2d822d04a2092c82f906100e301c437f928f268e3ecc831907508da3d22038c78d1fe252c49ce406da0ca003c03280690f1a3fc4a2d8e831d020524341845f20ea3d242519063055a01b483081cd035608b4128822320be4a3c01d86ff0b0641c403883ed02c106aea2d800f08be01b4830831500ca3d2483181cd0d06052483a806905be09dc0d5873d25de52b483682830b9a38220d5c78d03563fc2036c24b0bb63df2007ce831d0241ac007806d02921a0c83a828b20c20abc19682e1045a07bc130432d86f60dd4641906c855f474424f428b801e516c031824b21a1098622c879f0f7e07347c841ef8f1a3fc41f38261094501b6007906b00d2516c837806d20da07bc831808928aa41843c68ff127f64d9438483e529623cda0f7c25900da41b4835878d1fe241bc1f2800f28b607bc830824b21820abca2a862b125a41d20f7c0690f1a3fc49fd878f24d606ae11c8fc480db41bc036800f28b6022ca2a906120d601a40d5907503de20fc83141ef88961e347f883e529620aa4a57406d801e516c045945520c241bc835878d1fe219e4036907483571e347f8806d856208e43c68ff129623a22007c06920d606ac3c68ff11d06003c03682e10cfe39fc11f823920be418410985ed15f901b63c68ff10eaa0a4ca12400f80d241ac0d5878d1fe23a0c74081ef20de003c4bf846920da4fec9b2870904be00ec4be905e801f111c835878d1fe201a40f7906f29620f9437b832d03563a0c74090751f5e4184007906d08ce41cc03690631f361b82007c44720d601a43c68ff103de) (ReplayFast.packedGroup 6 0xca38cc34d06a6288a01bc0d1006d1c5e3c0854b0a86285a38ac24b25220a5a385c6210d551c26393933a8def2d145a7468b98360c7471c468986a64d2233dc353244d19d62c58a6c8cd32a64705466382364f522aec0ed0ab9138e35f84e28b63101c2d846558d824e7a329c6b111d113b607784ec8c971b64502461188d220fa2f4c62d21d1178e03e8a648bc312c4884419d833a49822efcf8f007e1b6490645dd8d66250a2ebc44f1b91174617c8a968b9b173487845cf86fe0e2426545cd861e45322e4cd271a7e155c69b45c18d1e481c2204435a86a474a1dbc04f070210d41db419f833e3d220c8c1910dc63c420e7c1cf185a0f9c1f183df208d073e0e785c107da0fa482645c1a3460fbc82241cf839e4692294c5290b0916f60958162856f0adc32586708b63158c17b45ad8d920f042c4821f0b8d166e32484a48ae315c458a458f8d920f042e4457994ce235c2644571836e30142a089fa8acb18fc91745638c7e3de22aec46325391566365921e8a6f1ac448344f98b123a5a0e7c1cf235d127e86b849f0b0913de02a8949043106561d98195077113c693c8319063a342a277d3e328ed13b6231867a89c7163432785c4891b165c2cd82748913162497384879faa3f02240c64718223dc2238c6670c45115e32481b888ab020499044478b061ea2219c58f27a509ae32492ab1faa17120eec26b03b9109617582fc8843067c1b2441f8b62180a20bd3892415101e3188f78871718bc1c5440585da1fda10ec589102620543e1877904390f2e6e185431c49076e1e581db15e90f3659f83d283b7076c1e5839915c90f2e91b81da8793191ca3443c7869a0d4c65543c388a61c2a12fc25f0896440a1dec051009a060a1bec0bb018607121b6c25b2681040e081931e86bb04ac26486a9096612d4a408304867f18447848332867b39ac105816081ff03fc0b6432f80964dd2148c29128dd0cb66338bf2862b2a6471442c999520c645ea42c7806209b2157c47d0cdd0aa636c83bc854b2df4182428b875a132a143c63f053d098e15e836d0efa19c2130c54b144d088e0458063270507be22e84311d3d075e3578f5e839f30b41f5904e8373162420f418785523f220b2c4b122c5058e2908e9a82c318f42dc4149934e0d12085c39307ea4e02078c25b21f9033e1c9928a816f1a7442540b5834e15c2059c20902660c12038d3d90b0d01be01991cb1b3901b69d993c480d3038c05040358c7e525a010c44d03221d9a009c435280d00462188ea5003a4d72007c6610cce11a43144009881600163188c6e8007001400180eb20ca0a8483182a720ea0a8c9d79060800b001482d8003001239ec904800f20d61e347f8844d089e41cc83a85e700dd003e001844b1cf50026034906128da000c00880350dfe1d14002905b030e4174007806920c2002483280cf0f1a3fc4009945b00e2418c036802080e33b540dc896080db072c3de4011801e01a4830806d0006033c3c68ff100ae0044951406d9d063a04040807f20c641740e98341129e377c9484069800a1f5a01ac003000a416c73d818f20e6033c3c68ff126d225dc834855907de41ac3f39070802300ec010400fa0ce4fdc002c00301d601a4002906b09d641c43c68ff1001e0fbc008906e801f01a4002906b09ea41cc27590710f1a3fc4832800f20c2000c067855d0f4e0044837844d0af2121c24683c7084219b4a52401181da000a002d065001e4184151878d1fe208dc03484cf00e21bfc941928f006a0014036822300220f22002c14720e201a426780710dfe4a0c01a887520da4194007906105461e347f88003019e08dc87090750e121c643a280bd0026516c837844b1f6e251c1e290690b7617042de8373000a0df4244895903a206fc831830906161a2c83387371df21f4c8398f67050d00d603886ff001e418403484cf0f1a3fc41f283e720de41c403684e7006a41ca038c78d1fe241940079061046e000c06792d912ed003e0348e831d02003c83584f109f248cc05b400fa0ca000c067878d1fe2003c37f8f250043417c0e782470449003e941806920ca133c007907300420a9c1509075275e418a010c78d1fe2419412087450006033ca2d802120ce00d42dd8ee70ca208ac2e7905e806b115c94180030f1a3fc496c83ca8043115c9418003019e1e347f8805703221d9c29b80f0801f01a426780031d063a0427784f7246639ec2ac822b089616ec1e5400b8a22145c65d400981d6000e3c68ff1001e0024835800320de00d4005846b08da41cc83a818f20b6051c83883ef0af21742005c00b20c21f5c01080698026516c09e4021800641bc004906b00ca1e347f8800f0016418411b949b28b63d2483180210b763f1494786ff00d213ac3f04069a8b600248358065006a416c0c3905d010e0332010c035000641bc004906b0f1a3fc4007800b20c2008482d818f20e61394838856d02c90086001906f00420024835800b20c2003ca4d878d1fe213ac27a907120e60fbc2bc82830aba41b43d38487078e108201ac03520c60224004906b00ca516c066878d1fe2015c007949b00164184151800920d61194836823708d641cc76d8757000641bc23690750cda0b2c1b4945b00d20d948334069801e002c83082a329361e347f88057001241ac232906d08d641cc76d87570006)))) (q (q (ReplayFast.packedGroup 6 0x8fc11c9124842308bc72a416f802a008c1089287002a008c6388fd68193252c11c886c818f096c79040bd83860092031c6451bd501863e990f480bf027c14340258f320c843cc802500be032406380bd12620c7c441821d06be23741a6887310c60f841f282c100c20f044b285210a4a1f14a4a81c480c3018c03089b90bea05bc2e642c180c6018448290ec843b0bbc910884b0581017e10e80c900c2017c0a881b702561e641908025058321542a58952843b0324030805f21bd0326012920480cb12a43628589073a29b2012c799018e0d9401285f30bfe01941a8888e80cb21cc417831f10ee0f04914886e804b228c3cc805f004a1b0c064892f124a019498c88170df619c415a82c110d217dc10e892680cb019403186430c92191c4938ecb1255032606383650f3200941a888730d86032418f88630bee1b2c1f288811092190c252487380ca018c030887a9093019403180610bd6165c43e86471e81032606383650f3200941a888631146032403280630cce21244da8873061e247c1f383c1229e149c4b148498c061e641a8831900c6018402f8889116e212412b81fd112a0af448090e49093180c12894951092200c2a5894c9113018c47740259146031c1b287990192018c0128015126a272c4d7831f0632222446185f70cce26f444e82510dae237c401834d0772255c439839d120b0c3c8a4489d8632230c18f888900ca018c030805f04ae077c0fe88b9113a1f2c3e182bd0e7e1fb4140867304b211fc720858711be14bc1a690b712030c3c89c48a3818e0d943cc80c90bfa17e42f788a30cce223c1a88063063e21dc477c6491e7e21ca472c5890782168c43c8fc091470c7c440488f863e222243dc91f21dd218e031806100be406c1878ffc8f33218c3cc93371145218e43187990bee223c48288e510f6242c06480c700ca018c0308523122a0d9433388ef0c920f0448f8f4490c71e64451831b10c5223e91484da8f33239443d890b019202f4032806300c2017c3cc886305ca223c4808323121e149c29788ef0b0e128c14a847f1fbe08d48114901911e1e6443d80bd05ca218c472806500c608e4120913d07ca05bc8a0488f90f602f43cc82e510c623940328063111e08e41208fef2279223e3cc890110f602f4172886311ca242c032805f129616d4105888f057640bc7de90369297017c4368231129308d4806490190f623ae30488298ab2180a3ccc949040a24040ef8829284623ac3cc858691d72394292852f0a5623bc48788eb0d7642920b7c0c9017a05ba414c12b024620a24a4d495100620a24a1c30d1e89231e31c8e7e90f721ec36880c700ca018402f88e51286241499b88a31292231c1af891506a6252c7fe90ef10e619dc1f290f0929721ec4728943120a1b4499b88a30646218c4a488c7122a0d4c063835f00ca018c02f8025002a247c18783c1203623bc2fd83e707c2453c8a48521077125261779221109620a6475854b1051250e43d83230bea218a43dc0c700ca018c030890f11ca21ec29188ef12861b2c1b289050782251e48f90ef061643724a1c90f12e221ee472890f004a00544c3921f0bf217cc2ff8901120a218c29688eb07720e740328063043e45541e0852711dd21d6322866e908b1f4c879481f80e2508c0e1852109b501c640f8307125a20f435482f303be141c295852d10ea52040da858700e21af4369884510021f0c9ed85aa908b151c4224875903e1aa46ce81b5125a14b429593870d7a0c1c101881f0d5236740da8025125a14ac28381df107a21d451d86d320f61f822e7c5cf107a207c17986a910ea04ac18384cb00aa00cc89388088b9f20f440f82f310ea04ac18382090066173c358881f0d521a8c34e86a7246220f4095830704161e5c3048605252606fc43d8f8a925b04ac474c81f11a31aa42644899848e363a43fcfcd0c5121ee32d929c90eb0bc440f486b81ca053c77e84cc907f2a3c589481d966a2a643c683271b011e368de878d17fd202e91690a8900b1cfc9e347fd8dc646623fcce2525f236a2245cd3d0a76352204ac0950915091612287308fe701f404190848fcf2a14530855b14ad1f8e0618a6b06c50ae615c82c11741025661480948f5b1eb452647e1a396132a3dec3750f791f5e26c84d723051f4e3e984dd09ae46423e9d19309b246723e3c7c719b20c8c56447c786420c7c58347bf8c8a2cba3dec05d08b24b423ddc4af19791ee63dc8b21063e33f23dcc32306422b3a3d7c7af063e0c8c51047af93be0c844e947ad946e15346b347698ed20c5a3d3cb31152a0af456b47a383361612211c7c30fb23dc42118f66815315142a680a88f3f1264342479b9c2237642ab8e3a8f2f07f418347939c4e387a3c8c08923f51c6606b8057054e116495141ff83fe1c64505478f86e206fc94e478d982e156c5f9478b8aaa154c69a46b98d7238049a04789861e3d2a2e8c5d1156607940f38b428f074dfc2a593a0808f011c4044781889e4b323bfc0ef09451df6040807d21251d6635484b3096a520472f475789aa135c87747558882459c21f474b813e18fc6b647498b123db2352d1630d4a3a2a28fc51f02c91d1682c92b725b91d0e1a88c508e630394408472f802e401a396c541154904d6017801d02691c6e1918ad887ef01543d641ff8e320fda0f8c1f103fe) (q (ReplayFast.packedGroup 6 0x292c19081c31995170e74987ff239a1adc19085c291631af4369880110aa0c8468448558ee21f0c7ba8a648a371b4447381030b7a146c4588a448a371b446ae85190a3650fc6f7864706a6368c42a8b74929704ac725916c91e7252c19088f306b92a3e3548d9d051529a6190871f1962232c51e83a52951264e19091c4820729ac08148b19096048ca4a82f303be0a1649294291326023435e828528061b4a090c12111620c1a145c2f102420a2c45a4a6586422582492c99314ca4ef412d892494cb299412d8c5b0a763172533d4631b4529966cd8da694ab37042a58a7e8de3191c3784a13942632ea3adca551ee21d6c3e0876f12c21434509c54b1425295650e89158a9633123ddc7bb1975170e37b891489b722d42e1802d09b5292e0958f14938336f46e28b7b01e2318a4d5c9c10c2a26aa515ca7b13ce287c8048a068b0f161c75749c98642335a101c2031dad25865158cca91f3292c47c89608f5b27243d645118a2229a42a08dec8a2314442a38a54949b299452685471b5129962a1854b14d1298e3238e3089d313a45ae4a4986422f8c6754a2d945a292252ec321141d29266b18a48949723e45254a51863a4c6a521c31d25c928fe632854919720d3462c4a3d825a080c0f9835e946f4ec49bd412da4160c1c09688b486bf22d41af8302946728cc5288549148528ce2a5854d1ad5283e9be854b141d28b62a5938a8e370c8438d4a2b94562d4a0c8c45b0321108617784210dad28ae61880f1198928a600e80a0944f15349b64a258a7e15146f44a23896a21f250bc54d1789282e2a38a32940b0814a4a4421a41e10824fdc31d24d11c9e393854d13d9274e10285ce86cf32bc1b349cb864233c24e4c54b0a9228fa4e2c54b0f5d10867208421242126f61908cfe9373152c50c49b79982146465042c98da20b224dac54319d526be6d885431c21266e5db8545175d264e5b993cc92ff12d44bf49878a8634824bfc20703ea00ca4bec5930b2a04824bcc54315fd1fe628d87f8894303b4250496d90f6198c8b6400b8016333c2868cbe92cb150c56e45218a4205924b1c0c1019607124b0c549147925662a58a2c92af151c51642158062007410a49539b3215045244933817e5142099c9d50a822b82090c133024124be1d684c9098e0e9433143ad896621ec33183ad0999249629e854318d9048609080329237152c29e8a5c922b33e42158cfe91df0c841918ac282073abc177920b03e6080c35986db020604644774905896e23ba07fced301fd239e037891500de122c0de829580de239c6a4892f059201bc4738d49195224cc18f8295292a212c57682030d5222d42a285431a26367469148e7859201bc6548933063e2bb41ae874284c32f342a389ee80df01bc473831d124a01c413048e780de246c164806f06420c8c4738ac306ba28342a58c9886bb14ac1ae48638a3a2af2037c1b505920a54a4a884b05e60bc40db886324a252a402a806f06422412431c1b710c5253e2e485550ab634a24a6c25b2571246e190891a8793096c1e4481f8d52212a3e2c6470f890986130881e90c70c844318c9892970c8487d49398db239ca3a1d2b11a450f1e3a183c7185d1d0e1a68742926b153468949318a8e28aa497c547146124ae02a887a924b24944f74071825601c42e749278f821c94a3449258a822f2a48ac9151461246e48d8a0c923f151c6a3491b8a8e327a48ac5411a790b3e16780cc90ef200c181820903ee1aa46ce85c2859321dc164490f953a07a4545487790ee0c745d6490b8a7634f2482cc970a8a327a404c2910a7610d23f0c0551011029e07080a6802b00543f04791802a1e423c7c0150f1d173e00a85ce8eb300543ac41f1802a07c2331c0150cc5157600a855c833f00540cf42d9802a0b621aec01506b90a9600a82a4867b005419e4103802a040a0d6c0150359240600a921a91df00549a948df802a4aca058c0150161237600a929c80df005403748d1802a39aa461c015293922ce00a88b28b8700542e148bd802a522a45bc01521390cde00a8336916b00545be44c5802a1312458c01529010e0e00a8382914700547b5489d802a3d2244ac0151d99223e00a93aa911300546c54883802a31ca440c01512f121f600a91d6819b00540664033802a00ca43dc015239521de1938ff690e7158c2038be490df493c05380e10d0921b635982a890d3077c77948638a86327a42ac2ed0b16096c19f4849802a027c3d593811162060a418c5431a8120be120901c90430c6c5e8481f944a150468b48058d5a4742130c53d04c11e663cc8ef28fa718fc04f829c8f8b1bec4b686708f3320143e547898d5e093a2e6c0e105c516ce69189391a99097600a825c8b0f046426dc01525810e861d284c686bf00540968af084cb00b41328d74852b0a54654831d02462eb214ac29502463fda14ac2f9064e0b2205ec3e122ad005600a9229017a22d414a416f8b1a396a064c78914524352012c3750741008e1ce8f34802b02f4011835f0192008c00a8025036a161c26d8821004a0c1c102881e8193008c1af80230256136a011c025036a02f44188586802b08b49438015004617340648c710dc216cc0b786088b9b08b494385cd123639fa2e6c323063622f21afc52122890b0609888d11cbd05be9438015004605bc4638214843b) (ReplayFast.packedGroup 6 0x16f42b387168e3f06dc265871f140a002c2de94a28e3f145c00585e5099616f435e871f0f7620042b3832310aa1c9c4dc4855958e021c4b08f091121159e29286b30c6e124c9c6836103821b842b393f1145252aa400c5170842132a3ddc71f00162004265471f836e132ca4a81df0d7a002c2de86d11b8e363452445178bca132c28b83af9eaa0eba152c20b0c7e0c1415286a7285d0a961058f55060a0a9435392b48a2f002c2f284cb0a2e18fc2de885510d21c7c4dc84cb001617942de863f10aa21a43dd871e8f6b152c43e471f8d7a331c3da8ccb102e10ac191871f291d21a62928f0b271a06c40e085670199215600585e50996145c400c5bd0e2d1eee35e8727a29601ba28bc1231ade145c1d7c20b075d145e36881b7244626cc35e83230f7252545668ac703be145c6c644cb8e4e0c7426547b58f763302393c00b244606dc3688a368bcb0c842f2458d8b1a193c92945e58bca1ed4005922314961c9a38fd08b158d002e190800a875f18ec90586a705e60bc42dc83a7075e00ca255ca6728c62e1a19ec7810516212a142c04515260a7a05dc9f10a7e27d2047c9fd0a82301a005c6d100160cf4255871f011e0c8c42a86bd00160cf425588010e3e023c10286d721f6021c369880701761ccc50982850a9621a4506487d8a7a285205dcf550f2e4bf47ed8127116a0e9c50740b381760b8a047c52b025602cc2649127099a1aa425a83ab011e21f418248ff85aa06341d691628e4f0c743934279854209e437448a78c760b541d59163285a0eb2434ca1f02de286a400c801095617ec00586d1064621563d7854b158d200642a8800868f21ac1a3480189561b443e2c5fb215112ae0058869095628642a58cc089571af438f886909561f1440090fb0da51f162c587c30fee3bcc1738e528f77331c3e28cca895712ac3dd48698e3e21564a5833c811f29ac047472b83ee0a9238fc31d0016132e4f6854128690d1e29584c902a212d40d8813c867b002c38f433987560cf43c08a23099502ce7aa820b01663b0489383b1116903fe07f8346801706dc005428590aa4a6c35c8cc280171af4368828500160c8c43486d310021f0c19c872b0a864dec5028ac690d31b4465f8ccf05222b34254812306060c1c0438a0505ce077c6768ceb0b1a51ca395c6d10a864dec6608869060d0ce6091831d0a862ec2142d1c5024a1b44191872b11fe0a4456694a9071e0c0c9108797050a4e941c98ceb05ce30dc5ab81531ee2096c19c87c08e570c7435e81250da21b4c40088070e56240c893838f2152229c4cd83ab101e25fc6f849038f86049448c878113260e4c7b8890312f9264ea548d7692fb26044b5c28b0605246618e891912d60e4ca54945e92d71b447b88cd113021ee46598087238233da48ccc970a7e3272459c38f116523d636b8e4103be365a479c5b50f55238e3c3805e825f0ea445a411f825e047c46848d98f5622dc01a48b39c0a04c43f094a89163096c327946880c72dfc0318dba91232d4c6638cc306da30c242ec47f10e92156618825b16a5213e5bc900918c1207e23f8d7c8ff31fe462447ff820e0c0a3fccb4700c6313219ece8b05aa25f440740b39ed20cf40b086a701650e261eb8389098d177635685dc85171aa4145458785de161a037c6d100dd01c64e980708fe701fc3f94781896636720aac07f02a9015e02b92a285b711b416d475b854e1e02062c0c51165177677d85dc84bf0f9412f46e981ae1ba23acc0ed1c251b1652888f4867b3d5419e416f8d8a05ba19bc3370259170e2a08bd88a23150c6624087810e144497e86a31f01144604381fd100626cc28881c31469144604381fd100626cc52e450d8c7e026c92344f384ea1f4a15fd1a922fe19b48d640878be217d404342858eb2367451e4103996a153450e40878206070c0818071010e2934a4a81df02461d6c41e820309b600bc36888e7050a1b443fc4103810e1b4415f86bd0a2213cc28686d310021f0c3b887ff05de1b5c42581df0b86040c47347ffa536152c0db8a2a8a1b143494d45118a2222441ae4511a4421af42888cfb0da620043e187710ffe28ac067d495019e52a23ffc5471395144609585070992207c28842bf810e16f494d853d057d143628689c88eb70bdc5264689940e29ec4f380f11505170e6d8854b14dd13ce4e5854325350afe1908ce4820740cc779839d1b79021e36888e70206021c038817383864802043c42109e608b43448173057e021c35e85c322a20e7485281df292a0c843ad408786c204ac1ae852b010e021446588d912323c0c42742bf8d7a1b4c3ff91cd057d1a2628988f3132513ce35e885d0d1201c442a86d310021f0c0e184f3148a146c434949490bb0bbc91086d71096077c42a86d310021f0c52a8ef31b6a152c53948558a2614646ca46898d1226f442a88b106c204ac1ae852b010e0214465885d11c62464781485594d222c2344c5130a32264c4b5835d1b29146e9f48e2289e736d42a18e14857f0c846778cd50d1230f2081c6d111ce146c08181c3136e215453241739d2620043ec86b7257e191c74286f709e651a415f8d8d057a096c0b948559d26200452585c310aa454429e929e94cb070c5258103116226f24dbc1c31496040c28c8a6522a21adc32389b7064230c45a9948f129926de19089b694cb))) (q (ReplayFast.packedGroup 6 0x18c2ff8063024221dc1b082030d6608147858907092607cc31b84db007e002c2048c870fa24b6c188420580c604844a588770d661e0c154800a80c704844a58877040a07cc00580630bfa1c9a031c121040a07cc4a588770c560df4291852f082e487c0ef86b5099a1e04031854b0f5a3bcc3e087c3239a1dbc39087ed0f421a2493385c3201227aa3d6ca7f14f6265c53a40638e3e3bcc3e087c30ede1c943f689c11122499c031471f8e3e36f23c0c1ff0a9629121bec87700161c9a0f9c94b0406278c78b837d09b607cc2ce898a8c5717dc43b82050c56002c090894b0e4f1c9c6cf8541149d144e3da85128c57080c4f1859706fa07cc4c542058242252c43b82030d6618ac2fe8205060e482c08c86a90d461a7435382f10f022892315c121129621dc3d6892d141e28b4315832103be105c3c147ad8242252c43b85070a5e24b43c187ad145a28cc97b88f8925b21dc52085f7125a28ea522cc6506a2523a520c12110ee14bc2958a3b94ba1e0a090c121148917262e486b923410df636c83072416049c354869d0d4e0df24c5c26d13150e661cc839d1b1123a61cd839d1ad11e061c5862f116e21fa1bec6b313c618c443f412190ee04ac401830303e61a7417988e924620df40908781270d23a60958803040a077c43b88e90a0e1af400586b31c9e093c1c99033147510861278420947f465c8b8860d233d28b65078351147d093e36c824e944b002c3c148b585de22d41638a2494574e24181416d82da50f2514d04107c24642512c6a706be22d2511c6491c2d19a652085411af118ae51687ad11f2265c519459b8d7e166a1afc40d13150c562ce862a852f1914531420995320c5433485531bc9076614b829f0c6607620fbc631001d04b609681f704120d7a50fcd451a8e352c3619266943328641ce8da71b4a36b436392668af711fc2bd4a1d9a4a347c78f8c40943731e47078b8d1e3e385250cce11073a36a2255c4ab124a4ea4a0786471e412456708879318fa2e440638e1e90fb1b7436c8914812f025c43e4a138bb6095a170c2e10efd2846508823f047244824f8c9f10a0928468088231204527c60a184fa93af1b3c48085ea936f275c4db425f807a097a4dec9bd046a275a4dec9bd13e20fb41f7917c93e340d41f4902e937b26f481b42e181820b823d8c0550f61241648289f107c20fac8c74905a31240ec1f29186897312e44828032940f0a0c52f8e768ca71b642cb865292572c6429d8b0e9003232c098880085830ecc39787e502620b0449584c89407126c20492f490ef06d443b455d8aba0dc24f8d03d07ba40fa43bc07110ed273e3478eb91ced057e4e7815f106d240e53e85411c0521a61878fff10d24314800472b817a08d4481903123020f7481746b98e561ae24f1c08b081a136a4edd01f07be40724ecc6332645275e4eb902307da455a4ebc3ef07d240724e9c231204d18463198611081a0e5249ac9351461003e007862484bb1894313808b04b9272e809913307ca44ba4e4c053077126f68ee9184937340a47a849b7a04a45641f5916491a316d43d84097846a08e404b487d90fa0904468499b9336408c1f1901e93370f9c1f7915c9327264c11a8239206d264e81282412285254e4a99024925324a4187830b21e524a6494914e92fb40948af83e522c925ae165939b00d51e2e75c8390817b02f43c54961841618223d8c7b10771254e8ac83e122bd253e22f877e9237090411f823922311e2e48d90228b93253c2e4878b1a95246e80e83dd203d025e04b90390c1a40aa48cd31111b92456643803e9213487c34b87dc920708e405ec0bd07d60f948aa40bd817a4572468d1371e9e44fa395d2450e5521f65d5902090ef070c522486987d60f8487f4003806e23540014855895a103c1ee8414901f191c2524801874a25aa3fcc63b245d1eee35383908e5735446ad47278a9614f4530471f9b6e265c6e0407180e2200a38bc39d095229b235ccd4f1aad170e2e187f90c8e37ac5a5816f1691170e6288c6b191605bc64940e381c6203a0c6ca251ae614ec6bf40e385aa0eac31d91271ada013400a818d014203040719417242d02ee05d854d0b85145e4ec853d13ad144e5088541197914463e187d91ee2511c97544cd9236254a265c54f0ea610021d6c9db0a822c221b5c36b0ce10cf616a880f1d16046c09488d082070dac9e3400b8642040c26583ad0672002c662854b067a28721d6c00b064232d429f8ce286730b540958338867b281496541038642002c67c810306790d761a992aa8207002c35e810316b2132c1ae92e919890d76484812b0b7a14ac1ae8cd5099a2b4c652839303ca144c819433d801633bc288800b19de0cf42a38a1c867b002c26583ad0256242419e43ad801632d426583ad0a2e15246624517801624241ae92ca875b151467741038642002c08184cb0d72145c4848a1d122a04ac295916d0e2e006c1d64717825614ac8b687810e560eb235cc3210016145c50e854719dd1796095887682070c8428b800b0205159e78a83468a2f0c8400584cb13664b2a265cbbd00170c8400540878112021414e400b80161b4426585bd0a2e1c7c4008567064621544e2800b099616f428b871f1002159c1918855010e152c50f89e31406286c506825b0a321ae22b3c71f0a2e200400585e50996) (q (ReplayFast.packedGroup 6 0x1ebc2a583bc825f018c09785cf00150f3e1e78b0089b7061488343bd864651f2036c3bd2852013403642b985721e9a210c677039d04e62cb813885730ae468582b9084105de03181768987249c77944c1996e341c1fd8ce6877b0ef4a1844b780c622ca255c6c7043e23ec932446795f2150c584442185762d6a204c063044e1fc48ff43cf863e33221e5ccb7063e2bda1d8c20b241504be1e8812f07150eb61d6853b0a8a2bca1ccc5170a82152c57c43959442152c664439188f6207a1c3c46705b10d0e09085b2865f19a42a6853f14c10c56133820485e71894313859d0821005e00b82f2852b0284070829485e700ac1dc893c85e321d491e929885cf16242e242db88de11c2034c069087d0b462398510858315449b742959f2e1e7a136c0fb2429097e1c988aa84bb45dc26090be84070d0c769836483fb0a0c3e6862283e703bc17141d98a8229c20e5c1970af1033e0e580cf1451072e8c3903b07ce462a097c3b1025d033e1f683df207901b6a1480a5017e48e2031c06d036e018a05bc4b7274501b6031944d00c60bc405b81d910ee018c2ff89b303e6002c06781cb100201b20e5c0b700c626cc43b81d903e6002c2ff82c0819f018c05b89b310ee07640f9800b039617ec2ff82950bea0d8435981fd07020dfc1d9803f026238143f48303274a094c17381530406033c71e8e2f0c9e38d2067c25d019e259c3e0425d99123252101d19523360f9482141fd801652a46c241f3803a00bc018862d04da09720e5c8770bfe1f4400591e70c5a167416d8622816f02dc031803103b2479c0fe82c710ee0d8416881cb10020e9c17981d9016e479c031803103fa072c1d381f306fe20041c982d1058e21dc1b0825f232a52540ef82530b56410c3e187ed0406287c2a183148407080c197425f8146150c3c98e271446146a101c3e50cde080a0e5c06329520b4405b803103b2479c0fe82c703e621dc1b081cb0bfa097c179c9af1436150c62f8db51b5e25045bb425f80c6076405b91e7006207f4a5482d1058e21dc1b0825f124a45ba12fc25f00c607640f980b723ce52a4168803103fa0b1c43b836105e625d4197839d0b910cbe1b080a3124a45ca179c87706c20b4412f83bf0bbe076405b91e700c600c40fe81f3039652a416386b30d9a2cfc17986b9062a0cbc17f84c321850cbea4a8062862b0e1c69042f3a3ce072c2fe94a9006207f443b839d292a077c1798ef30e3d028e0518db925c1097e031825f0722212a179c7c30fda1f043b7839d1432270438f885d0629097e0ec81f3016e479c168837310ee0d841168a0305e6133c19789050d72410c8ca918d04be466a179c1d910ee0d8403185690b920bcc4824387943a2d7a168c063006202dc0ec91e703fa07cc43b800b0fa217f41c3839310020b421c3c87700c6076405b91e700161f441e385fd0dee00c40fe81f3295229141ce82d083fb07f427942d1948a12ac101c543122907ce05b85f100c621dc0ec91e700160d842fb82950fa207cc101837f079e4e04a548d150a620b1ca3a8a3f23160e746df41f390ee018c0ec80b723ce002c2fb87d10be20a541b086b303e620041c0803f1cfe474421c82c707960b4468a8531147e466423f8e2085a30074017802b13ae091ca4a41f38bee1664a5482d117be07ca168c5f7003a00bc0158a0303e6241412689d6816f018c05b837f05a10df67ea92aa862b1c7c4278cc2816f21dc1b08387007e0c540ec80630d6602dc0e585fd06fa0ecc098879728ad0e4635487ba8397281430040b78bee16640e585f1076602dc1238e04862b00c40ec859d070e188c18a863304d902de05b85ea870f0e041bec2d100c50cbe03182f384a652520e5d4a90be2072c44c949483971a74367920b0a62072a0ecc06303b20bc64168a3c83b3018c0ec802b08da22f2101c08b070e28f20ecc87706c2080c01f806303b239fc178843d1096048c179942885e3018c42581230d521a9c6b783911479080e0ec82030bfe018c0458a3d03b221dc206800b07020b06a54806c8407018c0458a3d081a4bca0ecc1d90bfa0bc403182031096048c35486a728d60ecc1c88d6f1185076643b82f103b20d8401f86b32431072e43b849b0582072a0ecc063292a21dc4d98a0506c20bc401f86b30c02076439786e10c82197445e41d990ee0762178c063011628f416dc38105a352a46af41d989360a541b085d504a6241418580bc82db05b474a41cb852a094c0e7416d86a60d4461940a39b8a4b0c6e0406390ee018c051908b0d661082051c0a300c60bbc5358587005e21dc0d8816c81e721a405e40a380c6488451a406390ee018c0fe8803014617f41d78a3a8147018c0fe80a31fd6037629784168147018c97e86a31f02018c97e82f103fa028c1688639053e17d406e8f528147018c0fe880310ee0d841d98295145a03cc00581210c024bf4178869d0d461aa43cb81fd04061acc17c85bb0396028c89541cb85b60762051c277045a028c13a909f22de01040e581ed0e6a1c4494787011f8a00dc8a48249207503ce43b806303fa200c3cb92fd040618cc49b84db0c0218cc14a8a2d07660d84079829f05b703741978a13120903ce31986a70d3a1aa416d8c6f070e03ca16dc3b30c220b6c1c84205872a0a620f9c5311a2a15a4104919c824323a41cc8db280c7) (ReplayFast.packedGroup 6 0x1b2c1a8860315ce0de4324875f151505560318347063e055457741a7834e22720aac347063e018c3788ae70d8e09b41a886491fea205c37d815500c61d7c1578a8b075e2b6a0aac347063e018c3788ae704da3fd440b86fb102a1de440987710f8619241a886c710ce2b9447d85891156077c2cd82e70ce20adc7e0837500861b5ca4a847701b60c240e48ab713aa0554a5e46f180c623bc1a3831f15da1b2c90f80630a5a25921a3c06311de09b45618ca9068e3284655871119461b2c4b88c9f0de2487a1e3d139047240b21a3c063158623bc654826d068e327c1e38b510c7a3f6c1d7820b192e126c2f78409050a11f450846f18a5a21a21e3c06311de32a465586c30bde328c3248cab00c62b0c15d94490fda1fac3a791cd0dce0d2c47a83c6868f018c4778ca90a4614bc90f869d109628342a58c9902560d1a1bcc20b082d09b61bc826d17a50de61bc831d1ab10de61bc8d470de228bca0e89868de3247c1bcc3790386329a211c6cb0c050de6136831917a509b6031887715d60c7c65341e1841604ba054c0a9124e2f22054c0a91a560c6c56f831d0bfa34ca054c4230b42239c18c8c9b188634d41a9831b15be24b46d58d2d0b12248448e85ff1a6219244d086e703c207ac40987c30ee210140da81c30b464cd41bc84bd015209b2211cd35125a34b436d831b15be0c7418c8d33193617fc69889a103be07a45b082cd0846471c6974423925a34b469a8dab0de2108c4028d0e926f03c41a9922a925b249c5e4892d15be0c742fb8d32925b249c18d8bc8924f018c56f8877063e326a487c9cb225a0fbc1f1900e8fb70c743decaed06362f52106c20d03f200ca3bfc31915451d8e2fd86350d0216e48f08a930d091a0632f80730d090ab604082ad0f79183e17b9272874b1e14005408b8c1e243a042c08501161102104c78504110db68a482392075040e0f482eb04b63a1c3e087cb0ede1cfc0818332867b0a7c340877e802b00540ef833c802b18ec4cf83a50be2386c00a85fb1c49005619e863b075650b40318c15133e081c1008015021e0db43ed876305f90db65c98e21075618ec7b3836d07ea31fc17b806885fb0ba417e49258ba63ae23ebcef1001d1d5e3eb90eb09aa439a030c75700c10b9605f82e492370a4c16f4915956a2b02482d03d07c640fa47dcae515d62b0c5738aef06a2265a208cf89082121ae4358ace91f3118c33348e9874617aa07cc46f01f1025e0458089110e025c4e142dda1b60f6475c82dc8b2b0ed431e859503f216e243dc557112109ae35f826a823f0eac08f45998a5625b443d85988d4b14ac35248c3824a0eac55648bd81ce3bf2459c51d02c922662a58a20912f269486d9315087d0bc636988070df60bc2448c6c127723f549ca484f87b246ca1d2c5f1074914862b490ce874b14841d24663906e15c21d2c59107560cf4a16820710f600541d286628d4b0e84352897f22c50876427821d13a521d65398875183d21fe3248e3690eb044c6da478382262c02307c1e703ca2ce2085c4810216183a388c6bf0c921c443f7867104761e0a192c7e1064a0b12435cac7073a2b0a434c543193121762a389dc909f087480a482d905a246c4a4900a905b08ec118823f20310df61be84e2903f1d9445c47558c620304205848f0ea90dae3e087c3239a1fb41b5481da7ca10aa3afc75f1bd5200e401885c8b83155c24444438d1e1704221436b8c920daa401d43902dd0dae1b592aa82b7056c627406980d2110a400ce1b0a7637f2233c4670a7614f457d47e1a8424f2a3e6c9f90a82300a3ddd3ed181d031606292f48f6b0114056804908891eb611f80368f4f0e4c819478b8db2159208ec11d11b10e6e1ce839b19590e961d291e7081a1e2a16dc2db0c451e86318893d27021034096479f83a2095a168c6470856203c16888128f0b06d43c442c5a8c25112012c025058a1d743c24797995e02c497980348c4f189c7df471b80624ca212fc25f098d13be368871b00c613ba3c4c6d10f121e5c03187af06460c842a08aca8f2f1e24a1a831d064215044f6478990ee0c740e18d868f0708d444b4781863a15c2396c54713a11c7e24993448e3b4e3c30242f59722151c4f341dd85ea0772025c04b065502ee19180bb0e3a1c7c1908ac48e3f02ec38e86d10a9a1eba38ec31d01761b440318a270e111c5618e871c8e2316243b68779261222e232bcaa3167649945fb4329a8f60ca49bc459f8b16191c2138bcc8b3b1624a0640bb90ee02ea259c657042512ae2c484aa816f1ab405b41dd8b3e07721afc59d06bd0e8625983a08d73226430446a9903a4d52344c6d910fd19a66b788bc8caf0bfc3f042b38db21e220c8c2b3032119060a5886a8c57091c38a462787c23eb2308c6b1286d0c9e3248f2e840b32c41938eec8097012c10245998752131a06ac59901aa06d400540d581aa1b64317922e81ab04bc52180d50b32173e0de800a823f058408f93ba8b670c8c2d945c986460c7455345c5863a0c8c96245c38e5a27422d9c31d155d166609780bb863a02ea06ac62f283d025606a8094806f195c01b458782da0f1c1e084e885630ac490e41a18342033228dc151032e04f228bc0e51df914463178eb4825f5254097420584ea081216ec2dd0d0904be43b86d1025d13ce1e8883d001504be905812f00c6))))) (q (q (q (ReplayFast.packedGroup 6 0xfe900803e813b4dec044c063077901e618c8aa0807f1f8418c803e80b71e5c020c05f25123d8a01fc2c500c60c7c23340258d860d4c4a64013a55a30aa006c63d0d421b6c36c86970d3e1a8c006820103aa495c01f8013053e18ac54983f906160c42006c6d90db6009400681f904e9003636d86d9004a4a4404281711dee1a8c34f86970d42106c31e827703aa0e9c142835507b60fe402d8079053e0d5c4a88041085a4c0c00684ad0c9a062c15840798db61b6494883f900b6022420d82770026026c21d8289007e106425683ff0892036c11782a300f219348fb8881082a14d41bd83c30316312a03cc6430cda175c3428b0d02ba2afa012c69f256a1b64042863d004a0a744dd8179002601e2012c63d0b6a24f4012809d05363114222845d01de033204ec09d24e24a1204ec09b010a1be431e85b5127a09dc21f809d01ea011436c920d25920fd41aa83fd07fe12b437692a707f2193422581cd08d2237418883310312379a04ec6d90b6a18f421f920d07ea021437c86430d0a027492b8245081e0d541fe83ff0622215425686ed254e0cc40c48116813b1b642da863d087e48341fa80850df2106c02286430d2e1a7c2f592c902e23bdc36d835507fe12b437683f9013a19b495285bf25c503d607a82450c99045e3ca82ac813b21543ad84ac804b032c012802f033252aa012c63d0b6a24f4012820c810b1abc12781b5013e18f40b0811f013a1eac04283a7022e060c12f8201041a05a49988f63044e1e1a12fc09f03061f4c132832b02d2236208bc2270c7a058408f87ab074e021408b81b7036a097c404416182460a9208fc1b502c2047c2fe82690bf2238a08fc1b5036e007c6c9816104d2047c51b42698b6a1d2a0b0c1b7036a027c357802f074e164c9c08161241a11741c682010cbe09ac3f48269215109ae0d481b70db61a5c91d942923be27c46c18535243e1aa2134c1b50bfa4bd447988e284bf06d410685fd11c5089e2fc801e84430884362822700c62ca2113c221063e340a007c6331c8a09a4353800e844337f4110854114ed08860de880083df1b0c49b41ed8d82191ca0841d58d5e16e436e86aa832332a418f8aec80df01bc482415b85de080a030c0611089055638a93ad17f503ee0ea820280df0fbc1f3918e8087266c4be402b935a00ac46093a7168100ae59088c1172d009600e802b00621b6c03780250086089407d803f2496246207dc3f900b619ac36c801d005e00c41fa920d116e1bb442a81ef06ae1a0c33b807d07fe495c3269313062216fc0c891df0a69010e0188225003a01bc012869f0d2e1b640178031008603ec4a886ef241a22dc37685eb081e21541ef80ef08ba128c299852f0c0d03ee00e806f07f2010c1ff8235250a19341fc869f0d2e1b641fa920d0dda17ac2df945880871b6436d8367195e26fc759803e804b0054021801d004a239c2f986db003a01bc018822707f203ec0aa8ae71aa60d4c188836110ee20820aac6db01f61b6410f8ae915de193c1a98fa1296a0c4207dcab7043e3122037c6db008a02b406080e9249221f2012c6db0bf234f400f8a3102b60092021c6d90db60074368806f001621dc00a801f004a2e9436886d9001621dc3ed40258d3e1b641aa8763015a17b47cb401581f60c7400a80251a26010c2a281c31a910056012801500de010c0e1848a802b03ec18e8015004a1d0a00ac04310ee009407d87db05aa1a9418e890b002903ee02180fb10ee06d44f740fb808621dc50b8175008621dc0128bd500de0c8c54e826110ee22bc352854b178d0096021802510ee06d40e18260804b009491480a8804b00942fb85590a5e14b407d854304d503ee18d8ae2804b09b402182e9063607b40128155008609b4297852d15c634642fe84a91a8203ec15b41558a5e350a012c31b0aea009457385fd0a5a34740aa8d52804b0da4012852d0a863492012c31b004a150c11085fd0a5a346a110c52d15b907b6136831b243e1a6c12f81ed0bfa2bbc57394430c92205c37d82af15b6458c4b241ed84da097c0f68d5304423474a0e8956844315d40aa41ed84be010c13681ed28ce507449841ed86d2162401281ed0f824e642548d25283a282a0f6c8ab0726150c3a88d24804b1624364831b05d2155ca218649032617040f690f7102a1f043f584a908fa12143bc88ab117219c417381e903d60884012425f8586010c18d825f0bfa070c571425f8086487c34d826d0386352c6a18d4103261f0412f42c380860b0c0e18d188587010c1618d43037a2562161c26d00860ba418d84a9056e07b42c482c30bfa14f457042c3808635040de84cc856f070c6a5426b86362b720aac8310952150c6a182e901f716240f6404384da0554021935b00860c64174831b158617f42fb8ca11956328c2c481ed03261f0407d88aa8327192436191cd0e42064c95541ed8c921b0c3bd8c8d102a308a07dc4bd01f614b464c419386160b9a07dc4a7072612f42638c9880872eb445488ad063e0c8454e8bd517ae0d4436182b7179e17dc5e886491fea16244cb859b06d622ac3af8815102e206c13580430ef21bec184830f039208840f68fc10ce21dec39a837508960b0c94187670dd60f142b080fb03250ade5d6832117aa0c7c2fe8a9c82ab018c477826d068e0c7c576815515c614bc4b88aef0d6a) (ReplayFast.packedGroup 6 0x63690f8697038609942ff83751bf215646fd834b031a0d0434d837906ce11fc866850f0a2a0d521b3cd5306ce02a21bccddd06ce38fa1bac80509350d9e2a193490aae206439d836704da143c290436786ce132468e43678a1e15ea1abce0d1bae38b471881fd2692155c28788190e7615ea0c6c2650bfa070c12f82f9243e1a5c2ac83570aca06321abc9c9036a04d2132d21f0d2e075c2ac8603243e1a5c4aa425f8386156443b80bd04be15145ee425f90ee02f412f8559184a155c90f86b50d2e2f442db93c30ae20994610425f84be15646fc8bf700e2364212fc8770ab2097c0de854301790d061a08172822729e40898dba86ab13246c84347863604c21a0c10f281104a6802905709ba413a034c8ff118601a2071c0630f8d01a61d080e3075618ec0948068847308f40b04235868208d411c8ffa86833fe412090d8867f0cfc817823922750cfe11a882e8667108c4b84027805a009c49780b8866300c48f3826e865708c4955432786a650aa188c3110c5e2432188c063077a332217bc4730aa214a2098c311162e21740988311162e04944bc413182622cc4a0d832a826316cc17b832716620cac09892d706050cae188803e864f0c8443b8ad4862306dc17bc9dd0a822c3216ac2d50d4905e635d914a82d303b40bc4101820205a2173c78526d50b8612d8c2a8013197400442d38a0e26f2149c05511a104ce14982d3283a04ca169c03f036e04ca168c66b00290a4e14988770fb62a7215dc5ff00290a1600a82f9063a0a142fc87bc850b17ec00a41fd847e07f45e7423f80c621dc572831f194107f600a831d063635342ff8ae481eb07f405ec025182617fc5538bcd01ea303c9148bf30bf2303401f80bd24622f6c34b93c2804b00940fec1fd0f0a3052012c025050a00fc012823f181a18f49f78bdb001a48ba11fc1fd0f0a305411f8bf3182e1ab436482bb0b3e2f6a15dc0250c7e3de460b82a506a60b4211fc1fd0f0a057c60a41fd83fa303c14885f7056d07f6148803f182e07f46098bb71fea2f3440b86fb102a1de43248231064e30345ed851f17e617f42c78aa6846316243248813102a205c3e187790df622ac7e083dd0cdd07f62ff82b6817b16247b687c10e4216b2039c6c70c920caa012c0bd06120b4c01280730b22180a039c073154e02f61738c150bfa02f20afc70d007d02f65e68c0d0612304c1698c0f05ce30549148bf30782305c3c6848880e72f340128073045a057c41f862f06120b4c3eb8025045a01cc0af883f0c5e0b4c1c581fd167a0c2460982bb181e0b9c60a80bd047e48a45f983c1227a22f480f40bd80e608c40af407386120b4c607822d004a084c91f8a070fe20bdc1708073043e16d405e42f785a600941168213247e281c59e830918260aec60782e7182a087c89e83c1265d057e18482d3045a009418882f702be180a188c22d06120b84169802504520c4445e838b0c050c46116830905a6303c01286030c5e16e40fe8a11043e447c1f2900a85ef2cf41848c1305760b4c607821f22310b4e1738c1501eb1b2c158402581ea0bdc36d82d3167a0c246098025154e0aec2b886710fda1f0c909803f181a1fe493440f586220b9c60a8b3d0612304c0128aa70ae20a9407a85ef18190c461848c13004a2a9c60782d30ae22cf4a2e87790fde5122169c309182615c43238c16804b0b9c60a85f7062230341848c13167a15c46078645182e0094169432b86a21d7a169c2d305490c4617385fd18290c261738c150bfe0b9c60a8b3d154e17cc607922917e62f341e084ab0bf2303217fd26510f21632173cd87036a4c3a08bc353022d0b4e17b8d8685871e1414842b793ee514c55342af964e062c3df42a5854a31fc17382a518fe018c16142a5855e17f415242af95760adc61b887706362e9a152c2af054a0b0c63f42a5854a1ab415882ad0d960b4c8f742af80c60aba173c32315750b4e63d85fd0bfe31e463e8c4705620ab4914869b18d232044728393058b131c01f42c3863a2e9a15bc31f15750a961528ba7056e0abe1578aba854b0a9415bc063174e17fc18e8c7e85630ab490f42af90ee0c7c61b42ad8a5a00fa152c31b15750a760e79235098d0a56324859d287219ba063c647018d0a16325857084d30c6c60440978016130421a870907f6309a026d32b0c6a1abc13485f9012e1b8400f800d0099025e0e185fb04d21cc42f685f926560a1424884990d0619dc3f8800b0362025c066428584d217e42f685fb0e6216d41428d1110aa0a0c9424285803e0a12134c5f9052a018c0e1812f036e09a43d7429583861f12149c8ef15d90a162fd88ef126909ae3578432809b124c31b85b50bda51e4026829483c717445918b9903c6307a085c6470c7e042a134c54d0a9621dc1e58339079d05be9558fd502dd099623f93f884bf152c4fc425b8f0a1b4427840699ada02849a68068848b295c1e08a30843300c400e8218840306dc01f419983320802117c2df0fba0a4c20b422792361b82100c1d5027e24a20c5c18b164d07e6555831915a106660cc836483ab202c2ac8228839b2a8c0f28b3a831719243238b2483130d0413a41798b024c320b4c2ff222d058613f80368217162c04f872908e6042a08fc6ad0b61045e12d864706660cfc3a38687103610aa07ac2bb03ca1e62020c2d30081)) (q (ReplayFast.packedGroup 6 0x20484a8ea1019648e401682750c664cfc03d90a3010a00249e18441270223e422f80b90e1a0b0a03dc07d0106020484a87f3019648e40168275021a378c0ce907d21623a84356933f214601ec236861d21561aac26e86cd050d01ee041807d04d9016e0cd811f04f61ab403e805b019611a4232836305820bd40ce80af1bc647d436c840b0c421aac13286cb050206ec32882c30419016e0cd811f04f606a416085e300fa0204748807b267e424417293c30fa63d8c02d82c502ce07c2172c08100fa178c0ce907721323a4428182650efa137414341f1a78610340f882e4858b0b3c4478786858309ec2f1811f267e09ec0cd82c1134614ec4c441a98336047c13d807d260606a436686cb06c206ec4d2865105ea08340ce82c48353047c98186ad03520d8c17a8de323ea02bc36c870a85eb066c08f827b00fe01f4843908921061b8c168c917069a2382162c28105870a1c03e8261215e137483f428180fa429c850907909ba257c4b4855512b5098637182871346154c4c4419b8336047c13d91e923fa1ab4041807d1d421fcc6f191bf0d5609840af856a84c301f40418081212a11bc235848d050206ea08fc11f04c10b0603e808121364264371909084db42cc85886e304d90a1e4788969069e233a140cc570ca24232136c26d134509ee04f8261a4fa0982136c545128909960ce85030d5a1b347f985050822032c8fa4261927e14fc4b7420da11e42d42df90ac815f4c0405740998d8602620fbc8c9063e21820e6c1cd03ee14bc012417182e23bda0fbc1f703fb215c2a0898283ef06f40e6c1f7039a14ec4c141f7933a0736156802482cb00fc3c284ef0d6e1e24911816500c63814a5491c303be1e9a0b2c6d10f0a05920c6c03f04ee1b443c28789096e05966bb82c2817b18dc9a84033a44614744318f150bc202f40b283a9031a046c1e8863d041a0c54019418d817a14740b28863280e058c0eb40bd817a18fc78a88630a3a06341db842d039a4fc490684fc839b1e2c05e418d817a15940b1c6db294102f60b1812b0e1214fc21a40a993024aec60e408ba6ce0a7a021c3b30772013c1434025831a009443b80430bf237e40458bf50b1217fc551821f01522ff490f86990d2e15644aa82131676073432b82ff09561f043e585710e421cfc31692530c86189412c86510502448c15a83df105a145c88e408b804a21dc2ff80430116070c0da872d0179022e0fb802510ee17e42ff8043031a487c34b85591bf2070c0da80bd0aae2554109822903fa0984287821f22d2448c4ba8fe7011507f60fe821f0782143c8af897522d107de01288770bf2010c0c6921f0d2e2f5c60f83c1095625545a1402590ee00920b7c5510b0900960218df9004a070c05e853b17e100960fb801502de0634021940b038600920fbc18d008637e45fe8bd7078205bc2ac81c3017a11fc287878d0ad2078e8d990db237105be021816f00e250740e189fd0a8e02f20b7c16f008621dc0e180f482df15d401f4043a43e1a6c13282f9031a487c34b85591bf205bc02185ff0bf2145c98a81fd0386255410989090cfa19fc3168229121e20b441f81e3160621ec58f404382de010c0c6921f0ab237e40fb85fd262a07f46ec83c104da070c3cd91fd236509b66fc8dd90a1e070c70841f780860d1a0b7c5a105f237e418d816f0bfe145c0e181b5004e146c79585ff243e1a5c29b83ac82df0ba40c6858907260d040b787650b4d05be021831b026209b4174818d0b12168490f86b51bf2077c0f4816f17061c5c5bd81c3283a0bd20b7d21f0d2e2014166921f0d3615641d987e503ee3d4a037c2c108ad010e90f869b0086070c13d404385a217f4162806f049637e41b780270a36070c2ac9315243e1a5c356866b027e1b844948375008501be6fc82c505a217f40e1818d00de19241c9921f0d6a1a5c356837106961b9c37088130f86166c45581fd08fe0e446e9863102de383a168c2d105fa0b12168c66b105101be03781c3243e1a6c13dc03f03ef052c264406f83ee37e40da82d100de143c2a38a5880df0b140e1921f06820634174831b0d2e156458d85fd1c2a207c0f481df172a0b3440287e51ea5010e0218015061601ba0fbc35703860b140da81f706362c6c2a389e083ef06bc0c6921f0d2e15646fc86ad0bfa009c09e83670fba092c12385590ca217f4335818d243e1a6434b8df91ea61f940fb8805087a09ec5b38b95170a200c5cf4367a62a0e4c33586e106ea0d9c021c04300290dd621c849a86cf19ac00a830f220240141e085bf07ca06e46ed4027804e296a1abc2c50682145c0a58145049a42f418790b886ab0c3c115915e85fb487c34b930a858b487c34d826583860b1212fc95313b60fb41f3915483d70f5c018822a831b487c34d81c3058a097c2ac818d03d617fc17e81eb0bf217fc1c9825f06821564132831b04bd0bf618d8a9084cb099458e41eb8ab207ac20f81c3243e1a5c917803e83d706341c981c304be0d042ac8df9045a17f41aa81eb0a7637ca0f5c1eb0e2614ec5c441eb83761f043e487c3239a1ce43f682fd03d207ac5cd8b81173a2d8c28793490caa11fc1f9835b0ce61c641f842fd8f961d0417e43559c1a2e3c132c2e903d2291a0c6c3930386487c35a85591bf209942ff85fd1bf60d2c1ab818d1c3a386440e864b1c2d) (q (ReplayFast.packedGroup 6 0xf1a0bec7ff192102d699e80b4815f074443b80af03a208b40be812b0ace0c8c0cdc31f19e6244c2a28cb70bca12dc9eb417d815e0c8c18f817d199102be0d080af0d9a07440ce85f3063e1b540f881f71372066c1ec8975262a436c0f5933d271a26dc1cd830b06d9066e0e889b9015e1b540f881a10d2e06742f981d10d66066c18f8409120e0e6c1d981cf0d060cfa0fbc0af0daa0744116869d0d9a0c0c0cc81f1033a17cc18f8409241607dc408814101824f7449983d9104a251c26a8cbb0a2a333a0fbc1d1015e1a7490585f308121b5411686cd03e2212c34b819d03ee258c1ec80cf118e0a4a0fbc36127ba4cf4451815a819f097c18580ce83e30c7c05781d1033a326434b85492786325a0d0c1d1033608fc0cd831f015e1b3466881d1033a330434e822d0a1607c429781a083e30c7c0cd89b4815f07440ce80ae83a30c6c0cd8323063e02645dc8bc1175a2f0c35685f324521b0c5dd8bb3043e16241e085ad09561f3c3ea8b370f861bf431c8749175e13e45d8852d1ef2225c1b08ba305da0d4c202831709a646420e6c0992151066e19181bb063e17e4026819b19e506ee43b8098835304bc10781e109e6002c3d788b5109506860cc8302833f00fc0ced23102561d320b3c52d0049026604c8167004a0c6c191819d0a8227fa0cec31b037a05c20cdc53b013105fe89a82fb219d05f629e809882cf047c18d83230132059c0b8c0990a7603d20b3c52b239d057e292803e81ff1acc36d82ef0dae03fc0e884b881330c8c04c887704d2043608f802481330c7c04c831b176a3f8c0af409986460c7c67380990219057e191831f19ce04364b882b081330c7c18d8bb500ca0c8c673822d0d3a1b3436587f1021a057c66f83b10bf2327410f8ccd045a339416f864901324e5c492914682bf0c8c18f8ce7193a1b2c08685890d9a1a740ef831f063633345da85ad0f9e1f0c2d38303073a04ac65e411f8a5e0ab2086c31f19c102be4b8803e8133512c5468b5480cb34fc0328b1101320c6c605409980ca2c4443b80ae80cb043470580650bfa37da032c10d1c1617dc6ff806318160ba404c810d1c160094914852d1ba201946d0410d80c60c7460540af863e33a204cc31919d1020e3c18ab0810309a4587407f838642a203ec0a9073a4dea03dc0630bea17fc16b86c480b711840d04011950229f43238a8480130024190805b002101cea42866080b71e14004401180120044452832300c62192008c31d0013004400481cd00f90046008805b0632222c031831f10bd004618c807b0022018c2fb85ff118a06ec03988ba80f70c7c004854110e100260e68009105601ec00481cd063220aa02dc00900b626242a0885a80fb150447b405b80b601f404187df0e8e150400886ad039a01fc04088f71d8a234c2a685631275020e00880830102026430b80af0bde06ea057c0830102184c30b810d135502662a0897a80fb01f400480830102210404c87b30e6e016c42686130c2a2144026884681330044004883b00fe020c29e853910661c3441c407d8012151c29d883a80f7209c031831f1045016e3198011001205c43ee401183fa00260e680091222004445f8063063e2212008c1cd00120c644884009839a06dc08f80110012020c03e816306c2016c03d82a5111a23841a890a30132236c15e85cd22f102669e18545119901ee004801100b6058c356807f00fa020403d889f069a0cd43ba821b0e6e395c4e68d11055226c430a89c680f7004402d836100fe020c03e834f222a05f4851405b91fa14ec47b401180fe00442a8805b00f6232499a93430cf501ee02d80110aa201fc040807b00c602640fb407b80b600442a8807f01020c6404c88a080b7016c0088f0511c2245c77b86ad00fe01f41b0834d21060a3c370405b80223c1403f808100b6245c4708361069a443202dc0111e0a016c464807f01020d841a9910c80b70044782807f01020d841a8910c8023020403d805b002201f40be909880f7016c03d801100fa02041b0817d212101ee00480af050e0b442ab86e300f502be02d8011015e0d441a988c8815f02bc0bf9471007d02be470891700fa020499f834d2121016e00880af0022002430d92630fb9004600480110c1e004430d8ef70fb9004603f80810bc6444402d801102ce443c0088837001215dc0af41679d9210c422e862d05e5057e03f807d010223f44d182a51126263c76287750436395c937899910da0c22008c08100fe444c00889a3132a191c3278999021b17cc0dd401180fe02042f18009002215dc887405b9dee0024356861900b501ee03f807d010223f44d182a51126524c76286bf0eea06ec10d85f31cae266202dc4690bc63bdc06f86e1086e029400e84128013002413d805b0fe601f40418081212a047c03d90a31b9e067a03dc08300b601f413d810d216601ec0cd90b10dc635ea086c15f04f601f4041805b023e1fcc99f90a3033a41f40cd90b1050e13748558eb900fa020c2f38313211901ee004808300b601f413d811f0fe6067483e819b21623a84042863f278611049c09339214601ec85988f9021a0a1c90384dd21550436365808300fa41f475086ad0e1a0c4c84685e71fe6203419e407b84f6020c03e805b023e4ce4851819b2162057c1304009823e09ec02d87f3033a066c041807d2162) (ReplayFast.packedGroup 6 0x3d0c220939d07021bfc1dc928f0036438c082415b877e02340ad816381de1a0c1718111038613b20adc3bf002a1abc35886df04aa39c41ee8e65076611041c089c90772391c00d800704de0f0430f807b0221055e0ad815682bf4dec29e843482b7056c0af81b7024d057e35686b10e4d056e36f86af0d620ecc348815b0c4a0d7c3148469139219a43c4415ba6c2002a0abc08d00a61b7c0ab815f0886058c0ad415f80a61abc34886ad0d621b7c1a1815f02b61a3c31483a482c7055c0afc01507be0f840af827d1e4e053c728415f9eca053c72c415b9e3a09f47ad41579e3209f47ab41498d621abc36f801702ad04167a181051f663f820a0c6b305cd04ee356820882671abc356927480a74d8402941278d6200fa07cc2e700563c8a043c6df0f69014e02993710bea47ac9b880530d5a1ac4359937b04a2092c04380f90a860a440d88525024e161207cc6ad0d661ac49bd937100a61a4434680f90a860b3c0d88290824f1a4434680b111d1014e357805302131ab430040fd81fa193c3228e3a820f38ac14b8e2c81fb21fc719405380a61abc35682550c09014e35786ad00a60b5c30240b385ce00aa029c2b501661a0c9b8801504a219e426786af0d5a1ac407e8221020e394478793931e5a001c2df83eb1d623c7478c80530709041e35680fd1dfe02cc9b886af0d66226c0838f3905b20d9497f8b651f320c2c7a341078d62057a082cf431fc216fc7dd41019caa39a42df8e7c81ff005435786b107d60f947d180070702272475e40fda6e219e435786910d5a1b7c359800b17da188c14180fd0a4a059405440fd8d1a1a4c79c838709f502ce1258228810f1b7c04380b2805b043c4244015802a003415d8132802b00b41d280150db200b431687851cfe0b22016c02d00c621dc0c840cf8f9e171a021d2d300850326031866b0c11030e061927e80a3063c02840c5818a0324669806306322fda064c10d01922fdc03180c481930c7411040c5801a2c12044c00d158e018c9bd8c99011217f46604089801a2b1c031937b011217dc66140898112331c665800d158e018c9bd8bb10b121924421832b084e07a45228cad16a61b6c40240898112332400685ff158d02260449316816f373c43e40218d221abc6c740098012008202bc00900ad02be004898c813300245a64091801230fa038c009209501460048b2c8097002498240478c0a0134303402d97aa0a1447340199256003600c800d045a48b2012d25d0441006618d8171001a08b400c89710bb208a200cc22d0399003600c80990019006643b800d804a00640068361267a02bc191831f24425134016866502b605dc2f78899062100b60128019001a1f8c1b086d71d5e014408c8901289a0bbc36d933d0d6600b4365934f01fe0f32016c019001a0d84a26922106460c7c1ca4025803200341b086d70db61acc3d280af045a180a00cc31f063600645dd821f015e2efc006834b267a4f745e188a30cce1c441be86631771006618d831f06462f04365897124620c92006c0af045a06ec00c800d0296012a00cc31b03760064191831f178214b42978324801b06ec116831f063600645e180af177e0c8c5e0800d02a2039401293630ab200b45dd402586460c6c0dd831f00322f042ac822d0a2e06ec18f831b00322f0c0578bbf001a2eec10f87110c922ee439880c9071608ec3309146803300940238a2b008e00940dd800d045a02bc0a58091045e0062023c14d045a06ec057814f003200340488243044e0c1a012c22d015e182419181bb063e08b4057802519920034023892900e2052c28b8eaf1fb61f4416f82b904b901c60dd80af045a012e3c38018808f06ec0a6814f1d5e3ab40d0402d843e19244a191528033003411a830f061a011a006c01910ee0064006893900320034016822d015e012c30186cb028e487a025c19d041618f41d786d7292a0c1c2ca804a808f406c1209138801b0034038814300321acc057822d23dd00361168071003200b405782df060e08540ce800d008e02dc293852f027a00543d880cb294e0f4c39540b7845a02bc16f83070a36392c4c986cd0a460c0c25980c5015e0b4c00a4047845a01c400c8047060d01c611680af05be00640388307003208b405782df00e200b4181869d12e200b4006822d015e0b7c2f785b5245202bc00a822d027a02fc06594a710220f643954071815e00b400a85ef00320674006822d0282049c0a18123033220b408085b50b5e07ec06782d305063e9486d8163016d00b600c887706460064012831f199200b40918898805b0064183822d015e258400c8eaf028a0682012c94b064601c40cd401980321a7434b869b001a04dc057831f063600b43668149004900b6057822d21521824303826b0059006604c8018805b06bc09e4019845a0c6c00c80f5063e150c5d8832306360c7c9188bc0801b0c6c07e8107001a0c140828137045a02bc191831f068a00b401290a9038603d42a381b513fd00b6083831b01fa0034182813b045a00642b4878d028a087200cc97100fd003607e81050212041c0178019005a04dc1168c7102fa0d14181821703a216bc35586d9001a49ea0e8c31b045a02bc18f81cd004b1ad436a86cb004a2efc5dd8bc31746087c1ae82ed06a61da20bec22d01fa05f20d0c22d015e0b7c19187d10572)))) (q (q (ReplayFast.packedGroup 6 0x1002053c6ad0d660f947e382a70cda1ba41b484f08143176c01d80a7010e025c2ea8247002a02cc0508fc707ca3f82059c56f1e45028600a86af0d221ac436f80a11f7611641f08fa929120ecc37f870108361d4c98390591d463adc3118fcb1f0a0dec201860d1ec1028635786ad0d660282053c087012e00ec35786ad0d6639c42ea82471cfa3944050c66d0d16096c6aa4097807600747bd8e5d0bb63dcc04ac3e50029019e30f8f84807700ec00e86af0d5a005405086010c12019c73a80951cca0f7c5098e68812b1abc35886df0766005c093848f092a06c406640678d5e1ab401d80a10c1200743008a13045a005400e86af0d62019c04a8f7f012e3efa049c5e7291a024a052c01d04ad02860a386ad0d6203b43798583094614c422f9160812f0f847d683b30876106c0b08ea6812b005400e86af0d620fb41f38fa31ee60ecc21d823d0836058474e40679ca23c741f38f26807700ec0338e65012e117c04a86ad0d621acc0af4097802a1abc348868d0d5a3e8c35c83e702b23eb2033c6af0d621acc02a92ed00ce39a4052821904ee0ecc006841b0141019e0538055012e39b41bd8451003a3974976808703be1abc348868d0d5a1ac436f86b307664b4c20d80170876086414d8e4304b2091c35c8e550c86014c054937b0a86130c1488403098a019c26d40b18d5e0422053c6af0d620ecc35786b3014a086413b805525da0034348868d0d5a106c21d8037002a0f9c75381590d71029602a89a8812f1abc3588381085a0eea045c055003a1abc35886df0d66084c38d8c71077610ec04540878d5e1ab4304403b8d5e1ab435886b3010e00ec35786910d1a1ab404a845f0d7102560e192f480770e4c36f84630076023449e8052811b1abc35686b10d66021e054937b00ff0e7400a4053803a157201dc03b0386128201dc6af0d5a1ac435980a926f60e7c384401d80761abc356801d049605aa00ec07f003a095472a805306160dbc7304053803a005435786ad0d621acc054937b073a399405c801d00a60c3c1858e492876398203fc03b0d5e1ab40b5407b8d5e1ab4302403b8d5e1ab403f86050496095403f801d00a61abc34886ad0dbe00ec1d286230d1e040403d8600807701fc00e80530d5a1b7c110803b112e040203fc01d00fe014c34686ad0dbe16ec043822d04a2092c12a85f5004204e473e8e511caa1a3c0e48fb31cda1cf497794ad1cb20e9401d84431db20a2421f83310e05021e00e80530d5e1a3435686df0d6604cc3048eff0426023409c80f90d5e1acc10986ad01ce22f402280870129023635786ad0c123bfc12486af0d66084c00e86ad01f100ee00e86af0d5a1ac41d983431cc9007601d80530dbe025c2218ed90d1e00740468149087e117c1678eff0362253a00ec03b00a61b7c347809708863b6400e843e812f0234116805300761a3c35786910d5a1ac436f86b30766094412589251d1e188c0538fa7014a16ec300871d012d029e35786b10766005401d8e8f26b2014c35683eb068602ec7ec40a59f523c6479d8fb501b2405a046c13300a600ec34786af0d5a1ac436f86b30c12181477f85e90426023422183b3012b02540598428812b01fc00a80530d5e1ab43588b6916e22db45b7817916d500ee03f801500a61abc35686b10d66029405380b11f763f441f783b31f7e106c30485310cd63bfc33c857504263f1c78e80d1089e00ec04a40b1814e029403f80150d5e1ab435886b307ca0f847d4860907663bfc20d821301a21eb479140a7826602960a480a5014e092c79e801500a61abc3588fd101720c2c7c6943b061e3b92053c24b002a014c35786ad0d620f941f383e1014e3ea47a18fd9017214c40d8813d061e3baa053c149014b1a0c08880b1036213b2050c43b006e3a7203fc6af0d6609dc03f8251042501fe13b807f003b058c0298703003a03bc36f86831d1e253c22180a1037a07ca03fc10504ee01fc0ab8255014a092c05386b100a61ab4298810504ee01fc0ab80a501c200540db9167028e03ca053c0e1002a014c35786b1039e02e48b381810a35029607080530dbe1a3c76c843f014a029c00e83d7036a17d41714157802a014c35786b10dbe3a8c0ab8e990766110c2208e9d07020f941dc80491c85055e00a83eb04aa390a082c07f002a04cc0828a93008a3a6475183e9029e3a9a082c27700fe04cc06886af0d5a1acc07cc0b31ca1034600a80530d5e1ac436f808d1d460f941f58e9d1d32110c1d9408d8d5e1ab430486790d6603e400a86af0d5a1acc1f283eb07de02340598f1c811b014c35686b10dbe1a3c76c843f1f5a05c4437407f811a014c35686b100fe09dc04680530d5e1ab435886b3028200ac79390a90386345203fc5310d5a1acc03f408d82ae09dc04680d102c6052402986df08861c0c34783a321b600c462a85e904dd0346068808d002a014c35786ad0d621b7c1258255020a11140ad8e711cca0fa41a18e75017702ec0b8c1b70a61056e00a80530d221ab435886df26b23f4434789250c4609bc01883d70ff60f4c2fa80c105c6070c298813b1fc904160468149002a014c35786ad0d621b7c1d98443088239a47dd8f3d07020fbc1dc8fbf003614c413781b706161d5444a8f8c81a308b404680150d5e1ac436f83bf02b603441f083e502c63ea4791824b0766) (q (ReplayFast.packedGroup 6 0x477c00040398002000c34686931fb2124c2b489e50a0100a631383ed07ce3e8a003c5db014100060008029000e000c335801d001a20d401d805706d2070c09f81b500a6051c03585f500fa00e425f8fe91efe0a9c028407d8d5a1ac475d8ec723c6375468a406b801a1ab435886b305ce277ca4f80831d8d015e3588003000e00a4000803b0d5e015c1d98147027e01667d684bf1d75015e00380030d661ab424982910d62150c9bd403b811a00f441a800d0cd60da40df8053028e00ec02882a706021d6478d8fe8807700740388f7e8003001c00e868d0d2600ec27f916108be00540008525093a1e3c00c405181ae25aa00cc6af0d5a1ac4359807c8003000c00380290d1a1a4c01d84ff22c2016422f84cf003a00647b780d7001a3b840c7830f1e76024c7da82a708b6014400080568033001c01d868d0d2613fc8b08525003a1abc35686b10d66478c1bf92d314260b9c00c4059802a117c00e86af0d623e0c0068447083601647d88ed906fe4b4c75481611e510166359800d003a3e0c06b866b0d5e1ab4358803d00d61c1c33b875d1fda0a9c165836900f900ee0148007000600ec02c8fe5014a3f0c35786ad0d62005429883e109260ecc7d840a58d5e1ab4358845f240e0f6400a85310d1e3ec42f484930386002c0904059807600a400380b11f86481c0388fb0807700a4003803b00b2029477280b187ce0052052d2071dc201c61f6801480b300ec003800300b23bba01dc007000600ec26b84dd00b23efc187870f1e8d016635686b10a621ab435886b30926070c384854926f500ee01d86ad0d6604ec0aa403b83861ab4359815480531a3435686b10d661a4c73c80291c9200ec73a84ff09ae02cc68a403b800e00ec35686b10b0614c201dc0291cf2001c8b08525002a117c2678e49031e1abc35686b10d6612740a687a91c8e106ca598723260e00ec732807d01da06bc066403b803a397435786b11db20dfc9698e4320b23942014c029028e12fc73a40078076016403884cf014a392473a80070286391a052c01d00061b7c342805900e20294267803b01623f640a180071d8502c600a801d00061b7c342805900e20294267803b0d1a1a4c1f283eb016209c44f880071d7902c67d684eb014d02967759161002a09c41f58ee080e3016401d8003003a1b7c342892500e239240a38e7480e3005438281471dd60f947724059803a000c05280150dbe1a1402c892500e2029c01d86ad0d621acc0588e791cea02ec73440b1803a1b7c3428925002a17d435686b10d6602c41f28fd91fba02ee29884dd0167070c0aa40b18d5e1ab435886df1f7e14c418781b103823cf4115822300620652053cfa31f520f947324071803a000c36f868500b2249400a86af0d5a1ac43598393084214c40e1807c80b3000c05285f5045a04dc33591610506029c0388059031e3f7473c81ab1fa501c6001866b003a3dec72e81ab1eed016635886df003a000c05285f5026e4584141868504e210fc35786ad014e0d0c8fb8031099e005411680590cd602c47388e791cda021c20e8071054608ac72a4071889a012c0388575031902c61f58fdd1f96114c11580911e85029e00e8003014a1b7c342813722c247dc0188271099e17d47d48e651ede3ec4226818f012208ac79d40a58006003435786ad0c0a007436f86850cb61ab435881411602221c01f854b035a277a01dc68d0d5a1ac434985070b0a00ec09b84ff1a29021e00e80a4807700ec04340a5a76e036c72e4087800639c40438097897e3b0a043c5070b0a007436f86850d1a1ab43588693002a34549ac827113e100ee0098e49097e00a609f8e4680270fbc00a4003802a021c04b801d04ae1abc35880130052399405c83b3000600ec73880db012e3954043822d0d5a1b7c35992d300aa00c41bf8381043239a422088d9051a112c1f18f871cb239d472386010b76001c0c384cf030a14c409e857f1c92137473c40298076004c73880030d5e1ab435886b307ba39a430085d31cfa19b4278868b036a0e743c48dc28027025c01d80131e8600a49ac8fd9061e051c77540298076025c0098f43003a4edc043822d0d5e1ab435886df0d660ecc05c86010b7600a4969805500620e0410c844111b20a347958f611d863f1493b88d48027000c043822d012e1abc35883eb07ca004c79d8f3d07663b641fb827108363a347878f4d054e19b43a2401387ca0fbc1f58003010e08b401d86af0d5a1ac435980290c0216ec0528fd11f5a174c7da866d09e206d43c4814d00263aea052c6af0d621b7c35983b301724b4c02a83f700620e0410c844111b20a3409a8f5b1d7a3f1493b817a8053021c04b80a48007021c11680970076007435786ad0d623dec72e8f33276e000c37f928f002a0fac1f28f6f1ee60fdc13886011e264a5c51c400392ee00740148f6f0d5e1ac41f28f7306fe3b644e48002814302840538e51046e3c3a053c23d0421028600e8e5d1e2608cc7994097816200ec00e86af0d5a1ac436f86b3012e021c05080a71ce2176c2ea82471cd239f400a829f1ca20f743368e6505c213c405c804f05f606d476e40a7814209dc04380970076007435786ad0d621b7c35985db0baa091c00a829f0166029c7f08fbb054e11641f086e91f5252241b483b300863adc37f937b08360dcc7e587530a7a) (ReplayFast.packedGroup 6 0x160008065002e0014015810b27021eac701840d08165104217402b8042001c0008c7518120bac5c58065022e093c7014005804231d40328393005609640028b8b006a30240318b0f03ca3cc4a329426806b1c4c3e0876f21f9001601582590fda00140108c7500ca261400b810b006a380c20682670072017c0968081059a10d201cc017013e0e4c03281df00aa16ac3e0876f05da0d4c3fa833b1812054c08e818280570e4c3f68065002e00ac5c5809f0c7e042c14d8e03056a008c338402b804231d44098065018e380c3188023064d00960648c08800b0e4c032847323b6358433784571c06190c00282208047190c3248024804300044398016803311ec00a40178042006400b84350a4625c435a86cb00ca00e42fe85ff005600540118ce519c233343248231052a1b9417b85128047006400b8435007200542ff8319004500e60068019002e2a9418c8aca8057006400b8c010632337a014c001279d008e60385fd0bee3004601806504623fd2010c019002e008466e831901e900862a38019002e27d418c8a14803b00042b140198f12070c08693f2800f018c0034017802e018c003819d00c600341cc401790ee018c006947e800f003458740018052000400e86af0d621b7c00386850032005c0248385004100660038015004600041f4814b012d001e00a80230a0e000435686b10d6603a400c845f26c24e449bd85190a16001c0aa8f390199006600a80230a0e000434686ad0d621a4c015801726be0062015c6af0d620ecc014801d0d62008405e803e8047008c0a280008047008c01c8eef00021abc356802b0c11008e0148039003a3bbc00086df0d0a1a04074802300570934028402180520082011c015000201140568efd00361b7c00e829f0d5e1ab4359800d05ce4fd4590802b044a008a01cc14f0001008600086af0d1a1ab4304824d004100a60938029006f06dc3c44029824e1ab435986b103864dec0038001215201dc03a80150d5e1a343498029070a053c0a2850102aa142c7df8eef09ba0c347f288811f3100a609381c3002a006400bc001029e052c02c40078d5e1ac436f8017036e1cbc2ee400387d20052000c001024e001c00a802907ce0fb41f78003006e124c7dd4001824e001c00a80290002000c2c0801d0dbe1a141389358805300ec00380150006007436f86851ce20f8c1f48e6904e23992003c0150002001c73a803d1cd200a473283dd1ce215f424e88828053001c73a80010d5e1ac405c80291c920694273813c80531abc35883b3000e39d401e8e6900ba007472e80030dbe00a403d80390876013c75b86851ce20ee4043804300960a8c1508e550ca23962025ce6d0892007472e80010d221b7c02580530c52323a029c00108de1a541638f5d1111012e1168001000619ac00e86df04ee143414c804b030a1e42021c6b10d5e013c1dc8003003a1b7c1d9843b0d0a01ec00b80010d660864123809b1caa22041898e608073001c014807b045a04dc35786b10766106c73a803d1cd2007472e80030cd61a4435686df0d66390c06980390d0a39f405e842d054e116429886230e8a133c72880f725a608641238e4d00620a6c0c482428073390c35786b10766106c00e8e5d000619ac36f867708820e0496980431ca21d1415182a11caa019c72c4029800e00e40068028807316ec35786b10766007472e800100061b7c359843b009e3adc3428e71077239b42fa846f0baa021c224871b1caa394404c8185111100a635886af0766106c00380030d6600a496985f50e3500a6721801d1cba000c33586df1ca20a7c3a282a305420a9c72a8e591cfa19647c240078002007435786b1005211ac01c803d1efe3eb41d98ed906fe15b420d8ea725a6001c0b08f26807b0004001801d0dbe139402b857d124a1a1201cc029002a000400e86ad0d620fac02980391efe13942be8530807300a400a83eb00a6000400180390926015c02d84f51dde00f414185db00a30c3c7a3403d800200a400a83eb00a6000c01c849300ae016c27a8eef0cee3fa41538497083600f433586af0d5a3f3c1bb808d06d201ac302822d00a101ae000846b000619ac2dd85db0f3a3d1c30683131eca069c7cc405b80060004249856880af1ab435884e50a61014e0008003003a1b7c3428fd909ca249201cc169000100a600a8001005200dc1f583e102d23eea01bc0150d5e1ac41d9800102d2029a014c015006e00a400e83e11ee6000c1f58fbb0cee3f1c153866b001a00741f08f73007a01441b480188053005401486b10d5e1b7c00b80010006007435680a71ede3e8c2be849701ae19dc2988fb5099e139c15384591dc203dc02d8f00806f106c00e86af0d621acc01c8fbf1ee6014c21d8e9d00ae00dc13b827f09ee3c7202bc01d1ee608b411e808b1e39014e00e86b10d5e1b7c00b800100061ab434280530a62139c77280570882013c1dc80310dea3cf41898f8d01be220202bc6b10d5a14c426780ff1f75014e2bf80008073005400083e5007215fc35886af002a0f9401c841b00020074356853109ce00ec7bd8eeb00a63f2c1c08eb725a63a8c11c8f2280a700541f2801d1ef6000c36f8685099e1abc358801700020fd42288441009e0ee401880570baa014c7a181850121015e1158f4306263e5477c81bf1101014e99280008077))) (q (ReplayFast.packedGroup 6 0x26e443b89710d9614bc02b8361001a1a5c0ce8063066600e41d981db231640ec0588013230e436c8c4401180c6062c0088b2a80b30374003401780ae21dc031801680af001c75782ef10ee489408c92c72251013690f8006806f46c48dc80b120a9001e003805700b20134092800d00c6212c46581b7151e00da02cc1b71011015e0da8006809b0804003404b8112011e3869223000d00f65548319159d00ee4918555056d00de035805c802b0f7400a403387c60052017c3e1002900b61ef801480530f0400a40258a1e0052011c5150029007e0318198803b074c07d40118b760aba005c47f0029002601080f4800f02140028081010614ac0038069001200742a0805900ca12bc1768057001600740168083010219d41c98aad0256011a003c0090106005400e8007010218c44b9801f0022071c002854100ea019402f808b003a150402c86c100fa182c040867b06a6204c40b87710df643f419a825902ba008c2528671090611d415081c308aa098c0334009807600a4041800900c60ce43044009804a0022008c52b125d002602d80750106005403b800b00ae162c00e805900fa1b6c20d84bb010215d402f801100120e5c01787c10b4a07a401b806c805f1b048e6872503da1b94975855f09950026360858b0b461204790881d0f82120c15591cd03da1b94004854e803b001c04180811e2a14742f084b110c61b3c04283a1000a150403d801d023600ba00ec083010202140028541003a002c4318393000e0194025803d00ae0134019806700da040c2de805a809b02040418007010a00142a08065009600f402b801d0016218c1c98f15021e21dc02d82eb1cde01b49428036807b1b3c25886310b2e184401e404b8106020404280050a8201ec28e83a1000e1b3c258895d0ca60a2c023c05b03860c64033401d8106020443183ab0109001e042804b0106005400e80870102001c459851d10c6002c1c98005115615043e0806d00ca017c392806f1162011c03a4007800e0054043808d008f007c02b4007802a021c023800b009a00142a0805f0116001a026c02500e9011e04180470101012e04180770106005404380810016012c28e8863072600142a0805f009a01be040806f000d0236002854100be022c44880588097002c043804b000a150402c80050a8200542ad8007009b00a403a404b804a017a00ec085003a02140438083010218fc002854100ca017c0498075009a00e4025871f0066019c3b5808d069e177a049c0050a82017c00a80870126002c118835c8127020c03bc08100ee011e16a804680ef17c4006802500ed024600a816d0b0e291488d86f680d71514035404ba52618e492b80428017002c025402d801600b2011c00b004500460058010811b002c122408b80161f9a043c00b04410216005832e8107002c393408180164fca03ec00b10a501ee005885880ef002c4ef407580162a02036c00b13d101ae0058b1880cf002c51040658016282202fc00b150901760058af680b7002c4ff40598016295a02bc00b120606dc00580211c41015607e810680a7030436d80b6809700140ec93fd009606f467e40518a160052027c4790029012e1b487b900c602a2024c0150a5e14a43d18641053901160e78014808323b4020800d1592018c5d9804519ae17f466d80150bee334406281931086192419580070fd607a41ad83590cde02bc3384045801a2b242ff804181c60552000c001190900f600086888077000420340398002241a01bc00123a100d600093c0805f00041c1402d8d92295a005c03b005a17ec01b803f005e00e43c0800b005a00ec2f886bd075600bc01b80350c761b4418e82e105e21eea01ac02d001600e401d802f0a0e229c01f85cf0081002e01a803b005a03540fa82070072002c41e8599005e00f2021c0010dc1010600a8519063a00944f9403d93f606d4102403b807600bc36890a906521adc006801500721b4c40386fb0f0200f40988d6108fe070c2e4403d805e1e0401d83290d6e1b4c4038733001a00b42f689910c9e138c185924080771b4401790a90386171201cc0010a2200b2017c87700c61b4401c809d005e51344e2402f80c621dc3688039013a00b427989c500c604bc0f086d102ea0cdc09181a9005e01b201cc063001a00b409781fb041e13cc1c783390b320eb201ac7850da200ac04e402d805a00dc0b2402d8f0a1b444c080630f7100ae29e8004804b150400240218a76001200fc0010551005e0068914800f08c49734005800a005ca0e8200800b005c0da800d000a10d4031947e800b00149ff8007002e06f421a4005802e00147038021003e37d2010c02119ce0c6418f8c0900c62c3a010c00100ca008463a82ed000a381c31b801705524754701858b004a2e2c07887730eda005443b8c0903d216a494a8d9e804b00041548040800b00040028df50c763de403280251c06191c00b80051bea02145c581ef18e9009600282b31be90016002802118e9001600287d900ca005c0128e030792042c5c54025800a1dc43b087c30cd6005c00a802b171600942d58393073a367ca5481b5086900962d081e9004900ae00b802b03be00b4604806310ee238a016c1df05d6079c01a8b0e8057005c01585ab18120e4c0168424806b005c04f80650fa6276412c949119cd00ae2d583930f41) (q (ReplayFast.packedGroup 6 0xc041809b00224bd48fc8009001646cc002806b00820c64196400b808a01a40238095002a012c024800b0252052c129800500d605fa022c0470395006e02b8083010e026c008801b25ea00ae01580528063440418680932321006e02280110136021c041800300620f64004801b00960d54880404b802a00a4024400b81ea002c6104045810e0314008809b010e020c015c02b00b100c61ec8145027e065c09e8027008a11cc97a86f3036e001401890c7009246948d580290ab6044c61240318062016403f805b0052012c046405b83c643242ad887480a70124018c03100fe016a001c083010e026c0088053001200cc00184cf00a2016402a81b10ae64f4202ac02501ea0c6403e40038006015c024c041018a015401888ab06d60122029c083010e026c00892f501560174064869b0d32017c02a8031010a131c0298004810b031423983930872476c0dc845708e219146f0405f81364bd406486970d36021c055808300220144042805980be0162018c04106322fd200dc03107aa006a042c4c7008710e402140538a7a016a024c31917f900ee006803a8047039402680830a2e47b4733401b8046359400d94050769006e00d8022806f02140248013006640f200dcd65006e006c04180ad00a5021681f918f01624662029d2550012014c0098033207a003405d4053a4aa003405d8049a08202548c84023806e006c02280ad23da020c126802303ba4954016809f00a5008e0228009049a026c12a89b90cc2012401182bf235a46948ac85bf01160c6461040238cc200cc8bd91a70cda028c02880230f26017402ac04106322fe2024c661002a000c02a91b4805b00b48c89199002a462a016c049231e00b48c44049800600cc8c3403d810a021c04e88ea806f00c40608037013e0f4a01dc1310016033201bc0ed01ca011401b8d65076a037c0248272806f070402380ed01ca00f406091f9006e00ec0024037806e029c828803320ad029e0098095236500ee008803a80d7154c2ad806a80430084020403d8062030401e804707a6034c0d981c1008e029c05f8579018247e4026869d016600142a0853b0152018452940d3810e039407586510f3d00f607680e5018200c40418d65008a021c1ea401f803e00f2048c01f03f100ee00f803a80a7007c0484049803e014a003c049000d034600f8586819f17e400340b5803e02d2066c01f056d03264b88006818f007ca0c40bd803e0b7205dc01f122902e600f9384816f007c99e40b3803e080a057c01f12c502a600f81fe814f007c9ee40a5803e50f2050d401000d027e6fc8006813b17cc003409b8bfe001a020c01f0081022600f80888133007c5624097803e0712049c01f06c9023e00f8ad2811b007c67b408b803e3402043c5f7000d02162f78006810717f40034081803e2a2203cc01f06a22a6a010c00d0efd0076003852d008e0494a3584b50c82146a004c01f003a00440048079036e008415b4079801a004418c85c28013002400e801100f20c6408a4079836e00840354009803a0d4400385ff003a17dc18c801100f21f340db800880f3001c03c80110b362fac023852d00d22fe401491af004a03d40db808e80f3001c00e800d002212ec18c803f0a9606dc4b88a0113a21b2c1a885ff13f2166c4fe4077801a01e2025c31918310076003811f000e1564025801d010201dc8b24081808e0c2c1879199220a068c2bc401d800e007c0448df9003901de040804b0ca20934123824b22ea414c89982792309007600f8083009601dc0208085235e00a4043801d0cce46ea00ec01f010e0104254808b233200748b2830f0a1213840b78cec803b007c1b0801d0455022e371830d2372434c8824087803e4cf48cc84e9061a0c2c8829165134e172c3288348810b007c75c897507b246ec8dc933d0ff9020e003801f0102012c68285fd19fe015c0208029235e4c5403491a900fe0222040c01f009607548b2830f061644148e491988097001c00f801101021b2c2fb8971056e0094011804b008102060039229003e001c0088041004a01440448069010a020c04085fd056d020600385fd0a52159c3d188d70101021600f8007008201440448025016200a426c8ced12e21e8c34d85790992052c8014083800e007c0208051011201a403b801100fa14a43d18579010343fc00f830d1df2463a03ec01f004a03d46788ceb00d633b424486c30c920ba42c484d125bd01ee003801f00220ccc15b4077803e001c00680110bf217cc02b804100ea17fc5688a9b159e1b242c4802905d201dc0128051056e02242b38069027e43fc269830f0fee033a03bc01f00822b4401491af262a01a443591a880eb047c003405580aa01fc051406f800e164431785ef0bf239dc16d88f90b0901b600f8011124501ae008801f19ea03d2034c047262a0e22033c55b00090196199800680c749b4003405f803e022418c8beb17d22f9c0148ff50b12121a02ec523000d016e00f8007011200442918be080b3007c0088bee80af48a4003402f8d7e1b04062401f82e6059c0034017a0020c3481e4011800e067c00b800710ee0164291852f12e21a74365805713720d84006805b0bf216d40178925139e0c0c008801f208601c48c6402f80ba00bc81e8071232100be016802f208101768c5903b0162461a02dc0070a46) (ReplayFast.packedGroup 5 0xea001401e809f21b6000400a80030022008400e8029000e032434d80090172003400b80210016014400f84c9098e06c42bc93330eae019c856827f0f6e44c2005c067236500262c08004800f008400e802921b6033401285572366030c4414005807a0024000809f002a000c008800d0042005c00e8029000e00ec06680cf004a155c02782130036002c0028637017a44bc8c881e900f1001e008809f0006008400e8029001a000400b8015005e002406481b70d361a5c007801300a2007c03480070b86145c01180cf22c604c400c80048047084c00d81e9201d003e0b781b7003a00a400b800f0c06084c00d8039000a152400f80690b8607a4897400f8052033c098801925ce001440a91630eee137c00f4005801a00fa000c005009a1a5c00040058022000c01e801d000a027c010800d002a04c4007864907b200a48da80730c0500760068090801f0014008809f00060084006803d001e495405d83d9004a014403d801f11fe19040558036801f000c008809f00560082002c011013e000c010800d007a009c00a80b7000a007400786610316008c015c6db004a075c03d4023a33e0c2c8b5401d806a001605b80c10022027c0018021001a00f405d8005018e033c00d8683003a01a498a801f00a201fc8c5401d806e3bf40164005801a000c05d8011016e027c0108015003a118c236846f001200142ad919d0066464a00ec0230c721a14248801c8047003400180bb016e03040088015013e00f401781310056019431e803100120064011803f807e0262011c09f112e008c01b403f801a0c6454f40318196030423988df101e01bc2b88319011d00ae008809f0006008400a80cd007600942ab800923e6467200ec0030196030404b801d007d009e001803d0451007e03b80888037003400f401781020c645434015800601b2005c0b7016a213a001c00b000600fa005c05d0006020c043809b002200aa001c0030106021c04d8011008e01a400580b7008a005c031869b0992131c0a58393002a012406880370de6018200bc045000602dc00580470106021c04d8011015e005c0508151072615a41268049125213544124017824a02ba00ac04502a2020c031869d004e0494963800301960292005c00b002a004c0438069000602dc0228947049a005a00ac00b010e01a402380030106026c00880090de602dc0228947049a08ac00b80710092018402a830d091e1f9487c400b810e01a400180cb008a00c2001c09b0036000c0d880c90d361a5c26380470ae64f44021849e8007021c00d8069008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39507 : (runProg 6 (evenMask 217) (s39507,get4 s39507 0) p39507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h80 h87 h94 h100 h109 h116 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39507 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,Z6757,(R u1 Z5 1)⟩,⟨Z903,(R Z4951 u127 127),Z903,Z903⟩,⟨Z1893,(R Z5391 u109 109),Z1893,Z1893⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5832 u109 109),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4178,Z6920,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5054,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2048,(R Z5571 u127 127),Z2048,Z2048⟩,⟨Z2920,Z6030,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),Z4446,Z7274,(R u65 Z421 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5155,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2239,Z5644,Z2239,Z2239⟩,⟨Z3352,Z6262,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z689 80),(R Z4642 u109 109),Z7713,(R u80 Z689 80)⟩,⟨(R u65 Z1692 65),Z5280,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2489 80),Z5734,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3632,Z6520,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4050,Z6812,(R u65 Z25 65)⟩,⟨(R u27 Z935 27),Z4989,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1928,Z5409,Z1928,Z1928⟩,⟨Z2764,Z5848,Z2764,Z2764⟩⟩,⟨⟨Z294,Z4259,Z7002,Z294⟩,⟨(R u7 Z1132 7),Z5078,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,(R Z5592 u100 100),Z2080,Z2080⟩,⟨(R u121 Z2959 121),Z6080,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,(R Z4479 u100 100),Z7496,Z476⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5181,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u76 Z2272 76),(R Z5669 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3422,Z6380,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R Z4670 u127 127),Z7795,(R u71 Z746 71)⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨Z2560,(R (R Z5767 u109 109) u127 127),Z2560,Z2560⟩,⟨Z3671,Z6600,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,Z6852,(R u1 Z41 1)⟩,⟨(R u28 Z987 28),Z5010,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1974 u110 110),(R Z5522 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2821,(R Z5871 u127 127),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z322 71),Z4308,Z7141,(R u71 Z322 71)⟩,⟨Z1200,(R Z5114 u127 127),Z1200,Z1200⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨(R u57 Z3030 57),Z6148,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4535,Z7583,(R u76 Z574 76)⟩,⟨Z1487,Z5206,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5687 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,Z6428,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4711,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1773,Z5350,Z1773,Z1773⟩,⟨Z2633,(R Z5785 u127 127),Z2633,Z2633⟩,⟨Z3775,Z6640,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,Z6888,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5034 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z5546,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2873 u87 87) u127 127),Z5994,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4419 u127 127),Z7224,(R u71 Z363 71)⟩,⟨(R Z1231 u87 87),(R (R Z5130 u100 100) u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2212,(R Z5627 u109 109),Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6202,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z621,Z4603,Z7615,Z621⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5249 u100 100),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2420,Z5710,Z2420,Z2420⟩,⟨Z3564,Z6474,Z3564,Z3564⟩⟩,⟨⟨Z873,(R Z4920 u127 127),Z873,Z873⟩,⟨Z1822,Z5373,Z1822,Z1822⟩,⟨Z2655,(R Z5813 u127 127),Z2655,Z2655⟩,⟨Z3818,Z6686,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,Z6766,(R u1 Z13 1)⟩,⟨Z907,Z4977,Z907,Z907⟩,⟨Z1898,(R Z5395 u109 109),Z1898,Z1898⟩,⟨(R u116 (R Z2718 u100 100) 116),(R (R Z5836 u109 109) u127 127),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4186 u127 127),Z6931,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5060,Z1105,Z1105⟩,⟨Z2053,Z5579,Z2053,Z2053⟩,⟨(R u57 Z2946 57),Z6046,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4456,Z7287,(R u65 Z428 65)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5165 u109 109),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2243,(R Z5649 u127 127),Z2243,Z2243⟩,⟨Z3359,Z6276,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4647 u109 109) u127 127),Z7771,(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5287 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z6532,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4070,Z6817,(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4995 u100 100),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1937,(R Z5414 u127 127),Z1937,Z1937⟩,⟨Z2770,(R Z5852 u127 127),Z2770,Z2770⟩⟩,⟨⟨Z298,(R Z4265 u100 100),Z7015,Z298⟩,⟨(R u7 Z1141 7),Z5082,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5596 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6090,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4495 u100 100),Z7518,(R u76 Z481 76)⟩,⟨(R u28 Z1409 28),Z5185,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2280,(R Z5673 u100 100),Z2280,Z2280⟩,⟨Z3430,Z6390,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4682,Z7808,(R u80 (R u76 Z785 76) 80)⟩,⟨Z1746,Z5336,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z5771,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z6610,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,Z6859,(R u65 Z65 65)⟩,⟨Z1002,Z5015,Z1002,Z1002⟩,⟨(R u7 Z1981 7),(R Z5527 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z5962,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),Z4371,Z7154,(R u71 Z329 71)⟩,⟨Z1206,Z5118,Z1206,Z1206⟩,⟨(R Z2185 u110 110),Z5615,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6160,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4560 u109 109),Z7597,(R u76 Z581 76)⟩,⟨Z1499,Z5226,Z1499,Z1499⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5691 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3521,Z6436,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z4720 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5354 u100 100),Z1789,Z1789⟩,⟨(R Z2638 u52 52),(R Z5789 u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3782,Z6652,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z160,(R Z4142 u100 100),Z6893,Z160⟩,⟨Z1058,Z5039,Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z5552,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6002,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4428,Z7244,(R u71 Z367 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5134 u100 100),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2223,(R (R Z5631 u109 109) u127 127),Z2223,Z2223⟩,⟨(R (R Z3234 u61 61) u64 64),Z6212,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z631,(R Z4619 u127 127),Z7627,Z631⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨(R (R Z2448 u109 109) u127 127),Z5715,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3575,Z6484,Z3575,Z3575⟩⟩,⟨⟨Z882,Z4935,Z882,Z882⟩,⟨Z1829,Z5377,Z1829,Z1829⟩,⟨Z2659,(R Z5818 u109 109),Z2659,Z2659⟩,⟨Z3825,Z6698,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z6801,(R u1 Z17 1)⟩,⟨Z911,Z4981,Z911,Z911⟩,⟨(R Z1919 u109 109),Z5399,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5840,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4204,Z6973,Z268⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z2064,(R Z5583 u127 127),Z2064,Z2064⟩,⟨(R u121 Z2951 121),Z6056,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z458,Z4463,Z7340,Z458⟩,⟨(R u27 Z1352 27),(R (R Z5171 u109 109) u127 127),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2248,(R (R Z5655 u100 100) u109 109),Z2248,Z2248⟩,⟨Z3380,Z6352,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4654,Z7778,(R u7 Z725 7)⟩,⟨Z1706,Z5295,Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z5756,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,Z6578,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,Z6832,(R u65 Z33 65)⟩,⟨(R u28 Z972 28),(R Z5000 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z5511,Z1954,Z1954⟩,⟨(R u126 Z2806 126),(R Z5856 u127 127),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4274,Z7024,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5086,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5601,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z4506 u100 100),Z7549,Z485⟩,⟨Z1461,Z5190,Z1461,Z1461⟩,⟨(R Z2289 u100 100),(R Z5677 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3449,Z6404,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4691 u127 127),Z7824,(R u80 (R u76 Z791 76) 80)⟩,⟨Z1758,Z5342,Z1758,Z1758⟩,⟨(R u116 Z2598 116),Z5776,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3722,Z6618,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,Z6866,(R u65 Z69 65)⟩,⟨(R u116 Z1009 116),(R Z5020 u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u7 Z1990 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z5974,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R Z4390 u109 109),Z7181,(R u7 Z335 7)⟩,⟨Z1221,Z5122,Z1221,Z1221⟩,⟨Z2190,Z5619,Z2190,Z2190⟩,⟨Z3071,Z6180,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4578,Z7602,(R (R u76 Z596 76) u92 92)⟩,⟨(R u27 Z1560 27),(R Z5235 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,(R Z5699 u100 100),Z2401,Z2401⟩,⟨Z3530,Z6452,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),Z4905,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5358 u100 100),Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R (R Z5795 u109 109) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3787,Z6660,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4159 u109 109),Z6897,(R Z165 u12 12)⟩,⟨(R Z1073 u87 87),Z5045,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2024,(R Z5562 u109 109),Z2024,Z2024⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6010,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,Z4435,Z7260,Z387⟩,⟨(R u121 Z1270 121),Z5138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z5635,Z2230,Z2230⟩,⟨Z3321,Z6224,Z3321,Z3321⟩⟩,⟨⟨(R Z650 u109 109),(R Z4624 u109 109),Z7656,(R Z650 u109 109)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5266,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),(R Z5725 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,Z6504,Z3591,Z3591⟩⟩,⟨⟨Z891,Z4941,Z891,Z891⟩,⟨(R Z1839 u52 52),(R Z5382 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2696 116),(R (R Z5822 u109 109) u127 127),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3829,Z6713,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z6807,(R u65 Z21 65)⟩,⟨Z915,Z4985,Z915,Z915⟩,⟨(R Z1923 u109 109),Z5403,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2748,Z5844,Z2748,Z2748⟩⟩,⟨⟨Z287,Z4240,Z6979,Z287⟩,⟨(R Z1124 u94 94),Z5074,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,(R Z5588 u100 100),Z2076,Z2076⟩,⟨(R u121 Z2955 121),Z6070,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4468 u127 127),Z7490,(R u76 Z469 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5176,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2256,(R Z5665 u100 100),Z2256,Z2256⟩,⟨Z3386,Z6370,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4663,Z7787,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1723,(R Z5302 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R Z5762 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z6586,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4087,Z6838,(R u1 Z37 1)⟩,⟨(R u28 Z978 28),Z5005,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1962,Z5515,Z1962,Z1962⟩,⟨(R u126 Z2813 126),Z5860,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4295,Z7049,(R u7 Z317 7)⟩,⟨Z1193,(R Z5107 u109 109),Z1193,Z1193⟩,⟨(R u121 Z2125 121),(R Z5607 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6136,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4522 u109 109),Z7579,(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5196 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R (R Z5682 u100 100) u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,Z6416,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z798 80),Z4702,Z7843,(R u80 Z798 80)⟩,⟨(R Z1762 u100 100),Z5346,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2611,Z5780,Z2611,Z2611⟩,⟨Z3754,Z6632,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,Z6882,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5028 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5541 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z5982,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z341 7),Z4408,Z7216,(R u7 Z341 7)⟩,⟨Z1227,(R Z5126 u127 127),Z1227,Z1227⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6190,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z606,(R Z4590 u109 109),Z7608,Z606⟩,⟨(R u27 Z1571 27),Z5243,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2408,(R Z5705 u100 100),Z2408,Z2408⟩,⟨Z3546,Z6464,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z4913 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u100 100),(R Z5365 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2648 116),Z5804,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3803,Z6674,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4171,Z6908,(R Z190 u100 100)⟩,⟨Z1077,(R Z5050 u127 127),Z1077,Z1077⟩,⟨Z2041,Z5566,Z2041,Z2041⟩,⟨(R u116 Z2911 116),Z6018,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4440 u109 109),Z7265,(R u1 Z404 1)⟩,⟨Z1288,(R Z5149 u109 109),Z1288,Z1288⟩,⟨Z2235,Z5639,Z2235,Z2235⟩,⟨Z3328,Z6248,Z3328,Z3328⟩⟩,⟨⟨(R u46 Z661 46),(R Z4634 u109 109),Z7699,(R u46 Z661 46)⟩,⟨(R u1 Z1668 1),Z5272,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,(R Z5730 u109 109),Z2459,Z2459⟩,⟨Z3610,Z6512,Z3610,Z3610⟩⟩,⟨⟨Z897,Z4947,Z897,Z897⟩,⟨Z1876,Z5387,Z1876,Z1876⟩,⟨(R u116 Z2703 116),(R Z5828 u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3837,Z6751,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z6759,(R u1 Z6 1)⟩,⟨Z904,Z4966,Z904,Z904⟩,⟨Z1894,(R Z5392 u109 109),Z1894,Z1894⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z5833 u109 109),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4182,Z6923,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5055 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2049,(R Z5576 u127 127),Z2049,Z2049⟩,⟨(R u116 Z2923 116),Z6032,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4448,Z7275,(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5159,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2240,Z5645,Z2240,Z2240⟩,⟨Z3353,Z6264,Z3353,Z3353⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4643 u109 109),Z7715,(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5282,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2498 80),Z5735,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3633,Z6522,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4051,Z6813,(R u65 Z26 65)⟩,⟨Z940,(R Z4990 u127 127),Z940,Z940⟩,⟨(R u46 Z1929 46),Z5410,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2766,(R Z5849 u127 127),Z2766,Z2766⟩⟩,⟨⟨Z295,Z4262,Z7003,Z295⟩,⟨(R u7 Z1135 7),Z5079,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),(R Z5593 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2960 121),Z6082,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4486 u100 100),Z7497,(R u76 Z478 76)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5182 u127 127),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2274,(R Z5670 u100 100),Z2274,Z2274⟩,⟨Z3424,Z6382,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4671 u127 127),Z7798,(R u71 Z748 71)⟩,⟨Z1735,Z5327,Z1735,Z1735⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5768,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3689,Z6602,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,Z6855,(R u1 Z45 1)⟩,⟨Z997,(R Z5011 u127 127),Z997,Z997⟩,⟨(R Z1975 u110 110),(R Z5523 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2825,Z5954,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4310 u127 127),Z7144,(R u71 Z324 71)⟩,⟨Z1202,(R Z5115 u100 100),Z1202,Z1202⟩,⟨(R u46 Z2154 46),Z5612,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6150,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4548,Z7584,(R u76 Z576 76)⟩,⟨(R Z1495 u94 94),(R Z5207 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5688 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3506,Z6430,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4716,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1779,(R Z5351 u127 127),Z1779,Z1779⟩,⟨(R Z2634 u52 52),Z5786,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z6642,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,Z6889,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5036,Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5548,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2874 u87 87),Z5996,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4420 u127 127),Z7226,(R u71 Z364 71)⟩,⟨(R Z1232 u87 87),(R Z5131 u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2217,(R Z5628 u109 109),Z2217,Z2217⟩,⟨Z3231,Z6204,Z3231,Z3231⟩⟩,⟨⟨Z623,Z4610,Z7617,Z623⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5253 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2425,Z5711,Z2425,Z2425⟩,⟨Z3566,Z6476,Z3566,Z3566⟩⟩,⟨⟨Z875,Z4924,Z875,Z875⟩,⟨Z1823,(R Z5374 u109 109),Z1823,Z1823⟩,⟨Z2656,(R Z5815 u127 127),Z2656,Z2656⟩,⟨Z3821,Z6688,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z6793,(R u1 Z14 1)⟩,⟨Z908,(R Z4978 u127 127),Z908,Z908⟩,⟨Z1900,(R (R Z5396 u109 109) u127 127),Z1900,Z1900⟩,⟨Z2719,(R (R Z5837 u109 109) u127 127),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,Z6955,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5061 u100 100),Z1106,Z1106⟩,⟨Z2054,(R Z5580 u127 127),Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6048,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4458,Z7291,(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5168 u109 109),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2244,Z5650,Z2244,Z2244⟩,⟨Z3372,Z6284,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4648 u109 109) u127 127),Z7772,(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5290 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z5746 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z6572,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4071,Z6818,(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4996 u100 100),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1947 u54 54),Z5415,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2771,Z5853,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z304 7),(R Z4266 u100 100),Z7016,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5083,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5597 u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6092,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4498 u100 100),Z7531,(R u76 Z482 76)⟩,⟨(R u28 Z1412 28),(R Z5186 u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u76 Z2281 76),(R Z5674 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3443,Z6392,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z787 80),Z4683,Z7812,(R u80 Z787 80)⟩,⟨Z1755,Z5338,Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5772,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z6612,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,Z6860,(R u65 Z66 65)⟩,⟨(R u116 Z1003 116),Z5016,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1984 7),(R Z5528 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,Z5964,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),Z4372,Z7158,(R u71 Z331 71)⟩,⟨Z1207,(R Z5119 u109 109),Z1207,Z1207⟩,⟨(R Z2187 u110 110),(R Z5616 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),Z6168,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4562,Z7598,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5692 u100 100) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3524,Z6440,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4726 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5355 u100 100) u109 109),Z1790,Z1790⟩,⟨(R u116 Z2640 116),(R Z5791 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3783,Z6654,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4144 u100 100),Z6894,(R Z162 u12 12)⟩,⟨Z1067,Z5040,Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R Z5558 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z6004,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4430,Z7245,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5135 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5632,Z2224,Z2224⟩,⟨Z3317,Z6214,Z3317,Z3317⟩⟩,⟨⟨Z646,(R Z4620 u127 127),Z7629,Z646⟩,⟨(R u28 Z1611 28),Z5259,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2449 u109 109),(R Z5716 u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3579,Z6492,Z3579,Z3579⟩⟩,⟨⟨Z884,(R Z4936 u127 127),Z884,Z884⟩,⟨Z1831,Z5379,Z1831,Z1831⟩,⟨Z2665,(R Z5819 u109 109),Z2665,Z2665⟩,⟨Z3826,Z6700,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z6802,(R u1 Z18 1)⟩,⟨Z912,Z4982,Z912,Z912⟩,⟨Z1920,Z5400,Z1920,Z1920⟩,⟨(R (R Z2743 u54 54) u61 61),Z5841,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4227,Z6975,Z269⟩,⟨Z1115,Z5069,Z1115,Z1115⟩,⟨Z2070,(R Z5585 u127 127),Z2070,Z2070⟩,⟨(R u121 Z2952 121),Z6060,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4464,Z7342,Z459⟩,⟨(R u27 Z1358 27),Z5172,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2250,(R Z5661 u100 100),Z2250,Z2250⟩,⟨Z3382,Z6358,Z3382,Z3382⟩⟩,⟨⟨(R Z728 u16 16),Z4655,Z7779,(R Z728 u16 16)⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z5759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z6580,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,Z6833,(R u65 Z34 65)⟩,⟨Z973,(R (R Z5001 u100 100) u127 127),Z973,Z973⟩,⟨Z1956,Z5512,Z1956,Z1956⟩,⟨(R u126 Z2807 126),Z5857,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4278,Z7026,(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),(R Z5087 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z5602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6120,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,(R Z4508 u100 100),Z7557,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5191 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R Z5678 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3467,Z6406,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4695,Z7827,(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1759 u100 100),Z5343,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2599 116),Z5777,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3738,Z6620,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,Z6874,(R u65 Z70 65)⟩,⟨(R u116 Z1012 116),Z5022,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u7 Z1992 7),(R Z5534 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z5976,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),(R Z4391 u109 109),Z7202,(R u7 Z337 7)⟩,⟨Z1223,Z5123,Z1223,Z1223⟩,⟨Z2193,Z5620,Z2193,Z2193⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6182,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4582,Z7604,Z599⟩,⟨(R u27 Z1566 27),Z5237,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2402,(R (R Z5701 u100 100) u127 127),Z2402,Z2402⟩,⟨Z3531,Z6458,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),Z4908,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R Z5360 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2645 116),Z5796,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3789,Z6662,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4162,Z6898,(R Z166 u12 12)⟩,⟨Z1074,(R Z5046 u127 127),Z1074,Z1074⟩,⟨Z2030,(R Z5563 u109 109),Z2030,Z2030⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6012,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4436,Z7261,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5140 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z5636,Z2232,Z2232⟩,⟨Z3322,Z6232,Z3322,Z3322⟩⟩,⟨⟨(R Z651 u109 109),(R Z4630 u109 109),Z7659,(R Z651 u109 109)⟩,⟨Z1659,(R Z5269 u109 109),Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5727 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3593,Z6506,Z3593,Z3593⟩⟩,⟨⟨Z892,Z4942,Z892,Z892⟩,⟨(R Z1844 u52 52),Z5383,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2697 116),(R Z5823 u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3830,Z6718,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z6809,(R u65 Z22 65)⟩,⟨Z916,Z4986,Z916,Z916⟩,⟨Z1924,Z5405,Z1924,Z1924⟩,⟨Z2755,Z5845,Z2755,Z2755⟩⟩,⟨⟨Z289,Z4248,Z6981,Z289⟩,⟨(R Z1126 u94 94),Z5075,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5589 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2956 121),Z6072,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4474 u100 100),Z7492,(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5177 u127 127),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2259,(R Z5666 u100 100),Z2259,Z2259⟩,⟨Z3388,Z6372,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4666,Z7790,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1724,Z5304,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z5764 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z6588,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4091 u109 109),Z6848,(R u1 Z38 1)⟩,⟨(R u28 Z981 28),Z5006,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z5861 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4303,Z7100,(R u71 Z318 71)⟩,⟨Z1195,Z5108,Z1195,Z1195⟩,⟨Z2136,Z5608,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6138,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4523 u109 109),Z7580,(R u76 Z523 76)⟩,⟨(R Z1473 u61 61),Z5199,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5683 u100 100) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z6418,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z799 80),Z4703,Z7845,(R u80 Z799 80)⟩,⟨Z1763,Z5347,Z1763,Z1763⟩,⟨Z2613,(R Z5782 u127 127),Z2613,Z2613⟩,⟨Z3756,Z6634,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4119 u127 127),Z6884,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5029 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5543 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,Z5984,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z344 7),Z4411,Z7218,(R u7 Z344 7)⟩,⟨Z1228,(R Z5127 u100 100),Z1228,Z1228⟩,⟨Z2204,(R Z5624 u127 127),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6192,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,(R Z4591 u109 109),Z7609,Z609⟩,⟨(R u27 Z1572 27),Z5245,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2413,(R (R Z5706 u100 100) u127 127),Z2413,Z2413⟩,⟨Z3547,Z6466,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),Z4914,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z5366,Z1817,Z1817⟩,⟨(R u116 Z2649 116),(R Z5806 u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3805,Z6676,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,Z4172,Z6910,Z194⟩,⟨Z1079,Z5051,Z1079,Z1079⟩,⟨Z2042,Z5567,Z2042,Z2042⟩,⟨Z2914,Z6020,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z405 1),Z4442,Z7267,(R u1 Z405 1)⟩,⟨(R u28 Z1302 28),Z5150,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z5640,Z2236,Z2236⟩,⟨Z3335,Z6252,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z679 80),(R Z4635 u109 109),Z7705,(R u80 Z679 80)⟩,⟨(R u1 Z1672 1),Z5274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5731 u109 109) u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3613,Z6514,Z3613,Z3613⟩⟩,⟨⟨Z899,Z4948,Z899,Z899⟩,⟨Z1879,Z5388,Z1879,Z1879⟩,⟨(R u116 Z2705 116),(R Z5829 u109 109),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3839,Z6753,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z6760,(R u1 Z7 1)⟩,⟨Z905,Z4972,Z905,Z905⟩,⟨Z1895,(R Z5393 u109 109),Z1895,Z1895⟩,⟨(R u116 (R Z2716 u100 100) 116),(R (R Z5834 u109 109) u127 127),(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4183,Z6926,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5056 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,⟨(R Z2928 u128 128),Z6036,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4450,Z7283,(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5160,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,(R Z5646 u127 127),Z2241,Z2241⟩,⟨Z3355,Z6268,Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4644 u109 109),Z7723,Z705⟩,⟨(R u65 Z1695 65),(R Z5284 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5736,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3639,Z6524,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4058,Z6814,(R u65 Z27 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4992 u100 100),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1931,(R Z5411 u127 127),Z1931,Z1931⟩,⟨Z2767,Z5850,Z2767,Z2767⟩⟩,⟨⟨Z296,Z4263,Z7005,Z296⟩,⟨(R u7 Z1137 7),(R Z5080 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u100 100),(R Z5594 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),Z6084,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4490 u100 100),Z7498,(R u76 Z479 76)⟩,⟨(R u28 Z1405 28),Z5183,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2275 76),(R (R Z5671 u100 100) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3425,Z6384,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4674,Z7799,(R u71 Z749 71)⟩,⟨Z1743,(R Z5328 u100 100),Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5769,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z6604,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,Z6856,(R u65 Z62 65)⟩,⟨Z999,(R Z5013 u109 109),Z999,Z999⟩,⟨(R Z1976 u110 110),(R (R Z5524 u100 100) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2826,Z5956,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),(R Z4311 u127 127),Z7145,(R u71 Z326 71)⟩,⟨Z1203,Z5116,Z1203,Z1203⟩,⟨Z2164,Z5613,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z6152,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4551 u127 127),Z7585,(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1496 u94 94),Z5222,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5689 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3517,Z6432,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z808 80),(R Z4718 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1787,(R Z5352 u100 100),Z1787,Z1787⟩,⟨(R Z2635 u52 52),(R Z5787 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z6644,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,Z6890,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5037,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z5550 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2875 u87 87) u127 127),Z5998,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4422 u100 100),Z7239,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1233 u87 87),(R Z5132 u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2220,(R Z5629 u109 109),Z2220,Z2220⟩,⟨(R (R Z3232 u61 61) u64 64),Z6206,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4614,Z7623,Z625⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5256 u100 100),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2427,Z5712,Z2427,Z2427⟩,⟨Z3568,Z6478,Z3568,Z3568⟩⟩,⟨⟨Z877,Z4930,Z877,Z877⟩,⟨Z1825,Z5375,Z1825,Z1825⟩,⟨Z2657,(R Z5816 u127 127),Z2657,Z2657⟩,⟨Z3823,Z6690,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z6795,(R u1 Z15 1)⟩,⟨Z909,(R Z4979 u100 100),Z909,Z909⟩,⟨Z1903,Z5397,Z1903,Z1903⟩,⟨Z2735,Z5838,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4199,Z6965,Z247⟩,⟨Z1108,(R Z5065 u109 109),Z1108,Z1108⟩,⟨Z2055,Z5581,Z2055,Z2055⟩,⟨(R u121 Z2949 121),Z6050,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4460,Z7334,(R u65 Z431 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5169 u109 109),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2245,(R Z5652 u127 127),Z2245,Z2245⟩,⟨Z3373,Z6292,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4650,Z7775,(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z5753 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z6574,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4072,Z6830,(R u65 Z31 65)⟩,⟨Z970,(R Z4997 u100 100),Z970,Z970⟩,⟨Z1951,(R Z5417 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2800 126),Z5854,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4267 u100 100),Z7019,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5084,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),Z5598,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6100,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,(R Z4500 u100 100),Z7547,Z483⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5187,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u76 Z2284 76),(R Z5675 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3445,Z6398,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z788 80),Z4688,Z7814,(R u80 Z788 80)⟩,⟨Z1756,(R Z5340 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2589 116),(R Z5773 u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3719,Z6614,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,Z6864,(R u65 Z67 65)⟩,⟨(R u116 Z1006 116),Z5018,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1986 7),(R Z5529 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2834,Z5966,Z2834,Z2834⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4379,Z7163,(R (R u71 Z333 71) u87 87)⟩,⟨Z1219,Z5120,Z1219,Z1219⟩,⟨(R Z2188 u110 110),(R Z5617 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3047 121),Z6172,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4570,Z7600,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u27 Z1554 27),Z5231,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5696 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3527,Z6446,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z4727 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5356 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2642 116),(R Z5792 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,Z6656,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4150,Z6895,(R Z163 u12 12)⟩,⟨(R Z1070 u87 87),(R Z5041 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2022 71),(R Z5559 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z6006,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4433,Z7257,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5136 u100 100),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2226,Z5633,Z2226,Z2226⟩,⟨Z3318,Z6216,Z3318,Z3318⟩⟩,⟨⟨(R Z647 u109 109),(R Z4622 u109 109),Z7639,(R Z647 u109 109)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5262,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5717 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3585,Z6500,Z3585,Z3585⟩⟩,⟨⟨Z885,Z4939,Z885,Z885⟩,⟨Z1833,Z5380,Z1833,Z1833⟩,⟨(R u116 Z2693 116),(R Z5820 u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3827,Z6706,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z6803,(R u65 Z19 65)⟩,⟨Z913,(R Z4983 u109 109),Z913,Z913⟩,⟨(R Z1921 u109 109),Z5401,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5842 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4234,Z6976,Z270⟩,⟨Z1121,Z5071,Z1121,Z1121⟩,⟨Z2071,(R Z5586 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z6066,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4466 u127 127),Z7364,(R Z464 u12 12)⟩,⟨(R u27 Z1359 27),Z5174,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2253,(R Z5663 u100 100),Z2253,Z2253⟩,⟨Z3384,Z6360,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4659,Z7781,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1714,(R Z5297 u127 127),Z1714,Z1714⟩,⟨(R u121 Z2542 121),(R Z5760 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z6582,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,Z4084,Z6834,Z35⟩,⟨(R u28 Z975 28),Z5002,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,(R Z5513 u109 109),Z1957,Z1957⟩,⟨(R u126 Z2809 126),Z5858,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4286,Z7035,(R u7 Z315 7)⟩,⟨Z1182,Z5102,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5604,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6124,Z3018,Z3018⟩⟩,⟨⟨Z491,(R (R Z4510 u100 100) u127 127),Z7561,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5192 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),(R (R Z5679 u100 100) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3488,Z6408,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4698,Z7829,(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1760 u100 100),(R Z5344 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2602 116),(R Z5778 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3742,Z6626,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,Z6875,(R u65 Z71 65)⟩,⟨(R u116 Z1015 116),Z5026,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1993 7),Z5537,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2849,Z5978,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z338 7),(R Z4392 u109 109),Z7206,(R u7 Z338 7)⟩,⟨Z1224,Z5124,Z1224,Z1224⟩,⟨Z2194,Z5621,Z2194,Z2194⟩,⟨(R u116 Z3105 116),Z6184,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z602,Z4584,Z7605,Z602⟩,⟨Z1568,(R Z5239 u109 109),Z1568,Z1568⟩,⟨Z2404,(R Z5702 u100 100),Z2404,Z2404⟩,⟨Z3534,Z6460,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4909 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z5361 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2646 116),Z5800,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3792,Z6664,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4166,Z6900,(R u76 Z181 76)⟩,⟨(R Z1075 u87 87),Z5047,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2036,(R Z5564 u109 109),Z2036,Z2036⟩,⟨(R u116 Z2905 116),Z6014,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4438 u109 109),Z7262,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5142,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z5637 u127 127),Z2233,Z2233⟩,⟨Z3325,Z6240,Z3325,Z3325⟩⟩,⟨⟨Z652,(R Z4631 u109 109),Z7678,Z652⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5728 u109 109),Z2454,Z2454⟩,⟨Z3594,Z6508,Z3594,Z3594⟩⟩,⟨⟨Z894,(R Z4944 u109 109),Z894,Z894⟩,⟨Z1871,Z5384,Z1871,Z1871⟩,⟨(R u116 Z2699 116),(R Z5826 u109 109),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3833,Z6740,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3927 u100 100),Z6810,(R u65 Z23 65)⟩,⟨Z917,Z4987,Z917,Z917⟩,⟨Z1925,Z5406,Z1925,Z1925⟩,⟨Z2758,(R Z5846 u127 127),Z2758,Z2758⟩⟩,⟨⟨Z291,(R Z4250 u127 127),Z6988,Z291⟩,⟨(R Z1127 u94 94),(R Z5076 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2078 u100 100),(R (R Z5590 u100 100) u109 109),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2957 121),Z6074,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R Z4477 u100 100),Z7493,Z472⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5178,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2269,(R Z5667 u100 100),Z2269,Z2269⟩,⟨Z3390,Z6374,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4667,Z7791,(R u71 Z742 71)⟩,⟨Z1726,(R Z5306 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z5765 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z6592,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u109 109),Z6849,(R u1 Z39 1)⟩,⟨Z982,Z5007,Z982,Z982⟩,⟨Z1969,Z5517,Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z5862 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4306,Z7103,(R u71 Z319 71)⟩,⟨Z1197,Z5111,Z1197,Z1197⟩,⟨(R u46 Z2141 46),(R Z5609 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6142,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4524 u109 109),Z7581,(R Z545 u91 91)⟩,⟨Z1484,Z5201,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5685 u100 100) u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,Z6422,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z800 80),(R Z4706 u127 127),Z7847,(R u80 Z800 80)⟩,⟨(R Z1764 u100 100),Z5348,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z5783,Z2629,Z2629⟩,⟨Z3762,Z6636,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4120 u127 127),Z6885,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5030 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5544,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z5986,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4414,Z7220,(R u71 Z361 71)⟩,⟨(R Z1229 u87 87),(R Z5128 u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2207,(R Z5625 u109 109),Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6198,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z615,Z4594,Z7613,Z615⟩,⟨Z1577,(R Z5246 u127 127),Z1577,Z1577⟩,⟨Z2417,(R (R Z5707 u100 100) u127 127),Z2417,Z2417⟩,⟨Z3550,Z6468,Z3550,Z3550⟩⟩,⟨⟨Z859,Z4918,Z859,Z859⟩,⟨Z1819,Z5368,Z1819,Z1819⟩,⟨Z2651,Z5808,Z2651,Z2651⟩,⟨Z3806,Z6678,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4174,Z6911,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5052,Z1082,Z1082⟩,⟨Z2044,Z5569,Z2044,Z2044⟩,⟨(R u116 Z2916 116),Z6026,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4443,Z7269,(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5151,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2237,Z5641,Z2237,Z2237⟩,⟨Z3339,Z6258,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z680 80),(R Z4636 u109 109),Z7707,(R u80 Z680 80)⟩,⟨(R u1 Z1674 1),Z5275,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2485,Z5732,Z2485,Z2485⟩,⟨Z3617,Z6516,Z3617,Z3617⟩⟩,⟨⟨Z901,Z4949,Z901,Z901⟩,⟨Z1885,(R Z5389 u127 127),Z1885,Z1885⟩,⟨(R u116 Z2707 116),(R Z5830 u109 109),(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3854,Z6755,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3862,Z6761,(R u1 Z11 1)⟩,⟨Z906,Z4976,Z906,Z906⟩,⟨Z1897,(R Z5394 u109 109),Z1897,Z1897⟩,⟨(R u116 (R Z2717 u100 100) 116),(R Z5835 u109 109),(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4184,Z6929,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5057,Z1103,Z1103⟩,⟨Z2052,Z5578,Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z6040,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4453,Z7284,(R u65 Z427 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5163,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2242,Z5648,Z2242,Z2242⟩,⟨Z3357,Z6272,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4646 u109 109) u127 127),Z7769,(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5285 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z5737 u127 127),Z2507,Z2507⟩,⟨Z3642,Z6530,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4059,Z6815,(R u65 Z28 65)⟩,⟨(R Z966 u87 87),(R (R Z4994 u100 100) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u46 Z1933 46),Z5413,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2769,(R Z5851 u127 127),Z2769,Z2769⟩⟩,⟨⟨Z297,Z4264,Z7006,Z297⟩,⟨(R u7 Z1139 7),Z5081,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5595 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6086,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4494 u100 100),Z7508,(R u76 Z480 76)⟩,⟨(R u28 Z1407 28),Z5184,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2278 76),(R (R Z5672 u100 100) u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3427,Z6386,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4675,Z7802,(R u71 Z751 71)⟩,⟨Z1744,Z5333,Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z5770,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3691,Z6606,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,Z6858,(R u65 Z64 65)⟩,⟨(R u116 Z1000 116),Z5014,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1977,(R Z5525 u100 100),Z1977,Z1977⟩,⟨Z2827,Z5958,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),Z4370,Z7148,(R u71 Z327 71)⟩,⟨Z1205,Z5117,Z1205,Z1205⟩,⟨(R Z2183 u110 110),Z5614,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6154,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4554,Z7587,(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1498 u94 94),(R Z5223 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5690 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,Z6434,Z3519,Z3519⟩⟩,⟨⟨Z811,(R Z4719 u127 127),Z811,Z811⟩,⟨Z1788,(R Z5353 u100 100),Z1788,Z1788⟩,⟨(R Z2637 u52 52),(R Z5788 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z6650,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z141,(R Z4141 u100 100),Z6892,Z141⟩,⟨Z1056,Z5038,Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R Z5551 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6000,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4424 u100 100),Z7241,(R u71 Z366 71)⟩,⟨Z1235,(R Z5133 u100 100),Z1235,Z1235⟩,⟨Z2222,(R Z5630 u109 109),Z2222,Z2222⟩,⟨(R (R Z3233 u61 61) u64 64),Z6208,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z626,(R Z4618 u127 127),Z7624,Z626⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R Z5257 u100 100) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2432,Z5714,Z2432,Z2432⟩,⟨Z3570,Z6480,Z3570,Z3570⟩⟩,⟨⟨Z879,Z4934,Z879,Z879⟩,⟨Z1827,Z5376,Z1827,Z1827⟩,⟨Z2658,(R Z5817 u109 109),Z2658,Z2658⟩,⟨Z3824,Z6692,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z6799,(R u1 Z16 1)⟩,⟨Z910,Z4980,Z910,Z910⟩,⟨(R Z1918 u109 109),Z5398,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5839,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4202,Z6968,Z267⟩,⟨Z1112,Z5066,Z1112,Z1112⟩,⟨Z2058,Z5582,Z2058,Z2058⟩,⟨(R u121 Z2950 121),Z6052,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,Z4462,Z7338,Z440⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5170 u109 109),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2247,(R Z5654 u100 100),Z2247,Z2247⟩,⟨Z3375,Z6350,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4651,Z7777,(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5293,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z5754,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6576,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4074 u100 100),Z6831,(R u65 Z32 65)⟩,⟨Z971,(R Z4999 u100 100),Z971,Z971⟩,⟨Z1953,(R Z5509 u100 100),Z1953,Z1953⟩,⟨(R u126 Z2803 126),Z5855,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4268 u100 100),Z7021,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5085,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5600 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6104,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,(R Z4502 u100 100),Z7548,Z484⟩,⟨Z1447,(R Z5189 u127 127),Z1447,Z1447⟩,⟨(R u76 Z2287 76),(R Z5676 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,Z6400,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4690 u127 127),Z7823,(R u80 (R u76 Z790 76) 80)⟩,⟨Z1757,Z5341,Z1757,Z1757⟩,⟨(R u116 Z2590 116),Z5775,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3721,Z6616,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,Z6865,(R u65 Z68 65)⟩,⟨Z1008,Z5019,Z1008,Z1008⟩,⟨(R u7 Z1987 7),(R Z5530 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,Z5968,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4387,Z7167,Z334⟩,⟨Z1220,Z5121,Z1220,Z1220⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z6178,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4571,Z7601,(R u80 (R u76 Z590 76) 80)⟩,⟨Z1557,(R Z5234 u127 127),Z1557,Z1557⟩,⟨(R u46 Z2370 46),(R Z5698 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3528,Z6448,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R Z4730 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5357 u100 100),Z1805,Z1805⟩,⟨(R u116 Z2643 116),(R Z5794 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3786,Z6658,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z164,Z4154,Z6896,Z164⟩,⟨(R Z1072 u87 87),Z5044,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u71 Z2023 71),(R Z5561 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6008,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4434,Z7258,(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R (R Z5137 u100 100) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z5634,Z2228,Z2228⟩,⟨Z3319,Z6218,Z3319,Z3319⟩⟩,⟨⟨(R Z649 u109 109),(R Z4623 u109 109),Z7652,(R Z649 u109 109)⟩,⟨(R u80 Z1640 80),Z5264,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5718,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,Z6502,Z3589,Z3589⟩⟩,⟨⟨Z887,(R Z4940 u100 100),Z887,Z887⟩,⟨Z1836,(R Z5381 u127 127),Z1836,Z1836⟩,⟨(R u116 Z2694 116),(R Z5821 u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3828,Z6708,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z6806,(R u65 Z20 65)⟩,⟨Z914,Z4984,Z914,Z914⟩,⟨(R Z1922 u109 109),(R Z5402 u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2745 u61 61),Z5843,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z271,Z4235,Z6978,Z271⟩,⟨(R Z1123 u94 94),(R Z5072 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,(R Z5587 u100 100),Z2072,Z2072⟩,⟨(R u121 Z2954 121),Z6068,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4467 u127 127),Z7366,(R u76 Z467 76)⟩,⟨(R u27 Z1367 27),Z5175,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2254,(R (R Z5664 u100 100) u109 109),Z2254,Z2254⟩,⟨Z3385,Z6368,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4662,Z7783,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1715,Z5301,Z1715,Z1715⟩,⟨(R u121 Z2544 121),(R Z5761 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z6584,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,Z6835,(R u1 Z36 1)⟩,⟨Z976,(R Z5004 u109 109),Z976,Z976⟩,⟨Z1960,Z5514,Z1960,Z1960⟩,⟨(R u126 Z2812 126),(R Z5859 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4294,Z7046,(R u7 Z316 7)⟩,⟨Z1191,(R Z5103 u100 100),Z1191,Z1191⟩,⟨(R u121 Z2123 121),Z5606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z6128,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,Z4516,Z7567,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),Z5195,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,(R (R Z5680 u100 100) u109 109),Z2310,Z2310⟩,⟨Z3489,Z6414,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4699,Z7831,(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1761 u100 100),Z5345,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,Z5779,Z2605,Z2605⟩,⟨Z3753,Z6628,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,Z6878,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),Z5027,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z5538,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z5980,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z340 7),Z4406,Z7207,(R u7 Z340 7)⟩,⟨Z1226,Z5125,Z1226,Z1226⟩,⟨Z2196,Z5622,Z2196,Z2196⟩,⟨(R (R Z3120 u92 92) u128 128),Z6188,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z605,(R Z4586 u127 127),Z7607,Z605⟩,⟨Z1569,Z5240,Z1569,Z1569⟩,⟨Z2407,(R (R Z5704 u100 100) u127 127),Z2407,Z2407⟩,⟨Z3545,Z6462,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),Z4911,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u100 100),(R (R Z5362 u100 100) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2647 116),Z5802,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3801,Z6672,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4170,Z6905,(R u76 Z184 76)⟩,⟨Z1076,Z5049,Z1076,Z1076⟩,⟨Z2038,(R (R Z5565 u109 109) u127 127),Z2038,Z2038⟩,⟨(R u116 Z2910 116),Z6016,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4439 u109 109),Z7264,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z5638,Z2234,Z2234⟩,⟨Z3326,Z6244,Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4632 u109 109),Z7697,Z657⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2456 46),(R Z5729 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3596,Z6510,Z3596,Z3596⟩⟩,⟨⟨Z895,Z4945,Z895,Z895⟩,⟨Z1873,Z5385,Z1873,Z1873⟩,⟨(R u116 Z2701 116),(R (R Z5827 u109 109) u127 127),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3835,Z6741,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3955,Z6811,(R u65 Z24 65)⟩,⟨(R u27 Z926 27),Z4988,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u46 Z1926 46),(R Z5407 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2761,Z5847,Z2761,Z2761⟩⟩,⟨⟨Z293,(R Z4251 u127 127),Z7001,Z293⟩,⟨(R Z1128 u94 94),Z5077,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u100 100),(R Z5591 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2958 121),Z6076,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R Z4478 u100 100),Z7494,Z473⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5179,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2271,(R Z5668 u100 100),Z2271,Z2271⟩,⟨Z3413,Z6376,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),Z4668,Z7793,(R u71 Z745 71)⟩,⟨Z1729,(R Z5309 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z5766 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z6598,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,Z6851,(R u1 Z40 1)⟩,⟨(R u28 Z984 28),Z5009,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1971 u110 110),Z5519,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2818 126),(R Z5867 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4307,Z7119,(R u71 Z320 71)⟩,⟨Z1198,Z5112,Z1198,Z1198⟩,⟨(R u46 Z2149 46),Z5610,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3029 57),Z6144,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4527,Z7582,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1485,Z5204,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,Z6424,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4707 u127 127),Z7850,(R u80 (R u76 Z801 76) 80)⟩,⟨Z1765,Z5349,Z1765,Z1765⟩,⟨Z2632,Z5784,Z2632,Z2632⟩,⟨Z3763,Z6638,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,Z6887,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5032 u109 109),Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z5545,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u127 127),Z5988,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4418 u127 127),Z7223,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1230 u87 87),(R Z5129 u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2210,(R Z5626 u109 109),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z6200,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,Z4595,Z7614,Z620⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5248 u100 100),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2418,(R Z5709 u109 109),Z2418,Z2418⟩,⟨Z3563,Z6472,Z3563,Z3563⟩⟩,⟨⟨Z864,Z4919,Z864,Z864⟩,⟨Z1820,Z5371,Z1820,Z1820⟩,⟨Z2652,(R Z5810 u127 127),Z2652,Z2652⟩,⟨Z3809,Z6680,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4176,Z6916,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5053 u127 127),Z1088,Z1088⟩,⟨Z2047,Z5570,Z2047,Z2047⟩,⟨(R u116 Z2917 116),Z6028,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4444,Z7273,(R u65 Z418 65)⟩,⟨Z1322,Z5154,Z1322,Z1322⟩,⟨Z2238,(R Z5642 u127 127),Z2238,Z2238⟩,⟨Z3351,Z6260,Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4640 u109 109),Z7708,Z683⟩,⟨(R u65 Z1689 65),(R Z5276 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2487 80),Z5733,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3620,Z6518,Z3620,Z3620⟩⟩,⟨⟨Z902,Z4950,Z902,Z902⟩,⟨Z1888,(R Z5390 u109 109),Z1888,Z1888⟩,⟨(R u116 Z2710 116),(R (R Z5831 u109 109) u127 127),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3858,Z6756,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39507 ok39507)
