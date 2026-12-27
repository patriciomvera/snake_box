import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s20058 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8633995053186144632872) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 7674755336560062316552) (lf 3288670245) (lf 3288670245)) (lf 14966972615) (lf 3522869)) (node (node (lf 112711552868493) (lf 8855355988668131672116) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8560289130689348747284) (lf 16040452267) (lf 16040452267)) (lf 6241755165) (lf 3473791)) (node (node (lf 99516071190661) (lf 125358956118106) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584825526706189451290) (lf 8781505954281794551846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1925227) (lf 1138790)) (node (node (lf 87971467575444) (lf 8855491117547673960538) (lf 87971467575444) (lf 87971467575444)) (lf 7047012421) (lf 1859763) (lf 136353133297740))) (node (node (node (lf 1597587) (lf 16644407340) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 7674512144379207122956) (lf 58827831877675) (lf 58827831877675)) (lf 6107586579) (lf 3375437)) (node (node (lf 1433739) (lf 1117024661063729204) (lf 1433739) (lf 1433739)) (node (lf 132503030800529) (lf 7674593216869081333786) (lf 132503030800529) (lf 132503030800529)) (lf 761937) (lf 1053928084040663068)) (node (node (lf 87421443301523) (lf 981901280690257996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 8781541985277836836906) (lf 1564735) (lf 1564735)) (lf 7315742797) (lf 136353133191244)) (node (node (lf 10671579287) (lf 936857581996605510) (lf 10671579287) (lf 10671579287)) (lf 58829979623499) (lf 892989) (lf 1080992563630833770))) (node (node (node (lf 581639) (lf 1053959972092461100) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 7010510422517748121612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14295793812) (lf 3359079)) (node (node (lf 9731940489) (lf 12483084346) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 7674701306558673305632) (lf 12282388627) (lf 12282388627)) (lf 107598678076773038304280612) (lf 918828891043889196)) (node (node (lf 88520954912905) (lf 1080976068271980620) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624729795) (lf 8781650082664010203198) (lf 13624729795) (lf 13624729795)) (lf 131957436268718) (lf 1053967666459263076)) (node (node (lf 2617548835) (lf 720650709586149384) (lf 2617548835) (lf 2617548835)) (lf 8634058124478226456714) (lf 3244301) (lf 14228357148))) (node (node (node (lf 221195) (lf 100067638165556) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 7674755338759085572108) (lf 1433647) (lf 1433647)) (lf 12765561280206010400794) (lf 3473779)) (node (node (lf 12013723795) (lf 128656551526476) (lf 12013723795) (lf 12013723795)) (node (lf 4228309015) (lf 855780690384781348) (lf 4228309015) (lf 4228309015)) (lf 62129454243941) (lf 117659959091254)) (node (node (lf 120409073901723) (lf 16644735078) (lf 120409073901723) (lf 120409073901723)) (lf 1026937276964839618) (lf 16175145169) (lf 136350985814060)) (node (node (lf 88859811120685952419553286) (lf 8560036922513145774088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 936861435992506508) (lf 3244321) (lf 1026906483793362972)))) (node (node (node (node (lf 548899) (lf 1116991675177533484) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 8781695088973470040072) (lf 7046832169) (lf 7046832169)) (lf 1712209) (lf 3391803)) (node (node (lf 112711552966797) (lf 1053958873117704244) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8560036930209727168534) (lf 1450033) (lf 1450033)) (lf 778271) (lf 98966248185908)) (node (node (lf 117108525670533) (lf 16644784218) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 8781541983078813581350) (lf 102816351084699) (lf 102816351084699)) (lf 13355938164705535279146) (lf 16107266160)) (node (node (lf 2214846491) (lf 1080989262411513956) (lf 2214846491) (lf 2214846491)) (lf 5436399625) (lf 958517) (lf 131955623657584))) (node (node (node (lf 872488965) (lf 8412634126500250615852) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 5903651734897633214476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14295916691) (lf 3391835)) (node (node (lf 1695879) (lf 125356540198966) (lf 1695879) (lf 1695879)) (node (lf 1080961229026295952) (lf 8191147086930162090010) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6913040483) (lf 837761898996252712)) (node (node (lf 118208171548823) (lf 1080980472492589132) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911309471) (lf 7674701315354766327856) (lf 105015911309471) (lf 105015911309471)) (lf 7584194605) (lf 128657222852714)) (node (node (lf 14966579351) (lf 5903588682303826657288) (lf 14966579351) (lf 14966579351)) (lf 113813212455107) (lf 210014640652382) (lf 8043555121041219354652))) (node (node (node (lf 1630343) (lf 8634058105779951190060) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 7010528436916257636364) (lf 26941055131685) (lf 26941055131685)) (lf 135804116066455) (lf 3391851)) (node (node (lf 10805715081) (lf 954875283671449658) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7674755349754201849888) (lf 1482805) (lf 1482805)) (lf 127558718603460) (lf 1053936880133685292)) (node (node (lf 87971199090824) (lf 1117024662674341964) (lf 87971199090824) (lf 87971199090824)) (node (lf 15235375299) (lf 8781560015069509140550) (lf 15235375299) (lf 15235375299)) (lf 131407344681134) (lf 1080992562489983082)) (node (node (lf 12013854883) (lf 747672307484622856) (lf 12013854883) (lf 12013854883)) (lf 44535388921925) (lf 3293455) (lf 128653330300956))) (node (node (node (lf 1269899) (lf 1116994974249336884) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8781587004781436207116) (lf 3154468903) (lf 3154468903)) (lf 122610245001371) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 14631469146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 1044939574134423588) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047274537) (lf 1053944574500093963)) (node (node (lf 8043618172539944263818) (lf 1026940576170016858) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1026937276964839556) (lf 958515) (lf 12483493946)) (node (node (lf 100617059360931) (lf 7674611221371986198536) (lf 100617059360931) (lf 100617059360931)) (lf 1695823) (lf 3309863) (lf 8855491083462813499420)))) (node (node (node (node (lf 1597573) (lf 112161729380396) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 666609713080860684) (lf 128104984289417) (lf 128104984289417)) (lf 132505178595533) (lf 3244351)) (node (node (lf 7527046286980775231620) (lf 1080981570393604148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494582086001678942224) (lf 8781505945485701529622) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1004422578034032798) (lf 1245323)) (node (node (lf 7822122132367603810436) (lf 16644866148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816283967642) (lf 7305703380186586021930) (lf 102816283967642) (lf 102816283967642)) (lf 131407411765419) (lf 981896878013235276)) (node (node (lf 2080595991) (lf 1117024664284954724) (lf 2080595991) (lf 2080595991)) (lf 5436383241) (lf 16712130775) (lf 16644751512))) (node (node (node (lf 13221568645) (lf 117661972660268) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 7453178237092054122508) (lf 102815948431523) (lf 102815948431523)) (lf 14698569923) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 16644489270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 7674755346455666966554) (lf 3959857203) (lf 3959857203)) (lf 15369789635) (lf 92368305700904)) (node (node (lf 6715326495144419672198) (lf 1080981572004216908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015844126878) (lf 7674728344649111994430) (lf 105015844126878) (lf 105015844126878)) (lf 1957999) (lf 1026940571136852058)) (node (node (lf 1297054836638056464) (lf 5682263782215928414216) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 129206375243971) (lf 2040049) (lf 98966515908636))) (node (node (node (lf 92919001391241) (lf 8855464070661142249516) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651620) (lf 7305766414088694906892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1108003719927611542) (lf 3539307)) (node (node (lf 14027071633) (lf 1080980471284629562) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 792724797103849508) (lf 3557072917) (lf 3557072917)) (lf 15571132612) (lf 837768496066019380)) (node (node (lf 85231410240267290920763402) (lf 1053962173800071258) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778560517) (lf 8781695123058330501190) (lf 6778560517) (lf 6778560517)) (lf 13577312605488510992464) (lf 774704908015599644)) (node (node (lf 1017911383730471075) (lf 936823494652755976) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 100344827939109294114947084) (lf 3277079) (lf 8043699236229295472668))) (node (node (node (lf 42334217707533) (lf 119858847760436) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 7674539170375017906196) (lf 7449468967) (lf 7449468967)) (lf 122060489179290) (lf 3441021)) (node (node (lf 99516071190675) (lf 16107864176) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1071978764487606308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7584161833) (lf 1736843)) (node (node (lf 18143888236565) (lf 136354073329754) (lf 18143888236565) (lf 18143888236565)) (lf 118211393151171) (lf 811091) (lf 1753240)) (node (node (lf 819750800968704134) (lf 7674701293364533772296) (lf 819750800968704134) (lf 819750800968704134)) (lf 7449731143) (lf 3309867) (lf 98967321215016)))) (node (node (node (node (lf 1204363) (lf 125355869110316) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 7010429357724455305228) (lf 127554691580040) (lf 127554691580040)) (lf 1080978823360118928) (lf 3342663)) (node (node (lf 1302673) (lf 8855464075059188760628) (lf 1302673) (lf 1302673)) (node (lf 132503030849705) (lf 7305631313796454940698) (lf 132503030849705) (lf 132503030849705)) (lf 778333) (lf 128653062135914)) (node (node (lf 10256632915856606773254) (lf 131957099724906) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 8560145027595900534826) (lf 4094124061) (lf 4094124061)) (lf 130857655943338) (lf 1053954472051294284)) (node (node (lf 10805829787) (lf 936823497136144392) (lf 10805829787) (lf 10805829787)) (lf 663561) (lf 16712122600) (lf 1080989265095950436))) (node (node (node (lf 882786900221427845) (lf 1053958872580833324) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129205167055019) (lf 7010483400919983849484) (lf 129205167055019) (lf 129205167055019)) (lf 14295908548) (lf 3391845)) (node (node (lf 2214731785) (lf 136351656493110) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 747685501624156192) (lf 12148170915) (lf 12148170915)) (lf 1053967672365564066) (lf 837764098019508268)) (node (node (lf 7896026205551422750854) (lf 1117012568046256204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 8781541996272953114686) (lf 13356277955) (lf 13356277955)) (lf 7449960551) (lf 1080983766396960858)) (node (node (lf 88521290514576) (lf 8191029983444245594120) (lf 88521290514576) (lf 88521290514576)) (lf 129207314800843) (lf 3178761) (lf 7527091322972686172188))) (node (node (node (lf 756688309476966532) (lf 136350985404460) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11812577450) (lf 8781505939988143390732) (lf 11812577450) (lf 11812577450)) (lf 52232909840411) (lf 3441009)) (node (node (lf 10403094675) (lf 14228750412) (lf 10403094675) (lf 10403094675)) (node (lf 12148162708) (lf 1044926379994693668) (lf 12148162708) (lf 12148162708)) (lf 61029808136231) (lf 1026919680147488820)) (node (node (lf 102814874558611) (lf 1080989269122482276) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 8781695128555888640080) (lf 125908377247941) (lf 125908377247941)) (lf 132507192074449) (lf 819749700382408748)) (node (node (lf 1368103) (lf 7010510420318724866056) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 3473693) (lf 1117004868243521564))) (node (node (node (lf 81000834017446539126980612) (lf 131953475846196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 999880487445233684) (lf 12819243183) (lf 12819243183)) (lf 6241869901) (lf 3359103)) (node (node (lf 117110136283283) (lf 1753190) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 7305703377987562766374) (lf 1531963) (lf 1531963)) (lf 136905372803241) (lf 14630871130)) (node (node (lf 85837127663781805736280076) (lf 1080992567791583338) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 117661570228358) (lf 2023651) (lf 16107372656)) (node (node (lf 2751782949) (lf 7674728314962298044424) (lf 2751782949) (lf 2751782949)) (lf 16040730831) (lf 3178801) (lf 14362673192))))) (node (node (node (node (node (lf 548869) (lf 116559507669032) (lf 548869) (lf 548869)) (node (lf 2751766537) (lf 8191291192222633558024) (lf 2751766537) (lf 2751766537)) (lf 16040714439) (lf 3211577)) (node (node (lf 95118293049477) (lf 1117004869854134324) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 747680004066017302) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 3506559)) (node (node (lf 117108257235077) (lf 14630568026) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834533905444192282) (lf 7453376409769309945894) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 61030076604459) (lf 15704342539)) (node (node (lf 87971467575436) (lf 1117021365078933594) (lf 87971467575436) (lf 87971467575436)) (lf 4765294601) (lf 1728691) (lf 14363033752))) (node (node (node (lf 1597603) (lf 954875282731925548) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8191020978444014092300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430150867) (lf 3457357)) (node (node (lf 1695883) (lf 112162400469046) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328744) (lf 8560036932408750424090) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 663585) (lf 1080949681804935196)) (node (node (lf 100615582834835) (lf 1026937276964044876) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 7674755355251759988778) (lf 4228341815) (lf 4228341815)) (lf 7315742765) (lf 119860995612762)) (node (node (lf 12819095707) (lf 1071971068376105040) (lf 12819095707) (lf 12819095707)) (lf 99739700883462732043010058) (lf 761917) (lf 136355146563690))) (node (node (node (lf 1122439) (lf 1080981569856733228) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 7305658327697637818380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 135804653068487) (lf 3424615)) (node (node (lf 10805715085) (lf 128655343566906) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 8191210140623480274976) (lf 12550824099) (lf 12550824099)) (lf 107598678076771388835266596) (lf 918828891312324652)) (node (node (lf 87971199107220) (lf 136353132888140) (lf 87971199107220) (lf 87971199107220)) (node (lf 14161600707) (lf 8781695118660283990078) (lf 14161600707) (lf 14161600707)) (lf 1080995317913600174) (lf 1080989263955099748)) (node (node (lf 2885984291) (lf 6125039683181291503624) (lf 2885984291) (lf 2885984291)) (lf 8634058123378647646346) (lf 3162383) (lf 14362574876))) (node (node (node (lf 352267) (lf 1116992775226048564) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8191264172823892541452) (lf 3288719403) (lf 3288719403)) (lf 12765570287405265141786) (lf 3252619)) (node (node (lf 14161207443) (lf 131955086458956) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 1044931877552914468) (lf 3691307031) (lf 3691307031)) (lf 7047274597) (lf 12482723847)) (node (node (lf 120409073868947) (lf 1080992567657365610) (lf 120409073868947) (lf 120409073868947)) (lf 954875284410613892) (lf 16175145137) (lf 12080840756)) (node (node (lf 96218610196643) (lf 8781397851398063046664) (lf 96218610196643) (lf 96218610196643)) (lf 114362968260748) (lf 3211559) (lf 1117018062383251484)))) (node (node (node (node (lf 1138821) (lf 100067101294636) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 5534689831825006821388) (lf 7046766601) (lf 7046766601)) (lf 663629) (lf 3473723)) (node (node (lf 6346382602072256233604) (lf 136353670398004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 8781397859094644441110) (lf 62125695672361) (lf 62125695672361)) (lf 122610245099727) (lf 100065759813686)) (node (node (lf 117110136348821) (lf 15301656676) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155454634) (lf 8781559997477323096102) (lf 104466155454634) (lf 104466155454634)) (lf 13355929156955920744490) (lf 2031751)) (node (node (lf 2214846487) (lf 136354743500900) (lf 2214846487) (lf 2214846487)) (lf 860231) (lf 2023543) (lf 16644735128))) (node (node (node (lf 2483134469) (lf 8633995055385167888428) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664867) (lf 6272586616372495335436) (lf 96218878664867) (lf 96218878664867)) (lf 14698602707) (lf 3473755)) (node (node (lf 1433759) (lf 12214648886) (lf 1433759) (lf 1433759)) (node (lf 1080961228892078224) (lf 7674701303260138422298) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7181475939) (lf 11274616843)) (node (node (lf 118209782161559) (lf 136353670594636) (lf 118209782161559) (lf 118209782161559)) (node (lf 860289795624386718) (lf 8781587024572645507120) (lf 860289795624386718) (lf 860289795624386718)) (lf 7315693645) (lf 128657222615051)) (node (node (lf 14966841503) (lf 7305541231908302716936) (lf 14966841503) (lf 14966841503)) (lf 120410416455883) (lf 210014640652350) (lf 774704904660156444))) (node (node (node (lf 1122313) (lf 8855419034664868462636) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 7305676342096147333132) (lf 26941055131661) (lf 26941055131661)) (lf 1108007568553951430) (lf 3441003)) (node (node (lf 11879456905) (lf 981901279482298426) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 8191264183819008819232) (lf 3557187621) (lf 3557187621)) (lf 15571132642) (lf 1080958477897957420)) (node (node (lf 1269787) (lf 119861130461274) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8191291226307494019142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1974385) (lf 1080992560946429963)) (node (node (lf 15235080355) (lf 765686706262540296) (lf 15235080355) (lf 15235080355)) (lf 44535388921869) (lf 3195157) (lf 131951865233436))) (node (node (node (lf 1400971) (lf 112162266251316) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 8781650055176219508748) (lf 4228243499) (lf 4228243499)) (lf 120410684874907) (lf 3375485)) (node (node (lf 1220629) (lf 15302557796) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 936857579513495588) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7584161893) (lf 1080966174479351866)) (node (node (lf 8043618171440365453450) (lf 119861129560154) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1630279) (lf 974947) (lf 136351925338170)) (node (node (lf 6715398561535624495238) (lf 8191120055436793167880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436465227) (lf 3326247) (lf 954857690277183528)))) (node (node (node (node (lf 1138823) (lf 14228488236) (lf 1138823) (lf 1138823)) (node (lf 96768366002312) (lf 6124985642184786214924) (lf 96768366002312) (lf 96768366002312)) (lf 132505178579089) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 136353804615732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795094032) (lf 8191246163922941165590) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 122610177982622) (lf 14228324491)) (node (node (lf 7822230218758660702340) (lf 15704342630) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855786745484361882) (lf 7231979454286396899370) (lf 855786745484361882) (lf 855786745484361882)) (lf 129207851638955) (lf 981896878281670732)) (node (node (lf 4228112411) (lf 136355146186854) (lf 4228112411) (lf 4228112411)) (lf 860229) (lf 16712130743) (lf 1080983767537811546))) (node (node (node (lf 10000375941) (lf 981901278542774316) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 7674539165976971395084) (lf 129204227498147) (lf 129204227498147)) (lf 14698569875) (lf 3408225)) (node (node (lf 1140957193) (lf 954875283403014198) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8191291202118238208026) (lf 3959873587) (lf 3959873587)) (lf 15369789603) (lf 1053934681110429736)) (node (node (lf 7895918115861830975622) (lf 136353804812364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015575691422) (lf 8781532989073698357310) (lf 105015575691422) (lf 105015575691422)) (lf 62129856929895) (lf 119856096395354)) (node (node (lf 88521357631641) (lf 5903624711100845686792) (lf 88521357631641) (lf 88521357631641)) (lf 129207314784459) (lf 2031856) (lf 810733701679185948))) (node (node (node (lf 6198790635083801870468) (lf 1117018063456993324) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238057828838834188) (lf 7453340366678639755276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1108007568553853078) (lf 3285391)) (node (node (lf 14027202705) (lf 136353670447162) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 855775192826560548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 61029942616135) (lf 12080701492)) (node (node (lf 87421711769747) (lf 1080983771564343386) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289283) (lf 8191291228506517274698) (lf 117111747289283) (lf 117111747289283)) (lf 13577312605488510992432) (lf 10470227996)) (node (node (lf 29140078370853) (lf 999873890375467016) (lf 29140078370853) (lf 29140078370853)) (lf 100344827939107644646129676) (lf 3195163) (lf 8412634117704157593628))) (node (node (node (lf 42334217805837) (lf 125356405981236) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 7010483405318030360596) (lf 7449600047) (lf 7449600047)) (lf 120410617757850) (lf 3473789)) (node (node (lf 117108257235091) (lf 2031828) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421737) (lf 7305676356389798494246) (lf 3691421737) (lf 3691421737)) (lf 136905372803301) (lf 1753223)) (node (node (lf 18143888236557) (lf 1053967671492427876) (lf 18143888236557) (lf 18143888236557)) (lf 963883583311200390) (lf 811059) (lf 15302066276)) (node (node (lf 819750800901554310) (lf 8191210127429340741640) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027448523) (lf 3391789) (lf 100066832859176)))) (node (node (node (node (lf 1335435) (lf 11543560236) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957384) (lf 7231790286609372577804) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 131955422773392) (lf 3162443)) (node (node (lf 1433745) (lf 1117018063993864244) (lf 1433745) (lf 1433745)) (node (lf 97318390276241) (lf 7674566195271317061658) (lf 97318390276241) (lf 97318390276241)) (lf 6376104017) (lf 10470088732)) (node (node (lf 1252017190627065862) (lf 16644915306) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4094074925) (lf 8781505956480817807402) (lf 4094074925) (lf 4094074925)) (lf 129207784521898) (lf 1053954472319729740)) (node (node (lf 10805829783) (lf 855777395541000234) (lf 10805829783) (lf 10805829783)) (lf 860169) (lf 958557) (lf 136354743910500))) (node (node (node (lf 73735) (lf 1080980470345105452) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 7305631306099873546252) (lf 129205167022243) (lf 129205167022243)) (lf 14295908500) (lf 3424613)) (node (node (lf 3288604689) (lf 14228602938) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 999887084515000352) (lf 12148170899) (lf 12148170899)) (lf 1876069) (lf 11543830572)) (node (node (lf 88520954929301) (lf 8634103159368411021388) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 8560199081786545356862) (lf 13624713411) (lf 13624713411)) (lf 132507192090831) (lf 1080983766665396314)) (node (node (lf 88521290481808) (lf 5903651732698609958920) (lf 88521290481808) (lf 88521290481808)) (lf 129207314768067) (lf 3227913) (lf 102265050841116))) (node (node (node (lf 756688309946753158) (lf 8855491092258906521644) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 96768634470540) (lf 7453376395475658784780) (lf 96768634470540) (lf 96768634470540)) (lf 12765570287955625001034) (lf 3457393)) (node (node (lf 12013707411) (lf 14362968140) (lf 12013707411) (lf 12013707411)) (node (lf 1482900) (lf 855777391849848868) (lf 1482900) (lf 1482900)) (lf 108203214782563847118798918) (lf 136351522578484)) (node (node (lf 120407060603027) (lf 136354744402020) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 8781695136252470034526) (lf 117111747289221) (lf 117111747289221)) (lf 16175194321) (lf 837764098891923500)) (node (node (lf 56628540153895) (lf 7305658325498614562824) (lf 56628540153895) (lf 56628540153895)) (lf 112713566560397) (lf 3490077) (lf 981901277469032476))) (node (node (node (lf 112709673787525) (lf 16644472884) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 8560036929110215540756) (lf 16040468655) (lf 16040468655)) (lf 6241869853) (lf 3383707)) (node (node (lf 86321931657349) (lf 15705227370) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638576050203) (lf 8560081975002093977638) (lf 34638576050203) (lf 34638576050203)) (lf 136355549880548) (lf 15301640203)) (node (node (lf 85837127663780156267462668) (lf 136355549724784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 963883583311200390) (lf 2023635) (lf 2031768)) (node (node (lf 3288670247) (lf 7674737322161552801800) (lf 3288670247) (lf 3288670247)) (lf 13893198023) (lf 3211569) (lf 119858042454056))))) (node (node (node (node (node (lf 548871) (lf 1080981569588297768) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 8560226073697495678984) (lf 7046766629) (lf 7046766629)) (lf 16040845519) (lf 3277113)) (node (node (lf 112710479093893) (lf 981901279079645236) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 855766396733521942) (lf 16040452263) (lf 16040452263)) (lf 778331) (lf 3539327)) (node (node (lf 117110136316053) (lf 128657491050586) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 7674737338654227218470) (lf 105015911276715) (lf 105015911276715)) (lf 13355938164705535475786) (lf 15704612970)) (node (node (lf 86321998758028) (lf 1117024663613866074) (lf 86321998758028) (lf 86321998758028)) (lf 663623) (lf 135255098540210) (lf 119860995752026))) (node (node (node (lf 7158066364012550996100) (lf 963882481986666540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8559955859918876213260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698586323) (lf 3490125)) (node (node (lf 1302663) (lf 14228570166) (lf 1302663) (lf 1302663)) (node (lf 8855234388183685070992) (lf 7674611231267590848538) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1585318752055590944) (lf 136349911965724)) (node (node (lf 118207768879251) (lf 116561923588172) (lf 118207768879251) (lf 118207768879251)) (node (lf 11732412989545260630046) (lf 8191291210914331230250) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7584194661) (lf 16644735115)) (node (node (lf 14966579355) (lf 5460866824533992112136) (lf 14966579355) (lf 14966579355)) (lf 99740291179273090748661770) (lf 1711431637323710524) (lf 94568469331996))) (node (node (node (lf 1237127) (lf 136353804550188) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 7453232280287582666764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122609976533143) (lf 3457383)) (node (node (lf 11879456909) (lf 131953878499386) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 8781505950983259668512) (lf 12550824083) (lf 12550824083)) (lf 107598678076773038304034852) (lf 117659288035372)) (node (node (lf 84122707067016) (lf 8855491109851092566092) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235342531) (lf 7674737355146901635140) (lf 15235342531) (lf 15235342531)) (lf 1080995317913600174) (lf 128652189450342)) (node (node (lf 2886000675) (lf 7305631303900850290696) (lf 2886000675) (lf 2886000675)) (lf 8634058124478159274122) (lf 3211535) (lf 119857237147676))) (node (node (node (lf 614411) (lf 102266661453876) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8781559983183671934988) (lf 3288719399) (lf 3288719399)) (lf 122610245066955) (lf 3449251)) (node (node (lf 12013756563) (lf 16644669516) (lf 12013756563) (lf 12013756563)) (node (lf 7986405399) (lf 936853181466918948) (lf 7986405399) (lf 7986405399)) (lf 7584161895) (lf 12482723851)) (node (node (lf 6862900449933387776138) (lf 136355147055210) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1026932878448541828) (lf 16174948529) (lf 117659825012788)) (node (node (lf 100616656707747) (lf 7305676339897124077576) (lf 100616656707747) (lf 100616656707747)) (lf 112713499443340) (lf 3227943) (lf 1053928081826037788)))) (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 5682263784414951669772) (lf 128104984289447) (lf 128104984289447)) (lf 7583965261) (lf 3506491)) (node (node (lf 7526974222789667537028) (lf 981902378591273012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 8191210135125922136086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610245099679) (lf 102264783069242)) (node (node (lf 117110136283269) (lf 128658162139236) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466155454618) (lf 8781587019075087368230) (lf 104466155454618) (lf 104466155454618)) (lf 13355938164155175485482) (lf 2031627)) (node (node (lf 4228128799) (lf 8855491123045232099428) (lf 4228128799) (lf 4228128799)) (lf 581641) (lf 974951) (lf 119861129969754))) (node (node (node (lf 9463472261) (lf 8855355984270085161004) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 7010456379322219577356) (lf 102816082665643) (lf 102816082665643)) (lf 14430134467) (lf 3490139)) (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8191210137324945391642) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 11275427880)) (node (node (lf 118209782145171) (lf 981902380201885772) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844192430) (lf 7305793463174249873470) (lf 105015844192430) (lf 105015844192430)) (lf 7315693613) (lf 131955757768816)) (node (node (lf 8191210140627843104918) (lf 7453115184498247565320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 129206509478091) (lf 210014640521278) (lf 8633850931400998748188))) (node (node (node (lf 9740061023700435124228) (lf 1117012565898772524) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 7453250294686092181516) (lf 24741897609229) (lf 24741897609229)) (lf 999917328870719638) (lf 3457387)) (node (node (lf 14026940553) (lf 1026937275756085306) (lf 14026940553) (lf 14026940553)) (node (lf 3557187605) (lf 8191291205416773091360) (lf 3557187605) (lf 3557187605)) (lf 127558718603460) (lf 136350985707564)) (node (node (lf 50031738724379) (lf 16644751572) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8560226107782356140102) (lf 1613893) (lf 1613893)) (lf 62129856913489) (lf 1080992562758418538)) (node (node (lf 12013887651) (lf 792708304429416456) (lf 12013887651) (lf 12013887651)) (lf 51132727140421) (lf 3162391) (lf 16644276252))) (node (node (node (lf 1663115) (lf 14228553780) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 7010456383720266088468) (lf 7449468971) (lf 7449468971)) (lf 122060489244874) (lf 3391869)) (node (node (lf 1243022086335799300) (lf 1736806) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1107986125593821334) (lf 999913472794427428) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 62129454227497) (lf 13690830859)) (node (node (lf 8043618172539877081226) (lf 1053962173934288986) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 6912860231) (lf 974931) (lf 13691453516)) (node (node (lf 783718705347707014) (lf 7231979435594699227144) (lf 783718705347707014) (lf 783718705347707014)) (lf 6376005711) (lf 3162411) (lf 963864889531924520)))) (node (node (node (node (lf 1335431) (lf 14362705964) (lf 1335431) (lf 1335431)) (node (lf 127555161366694) (lf 6272559594774731063308) (lf 127555161366694) (lf 127555161366694)) (lf 131955422773452) (lf 3547567)) (node (node (lf 1187979) (lf 1117012566435643444) (lf 1187979) (lf 1187979)) (node (lf 97318524526761) (lf 8781650060673777647638) (lf 97318524526761) (lf 97318524526761)) (lf 122610177917086) (lf 119856969113690)) (node (node (lf 7822230220957683957892) (lf 16107044966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 7674701312056231444522) (lf 4094124085) (lf 4094124085)) (lf 130857656139978) (lf 1026932874555457612)) (node (node (lf 4228112407) (lf 136355548889190) (lf 4228112407) (lf 4228112407)) (lf 565257) (lf 16577650871) (lf 136354072821850))) (node (node (node (lf 13221601413) (lf 1026937274816561196) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 8191048000041778364428) (lf 129205167038635) (lf 129205167038635)) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 2214731789) (lf 1026937275487649846) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8781587012478017601562) (lf 12282405043) (lf 12282405043)) (lf 15772442819) (lf 1080956278874701864)) (node (node (lf 7896026202252887867526) (lf 981896875798642764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4765294659) (lf 7674737351848366751806) (lf 4765294659) (lf 4765294659)) (lf 7584211051) (lf 1053962168632688730)) (node (node (lf 88521223381137) (lf 6124994647185017716744) (lf 88521223381137) (lf 88521223381137)) (lf 120410416439491) (lf 3318163) (lf 1116991674103791644))) (node (node (node (lf 684626317392527492) (lf 1053936877919060012) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 7674701295563557027852) (lf 97318390292621) (lf 97318390292621)) (lf 9076798001593970114710) (lf 3375473)) (node (node (lf 1812127763) (lf 136351924928570) (lf 1812127763) (lf 1812127763)) (node (lf 1482930) (lf 936839987327189028) (lf 1482930) (lf 1482930)) (lf 61029942616103) (lf 12080021515)) (node (node (lf 102815008792731) (lf 125358553481316) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311491) (lf 8781650089261079969866) (lf 125907840311491) (lf 125907840311491)) (lf 13577312604388730732592) (lf 981870490875019292)) (node (node (lf 55528894308389) (lf 1044909887320260616) (lf 55528894308389) (lf 55528894308389)) (lf 100344827939109294114897932) (lf 3244315) (lf 8633995046589074866204))) (node (node (node (lf 80999653353768227677749252) (lf 12080431156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 7305631310497920057364) (lf 11879702699) (lf 11879702699)) (lf 999919527894007962) (lf 3506557)) (node (node (lf 99516339626131) (lf 14631485530) (lf 99516339626131) (lf 99516339626131)) (node (lf 171527438237736) (lf 8781415882289246978086) (lf 171527438237736) (lf 171527438237736)) (lf 132506789388457) (lf 1753099)) (node (node (lf 15944730714125) (lf 128657222615142) (lf 15944730714125) (lf 15944730714125)) (lf 113263053914246) (lf 679987) (lf 1245286)) (node (node (lf 1384489) (lf 8781505937789120135176) (lf 1384489) (lf 1384489)) (lf 14027448519) (lf 3457325) (lf 102265856147496)))) (node (node (node (node (lf 1597579) (lf 128654404042796) (lf 1597579) (lf 1597579)) (node (lf 127555161366664) (lf 7305577262904345001996) (lf 127555161366664) (lf 127555161366664)) (lf 131955422757008) (lf 3195211)) (node (node (lf 1695889) (lf 136351522275380) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 999883785980117018) (lf 132503030833321) (lf 132503030833321)) (lf 778321) (lf 10469212171)) (node (node (lf 1252030384766599174) (lf 16644964464) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094074909) (lf 7453376411968333201450) (lf 4094074909) (lf 4094074909)) (lf 7584194667) (lf 1080976069815566412)) (node (node (lf 12819112095) (lf 1071953476190060592) (lf 12819112095) (lf 12819112095)) (lf 1663051) (lf 958525) (lf 128653061865574))) (node (node (node (lf 188423) (lf 136353670332460) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 7674566187574735667212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 117112082825364) (lf 3457381)) (node (node (lf 5436088337) (lf 14362820666) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 8560036935707285307424) (lf 12550856883) (lf 12550856883)) (lf 55531981545509) (lf 11543085067)) (node (node (lf 84122774184073) (lf 8855464088253328293964) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 8191291221909447508030) (lf 14161584323) (lf 14161584323)) (lf 132507192090799) (lf 1053967666190827620)) (node (node (lf 88521156264080) (lf 7305604282303086018568) (lf 88521156264080) (lf 88521156264080)) (lf 8043708269824413548682) (lf 3178765) (lf 1116994972638724124))) (node (node (node (lf 1138699) (lf 1117021361991925804) (lf 1138699) (lf 1138699)) (node (lf 11611226252) (lf 7674737324360576057356) (lf 11611226252) (lf 11611226252)) (lf 12765570287955625000986) (lf 3482023)) (node (node (lf 14161191059) (lf 119860458373196) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 891806189405683748) (lf 1499191) (lf 1499191)) (lf 108203214782563847118798886) (lf 12214255627)) (node (node (lf 120409073885339) (lf 128657088397414) (lf 120409073885339) (lf 120409073885339)) (lf 125907840311429) (lf 16175194289) (lf 11543969836)) (node (node (lf 88858040197222780681601030) (lf 7674593206973476683784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114912724033677) (lf 3522845) (lf 1026937273742819356))) (node (node (node (lf 95118293082253) (lf 954875283268796468) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8781397857995132813332) (lf 11745452199) (lf 11745452199)) (lf 761933) (lf 3408255)) (node (node (lf 99516339658901) (lf 16107880560) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455804051498) (lf 8781442903887011250214) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 131957033566376) (lf 15301959780)) (node (node (lf 88521223397517) (lf 1117018066544001114) (lf 88521223397517) (lf 88521223397517)) (lf 5436399685) (lf 2023603) (lf 116561923997772)) (node (node (lf 2751782921) (lf 8560181037701221892104) (lf 2751782921) (lf 2751782921)) (lf 14966972619) (lf 3244337) (lf 131952670539816))))) (node (node (node (node (node (lf 548883) (lf 98967589650476) (lf 548883) (lf 548883)) (node (lf 3288670217) (lf 8781587002582412951560) (lf 3288670217) (lf 3288670217)) (lf 8781650092566125297862) (lf 3359035)) (node (node (lf 112711552835717) (lf 116560312975412) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 6494001593950499291158) (lf 16040583343) (lf 16040583343)) (lf 6376087583) (lf 85772108652572)) (node (node (lf 99516339626117) (lf 131956025983066) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911211163) (lf 8191246172719034187814) (lf 105015911211163) (lf 105015911211163)) (lf 13355938164705535475754) (lf 16107044875)) (node (node (lf 87971467526284) (lf 1053967664244637796) (lf 87971467526284) (lf 87971467526284)) (lf 7047094343) (lf 958565) (lf 14228324454))) (node (node (node (lf 1089541) (lf 8043699245025388494892) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 8781316788803793485836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14295916739) (lf 3359067)) (node (node (lf 1433735) (lf 14362787894) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 8191120065332397817882) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1859683) (lf 774711504212951080)) (node (node (lf 100615985504407) (lf 1053958874728317004) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911309487) (lf 8781587021274110623786) (lf 105015911309487) (lf 105015911309487)) (lf 7584194637) (lf 119861129461771)) (node (node (lf 12819095703) (lf 5682227753418909384712) (lf 12819095703) (lf 12819095703)) (lf 99740291233317385855918090) (lf 7449862207) (lf 7527046286976412385308))) (node (node (node (lf 1368199) (lf 981879283612598316) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8191102043237306908684) (lf 1417261) (lf 1417261)) (lf 135804653068439) (lf 3359083)) (node (node (lf 14026940557) (lf 16644522042) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 7674737335355692335136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128108474425541) (lf 981879286095626284)) (node (node (lf 87971199107208) (lf 1117021364139409484) (lf 87971199107208) (lf 87971199107208)) (node (lf 14161633475) (lf 8781587035567761784900) (lf 14161633475) (lf 14161633475)) (lf 131957436039342) (lf 131950724382822)) (node (node (lf 11476983971) (lf 7674566185375712411656) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 3244303) (lf 10469818396))) (node (node (node (lf 1155211) (lf 8412553066105004310580) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8191291194421656813580) (lf 7449485359) (lf 7449485359)) (lf 122610245066907) (lf 3187075)) (node (node (lf 14161240211) (lf 1753300) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 999903577189629988) (lf 855784546461073558) (lf 855784546461073558)) (lf 62129454243881) (lf 12483387450)) (node (node (lf 8043492070650799079562) (lf 136355549708400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1026937276495052932) (lf 1085498367650955440) (lf 12215058486)) (node (node (lf 100617059377319) (lf 7453250292487068925960) (lf 100617059377319) (lf 100617059377319)) (lf 114362968211596) (lf 3260711) (lf 1080949679992913948)))) (node (node (node (node (lf 1335429) (lf 1116994973712465964) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 5903624713299868942348) (lf 128104447402121) (lf 128104447402121)) (lf 925777) (lf 3522875)) (node (node (lf 7527046280383705464964) (lf 1053959972629332020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126824) (lf 8560145016600784257046) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 122610177982670) (lf 1245195)) (node (node (lf 6641530511650192507012) (lf 131956697071716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104466155389082) (lf 7010555475006696325162) (lf 104466155389082) (lf 104466155389082)) (lf 131407411962027) (lf 2031755)) (node (node (lf 6375612447) (lf 1117021365750022244) (lf 6375612447) (lf 6375612447)) (lf 663621) (lf 974903) (lf 14362542182))) (node (node (node (lf 10000343173) (lf 1117004869317263404) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 7305604284502109274124) (lf 129204361732267) (lf 129204361732267)) (lf 14430134419) (lf 3539291)) (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 7674737332057157451802) (lf 3691421747) (lf 3691421747)) (lf 15772459235) (lf 1026913083346157608)) (node (node (lf 118209782210711) (lf 1053959974239944780) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015844192414) (lf 7453367415764194721854) (lf 105015844192414) (lf 105015844192414)) (lf 7315497005) (lf 16644751499)) (node (node (lf 1318945) (lf 7674476113383164837896) (lf 1318945) (lf 1318945)) (lf 120410282221763) (lf 210014103650366) (lf 1116987276057215004))) (node (node (node (lf 92919001325701) (lf 8634103141776224976940) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 7010555458514021908492) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568553951382) (lf 3506539)) (node (node (lf 11879587985) (lf 116560715628602) (lf 11879587985) (lf 11879587985)) (node (lf 4094074917) (lf 8781587015776552484896) (lf 4094074917) (lf 4094074917)) (lf 15369781444) (lf 819754091852234763)) (node (node (lf 50031738740763) (lf 1026940576035799130) (lf 50031738740763) (lf 50031738740763)) (node (lf 6778626117) (lf 8781587036667273412678) (lf 6778626117) (lf 6778626117)) (lf 62129856716849) (lf 136355146186759)) (node (node (lf 15235113123) (lf 891787497707962376) (lf 15235113123) (lf 15235113123)) (lf 100344827939109294114947140) (lf 3227927) (lf 954875281658183708))) (node (node (node (lf 1155085) (lf 14362771508) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 7305604288900155785236) (lf 4228243495) (lf 4228243495)) (lf 122060489244826) (lf 3416479)) (node (node (lf 86321931657363) (lf 15705210986) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220062870) (lf 1044957166320730148) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047258153) (lf 1736715)) (node (node (lf 1286173) (lf 1080983771698561114) (lf 1286173) (lf 1286173)) (lf 12027736546106338197510) (lf 974899) (lf 1736856)) (node (node (lf 819747502366670982) (lf 7305766411889671651336) (lf 819747502366670982) (lf 819747502366670982)) (lf 7449731147) (lf 3195179) (lf 1116987276862521384)))) (node (node (node (node (lf 1597575) (lf 119858310889516) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 6493920523659648335884) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 114912791199888) (lf 3293511)) (node (node (lf 1187975) (lf 8634103146174271488052) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 7010483408616565243930) (lf 132503030849709) (lf 132503030849709)) (lf 122609909481630) (lf 128653061865479)) (node (node (lf 7822230220957885309060) (lf 2031718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124077) (lf 8191210146121038413866) (lf 4094124077) (lf 4094124077)) (lf 130857656139946) (lf 112159515000908)) (node (node (lf 6375596055) (lf 1117024664687607914) (lf 6375596055) (lf 6375596055)) (lf 860241) (lf 16712130793) (lf 1053967667331678308))) (node (node (node (lf 13221666949) (lf 116559776104492) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 8781343810401557757964) (lf 102816082649251) (lf 102816082649251)) (lf 117112149942421) (lf 3375461)) (node (node (lf 5435957261) (lf 1080980471016194102) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8781650062872800903194) (lf 12550840499) (lf 12550840499)) (lf 15772442787) (lf 810742500255236140)) (node (node (lf 7896026205551489900678) (lf 8634058123372137234508) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5033730115) (lf 8191246185913173721150) (lf 5033730115) (lf 5033730115)) (lf 7584211047) (lf 1053962168901124186)) (node (node (lf 88521290514584) (lf 6493929528659879837704) (lf 88521290514584) (lf 88521290514584)) (lf 129206509461699) (lf 3482023) (lf 100066027552796))) (node (node (node (lf 756683911430455428) (lf 1080958476085936172) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768634470540) (lf 8191210129628363997196) (lf 96768634470540) (lf 96768634470540)) (lf 1794139) (lf 3408241)) (node (node (lf 10134659219) (lf 1117021362931449914) (lf 10134659219) (lf 10134659219)) (node (lf 12148162708) (lf 999890383049900068) (lf 12148162708) (lf 12148162708)) (lf 57731273252903) (lf 117659824906292)) (node (node (lf 120407194837147) (lf 1053967671358210148) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 8781650092559614853200) (lf 125908377182403) (lf 125908377182403)) (lf 16175194345) (lf 11275534376)) (node (node (lf 55528894341157) (lf 6494001586253917896712) (lf 55528894341157) (lf 55528894341157)) (lf 114912724082885) (lf 3375389) (lf 8855355975473992138780))) (node (node (node (lf 81000833945388945089052676) (lf 128654940913716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 7674566191972782178324) (lf 11879702695) (lf 11879702695)) (lf 761947) (lf 3539325)) (node (node (lf 117108525670547) (lf 15302574180) (lf 117108525670547) (lf 117108525670547)) (node (lf 20938407976) (lf 7010555472807673069606) (lf 20938407976) (lf 20938407976)) (lf 136904835899561) (lf 14630469643)) (node (node (lf 18143888187405) (lf 16644751462) (lf 18143888187405) (lf 18143888187405)) (lf 117661100425350) (lf 13651122103079349665842) (lf 15704719466)) (node (node (lf 26940786663461) (lf 7305793433487435923464) (lf 26940786663461) (lf 26940786663461)) (lf 14966989007) (lf 3522861) (lf 14228455464)))) (node (node (node (node (lf 1335443) (lf 131952938975276) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7453151215494289850380) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3293515)) (node (node (lf 1302667) (lf 8855491096656953032756) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 7305658335394219212826) (lf 132503030833297) (lf 132503030833297)) (lf 778273) (lf 981870490002604060)) (node (node (lf 1252030385236402182) (lf 117661972922444) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4094009373) (lf 7674737340853250474026) (lf 4094009373) (lf 4094009373)) (lf 7315742821) (lf 1080976070084001868)) (node (node (lf 14966595743) (lf 999903578733396030) (lf 14966595743) (lf 14966595743)) (lf 50033081294923) (lf 893021) (lf 131951596798054))) (node (node (node (lf 319495) (lf 981902378054402092) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 855760899175383052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 117112082825364) (lf 3539301)) (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7010528447911373914144) (lf 12282388643) (lf 12282388643)) (lf 107598678076773038304280644) (lf 11543863340)) (node (node (lf 88520954929289) (lf 1117018065604477004) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235326147) (lf 8781587032269226901566) (lf 15235326147) (lf 15235326147)) (lf 131957436268750) (lf 1053967664244621323)) (node (node (lf 1335331) (lf 7674539163777948139528) (lf 1335331) (lf 1335331)) (lf 8634004080183119200394) (lf 3195149) (lf 112160655638556))) (node (node (node (lf 106507) (lf 1117024660526858284) (lf 106507) (lf 106507)) (node (lf 11812577420) (lf 8191246158425383026700) (lf 11812577420) (lf 11812577420)) (lf 12765570287955624935450) (lf 3359091)) (node (node (lf 10403111059) (lf 125358016593996) (lf 10403111059) (lf 10403111059)) (node (lf 4228309031) (lf 936842186350477348) (lf 4228309031) (lf 4228309031)) (lf 1908841) (lf 12214951990)) (node (node (lf 102815008776339) (lf 131955623329894) (lf 102815008776339) (lf 102815008776339)) (lf 125908377182341) (lf 132507191877809) (lf 981879286968041516)) (node (node (lf 88859811084653856798556166) (lf 8191102041038283653128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114362968260804) (lf 3178785) (lf 1117012564825030684))) (node (node (node (lf 112710479126669) (lf 8043699249423435006004) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 8191147083631627206676) (lf 12819226795) (lf 12819226795)) (lf 761885) (lf 3441023)) (node (node (lf 117108525703317) (lf 2031830) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455804051482) (lf 8560145025396877279270) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 136355549880488) (lf 835595)) (node (node (lf 86322065875085) (lf 136354072412250) (lf 86322065875085) (lf 86322065875085)) (lf 581701) (lf 1859795) (lf 1080976070956417100)) (node (node (lf 7046766631) (lf 8781541966586139164680) (lf 7046766631) (lf 7046766631)) (lf 16040714443) (lf 3424565) (lf 16644374568))))))
set_option maxRecDepth 524288 in
private def p20058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32c0188c0a82d305940b480e708d93056201834a97cb12dc5f245c584f20a9a2e0c34506861612135c06304d6170217dc06304d60bec2e24c138cda0d8a608c3f506e9303e2118438981b06741984c0b8422015a604c40306e9301e15a82d4980b01140d380b0980706a40984c018016015a5ffc4af09912f860228be097fb0cc45fdc333057a0c425c6c1ab1719045e088811701b60b525fcc0cb00a92fde29d80b097eb035c09c45778b6e15da5f9c66d06cd2fc6006805497df10145c44b8d850e2e325f5c40117d52fb61fb849697d711141bc4b9f80460d925c4c2870a8d27f620184928cf7069c33bc0d7026119d606080568cdf031c1ee808e8cdb0cfc19e85848b7301342dc81188ccf0a1c1994665819205040178bca85df189433942e785ce15f4177465d89be2e7a329c0cf1711190e1cc89fc809b00ec02644c38b0e130a0a8c06102a1077601f81dc80f3017c03c422580c6089203ac05f00e90e9603283a486df01041b741df807e077a0f0c03f03c1046e01e811a823b00f408e411f807a047a1d1c06507450e9e03283a680ef017c03b43cf881a0f3a169c58905a508a60318228844f018c11344c58b0e131225fc587097d13062c384c080a70114029463b8cca190a31ac6650c75186e337866c8be719bc2f940938cce024a30ac6670c35183e30a860e8c03185430045f78c2a17da2eec6150bb918b631a862c8c4b18d431245db8c6a176a326c65d0c99191632e86448c471974311463d8cba18f2323c67b0c8d190633d86408c0b194c30245a58cee1692339c6750b4919b633685a48cd719ac2d246718ce61692330c6710b4915de3308576836302e401d81b08233035401e8118975701ac5d54b7b819a2dea5f4c0d117150ef603683bc8123019c048408f80ce023a0f5c04703d50efe03683be878701b41e141f3808e07ca0f7c04703dd07b602381ec83e3011c0f8424580d6091211ec06b047908fe035823e848301ac1204b6780d62d9a121c06b048504c60228130826f011409b4139808a04e202dc04300b50236033808c8117019c0454135808a04d2099c0450265059e034816682cb01a40b2416b80d205aa1bbc04906ed0de6024837886e70d041b94b5d808e2d725f3c02d018201520d8c1b1009917360cd8045027617325f2c4b5004917d632e85f48cc712bc28d4611808a066c09f8130838b0b7c0e2437b80920dea2f2c495092e0c962158472838b09bc01f8193064a07142f286630c21014e01780528c3b01a40d2861c80af010c02b4be381b200925f0c19b01612da609180e88b8b1714114466980d62da2318c2810a911876069861987ee02c2029c13d00a5184e334861c8be301ac13a80b0878301b41e045d5853e02c21e2c06d0789170e04e82a88127170c049432585f60c922e7c5cf0ba9178631885f08ba7184c30c45c185f6024c2e98150836317840d845bb8b7617025efc2790661088e031822285e3068c1784bdd8cfa18263378608979f02640528bce97b719f4314c66f0c5117262e4809297b30acc19182fe97af04fc02c4bd587f202c25e9c02f00b11ece06087b28bdf08942e2c0930b8a17ba2f6c6670bd92f4633185e48bc317842ddc6630b75181e33d860696d716b433cc5a516d619e25cecb610c6d197e2bb865f0c6d1f8633485ee8f67019c016808a8f571eac3d981d70fc1171e2e380928c2f125422545e98bd218c430b45fb805e2e722dfc5bf0cd217ea5e7c02f00a5173e33185ce8233064408c4055808601525e5c04300a5174e2e985c58cd217122efc1b101262f2c2ef416980d205a22e6c0d7026116e62e686670b71172e33485ca8cbf19ec32f4bcd81760a325c8c06d172116d62da85e88c9319f42fcc66f0c9105b6034816c838b07140ee416d81be05b2146c28d012617e45e5c6670b85016602180588cb7154c2dbc5b70cb52f260188b78865f01a40b6432d865e02ac19641cb8392072c2c24bc782560bb25e2c07f07cd2f0e15a82d6978306ac19880af092d2ede2d284a5176e19b25ddc42317752efe2c785ac977b03f45dc4bbb821610ea5dcc2b705ad2ede3378632976b06d407f81809767108c5d8c0ff0875189e33d8626975f0c3418782c3047d17fe33285fe975b007c01084b8975709f411f4ba986b20f7a5d3c3b307bd10762d485510cf219ec32a4415882a027420e4ba5801a00841b14b8186822e025d1c06d07f60d041e24ba181ae043a5cfc9fd140a0e2c4fd49fd872e0e144fe437580920dd25cec0430192050402a45d18ca617425cdc2b705a92e6605180a900492e5e2928b958b0e13145c9c5a50c761994338444d889a01241fd837486e701241fd837297230ff41e24b8f8b22123a5c6c405016106f62bc857f089d06de0de8099036d2e2e1fb841a97130aa45c3c0ab03712e1606782a6970709ec2a34b8180da0fec1de445388a615ec2264b7f87ee106c04c849496e701b419d8b7296fb0fd4249c04906720dd2247c493015a123a5bdc3f508352de602180cd00ad2dde1fb849496eb010c066805496e70f5c1f983bc96e311e41d0852116df116c5b6c5a50c4e2dae33d866a96d30a041204b67838e08f231cc66f0c71094612885a50bea19743394b6588f20e842304b6388ee11725b0c67b0cf12d7e213842900492d760e3827d03e50f3e293847d079d) (ReplayFast.packedGroup 6 0x7c2689c2e31a1934462c182ec97eb0adc1864137826e2fd40a44d0f87fe0a0428885429a1b07040fc81dc9a170c543b14d0991760c643e04839907214a44b14a05863a0c7c404465d89d613944c5404d809a1972321c0cb05510e6e0268643140901361c6839a805300a4026419781ce065a60ec1c104de07725d5c0c118390f26212846e874706946424337866e0f241d14075838e2eaa026c0b300ea0132683c0e708d60cba682c0c900b533e61fe8469092933d625a83b10a290ad6008833b19ea0ad467c4541834e0cca29fc53f015e1502681c23504b1322e25485bb0a6e322a680c5790afe08340e5827703d9095612a8cff806a022a655c03100a92d3629584be83bf13640ef4b4b886a1612583c4c90afe10fa26dc53709b52a662c1857d08a92a4e2ca8caa800f001c1b7439b87320e6c5a64a3b8956147c2604a2f8afe15e422849b9895212fa4d9c46d02cd05de0bb8a9902ea28ea0bbc17702e228ba4d8c3b30a2926a604483e6934f269c4d989a502e626c24d3c9a7135205d44dd49a782ee05c44d344c583ae14b426246e188ee2daa023c0470092011468184531a021b841c28a92812f164404b40a5815202940248045092e2c1c24a4097809201142118450808f029c0528049008e01140218d0308a6025c4dc89df05c633fc37040979a0616c402480a9012e106c1c68b4a9a0702a40528049008a125c24a8591160f10ac2284a938092011c0228a9305c62c1a680c0a7014a011c0228cff85ce164c17682bd066133f663982d499f715fc2c181d083bf09c40ef4cf98872044a02cc03100b110f65af843c99ef2e641ba4549813a026c2a445df87b6172619d83bc88cf06342ef419788ce0cba01ec03d032e172267ac42d19e70d242c24cf1812e025419d8037004933be09d813299db00dc1b24ceb8756306a674c35f099d339e326862a99cb011c0f6801b0161338e2118ce18b2a161266fc4ab097d3376215846d18f6115266dc19d03210aae28e8485055615c42b685050c9216a2155c4850a3a0aac22d4cd5863e335266cc183030200cc0474cd787660f9266ac52f00e60f56338862307a9334e2ca844a99a30aec07c82d888b711dc242845a879f11f417783ce999f022412d4ccd806a0242665c2890aa5332631a8658998f019c035825c95a70b845694a8b95220b7c5454cc580da019c1f14cc380da01ac2bc851a997301b403484709683103c6604ae196c216aa54bc323192129ce08282da949f0d9421f4a3f8b020b5237cc0eb03091a8e1268249149d1a8651f824b15c11a7e0368069084a11ca09cca7319721b9c00c809f02720284195870f0146028404f809500da01ac2d88cbb092a06e42a38519152e1be434f86a30d42121429a8b408df3053437c4a9780d22ab424f8a96998319c42db85508c171934305465b8cb619c265fc6710c7a12fa658cc390a0d19e633c85aa994f0c5c6534a6d94da1d3429486c894db147429186ca947328e45364a738dbe0c8c3734a39996229cc0ba8a3894db29b454b4cbd88360f8a65dc06d00d20c9265cc06700d232dc2e68184996f019c0348182996b019c0348184946705dc0b88a32996716dc3384a6d94da05dc5164cb182e205cc50c4caf84fa071c0f64cad806a023a655c12b084610e422784510802124a654c5230a72186c33e8c9a994f148c110866b0c0e0bf2652c1cd039e1612651c2c3194316140e78310993f321c1e24c9d82020b6a565c49d09462b2a64dc58d0b5529f6067819d0161173e0cf80b08b7f100c1bc45bb8a4a3232221c42d08860d142c2414f808a053a148c42b188d09b625584c2829f0124229409384ca099c53e4077813606ea004c02b052100161f7850304da02dc1e580770b7a17b430a83a5074e00140048093029e08a203ac5bb00e90646035827f01610546072832e823706440a885cf0235070e13181c304920892148c3cb049e01e42df8290993302bc04e81ed001e015a64bc1a101be04e264ac40106f131ee1fd8c7a9927141c341c321043e0c2a155c62d0d0618ac32685350a0a15ac2d442a38556026c1514c91844214d458d4c8f8112061a646c4a90981322e26e86410c6d15de2bb8552991303f416b4c87885611ba642c0d902c9320e29a85aa990319346294c7f84fe0cca63ec425087131ee1a0837498f318d432543698112097a1b0c36100220da263bc3d9082931d633885b70aa931ce2c084ce98e3109421d4c6f856e0c42629c51d18a531b6212843e98d705740c245098cd6191c2844c698b2a1152633c59505d53196211843c98c719c4326850a98c3108c21d4c5f86b2110262ec15d18b70ecc2394c5986b2133a62bc59502560baa62ac2350621314e29a850898a312bc28a4c4f876611b2626c6470c41312e1a6843898931654095844e988f05742374c4589660092621c48508bd310613f8330987f103429383d0987b042421f4c3b896612c40124c398c8e19aa61bc42508d9175614b85d4986b042c16c4c33846a145a618c4af099530be33582b10c0e0c02616c235061530ae11a82b7061530a61588300984b019402f8c24984f042c16d4c25881a0f42611c4ab0a150c0e15983230605024e03283ef0125308601a808c8c33067c0688618983f299426c8a5a983b00b40464c1b89163066215846c982f068406f81649817)) (q (ReplayFast.packedGroup 6 0xd1c22547b19a421ec26a7c31d1a9d36ce25984ce9b6319f46d64daf8296087c1884dad8a7216342d44d65863635926d5c08904b9363e011823e9acf052c1874d6583ae2eb25fdc16717f60c3a622c4d109960d746224d6198860eac0ae8d2508de15fc2c1830d099e09fc1ed835d047e060c6a2801519b5354e2918d518ce2193469489169a9f0c6c3d24d4580fe060c6c781849a870c841854d4185420a640584d3980ea345a41bc823106e14846964cf3868e33ca698cd2910b134b6338864d1a5134ae28f8d309a5312b429c85049a430c7c40341cd9a5234ac690807500da34b40ae8291030602bc05683b5173211bc0c28baf039a15ec6778d509a6f0c6c409493b927614b4295882a9277213c297893a9a63148c29088289a53007c0108d2887a701cc339862507a534be1b184ce8f8311fc3e047cf88fe11f43e74cd58a42147c49f4c8b853a0962640c21d1756097a621c43302c611ba61ec34107f60efa617c25d07b609642b184d097f7059c5fd4be38346059a5d6c4ab0a3e13065c984c096d3175412c489b945a28dc2d38a348e930f5c1f98439084e10941e2459d87e6106a072c0e50e92005c118859d113301b45af843908760cec433c0f70049192e0ac81848b3b08c403680e5002e1d245af86d9046201b407280170e922d7c325859d043e0e746b385891aca350a2cecd930b3a08c403680e5002e1d245af843906760f1401280ad0b660b141168bad1ac11d26008835b010e1d0e1e283f307cd192e11880e5043e16c4394864b1b251cf60798b688c97005c5d1806d073a10e421d834d07ae0cec1e28025013a03cc02a873d0a3e308c325863519be137c026473d9a6221ca394c01106b6021c1e2841107cd1b4e05683328b3b08c4072801700da16745af80e5002e08c42ce806d087210ec19d8be28d37320443b459d801a0044284c167015a0f12072c06d084a0ebc1d5846f0d36029c072808902b6055c2268d53045632946a7825f01620dd406580d30b66165c026444d86b630f2072c0e5084a11bc34d844d08720d643a4842508de052c10f839d0b12350c61740e5889a1094237869b0296087c1ce80e519161b64621850919a90396212821f073a10e41ed80e50b3a34ba284c58711350396212846f1a720eac69b814b075e087c1ce841b07ce0d640728591111e142444c88970ad219446a2886681cb0d34212846f043e01b41ce8ca51aa603942c284a70da6161c439444d884a11bc34d8c17075e16c4226469b87560ebc10f806d073a057469a84250e16025c2d8869b0db30d6421c469b8d361cf439487430b0e162436c4d3582c608c469a802501020d6c6a083e69b530c5445d48c5862a23126d3c01f004209146d2c0af0789360605580ad1b01368e13f8da183460cc244ccc431131367e0108011022536762d8887a9b37007c19740a9881e13c42a84017802e02a26ccc42d0049365e2d888f29847147c6114d958b6224226c9c5b11235226628584ab18a622626c8c1b30161363e0da8112815302a41e24d3d8e9234f26c6c5910895362e0fc84dc9b1318b46124d8787fe0a046c04d858692360e19d84ce9b03091401183c49aff356443d4d639ac621e26bec1a101be059a6bdc0d1083535e61ff85449aef12a42708525197d35d627b84d09ae717e46b8c6570aa135be20785509adb163429b85a89abf357c4b14d6b81a60aa26b4c32905d5359e43c82ab10e1359618e87c505561f2a6b1c31d0f9535862c2830d0b260cca6afc53712b935763fe82f3115d257e29a853912bd252e242894a9ab70094162839b885e1612026c04d073531a6217812d18d134c62c489111a62356618e87cc9aaf15941f34d558ac2132209bc137028d029e00a80a70489353e00a85d504bd143625685390a1914266218d311a9e14226a9c245014e00926a8c2ed0665353e29a88989a9b0d742674c2f8b1230bc48c4d2f8b4234ba6a5c537193535260cc80b09a8f0d741f34d458c1e0c026a1cd311872243a640c31d0f911d0e698867119021d0a6a0c0d304bd30e628e8c389a7f091413a825e9a7b219418c87b0913f0a042b348978b0e34c2369cc430cc219c431a864d0a16225c44f84eb097d1a6e369831d0d35113622688fe9a77071c13e8244985f243461788c29a73003c00682450156059269bc09b0132091400f8164985f14946174cd58ce219ac326860719aa21da69ac22d02c202c2698c51f1a6134ce18a8c2e9a6312ac6314749862a0c743dd473d8e7a147428f87428e7b1cf429287489a5f21dc3d8886510f20c6461c4cd58a1615cc255830110cd322e3da831910d130e661c8c529887310c44b851d1131310e292851f113d29f60cc81b884d7120466a4193832609aa17dc19305f51a8e2708c8a89b7163426d46a18d461a82155c5350555046e13c8a7c81ab035408d4c2588ee310a1f5c52718490cde1f5833699f3069467c4255818a0952677c19b19dd09b628f826c8b7713842dd4c29862a30a20cbc1a5032d19d6016867496cf09f45b34d219a4234ac0474d2d87820efc0118347188e090a695c00f002234a611f80af077d349e0ae84709a4b0574691c46f0b060c42614c06100c630a2690c09b013a08fc01183be9a3f101414080b09a3b0c6c35e4d1b83ae094a68cc15d0791118631384609a2f0af41744d1584ee) (q (ReplayFast.packedGroup 6 0x250e00b894316da0c6c4c5897d12ea30e615583a110212db64a1848508ee1624338866b0c9a2d84313897d16da142c6d683a112822e5e29a85a90b5e15ac5b8c56d0642141c5b1821f1acd2db623b85890cd62d842428b6d1ada110407f879c96db303c4bc497d887215fc62c4943890a11dc2c485b1107e34c43358b611b26142c6d683a1128525d6242882d074210542058b5291c3238429085231021238640e852f11c125ce18d881690cf15fc25984b110ce10fa4a2c35f06ae108c5fd8c6101ee25142c88025058616124a2c4b319ed215e2c98598907f2ea42b084d0802f01b400b83fd19f21254300c0ab03562eba00bc2c900e203941ce8d191746005c5b88bfb0c0220fc24282ab105a36e442b40179a322e8c0388589073a0c6c291801717f61804285892d08fa19c43268d2912d518061ac857396e610e2285c4770a15005e07280711a32148c18d8589073a251433885a50c9a16dc300850b130a14d461c80170a0a0f0c2538573068e0cec21f80eb05a6092426684df0aa5142e33586270ce219342428c2508b6052c2b8856d0a162dac4a8c21f1ba12516284801786b2005a37cc5890cc219c42ff85f505a6094c03786f890b7137c2cc482b89d62e523eac4f70b3101c603888ee8f9334946b081cc8f5b265c294885c8e9f25440c9895c8c4b11dc4a843cf83ae2e52038c07101ca0f3c4278d190f5a25f40388d190f910f3e07280711a321eb42128589073a18941a68359187a0f443a783cf128e3634497474f928a216c3f4840b04d5189663e807087a30f444a2852f10b5130e23f847d0fa901c63a7834d01ca01c44278ba3073a18944158d8d131625b423b858916da19842b8863512e621040eb84c29057265c42e898f13060c6c0eb84eb08ee2e5a3a7c0e500e210e4312c0e5109e0e74482841f0b1211dc4c58b6c80e301c41ac842186760f0a038cba3073a005c1e083c3015e0fa41f98023068e24dc03889831b1a25b2038c23f0b12312c1e8898b00e10f462938529105501c63358b6100e236344ba8193890a35b2038c6730c4a19ac313885d0e9e251c206848508b630941e88b250ada1084038807303262daa625c9971b1a25e25fdc4231b19005e5b9801718b12dce2bf84ce909f2dcc2948525109d2dce4c6852d10b5005e1ac843f002e160425983491bae0f1406c80ad07e637640b34b7181ca16ca5b4c033011524de23e8477126d03960728d9293170c6c40e497f81fe11024bec47f0b1219842ff8635084a24344bf881d03ae25f24bfc0eb18e125f616985731896130a3d6c31d06361eb24b4c299042503962d880e491330c6c40d47298636075c6e1464f890a25a2231c057028d03965b480e5073a118c44a88830a4212146da889c88c72da407283c30022008c00b8d971132118a284c47708fa24e2231cb6901ca0f042c483c3004202b4057839d0fbe2fec10f8d5908c6225c66a8909127e318c2428b7088c72da40728d85078511862ff857305a50ea618d87ae81cb21ec07283a90112365c5b48729002e372444c43a981ca365c2c48b6900da0e7469883a9083e160c21383c5015e02b4284846106662ebc185814b043e308c327862d1212121423144618a3e160c2bd841f073a25f4190898b08c236bc44b497d9a720c2a284cd970846160c20f8d9716d214241ce897d06b2369418583110642052c230852310891186335846112fd14261ce859f0a120d646d28d4313150ea66988589073a0ea4488851f09562dcc330866b0c4e24246ea8d53185f075c4104b7388ee24221d4cb7307520b0c6174d31863620824c5c47712ff19244bf497d92fa214c6aa898a985f0d646d2843f07ce05fc188450988ee25f2072cd9716d20e743ef8c2f0a3e14240728d590fbe162433586271212121422d8c250ada052c6e88b6a8a131f7c1ce8d4f112e087c284839d0fbe353c2c4851f0ce2193433086351a6210e26eec333175d34c61a6826d03ae34c26e3c033018a022a617cb690fbe365c6e380e5185e24423efc47708fe1f7a6e3cd9716d2371c4884b6d96da116a6edc08506b60f9a6ecc06d089a009419d83e702fe10fa6ebc311061a09fc11f43a9802e0d645b98d851b4a375c1f383c5057a02141d44dd786b22dcc6c28da507ce0f14188808502b22e6246ec47708fa23726eac57508b52f8e5d988fe8a13160c214850917c60c426e9c5751aa51f1623b87c49b4b36146d28dbc98c72fec10f8c629ba30c8418745098b06109c214850906252dc62b88b709b9f16041854dc786b22dcc6c283e7078a02bc04e80ad1b7a022c0068bfa9b8719846a9c5ff0c6a0b4c6e184c29aa310946e34b699b2e34645b487d910f61f342c4839d063a23942908d5096d321ec6cb842508de0eac1d7806d1aa61c2c5b44d539b9e0e7468c8d4f0b12354c4104dcf9a3234d26e6c4f509a1372e25984ca96d305845b44dc9846209726e3c43918e2371619d8cec9b870d34075843e9a6b11fc3e64b699a6a2da26e0c2bd064e0c2a3ecc47f08fa1f623e9c47d08fe1f4a3dfc47d08fe1efa324c5391a52192464d4dbf857a164c2c24dbd9b6608fa6aac5231aa936ee23b88329aab12146da47db88ee11fc3ed4b7387e62dcc1e283491aa936e62908db4875301b405780ad0752009419982c5061536de14e825e9b6b34a43248dac9a43) (ReplayFast.packedGroup 6 0x165c10b871c839b005418687111bae008c00f84350af610dc18880750bee0ca40e645f79bae008c00a8465013202b420d83c507bd0a462558506839b04cc17640778636206200ac15d002a01dc2c88cbb052210ac246848b08e601c461e83bf056e0af41628011067637744ba8c0f0136044c04781830276114203bc15d125e15ec2c184331bae0c44007807512ea0734300849708ca027404782ed19de060a00ac15d002a164465d8291085612342418473008e0ebc03882bd0e6e02146ee892100ee060a038cca11bad00560ae80171122160c21284311bae003c1b380150c021a2424b401582ba22442c18dd7001e1094219892d177a351418683210622087c00a801708e20e746cb83ab19b6060c0378071107219240ae84711b2e20e41ce8c230ca217dc4448d371a3620c2324c64912a901c6038888e925b057444885831bae003c2198425173624b20e6c15d039a11c2497c15d188e11cc30085728c7f147c42744c59726337a129c31b03ae131412985f70c7d248607d8085030922264448649110d22460ae8473188e0eac3008496907f11dc4a948178b12205c6b28900906f23ac43688130b0e3592419cd2b1275200e6eb8311003e008c21a8ca48f93161c5d6474f889e114420084948e87027424b4723815a105a35dc28b0fed0b26145855283a710b42c240179736074c00b886c83a70b240e945f392ea0f4601a818483a7074c1e8815d126d0f460e9889107a20c6c4c588170be620441d082ab0c6716c440f45f38d761afc4a1874287a320fc1e88017107217cc2c484770c3619f42428dad11d917ce00b88e887a322442d88589002e20e4312861b0cfa1d3a0e9c891002e137c27981d30b420c6c4c5881f103614d4207858d083a120c24287c9102d074e00b81d31302224427981d316da13dc26f8017124217cc2c483d10c36195c6ae85351add17ce00b81d312422db444884f30b120af41e88983106e208c1d0883283a72db444884f3002e12942cb872302ba18cc4988601014a17cc26783550e6e24bc232842b03a6147429188428be702144a28be9030511961888c7f0619074e0ae8601090624c427984f7002e0af46df8311061a10ac232821f0642125c1fb83e300de20c44af85af0cfa17cc2fc82530a0e074c256880288c7067423147239286224427984a516da005c41c8b8f0b02133c1aa8737008e12143914b8f8b122dcc40989838cd6191c4c188ec96e711dc4744b6d802e23ba5b2c27506151d0e3a184ca96ab195c32a85f916c216a42d7856b192521f623e887c958314d42c785a894db186c33e85a8930305743e489810b0611cc6c2898587fa0efa4c0c98106211f260ae87c908e121ae360886a930732a429c84ad192526066eb800f004608dc1b18dbc92eb06040c280c3011d25ce007802306c525be0188216924311f423b89208e8712cc258874292db0d54267496b9a6221ea41cc8390a3a148c41d4945810a351a4a1c011010a0d74361493985860c2a3a7c74f12c524de26589318b0212cc6eb492f8b0a029439b492d82261c42470c8b105e61ffa448c5b3107f005c6cb4601813e1802344c3f707560f7a319cd611a4d15ce1fe8496894b019c0368095014632f21eac7370615025e20d83de802f23842b9892d06ae0d7c00b83d508462ecc04b85910e321a243a143d58ae60d6449685b107aa005c448888d081e1d9441280ff125e10ec0a5841f107e18cc25281af030e32b40608148925b238449643d5884a34640ae847307fa0f52497c0ff176a32b40c2492d802e21ea470c2b718692236242888c8a170e8428547118e220c3443fc19d0301219e242853907422d52425cb73087d20fe314887710d62d94438482588fa11dc43f47ad861a0c3c03587368f2b01a4035830e8f03025404f81bb196d1d0e39b802502b2375a39cc739167a128c5614739893e1274560473785860b1401247358966074238ec76705e61d5a388c181030a030c0dd46c38e860f9234bc275047d005e00b842502ba11cc68c83fd08720f561ac839f86760efa00bc017073e1a5c2478bb30d861c743d183d507a21e0438885890742142c155831b10bd0f564be83d48e3b0d7c1ab848f0846120c5c78047087603dc38c802517321c6e04f84948e330b0c25985848d870e7c607848e8d830e84155469786b22ea441f8b7e873f1eb41ac88e1073d0f461e885210a461474416439f8f5a0d6400b8589073e0f5434b89730d82102c23e86710b6e1b0c29a855109ca1c444b5809717661a544a247118f2a2ecc4b846c38e761ce44c2894512dd1b061ac89390e221c4c4a2892c8d2f0d642c48697063625d415583a1105e1b0c360894510491a5e24284770ce219ac285864d16c2189c1d08b9706b21c7c38e8949128a24c21eac5890b6234c4484850b074223921cfc7ad06b2005c49b8d93073e260c39a8737128a25b21cfc359082a0d342c4816f090a262c3358b610c4e1c6420583d5176e2d4c02f806f016a06bc1cf8183030e052c07f845d0ada2dac2d482730d2e119a38cc3590e361c644a38945125d212625685391926326a3d6c01712862db43d6886710922604291884a90931474294884890cf11040848a6d090a011c43384ce8f5b1eb4291851d10bd2db62d8883f12fb25f42908523105d25f642e852f128d250e4a18c0f11e9)))) (q (q (ReplayFast.packedGroup 6 0x319e0958c490b06319a6a1c35d1b990306060808e9a7312c41ab84c89a6713d46184d3189a2132c25883629a5f0d7c6e64d2b83ca0742691c127066134660d5833099f31094214832e99e331040ce81a3030533be2b283e299cf06641974ce1806e044a4b8c48512e125864b0853912c9308e2598c2283a716540e94cbd84ba097c14b824497c723cc5f1877a81eb061c0c180f51979335607f8c70925b0d7c4964cbd80d2009265dc06900d60c42587c47d12552b6e6cd823c8a9315242b346a18d422c3c524824f15b530be0368c2e996f00dc16d4ca983560c32650c9371895324e23e88d898ff03f40dd4c638962210e1aa84c882b7056c4214c4b8856338261ec27504f6145a391c0990e4504ce0d08132986b068406f8130985f0cec0124c23801e008c6974c03893a2b3a5fec27f04892fa6085843f0b060b5a45cc2ed05d2069c099488b8b5a2efc45c414f8b12222a052c0a5029d2f1e25784ce976f04ac3248c67176b0a0c0f645738ae611ca5d6c40106e92ea6229894c972f12c42674b8f862e2f625b8c3af07bd2db66088c090acd2dae219815b16d626142394b6b88da11bc1df815b17312d562468af182ae11ba570c155065206cc09381ac952b24ec2c24a3f867233da498c33912751fce49887f293170bb407185849307026c04c8330873716541cd4981947e132a4a9c51b0a7a08f249dc2b905760092496c357125924de15f89368cdf00d4337493785820092498c3230fe924be0be817f029124b608588d69163231c19188b091af334416c82b90049235646b853911a922b65af88ad004924860958c4908a610b41ba490d81120f8a482c0fd05b523a62c182e891bb162469948b98b1a22e2456c0f70875224645d8323114921c62c98870911f036c06e85849113027405681ba90e30b04174486b833e125a42ec1b51b21213e0cf81a50305210e219846e90730c8c4324837895e08d428b883702ba348c187828703562ff241bc839106d20fe470887a907308d46d54837895e08d428b851b07fe360c1de4831988e349c21883be879f0c6c1e7482b88a2300c225481983ca33ea40bc1e50429204621b86c29007026c04c83328fdf075c0ea87ee8f1b30bc43d47778136363a3b2c33906ed1d7625585048e53138c4ca463384f20cca03bc6391ae101be2718914802f186c6d8401580de005400b891080df01bc2c1801500ee18cc21d80ff0f4518062c3872888bf1414673845e80ef18cc03b8015104200543008d310c6612ac28f806f055a160c2c381d71aa6198423b890900de160c497460180de0adc300471186a610fa33fc0eb0d1101be319806f00ef2ecc00a877a80df01bc23b8633002a18fc5cd858710f634c4330866b0c4e121403b821f0cfe052c4228b6303ae107c2b88dd28cff161c30d867d061a0c842d688450ade19fa344c34d0881180600a887a80df18cc00a860100de108c2ca868900e101be319801500de2422300c0150d1218cc00a84650c023464484468982ba2422324c595178d18fe296851f10b918ce00a88f28a1733c41f340d595c21952042c085030d01be212892e808f0b146eb4015802e01bc00a85b1121d00560378047002a005c48688df0d822402037c017008e01bc5cd863f01aa161c41986330c92142c344463380de2e6c388831b0c65035641980d48e2316c443c40d591b618cc2c380d50a1623ea37cc5b1108519262d888e28c7f0054037856d8b62241a037c017008e00545cd806e80ef121423b830b06220c840a58b6b0ada2d8a037c83311ba18fc324806f00ee1a263bb8bb311dd1926482887109d6205a31fc8f500de23ec03bc63f063621aa037c8110d822072023c0170b62011c4878047002e16c4129801500de2404439848508ee162403b861b0cfa35b4485406f808e005c5de8772808f005c2d8825300de011c3248bb30ca316c447846498b62011c3bc463f88ee161c30d866b0cfa189c3238485095614d42d78b710b51011e00b85b104a601bc00a863f176623a424280471026121423b8bb3177a1bc4324463f8eba005c00a85b104a601bc32887810c7e11dc24280470c9316c4129864910ee23bc18d81d7181e0d3441546498a6a1a246078c6102120d4c39b86488d1313ac41b463f920a14d44748c0f069a13ac31f8cc919bd194600b85b104a601bc5dd801511d2121415b88ef0a6a19265aa863f89d635ba129c84f0a3a148c28f885080df01bc00b88f681ab0c6c437406f902a01bc0a5801501aa073623b88f481ab16c447e84350b0e035430d866b0cfa189c47a8b6311f615b429a85a881ab0c6c43782b705ae042c473406f802e23dc2d880170c7e035400a81cd0c920af42c983111006087c07f897f030a0d342cc806f09be094c40a4649802a123c06a81cd0b621924190830d061e160c15682c3043e08fc1408bb10ca119fe0eb86f88ca310d440a831b03ae1be457886250a6a20fa324c01501aa07342d88587086a23f4324898b120a22b423b858f16d5192621a84ab0a6a16bc33e867f0bf20a4410f83110b060ab440a85870636075c30d8d5316e507365de886e81ab00540e682bd058a04d424785b102de0be421a88fd0eee14d429f8ab701aa2a522fbc4850f1910d624288f4839b375c18881cf0b6207346df846500e208dc04c82a700ea003c5cd80550eca) (ReplayFast.packedGroup 6 0x7040ec80c9195604fc1f88a0b03ba16d401e4453850e3024201801d01610fc616e80c914260b8c5058611027e2fc219ac3991349099e2a5854f0836288208cc1191415099650b8c0b071e286a08fc271023e344c508411f8bce1744171811e84c732641ba426184c2098c1328a151426071c10781ec83ef0e1451041e187162892049c289000e289c064804306d60a141078caf03da07c450a800f00360afc508825717962f5c12482010fda114c5c68c56800f14c40498a0b0bd2285c0038a13041e047606486a10669001e13383f103ee136417181e10bce17ac2e885d3000e04722f4cc0b066b0dfc50d4093944e032409f8cab14360e145108b751422016c0068211041e184450b8a1301260b7419a85e91a1907de0fb8a10873f0f5c1cf43938726286a1b7c38f14410cd626c833507e20dba368c07d030d1b2e21d8bb119091b26251849d15751b1e359831710c91afe4548323117d1ae6405832310191ade10e81f08d670c6c18a880c8d5f342c3b44115806e0452356c12101d11a8601880568a9b05845fa420b8a9a2b6410589c88a9b080c10289e089af0c440d1830a89ab125400480b089a7042c65a40f581ea1b4418b86b688eb03f465a44198d66198c357438786b23572089c47d08ee1c4a07ac31506361ae2009c69f0026019c00e80190016006c08880f5022500260518d528003000400e80190016006c67b40018012000205bc0a1013e01ac0348df106660c3a000c0b7000109ce154825a816f082c35640018d82002437384751802028c05086630a86129400d80a103da028c04a84190e02000438289e280131b9c35f84750cc6028c04f806d00d21c3c2d885e508e237c425287170cc61c54034806d08e2129426a80a3012a1064050809f0662150c0fa806700d6135c350838709a609cc58f8b1114962c742a680b700122b721c3c06b16420e1c59344d78cc6139437544d58d921b2c61c86c6800301ac26b806d14ea019c03484d509a6000454f44d789ae13542698af289af2c8426b8af48dcf1b9c387470589ae27fa373c0a1012a019c03585b118dd1b7e050809505511afe04a80a1198e1afc15386c18b621c3a0bbc17714dd1afe36084750d7e1c3a350c06700d61a8235fc7950dce1b7c38a86bf0cc61c1405180a100d616c43848547152d1c56033806b04ad0cae050809f065511d623a870e8d83028404f833288eb16c4036806910b615ec23a84730e3511d642d806d0af601a423a8cc3094a14fc38b86c10e2a138438f46c180da1b043a688670e751b0627087410d821cc238bc7470e8a1ccc3608716980302546004df1857a32ea6f7c06d00d6146a38dc0a30e3531be12e82a68d5301ac0348c6e8d4f1acc35382210d511bae365874d04421baa608cc7b18220f8a6f6c02300420b1a053c25d04be029c2f84deb804210c40b2c47302ca11b2250c59f0932128420e47c588fe1f126f4c7ad04620f526f3c35308711eb601281630f59198e035806d0cc5379611a8d031bc709746f0c0c50119377e18f847f0c35377614385168cbf197c25f4dd98102097a1eec3dd184137560f98212997f12a465f4dd381ca11b2262c51f09893746062818688bf14841d0847908bd372614d825e9b8701f412f4dbd884a10ec6dcc4731b6b0e8c2364ca984620c42575c9d1071a2baa5cfc00f173d2c2615c82d487370e6c0124af98766349a521c1a5195100065828b0915f20004521473d884a0af40b1873c9b63108c060c59502561142016c02d018131262118c489b5f31846b3c03708712d3619182b305f92d2609581449617138429b858d0839063e03582811acd06360c4818f031a2ab2474c57b11d12bee460832311552b8e1fa837884132b8c104820503fe2b42571cae303f2080457d4ae395c607ec56c4b03869e2d3253aca751606134c5854a7589ae13545a44a6f943a29d40b98a6e9b4b286c1bf8a1c9b37007c0874d93803a0d926c8c88f021d363e652823c82d3068c18381689ae70cfc1b2439f87e60e7a680c39d08d905960d28164979f018c0308a2a96ef008c01082c70cd92a0e16f8a82835306a45bb427d8c2200345eb41eb838e09f40f54ba181ae2f3c098413381be04ca5c1c02f1741200613d85c31705191668084ce8c3f2f9c109413581ae04d230ac28503e117b649d802501e20b5a1a4c57f08de11cc1a489848bc3160c2be844e8b7b14d403b8a3a8b771a8c16f828c87df2d7c21c43ed8642076417443cb8c8a1a021d2c3bb08d90a366a58b9d0b75089e5ae8214844b02fc1f6828c80f335cc2824045808a1eb406f8024800b149c4004003847208b400a40018a06099c1f783cb000a092c0018001074a08942f0861e800b0f2c125850304ce02fc1f7800500f216f42f68615044e05341d34d8d839607ba353c06b00ce095c3534d87895e145a385c70b0b221bca665c5b71995360e2c0857905d91a8e2c686a29a9f02241f2475d8a3e1d72148c51f05211ec66a787b09ae314446c34cdf8a3e337a1f5c47d07d50ad61a382b4983b0b7c60e4d6f8b0e186a1b1c03706c5359e0688bd4928f359c4cb8527128d359e28e8521129135962428bbe9ac302ac05685449abb019c03683e49ab301a40368472825b04b46aac451175a113a1cdc9370735354e034806d013e179465c4d4782460bb26a2c4f50995)) (q (ReplayFast.packedGroup 6 0x160c2198a3184760c421e8c03707a128be11a8c55061e160415e81ab0cce30ca513c6311685289628a851b0502363a3d2c27f0f49288e208841309a928861ac8b06943f16443ea4a1d96862cec2818b1894371c646ad475d99be31e43ae4175943605d40b98a769437001c0b88a3c943301a46a44a1780be01945184a15813e1aa419841d38b2a1144517858303a50e6e2c3895a83a7074c1cd4433886610c401243a39ad602bc1d14a13822a133a508c1f707fe30ca507c319062a1ed2506cb5d0425282e25b82330a2d1f5e11a825a8d8b11f423f87d684af019c12b86c493f301ac68f49f7896a12dc3a349e381ca30da45fc2e315a506f645f81bc93ab0b8c54749b3865a1cdc23243a381a6106a0cbc197074610ea4c7c3e319fe0f7a49fc98f127e14bc429498f8a5a14ac417463f8c7e214c291898e934b138c2548b028c5308cc25b8d2a8aeb0bcc45244c58b0e131217fc6090c520bfc2ba8b62932f108c6308db10e8e0ce421c4995926e009425b8ce29317002c6c949818a6a14746604973845e146245fcbad145d1eee45f87ba92632e9408a48bf86461eda433cb61193521962c4886c90b712bc405c4f709951e5e3cb87990a3e1e823cbc5250a3a1e5a3f6c20d1a76095a3f5c5130b091e962be858302391d361918bbe8e8f03cc08180248e8b1e545d7474185e61d8a39dc3af1bd51cce2928b0a8e0b007c382470186361c0208fc0d3023d1b1e12386c68e6304f45c14729827a2e8238fc05f179d1c6e2118dae82db06840b6471389ee26021eec0c707b918062968600856b165415a470b8582262a384c3411a411c160068b6a8e0314b468d46f988fa30fa061c0c318411bce2118bb313651bae0d18190872b11a45c8438f8af634421bfc38f071a0e141bf89f8871f1bac1ca838f13f51bae5a2839913ed07c614181f08dcf041463046d98a6e035232ec58709c612a42958b931605063e0c78b5d061518c631889950a72265a318c5350a6e264a08fc3f9023d184661886311915182e1d98db90866044401b803319ad01de292853500ee337a302c51b0a2a17f6140854681ab03542a842658a6e09922f7c0630bdd17ae06781ba8b8337b42e045e988a2035c41545e78b2216622efc23b03a10ac6158831505a5024e17582ed0506024a2e9c3210906319a2e8c42b189d173e37c88448b8f077c2bf8c5a87a72f9428d439387a60e4a0d8c34f1251062e0c581b08b6b1e9418b87ba8093012449845a9801e007c088455f803e008c4b98c4506cd15665608b9d19bd141e0c180330301037606e8d988a03141c30582fc890f36d419244539876133a0b3c0d902cd0236019808c888b17041bb43f5809e084a1f8c51b04ba0ffc2ef43d383fe082a1cbc65d071626421c9c20b03fa07e44ea438b897619743944381804608f4121828119e90dee25b81de86df08d412e4337820e2ee219ac127057a35a2195c53d17ed0bde49d82d885270d6c21f428f80420044087428780da0ff42e742678af6160c17542658a4a13842548551199212fa131c0d31715098621186d884930c7c29783d2844708841598323062e0bf2107c1ab092d07de11a851a83c3009425b823b03bf0ecc28d41d987be0f94063808a838725c42d441c18b0215e417440a58de61c2c052419d8ece0c8c3b440bf8a7e151c1ff851a80870f6c6564007817e001c02189a4817f288400383348127072c0f64007800e288404980be800f001c2518a0e83370d1428a4043871a0e5402140bb81a602ea0cac5b10f15063e14181f2819b0c3412240bb84f62f52049c18f143a07840c78a1d0126284406683f7031e28741308195179207d41078a130176289c2ac841a8177001c50781c10176077c5e885fd04ce0a4a0cacda5031f001c5d68011032a2dd40c78142832b0ce41b78a1a831f1114571413f8512085208fc55f083504766528244823302b404c841a817f288c003849f141d010e0218a1a807b033c5f04007800e289401e839707162884021cb7d143900f600383931449001e01e8a1d000e286402180938bd2285a01ec0c9007a284c10782630022015a01eca11012607d401e8a19183a179c30282df05ed024e01e8a190192016c02b813f0022282c6048195023e289a021c0931426046408e4007800e289c0218a13017e0fe40fb40438192063c02b820f144a010c1c58a1c831f00c40cd820f031e28920cdc00f1769063e50d804307022872021c04301920674000828301620fd41cb8a20807b00f405f4119942207d460e8bd10bfa179c2e885e30fc2084450b82df04de001c51381c3142a063c0cc819b023228320c7c043031e07da0e1c007144e284412481c3051e14042a5853e817f032450881c103b2010c0ce8cdb142a09a405f81f50422285c12b83f1049207742f185e70fc2174411182f904ca28740038a27050e02c4034800b06561b14506805502560462132c0430192336c50a8a11017e084450b8269038207d40ec819d07e207742f187e10386114c513850318f6287a05fc0430192336c50a8a110d42015c0058011023607e450b8257049236941bd8c650fd500f601e8a13041e326201ec3fb07ea288420083e9008603240ce8453144e09941388a110382076401f8a1f00ca288c51081fb017e00f450d83f103ba178c5e886130b8e121c19b403d9422) (q (ReplayFast.packedGroup 6 0x24da4b6c3691b5609d408e47f58b3e31123f8c7f50fe109261a6824888a705741a442f7998e0bdc08080f108a60d543e342f785b20bdc2c0896c85ef331c16c82f70b023532368c1b50da1030e061825e9a3f331c2ea8dc30161044e34f8112818b13d40624d1b8cea302c12f4cbb81fe32ec5fc87469a27025405082a697f30b0c11881678622135c0b348cb853a2fe216bc8cb05ad3446607871b05aa15f40248c8a9a170da45418daa9103102c4404c5f9a7e09725c8cb9101c9316662f8c591a03042407b8b6a99ff26a45b1890c99b711f44934cc992ba26944934a75881e29d2560c4f5044d0c4e14e861e84ef09dc0f940cd819a0c4a54fcb3b046233ea30fc25904be2d7430f47d188ee1f42465c5831195231646287b082bf0b140af4a4b99722a7a51eccb91479285e65c8ac084af01ac12b455f8036157a461c8c317d11eb62928a4a8e0b008438247a580c2285a182c3050f491c46213871087e30fc428b42b580420ad2124c481049101e628e80788abf003c2af44878856121a365ccf90d951e563ca87ac8b7b14942de40458f2a0112384c5910e11114e663845296eb1e545ba43d58f2a0f52661c037022d24b6409831711751da63a983190ed1230e269892c903b207418b88c2997b02046e447ed806600bc3f68212995b097c3bec77d04b923266d583690efb0a541224437869e1df21b1c5850cda10dc1b146b98d7e14b435c48b7869e2322111c223116d1e4e23b8792942b028450a4ca181f20b6a465c2b901f20a4c49d46259b76189411084771195230618a88c09133226443a48d19a6e21b2462c0150d6520ee46288788447258c41d822311a11f1e49d82d4800b1474002466790ea0c743e3454587f215120d1c1a30ccd06b619681b70359326e0418db68bdf140c2f74c9982c232642388583148532660b08472974b290c23246b782022ee210dc6b70435011e0b18046916711046568ba4820f11f445940dd920a322c16c810701ba17a2645c583057620aa63cc2d505b6041c49d46b38d661b1c40347b988fe1ee2637c8131176088c47747b988fa1ee2633c6471091031614e8dcd018a097a113c29d044e322a40fc81f063621e262bc357057203e2447c4231bce1ab63a38c6082bf057c35641ed995e07b2088c88f02211fd618a87f4988f21740c340938b02024a217c42f025931166d688d71a513086219846c925311f449448d7890634020f6c1ed04ee096244fc0f911ad03161ee80c4847f08fc13a889e8a9314ec2e440c5984203142a44a7d824e0ca4173412d8b2a04b2074cd391a5e2cec3a38937004a048c0748143028a014453e4b45930a0392421c02516d6210a268c4d106aa2d12510cc3b07cd132669c83591442132461fc4b30e8d06f625881bc9877104c20880b08373027405681b88a4314841d08d2c924b11f4492481b90360c5c460480d8e86263a2dac5b506320c7c4064c39884611525aac42b16a930ce2128db88e8702643a14c2f806a061a60ec4250b0930265f28024980300bc2204bf98462096207cc10d01f12fc65f88bf7887610e41a9874697e3109c59d874706b611025f7c3e308da01ec2194be59ace10ea5f0c0d902d503e607c802497af0b046a34bd581ee0092491c47d12451c2e38588b885ff0c641918d65090a053417f867c97a302240c146e1890a1b825cecb9d01122e925e7cca504852f2631b864705212ebe0828bc285370a5414d80b0970f026c5c34ba598e210ec2148a97952e06125cecc7108761104214842706ca2e7401a8a9697432ddc1b24b9d87a20d925c6c21917f208525c1ccab042521fe12c825d018a0aa221ec1a310fd0296052843c93f302944fc41d3814a074a219c0a5086527de05289f69437029450d4997814a265a4cac0a513291d1e0528746936702944d946eb814a1baa5bec0a51a810f4e05283d285ef029417b4453814a114a143c0a5050d157e052855e81bb029406e4a95814a2a52195c0a5065502ee05280ba96eb02946f447ad814a1eb25b5c0a51875135605284d487df02941f743d5814a0f522f6c0a50bd92176052885c96c702946174b5f814a3282456c0a5115924ee052893a925b029449648d7814a235a49bc0a5126d1cde0528736968b029462245f1814a17c20c8c0a50321046e052811a8bab02942ea4619814a186230ec0a50c3902c605280b0804b02940124b3b814a2d7a590cad318652c6629288dc96230d4c0f0c35b03c1288e0528c5b02c2313c1d98ba70826288c19582390a312c2e0528c5b02c6313c1d9830707a614645c68413160f01ec1f14af5846a373c0fb4af3987a03141534add95ba0c1c62d45e5880a179256ec3b317de146256ccc4f15f215fc56c4a3d814a05745dc8c47020e28f256cc3b303be05a423843a5814a10cc1d2802483c302941b28c5b02c6078256bc33b06c92b4e0528be495830cdc54f4abb837204da54fc0a51a4a311c1188432952f339c0c34a19814a1f5c11a81f70a32160426b80ba853f0294044825d06d20a5c14f8c8f030a2864208890d075a0ff41d58a85197a2ee40724a85803e08c46734a83819e09d415448bf917e2a0c5424a8f840607f456b4a8b840e07ec4ee49cd83f62732544c2e1151529de17082df151127564ea8afe94eb1474299855094df26c42bf8c4e949712a427084be947b) (ReplayFast.packedGroup 6 0xd82108c09b013a151a0dbc5830b0206da0a0c013120a05020dbc34b1bde31e20d4c4b50359065613d82a68283004c613878a814f004c48280a705a904d62c38194814f004c0368c790afa322c19d8be90f05025e4538323117902460248385073227fa024ca07071a2d3a009cb9b002629cc024871311e50126009809114e60b5415c857d193a06dc2d880a7197a088c15d8cc70f8e09dc2cc82d505b6331c26f8891057215f42c1832d0092050409e821104b2091405580af0e9e124420d8738809322441968049091e2aec056811906f20e0c09a80970c9d0126448857d0b060cb4024844b08a206a41c18097119a1f744a782ff1169025e2c38d09098a25746bb89628093012463d8371012d09de0098c9d0122029c66387c705aa06dc5398cbd0b6216041968d5b1aa633d430281b9080a224439c413593e62cdc1c48b3c814f004c04882d505720b6c64e813501f2091404d80ab015e0234053424d93ea2ccc1c88b3e826b004c64e809101f20b542be858114e606dc66387c7045e16c41b084150b3204d428a834106fe2eac108825e826b16042c18511182a151a07ccde304b103c627d8397144d02460db85b1026a06dc38988eb0026327409a81b70122088c38980f104a616d42c385a50c1e03e2111c7db0e7600243e341959336338c4ab40f998de2292048c1b70e2604d407888330f9e16d4196801305b60b540808583055a15f40488bcf0b6210542cc80f9032a25642078ae514aa2c541268812832b137c2c386610b4a19c440986350c1e16dc6648223194e29d446740f981f21afa0b2c21d04ee0862078c01301e20b6c16a81010b0615f42c0819481e3004c078832d06ea004425a80210046004c0db842d0b62105416a858302ca20b42478b870e7110b62d8859101e2008c0108011096a10b44168165144a02ac05783410c2d0dd609a87cf036e1c4c2da86bf0d7203e62c38afb172603e2078c2db05aa03c40808581057237bc01242bb90a21cec00c85ec8503146c1408514852b0d3c49541b7826a23ca0b2c16500da0eec3e341959ab6289209aca730025045e18f87cc821b15fc6f78b3a81f3269446c402b8176097a009c1b700561aa450a80f900261a2c346868705fe1a5207cc06700d2067451c8686805700ac09a82d505b615f415c82b701f2045c019878b0b321df43f640f9826a0b542c182b705720b6c015810d01f2379c30f82951bc2091412e4135826a0b6c2f081950b520b5408b85830afa0aec00883748b5316a433b816b813205aa2f0c02f022d05ae055816a826b2e6c16d81350056043416a8583055a24ec26085b11bce1f640ce87610ed61e6c3d18587194d04d65cd82db05aa334408685830afa0ae409a8ca08983160c62b8438826b0674196843916c60d4c19c8c33082a1dfc415848f0bee2cf2015c02b05aa0b6c2c1857d05760c4c2608117002204d42be858306eb0dd4415878286eb0ddc5d685e0826b04d433b85e9015a0dd2260c02b05aa0adc2c182b905b6043444f80db0afa0cb42c081b70982123c0ce861f1a921ce22dcc05517ce032c12f44c18bd20d041b88604876f16442f4406f89d601ba172c587098107ce04d882c835b254c28a40db804220a2059c0ab01320a9a015c02b032a00ac3c1802b104e0b6c08b802f00222e6c19682d5057216042be858301b602cc04c809d02621d3c305841506ea0b92059c32d0166182c20a819d02d602bc1ba89ec82d70a9c6ea40b3816604c43a740b3815602b411e85470a2d00ae16a82db0056315c5e3402b85aa0b6c06d8b9b057203e449e816b021a16042be8583005628941db83b1016604d424781ad16fa07cc04d853d1a5e145c5b3821283e707cc5c684f90f2102ce16a85830b0215f45cd8a2517020ae46c7832d05b6036c05980990e4634bc172c19d13d902ce0988495187100ae16a82b90b0200ac04d8b9b105900ae16a82db01b62e6c15c80f9127a05ac08685b5065a06dc0fa8d2f01161d440ce87991a2204d424785f7133e2ab452b89f315ce2a34561802b02e602cc2dc82e50dc21d5249ec3bb1865214639d8009004920b611e80be90530eec0b246d98b1a1b623afc3b10a3515ce2b9846e8eb71d6c29485270a4a20a23adc75b10a214bc49e475b8a5614b441647598a5214b44c847518eb21d443ad82ff0ebd1e66294852d0f31015602a802f05b5208e1a7882294132d4469b8a0893a3274410181fd15a90b5e5d6837505ae113a4e8c9d103f227724f6c9ed0707364c1c18391166927b659889ed07122cb25c4c5c90c09134e5088b8885af02b433b410b89a6042c16b4d99848207426c9c9ef06fa27c26c7ccb700da0cec44f4d6983d618546c3477f8816103c3bf4d67881e23f26adc06d07621f1a6a9c41b01460fe467a87c69a93105408f8cf49a8f07e44ef40bf817e145a140c2810479350628b851900da2b4a2fdc5fb05b5044601b81109a7f00dc1b34d399a7227741c289da9a730e341cc8b048b7f16fc1a54ad1840e080c0fe8ad092ab139427589549a6f0e245ac4d2f80aa043416d42d786a60b5a696cbd305b534ae1ac84149a5310541bf4d218b020d2a671c8cd044220d241ec2211079330e2058948926b33f4413ccc305b51ea65b5893719c51e9e23e8477126912063d3848108f21ea23d3c7a708f6209a622c2bd0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x35ac06c82a90a160f8a2f2cc5d0afe17921d2c15b07491c6e2f688ac88c3198423082e48303056407781808e270fcc6bd46e1830233e421f46d381b23382361cd9f19c21b0a05dcd61017635e448645e5876626c457c815d19321792365c3b30c091ae64fb83708d2b07ec351468d8b0e14b40eb82508d1714dc3334325876600242158ceb064a313c0d2868b07c6020426a832b12e51a2e2ad8973187507860f08a228d0f10945888ba68cbf021c12f464f801219261d981f715ea15fc2da463b991a219c31b4635869a3192312c2c30bbd187e0f2864886fb0df462f4617895218d431d8d8b191918460eb82e48bbf12dc2ef40db884a036a305c47d0fa110be0098d2c8043008421745f7896a1d7a2f6c4271bcd17862c3865e8b7332d462345b7812a2fba1d2ccb9074916d65858add15b116a627a86108b4b07dc50883bc8b3b08d405f454996c630820f4c1e903d913e607d8c2e89bb020c5b544db8b0a30fc21d437d80660df226bc1e50bbd1336257851b0a92361a248cbdf04b1024e2bf80928887133c0f681c0825b108c1ab812d088511d624984ce88870d7c1ab87a888431d942108406885b108c6248db1175a0d5c21c440b86be0d5c20543d3884a0f4a205c0f70f51100e630871b08460a3c096810e87e304ac0a280c1006228fa1f6cd3b17fa0ba21f0c12b02850f4e3658572879708ec45643b79a02212a1c8c33b18a10e0e35080c902850e061d989b10c0a08441fc898e83d332bc0f4887e86fb03e4046809b04890bc660b82f119090dd60938c4086e308cc1f8427380ce025413942b985722ee21b5c3ad01610d465e48a3a8697004c58481ee868f15fc28a42bb857620bc293885e82cf08d40b34345905a02bc5c443418afe12d4527433d846603e20a6c80f0f5e053442642bb8a5e14a44a442b99bca00cc1b742ad8cda2d2a14ac2ed027a0862140c32b0a2d06de56981b7004909366d08d1908dd06c60d88dee847b00941dd83d2844f0a341f686a28027301c0094223895213720f9c4050c0906c62bf8d588353087c0a585c6833735446de4117822e20820c5c587197d05ae63d8c37175a110c64a413582ba2e9451e411f8616135c199410d81a617145b282a682171d6442f852510a503c661d898e81bb30f415340a799be26e43ce408f97da2032037c10d087d01562ce83e480272e6c009404d815e1b4a009c013057201bc02a8227002601542d8804d00de023c4588023065a090c61380f0811f089c047406f80aa0134196801309f201bc08f808f014e04d4085833b067215841f1807f02d6258406e416b920a32aa09ac0550026008c08f804d011e090c03784f9065a2fa4078c96102d62c6a053c01300aa047c026808f00de13d427c84df0446029a06ecb39167e0e244fa40a792fa0cb45f4839b161e256c14a8b33014e26e429c863d103a19c2053c81b098a264a047c0110042008c67a81a91a820eec11e809b0156023c0f9406f89f222c202ac04d065a004c02a8cf5014e318c037810b06720cf444882bb01e101be02680550026029c0cd832d18c6008c67a88c917d20e0409a8be919ea0c4c196806f1685029e02a8013014e042c1a283410b220ce400e802301b905ae4b2883d11a5029e0098be903620154011804d19ea23241c0832d06821c4c053813592b223344ab8c911069029e1568013014e013402a8cf5004623245f481b107020cb409a8b3316262cbc28188ee826b0ab41a18013014e013402a8cf506821c4c5f481b1004623241c0816b192a11b4196813504a60c4c1408625163505ae0d882ad009a0154009837119ea2fa401188c9065a0d4418980a702de24140b58b7b17ce0f820b5c021004607d40b5824d13ea04c46bd8a9103162b12156c01306820d1c2c882ac868f004c5f48345920a1e0a156c01d0046037400941b1802601540cd810b1121066e0098be9112105962be8c8880ab01541a28339033613340098be9014e008c02682ad112205941968243068e06c44aa89588363105427584e3128206c42058b30868f2d0c50e8d5e855b01541a28013014e013428a419b8026015419c8be9009a029c0cd82ad120a22442dc841506720cb4126831392be23ba156c013009a0154053833917d2066c26f836b0046090c44882ad1252249466d84ad09b60f2c6a542ad80260d043898be911220cb45f48135082a0b5448282ad11d60c4c3bf8b30862722dc1a78823194e249a02ac01300aa230c389831280ab004c111805505aa160c690434189f6230c189c9050f15059648285b902c9015602a801306762fa41a382ba80ab0cec02a804d11620cb420a863116722cfc1be8b3280ab013425a80550a2907ce1978a9718fe060a02ac4b50676008c0098d29120a01542dc81f285770b6c48283b70f050136009804d057331e423a8780809b004c02681418b622f8a08fc9050625013602680130a7e0d1405384030c09029e036834118f1013600980a70282047c2ab855b07c624145f3804c823f050405380130b66047c29f4281925a186c33e894b0b5d047e38982b9196e042c1b3802300420cfc1408cff023e0da215ccd5d1a9e31e413bc4b5036f0e043af4141814e05042d88013120a004c0368c7906762fa43c54141802601b463c83b10a7d029e0a085b102821c4c05380130a7e0b540db8223984e) (ReplayFast.packedGroup 6 0x1ba01ec039004e12ec20a834100a214fc638843b091e109c22083650842013c01a81450292097c5c3803c80a312ec638843b0afe109c2208b8906ca06e402781488073079c01380130f6212ec54980ed0b62043424787df007203ac09f863f029a039408181d906a61d1c0f280130b620d3406e84df057a01442bc829480a30af42d88013069a0d4c06e874709be07940e8821914fa08dc02880f0829b1f7c3d88587097618fc33085ff12e21e3443d82d3056215bc46a8a6c827f00e408181e7152627dc09f814d0e8e2cec2df414d857a135a09fc03901e6040c08681e701da16c401380130f1a06dc12780f3020606dc13b893713ee10e40f28be10b622a4c1a6813e807303b42d88027021a004c01c87b10b0e1f7c25d863f0ce218f448d878d0d1209b201cc0ed03ce00e415e816b029a15fc26b8b3a829b079c076803902d61c442d88027152604344b887df091e004c21f814d094e224c0af8a79059a1804410415f83ae21120a6c34d0b621f7c00987b1057a16c400984d7004a057c0a680510542087426f80dd0a5a21120b5c35b052615ec2bf8335029a104c03d83e6829b0a04195823906d6145201cc0ed03ce00e4165843a827f25c43ef848f00261ec454e81d1043e04fc296814c827f004c2c3882101ba094426f813e8073013c1ad8293001e15fc0d683ad007201ec0b58b670a2e15742ab821c82d723a41c78969180904360f380ed004e2a4c0098c71020631140b581a513c604343a18353075e2da41f241a581e6040c549885103ca05bc2bc83d3015636620b7c2e905e22f041e4416b884a27dc085410d80261cf44f180250e86079453e80a517da0e544c7410b989e26c40ef8c5b0e8606944fc40ed83ce009c5498013021a042c08180ed0b2617b45f8893703ca0ba417681271afa04f41098dc717be328c2ef881081db12ec1cb80ed1089042e01381e7021a2a4c00987b10f8a042c42b844108762fc426f834d02d6149429685ce82d713145ca81e50b06004c12785df0689042e24787b10b0e12ec4b8810b072e13ec3388a810c7a05ac646891682d712ec1cb82d101da2022086ca9300261ec40fa84bb05ba10946388103188a05ac17a821504a6164c42b8bf10872307465284df037e07941a684a71b06070425f8127027604f431b83d30426191c17c83271b8e043415383e30e860e740b784c5068a02420b7c01306ea12640b740918a7e34e4048827103ba178c3f0822915be0e644e543758976094c1a2850508fe14e43d5434590ee075c42042f593ee0e0210ac4bb09f631c4009821503ca2fc20f3c4bb03ce009c00987b105ea16c42c98857082a137c54983750206066c30583450872160c59d844503ca0e3c09e837e868b161c25d834d173e0d94262866d067e0af41a28877197e19fc42a419b884a066c63e8d731b7d0dd6549885709be16c42c984bb03ce004c3d8858718e210ec220857f0b06109c1a68365009e05240dc83bd0c0a0dd4214c4c5172a32fc43b81d710a90dd63d1848085eb009c25d81e700262a4c17a43418b8a108c632802107e10bd63ec87b112ee138c2c386710c7a037464682f5069e20ba06ec58701ba32fc42c42f583ae12f4581888282df1b2457640a5884a15ca013c0270976029407f8bb117e22e741188818814b009c36880ff176612ec052897f176216c42c98c71173a2e7c3b2857f084e2cec20a848f0b4a0cd41e180830a7e097c12e84070be102960138bb30976335424785b3053a326c052881716762ec2052c29d04b2326c07f8bb306821dac1188ae1045a158405285570842347a013c4bb004e05bc0f3c75b0b6224fa013c16f004e137c42b8821004e137c42b8cd51762160c2bf841f09be03fc5d980130b0e25ac284897105ea005426b8b3b009e08740f382890aba145428b839d043e2dbc346889485eb2ec41278b3b09be013c10e84bb072e0a8407f88b2804f05bc01342cb9676093e0f28cfb11d20dd41c7416f97622fc42bf858303ca33ec21e88e91882135c00a40ed891e12ec4b884fb15de075c450889d081e1cca06ec5870f31009e07f8bb30026009c66a882112fe2ec42d88593069a107c2c185f302960374076881f1132103c13240ed8b0e19ac65f8627108e10d422e40dd904a1e9c254858d0bc20b2c3cd402781fe004c2c3844118e20d3401385b112d614243cc4027976603fc638848f088210ec21384290b0615fc2bd816f002607d425d82dd06ca17cc27c8027006a06d4673801501ba1e8c3d482f5111a180c2e580ed000e29e41278a7e8f530c6c33f47a3904a1e9c0eb879b844e23f23ccccbf079e227233fc1d70cfe0f3a3c1c1d708c119fe33f84608c1711fc30544618b0e11821e7c52d079d187e0758c608b8b0afc30f4215842a086439880510b8a0b9a0f3c219043a079c1538b851ba10e9611983a487070e0c0a2477d846224e23afc04f0ebd118e04c812708c51dae07f8b9c887b03fc093843d05cd1b4607f86d086830d042ab8a0b0a2a2b5c052476194fa049c1738c0d028d1d7e043810306b600e22dfc35319ea0ec42df475996762fda133c33104cd1d5600f82bf03ca22e23a8c5250a56238a3a7c35307620f7a39dc4b70a2d02161b38d3f01091b4e0448c8f0da6060a391c2331b5507ce0f985148a1702246858dab06d2323c0c1822f0466)) (q (ReplayFast.packedGroup 6 0x534085800109de1ffa0a6c10b10f60534085815f034a06b20a6c00102161f3423f8d7f029a246c0d387c8829b042c47980010216057c0ca814d034e1f346bf819b0a5623940d6832518c2303c35c8996835b042c47f419b88fe066c47f41a783aa1ffa0a6c10b10f6042c0af814d11fe06965d988f2829b000408588210fde25ac3e6847f0a5a35bc33e87c91236161c0a683cf0ce60b9447980eb069a18b4253856b0ae2066c63681c30a6214541ce845b1211066e2308b9501d618d20cac10b0b6505be50283a882bf042c3bd414d863614b43c1414b8a4a052a03ec59300f9052e276858d0a6e185c32c855304021a52099c5b109f9042e2d880010b2612ec03ec4fd0b31015602a841480a32a3c4e94027804e014203bcab903fa2702028cad1139a2722013c20103f2080c4eb4001804e1c3c0138051002637c400087811a79014600080270032002c00e801b19ee1a4c01380a3013e1a7c0af849517f5009e009800100ee009c2d88d7f12d60144463807d12360af414e8c9b122e042c25585391b5a19f42fc8291043e0c44667814b02ba1db422f89088217120c2428a4b121101f615e829d0fae30b462a823500fa0ca40998280804f01dc00980271afe25ac02888c7057a042c48d8051118e245c1c5814d059e21ea085c2bd185a315419381330b39014618a887a804f004c013887900ee009c028810b059e246448a82bd09c6053629c85a10c761a0c1a8402780ee01440858027002600043b1402780ee0af42c982cf044e009c489410b8002004c357402789d6009a028c10b00ee16840098051057a30b462a823506420c9c05f81331ac6199c34584e11a961a046658d0282670564569808306dd014600980771076042c1238133002601dc000805102d621ba099c077059e0c5437186e503ea23042d084e1191a14dc14686a30c6e18e41378b610cae35b42a8855309120892085c0770002004c40f810b064222642d084e1081e1b62085c0130d660af44628593061a0bac099816b11a103d6147871081bb04241e8843e80ef03d40a685b1021601dc000816f0f0e03743c4416f897616c43cb85930026161c211804f181e100c1a680a7098a1dfc3d080db0f3901de07a810b00ee053203cc4a90e66235c03c40a797ca17b400b893703ca329417482ed1b56069c00a898317be2e0a03bc07700021dba03bc59f0b62000425d8423181e013c1a680a70c6e2d84323816f0b3e029c31b8b6100ee35b424d826480ef1e74207807682df1e4c3d087f50f3d053607a815f11ce03d42d8810b029a161c47e852509d623ec29a8b40829b10942c980010eaa12ec63e8be5029a0d4c38d8c4509723072085c0f50b62042c000816b0f0e1e2420780dd04ca1ccc23b8437090617443c2416b8846008421c8c6117ca265456982b5067207cc669410b81ea239c085815f8b6223e40e688fd01bb138c2c3852501b9042e00080f50b62164c25d810b0f1e053432e88da829b11f446d410b884a042c6278c5b0b021d0c0998b8b05d61a1c5e0413f8762353a086c44d115903d6000877a802f17b4456835b02121102000c0010026005c6f88cc701e903060958cf704ce0302000c0170146028404f8095000213544904001802e37c400b86f10026005c08685b10e5a149400080a30142027c036806b09761a7c42b85470662129428c811313161c5c21c84a911d20b9436b820d03ae095a086c017021a1cbc00b410d803a0064005801b19ee36c439240d58a5a1842048ca0f10d20c743de406f80de202418b886880df0c6c18a880e802f01bc2d8801711e501be00b806f012212ec02788ed081e14dc2c685250e66174c06a40dd881e036e29b8cc08123005c478406f802e239a028cda910d9013e26f8857072d00f61a7891e807308440ca4027881e16f200bc039012216c401e805100de2a4c0798103004e004c02789710fbe35fc2c38016809f0a740098c4501b6013c4f1835314862fb45b840db884a004c42881e502de084c2bc873103a20b9c115824c812300e401e805100de2a4c1e38103004e004c0fa82dd0b66164c42b85ed17e2137c1bb8937037e079417682e9024e04f4190821305362f7c1f48bf90462115c63e8c1d075609741a684a7186e0f7424180db097e024431b86670d362d8463340db8a3e14944bc409185f212fc31b8b610c8e024426282f9012216bc23f853510921f9a048c0910b5e34e41388d0d0bc61f843098229074e2c8c4f38389163901be54989f700de109c2df4051804e036c00985b11afe2a4c02840db9526009c01c803d01b6040c25d80dd057a04342c9819b17f232ec59d866d0871043629f8415072e13ec3188b5901e3103c66140dd804e00e401e80db002603742c980f100460df2078c1030e8e093c076cca501f1037669e805081b703cc08189f700de2a4c06d82bd185a134c59040db884e008c0098d3d01b6182c028885709be10e41a68b630a2a14c43a885870ce218f421a84bf0ad629b2037c1030e8e24dc314404f9196009201ec03d0b62013c1a08027002635fc2c38c710fbe25c400bc9171236147c00b404f80de1c4401c804f06b624dc314875880df00f41a085b1004e01ba028c9770fb20142037c0130fb235fc4bb80518cba24ca01ec039007a110421d8bf106b6079454f824e809f10fc2c1875f0c52) (q (ReplayFast.packedGroup 6 0x3bc32540d1828216cc0a0888901a20704631815a81a3243406881b682b7050425281c31112056c1e241c389a2070627b8d0a82b7056c0cf85eb06d106ee2798be28373323c5e880d901121b4c3618db302ba07720dbc41b121906b65178d24834b08b412d417782c608f205fc53f050a2d7405f406782ee019a0cac00f1b35062653b89d482ef0e641c68b3482eb115c247416f82de28143da416b8a6e163c5b086411a960b7c111415f884616440a6cc0f08760d5c16b85e882930004196412f86461402095caeb07320e144e7412781921a82085c5b1019f000441f40c3854601f42f8825c8183005412040a398aa16040fb409f8b120c74338409588f21482049cbb10af6166203ec0ab01320aa2033c9ef070a27c2027c0af0b8500662f580ab0031008667983bc8033033c154400b934e05d41c48176800b161c214400180ce000400280a1013e007400c800b003637c40604001800a1b0400280b7000a000402786fd0cc60254050800b00ae01ac1398020809f013c0af872f0009019e002870f0b62013c33180a30142027c04a806700ba007400c800b00d6006c034854300fa33945e5877505521de40dd841b19ee103c04985330d31024e5a78b0d164e281c55a8b2b14d22b3c020836d04d207f40c4824b179901f6002804f02be1c3a010c0950146106c0508543013e33940358021054a106435886b50d4e14e42078b2680430a940134005980e030c5f18005009e16c42ca807d018600840db812b012604bc0d28bb701f6074c49b40c587fa1252002c0c317c6215c0618be3000a065403e804f018600842c985b1018a042c13c82a91ad6190c04e837906fd042e0ca85930042001403e804f018616c40628db3176a2f5c26784dd04bd031626381e91a362f5c062827905521d8419886d1036a1d0c15e82ad09f2292a062c36904be0964041827f08c60cc415e8231018a304a002c0c317c601f4027802102d6013c2d8859309be065403e80c300421d940f48d1b10e223a417382e9057e042c0d6814901f62d8c2c985b1082a07a417482bf05ce049c4748bb11a2e0704144880118a2317c497857316e6053440287f1000a06e20e0c0270fed06b60938bb103d206d43fb802705522a0c057825d092e05f4237843500a106563bd85930b3200843bd85b10b2601f402780c30ede06b4674819506ae07a449b870a832b36cc1f740c3818616c40ca877b152623ca0cac0c3024716c447f40c586ae0d7c09140c3818601f40278021018a04be2ca82bf03d21cd417682e9046208ac0978330818b030c15f807d009e372c259802109fe164c0f487350e160bb417482310456348a061c19500fa013c01080c5018616540958bb701260b0450981a5976e0af41608583169219d41f881dc8187030c2d9417582ea2a6c0ba8a3314e1030e2c9807d0042013c06185990386070468b8327034a19d4321825e834b0694061859303820af42228d2883bb2f1c62f41c3995e191412c41c18042164c061804f0382024c26741c180fa00840278195018607b40938593099e2f1c2c081c107da1242061c1a50b2601f4010804f032a031449885991a36052432980c2834b01f4010804f032a164c0d281c3172e048a0e1c08702d6097c1f382791ad5048e49b8122834b0d54085835d02450316062843b08720d5c3a3416b9b66110a091c02502462f5c5da82ea818b15fc6748b3a809f00040d28773152623aa010c0210b622f8c03e8021053a03140278d451b9a13d412f84b10966320404383dd16da00942b38c69080a16a2027c1dd004316cc06280210b2a1f52010c021018a0004487840f11d6000448788df0a4e108c6078be506ca0ce4027890b19a614dc2c684830839008606280210385029e65e8054804316542118c0f18c200845f28a9302d6029c08740c5842a083403e8d330b6208645f180c4843337341ac894c842b08340eec5b103b908362d9815f0349080e2c4887a8117022c00684d083a7074c19c84ce83cf32541b98377068611b20e6c37315c607320f2c4f51b96350c42141df895e02fa0ebc53910ed07363b283de81d312b4658407d80fa077c5f180e903ea075c0e6878b025606f401084cf14260e0a0ebc07d03be075c216877a83af01f447f41cd80fa2532074c07d0ffe073403e81d703be07945f180e9129a04ac0de8d4481d313d46e580e883cb259c216897a83bf01f40eec0011221075e03e877a83ab1d3c4ca41cd80fa152c2d941a7881e069a03ec07d0ca201f40db85b1152623f20c9c4f10a6e14a465982c880fb06dc2c9807d032611dc0e68b7311ce04ac2158cdd037a11442458474839b2a4c0ea88f4832701f420781cd036e164c0eb81dd025616640de84df099e0e0c01b81df1026234435d85290aaa31d432a858916c2221c0c9888483bf164c2158b5f067211420eec8e703af07340db85930b32137c54981d70a5220520ebc40f102a1fe4437828b0b120c6c63a41d5884a31f45f28357126e136a03ec1cd0a9601f20e6c5930faa06dc0d28a930387000447541b9881e31d44cc838d134106de0008773032a1dc43b78c0f081631820d6c4c7076d069e27280da834b000447b419b89ca242a0cac77108061dba0afc4f710ad05366b389d080ef01dc0fc8203138501460288a8f1a8d042e1aa835d126d0006603810b0e1e) (ReplayFast.packedGroup 6 0x19ca017cca504b900260048b9080232ddc676400b8b120252004c011001601b403c8009076605a45118c990856023a008c02f0b622e6c0a7806d00f21ec40058009006601ec008898f19320f942b0856518761ecc045863f008e01d414180870615011e10b80ce80230024005803300f616c40368047005e2e6c03c83ab00e2033c0728011072a042c2d8814f007a1ec431f861b0cfa120c48b858d053216b4190830f00ea0fd43bd407b8136026403d8a20821713540d5874480e3079406740339736002c038402f801616c4636810b001631b42d88111006600bc1f385610aca087406741118012002c2128a2300e301b403c807103b1042e082877a80172e6c00540358dce1dea005c10b00161094004835306b20784009806d00f21ec41a685b10222245a005c06d00f200240b1800b0766047c0b4823b02ee08e43d9866f006a09544c784330e8616d462d879506120cfc67a8c4b0aae086a005c5b102c6004c0a7806d00f21ec4004804703ca002c64c8115022e003c01a83e319de158461d896f1b82063c31f80878b06021c2418160822f00240b1806d008e07942d88013029e01e43d883670046152431f8483010d0456005800902c601b402381e500f204540c2855f022e15220c2c1150ac2263c3bb8366822b01d40078031006a1a5c1f18561042d002e0b1801300da01e40238115001207942d8814f0f6200f41a683ab075e0e7c1ed807101ca003c01883951bae0af431f81850e8a0c3c5c3823f0926245c26f8cbf00161f8a0c2c66b16c2120c190888a82ef00241d9811f19320f8c11c8c3a822f01b403c85b109060e6c08b863f010d011e00f804680e301b4072800907660eac1d7839502ee10ac24683b3075e0e5439b80710b2a11920bbc20f0e6e0c320b4c0090766047c5378c990476156c2db832a82c72e6c0854161989e374a088c11102b7138c488411f876606c42e3837b0a3205dc0b0853d065630ec58341119236244469a84c481eb17b46044087807a19ac5b089171b5a246a040c88f01e901b65cd806d053a042a036c25900da00240c280870222058c64c80810b6208c41168025187602c45b88c1b06a62532088c4730b0632a4219406d8756044403685b1023e0a742ea81ab0a9a033a08fc11f075e01b412f8259010e08c4012411f82220ebc1d5846900da007c00682c50f2a290c18881910baa3762088ccb90c92047c0728a170221047e65c8d2708e211b42c18431030a021c5ba816902b60a5c000811e82b711c4236843119720614043815a830b32641f18cef034a30ea088c3ab075e04440b085d50cbe056e5ba830704b1044632480e5056e0ebc621831108de0f24118857b0afe009435b808705b6097c0888d5682830004560413f80021d9a09bcb9b065904be2918221056604ba08ec30717f903be2888668811b0f6c04640d988ae1722041c5870a4a19aa01ecd970f8200f412380d9002a22ec478810705661f0401e824701b20054477808301dd0366649803d048e1f0406c807916e503665b98107192622ec1d985a3064603642988a6f0a32120c10f8bbf17ba2d32083c001114903be11085350b3e168c17e85010c1e15ac3428c82814f02241d989b10a3215fc1178c5b030a097a042c15d046a06b201ec8f3007a204a03cc5e5002900f65b985b10f8200f464980790b622dcc3e08c93007a0224068850b1a1636ac1b48c5f009e09d403e85f1004635ac0428bc480f305746858bd0807b01e401e892881070c8c45d40798f8202240418078807b020c3e0803d011201e603c80ef02322fb4053808901a20f5c693846d0af6160c5f9800f195903be06889a9121a0cec1d58367010a36ac1b48cbd07a206642f840798f8200245aa8ceb05360da201ec0830a7e0c4c66d8925082a139401e842b143e248c2078078807b249427281e7007a13dc6ba8d310062282201ec92306c200f42078b468107000442d87c101de041c12f825901060e92083c00900261f04144811d083e15fc08383b314de1b2c1fc890c820f167c2cd89231252041c43e89250b1e0abc29b84a909c215da08ec46d15e20ee414d40ef8f82120c07780890766335c48681f307ee35ec25a808481df167c4918929124a13843998d6d0cfa18e44dc83cd11b102ee1b4827b017503662c785a3064616ac33e8609169a06a45ec40d19b5605040688c8f17a20364077806906d23164268811d12862dac267835518160094118813e823b0da413a80d117a201a464780d909a231640ad814101de05740ab8245023a36cc215846b181624346b580130372000409b415b828203446478bd101b201a42bd8dab06d2134413a859702b6055c0c283ab053613fa0c2c90d0c3a11b20adc1411b5603445e88069191e03642bc8d4d099e0d54012823106d213446058c5901de04fe197816d00fa004c0a381b881df03bc2578d4d0cc61c8c01240ef86aa04fa068c1410b6603440a0885b1a15034606881b3036a056c4a280ef011206141f18dab06d20a7c2f88d0b07562a14656815919fd03be068815b198a03bc26881bb01a204ec0da808902b60f8c4d48cc501de36ac4a28cff04560a1c0d983690be20fec1ac81c31751056e0688be3036e056c2798d0a82b707046e5815b09a1070638a85650949056e068808902b506de04484f7198e372c268815b98be)))) (q (q (ReplayFast.packedGroup 6 0x1bdc2f286ed0a5e11f401786d50b1234742d8870705de0faa017c2b70269008600386bd002200845de868e8043008436a402d8b6200cc383402188ee018403285b10e0e3624019401180020044003806100ca1af437286dd062e0c8c5ec860d0c1e18b43428c25177e1bdc2418c190de9004600380610022120c00086bd0dca1b7418b8bd917ba1d32008c6e5004200440008063065a1b741918b16804300b4010802f002205f40318001065a127c55f402f8022017c031802d02922922016c02b00021b72015c3230dc90046010800700be2d9c0778da30022044c2358bcf0b22164c1b986ff0056045c01685a714821364528402d812e2962015c0070182090c0e780ab01360194031817f02fa010c2d882db0dc2133c359803d0df6225c0b540118042001c00880ef0a2616c4579802d17ce2d9c0454011802200ac2d8805f14ce103c3834011800e0084008802f006e16c408c8d070a26368c0778415136205442c285910b4e00c201bc02f002200846d1849d00be169c52a402f8a26001c07780210d1e00b60be817f125e050c01689b102d9004600380ef004200bc0be8011093e300a017c00701de017c015849d14d100ae010800707e6144c07785b10836105408c809b13622b6a010c007004203bc00380210056030412180af0046327c37a402b8042001c030805f0a2600ac51a8ab700222acc2d88af31552153c383402b8056018402f802f0022127c514401187e60042017c5b10e2500ae015806100020cb436e86e506462aaa015c0210a2616c4383840d0dda12144d886f6804301840318aa70e3e16c463b849d154900461ec80c7082d001e008808900421e9402f806500c62934003802b14a6260c375402b80ca008402f8089005e00ac532402f80220224010806500be018c52685b10bf900ae0158084802300440038089004200ac02f806500c6293405787a5015a0cbc00f824501ce05446d08a53005e143c01b8584805f019402f80a4804300ac0038011011200bc6d5871f00421bd2017c02f006f164437a402f800e00446b8802f188200dc0a88d070fd6044a01bc02b0112018402f889a805f00ac00380111ae20224030805f1b02029c678889b0b6233d45058099011201740cc8153030e009401b802e814f00440a780678b621c1a018c05f14ae1214393402b8112213c0088089018a125402f806500c62934202840102561bfa003c011011200ac2d880a70062031400340318b62029c030805f00c602640568155145608d41e2833b005d001e0448011005616c4053806100be018c0038a2b146a08b46878a3700020ccc2d38a2c800f00ac0038307199e000431940078efa05640448011005616c405380bb135233fc19b8037006236ac1b78ba30002017c0038b5d022234e403386ce817716c405383d701a60da2053c05d00ca017c03183e3149a1e9450c8231045a04742a28a5314ca2dfc042402b8112017c032802b0f4a055400880a70b6212541fb86ed14c2103438340a78056019402f808914c6018c5268231046a1e9408e8a530b62169c29f8a64814b2994042c5a714c500ae008808900560ff41b783c30e1216c408486ec80570dbc1e0401181120174030805f00c600ac0ae8c6b010a1e940c18a2b046208b4052870501762224008805d02ba1e94030806300be28ac11680a51062060c63580a710d502ee42e80fb076a2e62053c15d06921644643842b0b0a261424582b710ba367a052c15d030631ac06883ab075e0044052819f0c32135469f8bc4814b05740c1846f0b06097c08d830c80230044052402b805610945d8868e805704b4044802b014e004c2d8850a814f01742d880bb014e0ebc63c40a780ca017c0b08a64805700f42d8812d0112058c0ab815f00ba0ecc053802b07c5057e09680890b62034402e806500be02ec0b5816902be29920b4c5b1025a02240b1846b02d105ae03080630e7e1d2c3748b1910ed05a637a859112d9058e030805f00c61e9451583b31a1e28dc0b0c70302bf14d4383412d8b62058c383412b983e04b452240a583060f240cf80a4811316c4044812b02c1053e032805f029e18840af412b8e0e0224095816380c2018c37686e508fa0fac29388dd0c421b543038c0706061b72095c08502561bb20b0c06500be053c310870702bf1be4376414f8dee189c03080651849042638381090e5500860b68b810b222a6422a8021015a341a096c00116b904ae0848702822f291c53584d914bd044e6c08da7065d0426032805f00c61be46268c52814708d457a80a30346146207bc663067a0092043c33919d901565d980110ef500be0448055135100466078bb318c2000421185910bd20ce407b8bbb005e03743c08113022a32946d58087002100be5d98001084601a461a8c61021203dc0bf81170b22303c2288339005e0092069c0d300a9047e25b8370822f2ecc3bd408b8426022a08ac0250e6e32a2089c0250f02043a04ac31b0129016602c8bd30881019e16f8066810716ec167816b01050446168812a8217042c0fd81fd136d042e4da8207150d039621185e881ab05642fb8ad307aa068c28b409589520352047c0010ae9022e0138756810f303c096815e801300245a2407b9bde0a0203cc387099101d6000871c80e30004470406d822600f2023c06b079500ce2c4831b0a52) (q (ReplayFast.packedGroup 6 0x202022c0450099016e212804e80b31f946ef885480af0eb429d8411080d014e1e4804e80a319b4676402f91f200bc09184e511f900be09188fd001a1fe4009886f0002229c017804f08ee23e4028808311ed014601788f9024623f400687f911fe13dc24784350a6e2d6c42d853e805f048c47e800d0ff2004c437858911fe014447b84f7005e00f40298c3111f6103c4c04053801a1fe4009886f11fe0c5418d831d117a20543e1883710160344229402f8ee223fc00687f909ee048c47e801310de162403c809311b61efc47c87c3081e00ba028c12311fa00343fc801310de1dc400088a7005610945d888f90f8611fc041404f9212014447a85910b3213dc027405192120144207856c80a301446ca890680a32404481826511ea0d34607802a809f00343fd40458a720112026c9870a6a2622025c5370fd1011629b898c803310542c480191345010e07f85b8806f0b0c5184033937a05cc4d540318282033a016c541008900ae000800d0fee23cc01588eb143e239a015c8ed1b2e23c42758525001a1fdc009886d10ca229429b85bb059e00f45a04007800e119a006c001001a0d2c016802b0b1e003400081f5006221e40f58d1503e218540f7887504b2003c01184e70a6e201c1ea84a105161b1c4ce81928033103c440400d801a000409b800d03ea000400c805310061a846008056803300ac0188879001a0004207804d1006106c4e8400d806200ac0fa803300321d8c0068665006e014c07f8652801b07d4015801900621d8c019800d028a010c02780c90cea030a021c03303ea049c016802b003200c443c800d10ea076c0a5853710e622fc5e382010a7e2bf200cc03303ea00c402180191a0a00da021c00d008605142fd8032808700cc0fa80310cca00dc02180fd0ca5010e01981f50cca016a019c043006200340fa802d0056012c0198a730286051c43c810300ae21d410881db0a6e2a245804033806201440fa84fd0065014e015886c80a300ac436803111e207d4018804b00a200dc016805d00b1014615186df10020144029839119f9017608081f50cea015c065821104be204c14588ed03b614dc57e4059809600340a1404b809600b43a08059126a00b402c86910e8200343b8859118c2108c26081bd0b090166025875308fe00cc26f804b006207d401687730ede1de429285870e82016401b840f05122e6c3b48c74809700b40258741085e016e01b802d0e8210bc0fa80310ef20e8c20789d080970034015814301fe03f44364043806216ca01bc00d005a042c17182e10095003601b800d03ea00c400080430ef230d40988bf500fa067404c803103ea016c08c840f15162ca2021c043000207d409d87290062009c03b83a309462742029ca7305ee2e6c48282db18460df2028cc9d0f8d012e4ec820715ed010e16d8037805621b4437802b006221e420781f500023184394802707462742006c0df01c20c34016802b01ae0b643b181250242038c00681f5000215cc247888d00a22de413e88390e7100ce016803305be07e40ff803103ea08241c98ae904f2190a019c0330096082a019c02b03ea00cc06785e710dd00ce019802d000200dc021803313c207d40008729192e2ee42f3832d11622bfa021c03313c207d40008aa3008609f43948abd177229ec196817115fe067445887bb02ca1662021c033005a000401bc137031100ce1058031005600cc102802d03ea00045cd8209065a032c45f805305b500ce2788878806316c40188d9714e61dea018c02b1b3900b6000802b020e04fc5398860805700b4015402f8a4e0c7406d402d85e6000401688a90b6222bc0a588aa805b0bcc000802d0bce229a016c00105e607d403a84f3115e22ac04788a70b1209845d988a30f7e1edc293831d034d00ae0fa8070804304cc2f340118e920efa004cd850011001e34780110dde00bc00386bd063e018402f80210dee11ec0bd861f0de9008600886ef005e001c35e831f00c2017c63880eb08fe05ea008c0210daa004436e80070d7a1c3402f80630bb217d417987010d561bec50f86f48043004436e80070d7a018401085d70c0e2e3c5cd86e48043004436e802f000e1af418f806100be018c23f817902f603ac5dc86e500562d343078685093e2efa008c02f000e1af418f806100be11fc008817902f606bc07583e10de90046017847f0042004436a40218bb6001c35e802d0e1900465d786ee800f001c34e8021000e0184032803106320c7437286f70daa0adc612862b0c9a00cc3818c2b02ce0c845e180110db900ce03280630a1a1bfa018c03108fe0084386805d00c2019402f86d50dee1624612862b0c5e18b431185dd0c1e19cc0bd8c290dde1a3c07586e500661c0c11a80370dda0fac29587070df613342798bfe806f2fc408f844080671c3403282ab00cd00c623f802100c2019402f86f7184a18bc2ee817b01d62f0c5dc86dd05fe1b92010c007004200c432783b30dea121c63886ee806300c438380070d3a11fc01086ed07d6149c31086230c0e027c36a803305721b92019c47f00c2018c18c83010ad219c2018c5b10e1900be003869c80431c34003806500c616c434e87030e0e11fc28e8c530a6a19342fc8657013e1b5400980a90d55001e003870c802301840328c2517b63592003c0070022005435e80010042) (ReplayFast.packedGroup 6 0x4a004c001000e003c60783570252040c09e810504c2035c0028423001601a450d844708921bcc00483bf00220ffc31880f10091002e002891b0002001c0078c0f06ae040c09e81051a6a098406b84230026006c38c8115088e11240b78ccd12fa245c0298071002a007400c800b0f690076441858900b500661d08073135a0e3452d4015800a2024005882e8027303c1ab800508461ab45b1806b0e421a9403383a1002603e4366401380c21624124400f81ae30d433d867717ea02ac0ca810f06be2f1c63980cc801b00143bd4007800204e406b8c0f06be0d5c0128019000e001427f8dca800f001400a8c0f06b20d7c16a800d1766024469a801901ae0d5c00380f910f603dc10f8589128e003a003c005002a303c1ac835f05aa00345d98091182e34d400c80010272035c5b582bb002602741b1858b088e245c108805301b2314448d8631095a001c2c488b10cf1004e00c8c0f06b20d7c00a82d5001a04f4000813901ae2dac1ab8025002607441098275054d004e002835905760d7c0068bb30122305c69a8129000204e406b8b6b06ae00940e381e3122e077c058891b0c6214fc256800706c61624223844900a601c420384090026330448e400d8002173406b8c350cee043c04c800c8033001460780010272035c1af8b6b1a8a005416a80ce802b000409c80d7181e0d5c1af802516d60d640e480150cee04f400b84cb0ac635140138076802f00142d940158afa00042e68423013206840948031001b015466c40079236218c404886903ae017a001c06f000605ba002cc61003e1644000800501ca303c0438423087200042c8800501ca001c2278677015a124a003c5ed000216440028bad01c900162d88005048e03cc08184231762008c00f85910002001c00e8c0f1aaa1294094813b027a03d401081bf194a32f412e8259039602341ee829b0c660fa41ea8c8500ce00545f589fd001a005c4df84a31375005e01d8399002e2a845528ab1156a063405c82690bdd0036006803b0732005c05c801908b22d5c59e8b250a060bea00cc49f16a5003600c8acb08b227ac4ef800d13e5006650084591405005600a8019070a0e344ee89f1001a27a200cc0190732276c4f7800d13c9006659a8b05001a2c7a003c01f00421054002824701e6040c2118bb10046007c2c8800103ea03b46078b63010e01445d0898b0146114429f8129027604f407c801906122d74182825505360fa4003802913560e6452e4029870a0e344d74007802a00a40208385071a271c4ee89f1140e02d40b98271000d00a601489fb13b627bc4ff89c5017a00fc1388033000d00a61cc802902e62b1a00ac015155e0e644de4015870a005200cca0d01f1001608184231762008c00f8591000200b42d8859909be303c1a68039007a021c1b28dc50896114419f8483027a084c05f85150f62094c01b8043000a011400c8b40807b00e421180230b2200b42d880f3176200742528d5501ea04f40e582128073303c1a685910b32137c2d884231762008c3d880f30206007c00082890166344c6e38633007200f400e80f5182232942258d4107aa098c12983e3073a011c002804b08fe1f2a025c7b1000a013429a847f009501362c385530eba195c31c87ad00b1011e35f804516720e1459f403d8b2216c401c8289181e0d342cc84df08462ec401187b10206007c000808706ca3714225833f0a2a120c01b803d00871f4c26185590f7100f63ad8005008a006432d40378eb61ec43628005121d00b62f3801f0265008e000859114e631840728423181e0ce40118492803f007c2c8800108460532011c0ad0cee355200fc423176209842c88c0f18c22f941ab80f3003e008c0008c0f06ae29cc2118c6117ca16446aa81290bce131c2c2802d003626cc38c8a1f1b1a04f409d85b104c2105415180270ffa00dc3f9804d0e7100b663080f300021ab416380a1005900de00d871913661fcc2078b35071a27c2011cc0f06ae108c5d8859100d21ab438c8c17032e113a00fccc701da009200bcacd1592116454d400f922e003c48d4015871a26fa007c63101d1000e48b8b9b0006008c488804f10f6138c04a400391e616cc03e80b7002a000c211844d001e156c031874f03aa007c086400f889a33d408680470e75000e2d9800300fa00540ba81cd00ae16cc03e80b7002a005c00784b7006e08ec0aa80d51b8201ec03f80430f21005e05b80168047008c01e40618d521b6a011c07d002a11dc036802280b714e42c680e912a219e2011c06100b603740308023006e2f544ba40639bb61d3c456804701aa00da027c07d1041000e03080b700fa0054001806300ca013c0338405068d000e0018311061e16046ee406380fa0054011803700c6141c01281810ef5018e42e877a8047008c031806680fb23cc02a802e809f0184027404b80961f92018ca951b21004e03e807900260d646958031069a020c47280811041020e009820281032f8c204826b0f99004e009891709d21ffa03ec5b11a5601f448a84e3121d01f62a5841506b213ac0cd407982b6245a03bc5b10ffd01d60c5891680e3115c1e1404f88e2013a033c473009d01961dc804e80c70eec027406182ba013a011c431009d00461f98010803b0074011400d801a071202fc317025d01762968820809b17045d640238046))) (q (ReplayFast.packedGroup 2 0x244400180748013001401a4007800a0004488800d1766303c3738d35069a245c6bf88e50a56062a000cc61000a000400b800d020a06f46a280ce800300145f1800701ae00040078103181e0d5c0048663095e0094312823b1ad2078c6a281de80130004003800f0206098406b8005123600242598b6b00d2) (q (ReplayFast.packedGroup 1 0xd345d98d3518c224440018cc7111e002c48d8d7f0989002e663823313ee09741ed851a8007002400080050ef62ecc607834d122201740028d350002) (ReplayFast.packedGroup 0 0x15802f0002001403c8001000e0024002877b181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20058 : (runProg 6 (evenMask 217) (s20058,get4 s20058 0) p20058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h48 h63 h64 h82 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u36 Z2247 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2253 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2259 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2260 36) 44) 48)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20058 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z981 28),Z6869,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2021 71),Z3570⟩,⟨⟨Z289,Z5370,Z289,Z289⟩,⟨(R u71 Z1171 71),Z7170,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2368 62),Z3884⟩,⟨⟨Z480,(R (R Z5626 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1472 u61 61),Z7604,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2719,(R (R (R Z4452 u32 32) u96 96) u115 115)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5832,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u36 Z1821 36),(R u121 Z2962 121),(R (R Z4857 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5245 u32 32) u60 60) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z6896,Z1032,Z1032⟩,(R u57 Z2102 57),Z3671⟩,⟨⟨(R u71 Z325 71),(R Z5415 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1227,Z7327,Z1227,Z1227⟩,(R u48 (R u44 Z2465 44) 48),Z4108⟩,⟨⟨Z520,(R Z5709 u42 42),Z520,Z520⟩,⟨Z1553,Z7672,Z1553,Z1553⟩,(R u62 Z2780 62),(R Z4548 u60 60)⟩,⟨⟨(R u71 Z742 71),Z6633,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1879,(R u62 Z3192 62),(R Z4898 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5281 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,Z6962,Z1073,Z1073⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3784⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z7456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2582,Z4210⟩,⟨⟨Z583,(R Z5744 u115 115),Z583,Z583⟩,⟨(R u65 Z1698 65),Z7795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2873 u115 115) u127 127),Z4680⟩,⟨⟨(R u1 Z814 1),(R Z6779 u82 82),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1921,Z3375,(R (R (R Z4981 u32 32) u42 42) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5314 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z7022,Z1129,Z1129⟩,(R Z2320 u61 61),Z3839⟩,⟨⟨(R u65 Z427 65),(R (R Z5604 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1347 28),(R Z7513 u82 82),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2667,(R Z4334 u43 43)⟩,⟨⟨Z641,(R (R (R Z5781 u42 42) u60 60) u115 115),Z641,Z641⟩,(R Z1759 u100 100),(R u128 Z2921 128),(R (R Z4782 u12 12) u60 60)⟩,⟨⟨Z942,Z6816,Z942,Z942⟩,(R Z1973 u118 118),Z3471,(R Z5042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5206 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z988 28),Z6883,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2030,Z3591⟩,⟨⟨Z293,(R Z5378 u42 42),Z293,Z293⟩,⟨Z1182,Z7225,Z1182,Z1182⟩,(R u63 (R u48 Z2411 48) 63),(R Z3988 u12 12)⟩,⟨⟨Z484,(R (R (R Z5630 u32 32) u60 60) u96 96),Z484,Z484⟩,⟨Z1490,Z7617,Z1490,Z1490⟩,(R Z2743 u61 61),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z5854 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1825 36),(R u62 (R u57 Z2972 57) 62),(R (R Z4865 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5262,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z6917,Z1049,Z1049⟩,(R u121 Z2119 121),Z3735⟩,⟨⟨(R u71 Z329 71),(R (R Z5437 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1233 u96 96),Z7350,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u57 Z2509 57),Z4136⟩,⟨⟨Z526,(R Z5714 u42 42),Z526,Z526⟩,⟨Z1591,Z7700,Z1591,Z1591⟩,(R u62 Z2787 62),(R Z4606 u43 43)⟩,⟨⟨(R u71 Z749 71),Z6716,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1898,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6973,Z1077,Z1077⟩,Z2235,Z3803⟩,⟨⟨(R u71 Z365 71),(R Z5532 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z7474,Z1288,Z1288⟩,(R (R Z2607 u118 118) u122 122),Z4240⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5750 u60 60),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z1704 65),Z7822,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2877 u115 115) u127 127),Z4710⟩,⟨⟨(R u65 Z851 65),(R Z6793 u82 82),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1925,Z3388,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5338 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z7030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2336,Z3868⟩,⟨⟨Z436,(R (R (R Z5609 u32 32) u42 42) u96 96),Z436,Z436⟩,⟨(R Z1389 u92 92),(R Z7537 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u36 Z2676 36),Z4407⟩,⟨⟨Z649,(R Z5790 u43 43),Z649,Z649⟩,(R Z1764 u100 100),(R u57 Z2937 57),(R (R (R Z4813 u12 12) u32 32) u96 96)⟩,⟨⟨Z954,Z6824,Z954,Z954⟩,Z1977,Z3505,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5236 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,(R Z6887 u82 82),Z1015,Z1015⟩,Z2059,Z3609⟩,⟨⟨Z298,(R Z5387 u43 43),Z298,Z298⟩,⟨Z1205,Z7264,Z1205,Z1205⟩,(R Z2449 u112 112),(R (R (R Z4000 u12 12) u32 32) u96 96)⟩,⟨⟨Z488,(R (R (R Z5641 u32 32) u60 60) u96 96),Z488,Z488⟩,⟨(R (R Z1498 u94 94) u125 125),Z7636,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2761,Z4522⟩,⟨⟨(R u7 Z716 7),(R Z5860 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1831 36),(R u121 Z3047 121),(R (R (R Z4874 u12 12) u43 43) u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5268 u42 42) u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z6926,Z1054,Z1054⟩,(R u121 Z2126 121),Z3756⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5441 u32 32) u60 60) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z7383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2541 121),(R Z4172 u115 115)⟩,⟨⟨Z540,(R Z5722 u43 43),Z540,Z540⟩,⟨(R (R Z1603 u96 96) u127 127),Z7771,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2825,Z4628⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6732,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1903,(R u128 (R u126 Z3301 126) 128),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,Z5300,Z184,Z184⟩,⟨Z1098,Z7002,Z1098,Z1098⟩,(R Z2239 u108 108),Z3809⟩,⟨⟨(R u71 Z369 71),(R Z5548 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1302 28),(R Z7490 u82 82),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4260⟩,⟨⟨Z620,(R Z5764 u42 42),Z620,Z620⟩,⟨(R u36 Z1728 36),Z7832,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R Z2899 u64 64),(R Z4734 u12 12)⟩,⟨⟨(R Z859 u82 82),(R Z6801 u82 82),(R Z859 u82 82),(R Z859 u82 82)⟩,Z1948,Z3427,Z5004⟩⟩,⟨⟨⟨Z263,(R (R Z5344 u32 32) u96 96),Z263,Z263⟩,⟨(R u7 Z1148 7),Z7063,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2345 u110 110) u125 125),Z3876⟩,⟨⟨Z469,(R (R (R Z5614 u32 32) u42 42) u96 96),Z469,Z469⟩,⟨Z1393,(R Z7565 u82 82),Z1393,Z1393⟩,(R u36 Z2685 36),(R (R (R Z4432 u32 32) u42 42) u96 96)⟩,⟨⟨Z653,(R (R Z5794 u43 43) u60 60),Z653,Z653⟩,Z1802,(R u57 Z2945 57),(R (R (R (R Z4829 u12 12) u32 32) u43 43) u96 96)⟩,⟨⟨(R Z968 u115 115),Z6851,(R Z968 u115 115),(R Z968 u115 115)⟩,(R u7 Z1996 7),Z3524,(R (R Z5075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5241 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z6892,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R Z2080 u112 112),Z3651⟩,⟨⟨(R u71 Z320 71),Z5405,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1215,Z7300,Z1215,Z1215⟩,(R u48 (R u44 Z2455 44) 48),(R Z4036 u12 12)⟩,⟨⟨(R Z514 u12 12),(R (R Z5647 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1510 62),Z7658,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2769 u118 118) u125 125),Z4538⟩,⟨⟨(R u71 Z733 71),Z6009,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u44 (R u36 Z1836 36) 44),(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5273 u42 42),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1064,Z6937,Z1064,Z1064⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3776⟩,⟨⟨(R u7 Z339 7),(R (R Z5501 u60 60) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z7398 u82 82),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2556 u115 115),Z4200⟩,⟨⟨Z545,(R Z5730 u60 60),Z545,Z545⟩,⟨(R u65 Z1689 65),Z7781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2836 63),Z4638⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z6761,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1911,Z3351,Z4955⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5305 u60 60) u115 115),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7008,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2310,Z3828⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5598 u32 32) u42 42) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z7499 u82 82),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,Z2632,Z4290⟩,⟨⟨Z631,(R Z5776 u42 42),Z631,Z631⟩,⟨Z1755,Z7848,Z1755,Z1755⟩,Z2910,(R Z4769 u12 12)⟩,⟨⟨Z917,Z6809,Z917,Z917⟩,Z1954,Z3455,(R Z5010 u60 60)⟩⟩,⟨⟨⟨Z270,(R (R Z5349 u32 32) u96 96),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z7092 u82 82),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2356 62),Z3880⟩,⟨⟨Z476,(R (R (R (R Z5620 u32 32) u43 43) u96 96) u115 115),Z476,Z476⟩,⟨Z1447,Z7581,Z1447,Z1447⟩,Z2710,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z676,(R Z5811 u43 43),Z676,Z676⟩,(R (R Z1816 u100 100) u115 115),(R u121 Z2955 121),(R (R (R Z4835 u12 12) u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),Z6858,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2013 71),Z3545,(R (R (R Z5118 u32 32) u43 43) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5152 u42 42) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z984 28),Z6875,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2022 71),Z3582⟩,⟨⟨Z290,(R Z5371 u60 60),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z7202 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,Z3885⟩,⟨⟨Z481,(R (R (R Z5627 u32 32) u96 96) u115 115),Z481,Z481⟩,⟨(R Z1473 u61 61),Z7612,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2735,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5833 u60 60),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u36 Z1822 36),(R u121 Z2963 121),(R (R (R Z4859 u12 12) u42 42) u43 43)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5258 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z6898,Z1044,Z1044⟩,(R u121 Z2112 121),Z3675⟩,⟨⟨(R u71 Z326 71),(R (R Z5432 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u96 96),Z7330,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u48 (R u44 Z2472 44) 48),Z4112⟩,⟨⟨Z522,(R Z5711 u42 42),Z522,Z522⟩,⟨(R u63 Z1566 63),Z7673,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2781 62),(R Z4558 u42 42)⟩,⟨⟨(R u71 Z745 71),Z6685,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1893,(R u62 Z3193 62),(R (R Z4899 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5282 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z6964,Z1074,Z1074⟩,Z2232,Z3787⟩,⟨⟨(R u71 Z362 71),(R (R Z5517 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z7458,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2585,Z4212⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5745 u60 60) u115 115),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z1700 65),Z7796,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2874 u115 115),Z4682⟩,⟨⟨(R u1 Z817 1),Z6780,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1922,Z3382,(R (R (R Z4982 u32 32) u43 43) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5325 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z7024,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2321 u61 61),Z3854⟩,⟨⟨(R u65 Z428 65),(R (R Z5605 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),(R Z7520 u82 82),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u36 Z2669 36),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z644,(R Z5783 u42 42),Z644,Z644⟩,(R Z1760 u100 100),(R u128 Z2922 128),(R (R (R Z4786 u12 12) u32 32) u96 96)⟩,⟨⟨Z944,Z6817,Z944,Z944⟩,(R (R Z1974 u110 110) u118 118),Z3500,(R Z5045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5209 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z990 28),Z6884,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u48 (R u36 Z2041 36) 48),Z3594⟩,⟨⟨Z294,(R (R Z5380 u42 42) u60 60),Z294,Z294⟩,⟨Z1195,Z7226,Z1195,Z1195⟩,Z2438,(R Z3992 u12 12)⟩,⟨⟨Z485,(R (R (R Z5638 u32 32) u96 96) u115 115),Z485,Z485⟩,⟨(R (R Z1495 u94 94) u125 125),Z7622,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2744 u61 61),(R (R (R Z4462 u32 32) u60 60) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R Z5855 u60 60) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u44 (R u36 Z1826 36) 44),Z3018,(R (R (R Z4866 u12 12) u42 42) u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5264,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1050,Z6920,Z1050,Z1050⟩,(R u121 Z2121 121),Z3738⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u96 96),Z7365,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 Z2512 57),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z529,(R (R Z5715 u42 42) u60 60),Z529,Z529⟩,⟨(R Z1600 u96 96),Z7726,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u62 Z2789 62),(R Z4607 u43 43)⟩,⟨⟨(R u71 Z751 71),Z6724,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1899,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4932 u115 115)⟩⟩,⟨⟨⟨Z141,Z5289,Z141,Z141⟩,⟨Z1079,Z6975,Z1079,Z1079⟩,(R Z2236 u108 108),Z3805⟩,⟨⟨(R u71 Z366 71),(R Z5543 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1290 28),Z7476,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4244⟩,⟨⟨Z599,(R (R Z5753 u42 42) u43 43),Z599,Z599⟩,⟨Z1706,Z7824,Z1706,Z1706⟩,Z2878,Z4711⟩,⟨⟨(R u65 Z853 65),(R Z6794 u82 82),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1928,Z3413,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5341 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z7035,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2339,Z3873⟩,⟨⟨Z440,(R (R (R Z5611 u32 32) u42 42) u96 96),Z440,Z440⟩,⟨(R Z1390 u92 92),(R Z7547 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u36 Z2678 36),Z4412⟩,⟨⟨Z650,(R (R Z5791 u43 43) u115 115),Z650,Z650⟩,Z1765,(R u57 Z2939 57),(R (R Z4824 u12 12) u60 60)⟩,⟨⟨Z964,Z6826,Z964,Z964⟩,(R u7 Z1981 7),Z3506,(R Z5063 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u92 92),Z6888,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z2072,Z3613⟩,⟨⟨(R u7 Z317 7),(R (R Z5388 u43 43) u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u32 32),Z7275,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2450 u112 112) u127 127),(R (R Z4012 u12 12) u42 42)⟩,⟨⟨Z490,(R (R (R Z5643 u32 32) u96 96) u115 115),Z490,Z490⟩,⟨(R Z1499 u125 125),Z7652,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2764,Z4524⟩,⟨⟨(R u7 Z719 7),(R (R Z5864 u60 60) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u44 (R u36 Z1832 36) 44),(R u121 Z3048 121),(R Z4880 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5269 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,Z6927,Z1056,Z1056⟩,(R u121 Z2128 121),Z3759⟩,⟨⟨(R u7 Z335 7),(R Z5454 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z7389,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2542 121),Z4176⟩,⟨⟨Z541,(R (R Z5723 u43 43) u60 60),Z541,Z541⟩,⟨(R (R Z1604 u96 96) u127 127),Z7775,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2826,(R Z4632 u115 115)⟩,⟨⟨Z785,Z6733,Z785,Z785⟩,Z1905,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z4947 u115 115)⟩⟩,⟨⟨⟨Z188,(R Z5301 u60 60),Z188,Z188⟩,⟨Z1101,Z7003,Z1101,Z1101⟩,(R Z2240 u108 108),Z3823⟩,⟨⟨(R u71 Z370 71),(R (R Z5549 u42 42) u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1313,(R Z7492 u82 82),Z1313,Z1313⟩,Z2619,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z626,(R Z5765 u42 42),Z626,Z626⟩,⟨Z1743,Z7834,Z1743,Z1743⟩,(R Z2900 u64 64),(R (R (R Z4738 u12 12) u32 32) u96 96)⟩,⟨⟨Z875,(R Z6803 u82 82),Z875,Z875⟩,Z1949,Z3443,Z5006⟩⟩,⟨⟨⟨Z267,(R (R Z5346 u32 32) u96 96),Z267,Z267⟩,⟨(R u7 Z1149 7),Z7073,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2346 u110 110) u125 125),Z3877⟩,⟨⟨Z470,(R (R (R (R Z5615 u32 32) u42 42) u60 60) u96 96),Z470,Z470⟩,⟨(R u28 Z1396 28),Z7571,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2703,(R (R (R Z4434 u32 32) u43 43) u96 96)⟩,⟨⟨Z654,(R Z5803 u43 43),Z654,Z654⟩,(R Z1813 u100 100),(R u57 Z2946 57),(R (R (R Z4832 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z969 u115 115),Z6853,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u71 Z2007 71),Z3528,(R (R Z5089 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1021 u92 92),Z6893,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z2081 u100 100) u112 112),Z3661⟩,⟨⟨(R u71 Z321 71),(R Z5406 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1220,Z7302,Z1220,Z1220⟩,(R u48 Z2456 48),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5648 u32 32) u60 60) u96 96),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u62 Z1518 62),Z7659,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2770 u118 118) u125 125),Z4540⟩,⟨⟨(R u71 Z736 71),Z6457,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u44 (R u36 Z1838 36) 44),(R u62 Z3189 62),(R (R Z4892 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5274 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z6939,Z1067,Z1067⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3778⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),(R Z7408 u82 82),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2560,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z573,Z5739,Z573,Z573⟩,⟨(R u65 Z1692 65),Z7785,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2854,Z4640⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6764,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1914,Z3353,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5307,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7016,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2316 u61 61),Z3829⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5599 u32 32) u43 43) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z7503 u82 82),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,Z2634,(R Z4308 u60 60)⟩,⟨⟨Z632,(R (R Z5777 u42 42) u60 60),Z632,Z632⟩,⟨Z1756,Z7852,Z1756,Z1756⟩,(R u128 Z2912 128),(R Z4770 u12 12)⟩,⟨⟨Z926,Z6811,Z926,Z926⟩,Z1957,Z3456,(R Z5013 u42 42)⟩⟩,⟨⟨⟨Z286,(R (R (R Z5350 u32 32) u60 60) u96 96),Z286,Z286⟩,⟨(R u71 Z1165 71),Z7105,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2358 62),Z3881⟩,⟨⟨Z477,(R (R (R Z5621 u32 32) u43 43) u96 96),Z477,Z477⟩,⟨Z1461,Z7586,Z1461,Z1461⟩,(R (R Z2713 u100 100) u115 115),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z677,(R (R Z5814 u43 43) u60 60),Z677,Z677⟩,(R Z1817 u115 115),(R u121 Z2956 121),(R (R (R (R Z4836 u12 12) u32 32) u60 60) u96 96)⟩,⟨⟨(R u28 Z975 28),Z6864,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2016 71),Z3546,(R (R Z5119 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5162 u43 43),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z985 28),Z6876,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2023 71),Z3585⟩,⟨⟨Z291,(R Z5374 u42 42),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z7206 u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 (R u48 Z2404 48) 63),Z3886⟩,⟨⟨Z482,(R (R Z5628 u32 32) u96 96),Z482,Z482⟩,⟨Z1484,Z7613,Z1484,Z1484⟩,(R Z2740 u61 61),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5835 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u44 (R u36 Z1823 36) 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4860 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5259 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z6899,Z1046,Z1046⟩,(R u121 Z2115 121),Z3677⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5433 u32 32) u42 42) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1231,Z7338,Z1231,Z1231⟩,(R (R u48 Z2478 48) u64 64),(R Z4116 u60 60)⟩,⟨⟨Z523,(R (R Z5712 u42 42) u115 115),Z523,Z523⟩,⟨(R Z1574 u32 32),Z7679,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u62 Z2783 62),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u71 Z746 71),Z6713,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1894,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5283 u43 43) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z6965,Z1075,Z1075⟩,Z2233,Z3789⟩,⟨⟨(R u71 Z363 71),(R (R Z5518 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z7460,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2586,(R Z4220 u43 43)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5747,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1701 65),Z7798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2875 u127 127),(R Z4696 u115 115)⟩,⟨⟨(R u1 Z823 1),Z6786,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1923,Z3384,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5327 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z7026,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2332,Z3861⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5606 u32 32) u60 60) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1351 28),(R Z7534 u82 82),(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u36 Z2672 36),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z646,(R (R Z5784 u42 42) u60 60),Z646,Z646⟩,(R Z1761 u100 100),(R u128 Z2924 128),(R (R Z4790 u12 12) u43 43)⟩,⟨⟨Z945,Z6822,Z945,Z945⟩,(R (R Z1975 u110 110) u118 118),Z3501,(R Z5047 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5222 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z6885,Z1003,Z1003⟩,(R u48 Z2044 48),Z3595⟩,⟨⟨Z295,(R Z5382 u43 43),Z295,Z295⟩,⟨(R Z1203 u32 32),Z7262,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2440,(R Z3996 u12 12)⟩,⟨⟨Z486,(R (R Z5639 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1496 u94 94) u125 125),Z7626,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2745 u61 61),(R (R (R Z4463 u32 32) u60 60) u96 96)⟩,⟨⟨(R u7 Z713 7),Z5857,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u44 (R u36 Z1827 36) 44),(R u63 (R u57 Z3029 57) 63),(R (R Z4868 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5265,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z6923,Z1051,Z1051⟩,(R u121 Z2123 121),Z3739⟩,⟨⟨(R u71 Z331 71),(R (R Z5439 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z7367,Z1235,Z1235⟩,(R u57 Z2518 57),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z535,(R Z5717 u43 43),Z535,Z535⟩,⟨(R (R Z1601 u96 96) u127 127),Z7769,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u62 Z2790 62),(R Z4612 u43 43)⟩,⟨⟨Z754,Z6725,Z754,Z754⟩,Z1900,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4933⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5290 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,Z6976,Z1082,Z1082⟩,(R Z2237 u108 108),Z3806⟩,⟨⟨(R u71 Z367 71),(R Z5545 u42 42),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1291 28),Z7480,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2610 u82 82) u122 122),(R Z4248 u60 60)⟩,⟨⟨Z609,(R (R (R Z5759 u42 42) u43 43) u60 60),Z609,Z609⟩,⟨Z1712,Z7825,Z1712,Z1712⟩,Z2884,Z4712⟩,⟨⟨(R u65 Z854 65),(R Z6795 u82 82),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1935,Z3422,(R (R (R Z4989 u32 32) u60 60) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z7059,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2342 u110 110) u125 125),Z3874⟩,⟨⟨(R (R Z466 u12 12) u42 42),(R (R (R (R Z5612 u32 32) u42 42) u96 96) u115 115),(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,⟨(R Z1391 u92 92),(R Z7558 u82 82),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2679,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z651,(R Z5792 u43 43),Z651,Z651⟩,(R u36 Z1771 36),(R u57 Z2940 57),(R (R (R Z4827 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z966 u115 115),Z6848,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u7 Z1986 7),Z3517,(R Z5064 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5238 u32 32) u43 43) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u82 82) u92 92),Z6889,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R (R Z2077 u100 100) u112 112),Z3620⟩,⟨⟨(R u71 Z318 71),(R Z5395 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1209,Z7291,Z1209,Z1209⟩,(R (R Z2451 u112 112) u127 127),(R Z4020 u12 12)⟩,⟨⟨Z491,(R (R (R Z5644 u32 32) u96 96) u115 115),Z491,Z491⟩,⟨(R u62 Z1507 62),Z7655,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2766 u118 118) u125 125),Z4532⟩,⟨⟨(R u7 Z722 7),(R (R Z5866 u60 60) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u44 (R u36 Z1833 36) 44),(R u121 Z3060 121),(R (R Z4881 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5271 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z6929,Z1058,Z1058⟩,Z2131,Z3763⟩,⟨⟨(R u7 Z336 7),(R Z5467 u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z7391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2550 121),Z4180⟩,⟨⟨Z543,(R Z5727 u115 115),Z543,Z543⟩,⟨(R u1 Z1663 1),Z7777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2827 63),Z4634⟩,⟨⟨Z795,Z6751,Z795,Z795⟩,Z1908,Z3326,(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5303 u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1105,Z7004,Z1105,Z1105⟩,Z2241,Z3826⟩,⟨⟨(R u1 Z398 1),(R (R Z5579 u60 60) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z7496 u82 82),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2620,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z628,(R (R Z5774 u42 42) u115 115),Z628,Z628⟩,⟨Z1744,Z7841,Z1744,Z1744⟩,(R Z2904 u64 64),(R Z4743 u12 12)⟩,⟨⟨Z879,(R Z6804 u82 82),Z879,Z879⟩,Z1950,Z3445,Z5008⟩⟩,⟨⟨⟨Z268,(R (R (R Z5347 u32 32) u96 96) u115 115),Z268,Z268⟩,⟨(R u71 Z1158 71),Z7075,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2347 u125 125),Z3878⟩,⟨⟨Z472,(R (R (R Z5617 u32 32) u43 43) u96 96),Z472,Z472⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z7577,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,Z2705,(R (R (R Z4435 u32 32) u43 43) u96 96)⟩,⟨⟨Z657,(R (R Z5807 u43 43) u115 115),Z657,Z657⟩,(R (R Z1814 u100 100) u115 115),(R u57 Z2947 57),(R (R (R (R Z4833 u12 12) u32 32) u96 96) u115 115)⟩,⟨⟨Z970,Z6855,Z970,Z970⟩,(R u71 Z2010 71),Z3531,(R (R Z5102 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5243 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1022 u82 82) u92 92),Z6894,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R (R Z2082 u100 100) u112 112),Z3663⟩,⟨⟨(R u71 Z322 71),(R (R Z5410 u60 60) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1221,(R Z7317 u82 82),Z1221,Z1221⟩,(R u48 (R u44 Z2459 44) 48),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z5650 u32 32) u60 60) u96 96),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u62 Z1519 62),Z7667,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u62 Z2774 62),Z4542⟩,⟨⟨(R u71 Z739 71),Z6529,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1871,(R u62 Z3190 62),(R (R Z4894 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5275 u42 42) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z6941,Z1070,Z1070⟩,(R (R Z2186 u108 108) u122 122),Z3780⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5512 u32 32) u43 43) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z7421,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2570,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z574,Z5740,Z574,Z574⟩,⟨(R u65 Z1694 65),Z7788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2855,Z4678⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z6772,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z1919,Z3372,(R Z4977 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z5308 u60 60),Z194,Z194⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z7017,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R Z2318 u61 61),Z3830⟩,⟨⟨(R u65 Z422 65),(R (R Z5600 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z7505 u82 82),Z1341,Z1341⟩,Z2635,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z635,(R (R Z5779 u42 42) u115 115),Z635,Z635⟩,Z1757,(R u128 Z2913 128),(R (R (R Z4771 u12 12) u32 32) u96 96)⟩,⟨⟨Z938,Z6813,Z938,Z938⟩,Z1963,Z3458,(R Z5015 u42 42)⟩⟩,⟨⟨⟨Z287,(R Z5363 u42 42),Z287,Z287⟩,⟨(R u71 Z1167 71),Z7106,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u48 Z2362 48) 62),Z3882⟩,⟨⟨Z478,(R (R (R Z5622 u32 32) u43 43) u96 96),Z478,Z478⟩,⟨(R Z1469 u61 61),Z7587,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2715 u100 100) u115 115),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z680,(R Z5826 u60 60),Z680,Z680⟩,(R u36 Z1819 36),(R u121 Z2957 121),(R (R Z4849 u12 12) u42 42)⟩,⟨⟨(R u28 Z978 28),Z6867,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2018 71),Z3547,(R (R Z5124 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5195 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z987 28),Z6877,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2024,Z3589⟩,⟨⟨Z292,(R (R Z5377 u42 42) u115 115),Z292,Z292⟩,⟨(R u71 Z1175 71),Z7216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u48 Z2405 48),(R Z3976 u12 12)⟩,⟨⟨Z483,(R (R Z5629 u32 32) u96 96),Z483,Z483⟩,⟨Z1487,Z7615,Z1487,Z1487⟩,(R Z2741 u61 61),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5853 u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1824 36),(R u62 (R u57 Z2970 57) 62),(R (R (R Z4863 u12 12) u42 42) u115 115)⟩⟩,⟨⟨⟨Z35,Z5260,Z35,Z35⟩,⟨Z1047,Z6900,Z1047,Z1047⟩,(R u121 Z2117 121),Z3733⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5434 u32 32) u43 43) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u96 96),Z7340,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2507,Z4124⟩,⟨⟨Z525,(R Z5713 u42 42),Z525,Z525⟩,⟨Z1590,Z7681,Z1590,Z1590⟩,(R u62 Z2786 62),(R Z4591 u43 43)⟩,⟨⟨(R u71 Z748 71),Z6715,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1895,(R u63 Z3231 63),Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5287 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6968,Z1076,Z1076⟩,Z2234,Z3801⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5519 u32 32) u60 60) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1282,Z7469,Z1282,Z1282⟩,Z2589,Z4224⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5748 u60 60),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1703 65),Z7811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2876 u115 115) u127 127),(R Z4700 u115 115)⟩,⟨⟨(R u65 Z849 65),Z6788,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1924,Z3385,(R (R (R Z4986 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5334,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z7028,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2334,Z3866⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5608 u32 32) u42 42) u43 43) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),(R Z7536 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2673,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z647,(R (R Z5786 u42 42) u60 60),Z647,Z647⟩,(R Z1762 u100 100),(R Z2927 u118 118),(R (R (R Z4800 u12 12) u32 32) u96 96)⟩,⟨⟨Z948,Z6823,Z948,Z948⟩,(R (R Z1976 u110 110) u118 118),Z3503,(R Z5048 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5233 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z6886,Z1006,Z1006⟩,(R u48 (R u36 Z2047 36) 48),Z3596⟩,⟨⟨Z296,(R Z5386 u43 43),Z296,Z296⟩,⟨(R Z1204 u32 32),Z7263,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R (R Z2448 u112 112) u127 127),(R (R (R Z3999 u12 12) u32 32) u96 96)⟩,⟨⟨Z487,(R (R Z5640 u32 32) u96 96),Z487,Z487⟩,⟨(R (R Z1497 u94 94) u125 125),Z7634,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2758,(R (R (R Z4464 u32 32) u60 60) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z5858 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u44 (R u36 Z1829 36) 44),(R u63 (R u57 Z3031 57) 63),(R (R (R Z4871 u12 12) u43 43) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5266 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,Z6925,Z1053,Z1053⟩,(R u121 Z2125 121),Z3741⟩,⟨⟨(R u71 Z332 71),(R (R Z5440 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z7378,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2538 121),Z4168⟩,⟨⟨Z538,(R Z5721 u43 43),Z538,Z538⟩,⟨(R (R Z1602 u96 96) u127 127),Z7770,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u62 Z2792 62),(R (R Z4616 u43 43) u60 60)⟩,⟨⟨Z758,Z6726,Z758,Z758⟩,Z1902,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4935 u60 60)⟩⟩,⟨⟨⟨Z181,Z5299,Z181,Z181⟩,⟨Z1088,Z6983,Z1088,Z1088⟩,(R Z2238 u108 108),Z3808⟩,⟨⟨(R u71 Z368 71),(R (R Z5546 u42 42) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1299 28),Z7482,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4255⟩,⟨⟨Z615,(R Z5762 u42 42),Z615,Z615⟩,⟨(R u36 Z1724 36),Z7826,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2888,(R Z4713 u60 60)⟩,⟨⟨(R u65 Z856 65),(R Z6799 u82 82),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1945,Z3425,(R Z5002 u42 42)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5343 u32 32) u43 43) u96 96),Z247,Z247⟩,⟨(R u7 Z1146 7),Z7061,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2344 u110 110) u125 125),Z3875⟩,⟨⟨Z467,(R (R (R Z5613 u32 32) u42 42) u96 96),Z467,Z467⟩,⟨(R Z1392 u92 92),(R Z7564 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u36 Z2682 36),(R (R (R Z4431 u32 32) u42 42) u96 96)⟩,⟨⟨Z652,(R Z5793 u43 43),Z652,Z652⟩,(R Z1791 u43 43),(R u57 Z2941 57),(R (R (R (R Z4828 u12 12) u32 32) u42 42) u96 96)⟩,⟨⟨(R Z967 u115 115),Z6849,(R Z967 u115 115),(R Z967 u115 115)⟩,(R u7 Z1993 7),Z3519,(R Z5071 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5239 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1019 u82 82),Z6890,(R Z1019 u82 82),(R Z1019 u82 82)⟩,(R (R Z2078 u100 100) u112 112),Z3649⟩,⟨⟨(R u71 Z319 71),Z5404,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z7298,Z1212,Z1212⟩,(R (R Z2452 u112 112) u127 127),(R Z4033 u12 12)⟩,⟨⟨Z492,(R (R (R (R Z5645 u32 32) u60 60) u96 96) u115 115),Z492,Z492⟩,⟨(R u62 Z1509 62),Z7657,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2767 u118 118) u125 125),(R Z4536 u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z5869 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u44 (R u36 Z1835 36) 44),(R u128 Z3102 128),(R Z4890 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5272 u42 42) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,Z6931,Z1060,Z1060⟩,Z2171,Z3775⟩,⟨⟨(R u7 Z338 7),(R Z5470 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z7396,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2551 121),Z4192⟩,⟨⟨Z544,Z5728,Z544,Z544⟩,⟨(R u1 Z1666 1),Z7779,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2830 63),Z4636⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z6753,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1909,Z3335,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5304 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1123 u82 82) u94 94),Z7006,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2295,Z3827⟩,⟨⟨(R u65 Z415 65),(R Z5582 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7498 u82 82),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2623,(R Z4280 u43 43)⟩,⟨⟨Z629,(R Z5775 u42 42),Z629,Z629⟩,⟨Z1746,Z7847,Z1746,Z1746⟩,(R u128 Z2909 128),(R (R (R Z4755 u12 12) u32 32) u96 96)⟩,⟨⟨Z882,Z6807,Z882,Z882⟩,Z1951,Z3451,Z5009⟩⟩,⟨⟨⟨Z269,(R (R Z5348 u32 32) u96 96),Z269,Z269⟩,⟨(R u71 Z1161 71),Z7077,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u48 Z2351 48) 62),Z3879⟩,⟨⟨Z473,(R (R (R Z5619 u32 32) u43 43) u96 96),Z473,Z473⟩,⟨(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60),Z7579,(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60),(R (R (R u28 (R Z1419 u12 12) 28) u32 32) u60 60)⟩,Z2707,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z663,(R (R (R Z5809 u43 43) u60 60) u115 115),Z663,Z663⟩,(R (R Z1815 u100 100) u115 115),(R (R u57 Z2948 57) u61 61),(R (R (R Z4834 u12 12) u32 32) u96 96)⟩,⟨⟨Z971,Z6856,Z971,Z971⟩,(R u71 Z2012 71),Z3534,(R (R (R Z5117 u32 32) u42 42) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5244 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z6895,Z1023,Z1023⟩,Z2083,Z3668⟩,⟨⟨(R u71 Z324 71),Z5412,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,Z7325,Z1224,Z1224⟩,(R u48 (R u44 Z2461 44) 48),Z4092⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5708 u42 42) u43 43),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u62 Z1520 62),Z7668,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2777 62),Z4544⟩,⟨⟨(R u71 Z740 71),Z6589,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1873,(R u62 Z3191 62),(R (R Z4895 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5277 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z6950 u82 82),Z1072,Z1072⟩,(R (R Z2187 u110 110) u122 122),Z3783⟩,⟨⟨(R u7 Z344 7),(R (R Z5515 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z7425,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2581,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z577,(R Z5741 u60 60),Z577,Z577⟩,⟨(R u65 Z1695 65),Z7790,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2872 u115 115) u127 127),Z4679⟩,⟨⟨Z811,Z6774,Z811,Z811⟩,Z1920,Z3373,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5310 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z7019,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R Z2319 u61 61),Z3833⟩,⟨⟨(R u65 Z424 65),(R (R Z5602 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1346 28),(R Z7507 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2666,(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z637,(R (R Z5780 u42 42) u115 115),Z637,Z637⟩,Z1758,Z2914,(R Z4776 u12 12)⟩,⟨⟨Z940,Z6815,Z940,Z940⟩,(R (R Z1971 u110 110) u118 118),Z3469,(R Z5034 u60 60)⟩⟩,⟨⟨⟨Z288,Z5365,Z288,Z288⟩,⟨(R u71 Z1169 71),Z7125,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 (R u48 Z2364 48) 62),Z3883⟩,⟨⟨Z479,(R (R (R (R Z5623 u32 32) u43 43) u60 60) u96 96),Z479,Z479⟩,⟨(R Z1470 u61 61),Z7603,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2717 u100 100) u115 115),(R (R (R Z4451 u32 32) u96 96) u115 115)⟩,⟨⟨Z683,(R (R Z5830 u60 60) u115 115),Z683,Z683⟩,(R u44 (R u36 Z1820 36) 44),(R u121 Z2961 121),(R Z4856 u12 12)⟩,⟨⟨(R u28 Z979 28),Z6868,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u71 Z2019 71),Z3566,(R (R (R Z5125 u32 32) u60 60) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20058 ok20058)
