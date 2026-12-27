import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35097 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 92369446043676) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 99517145063587) (lf 11006861348) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 130853293113386) (lf 5436399625) (lf 5436399625)) (lf 1957999)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 107761266884616) (lf 129205167038635) (lf 129205167038635)) (lf 6510223377) (lf 8523800679)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 96766955749396) (lf 1466419) (lf 1466419)) (lf 53332287348821) (lf 3178801)) (node (node (lf 2214846491) (lf 125358016593996) (lf 2214846491) (lf 2214846491)) (node (lf 1482909) (lf 855771896036704288) (lf 1482909) (lf 1482909)) (lf 15101313232) (lf 3408241))) (node (node (node (lf 13221568645) (lf 128653330300956) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 13959651408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314784459) (lf 7305793463174249873470) (lf 129207314784459) (lf 129207314784459)) (lf 140203907735759)) (node (node (lf 1812127763) (lf 9371999926323713490988) (lf 1812127763) (lf 1812127763)) (node (lf 1351106279510409228) (lf 6272568601973985820684) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6107603027) (lf 14093884496544365527102)) (node (node (lf 5972893717) (lf 8412670162993851039802) (lf 5972893717) (lf 5972893717)) (node (lf 3557187605) (lf 7010483406417541988374) (lf 3557187605) (lf 3557187605)) (lf 122610245066907) (lf 3408201)) (node (node (lf 14966841503) (lf 128657088397396) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196298414) (lf 765702102512386084) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15369789603) (lf 3473789))) (node (node (node (lf 92368641532036) (lf 139648446742556) (lf 92368641532036) (lf 92368641532036)) (node (lf 1035927981128999074) (lf 5903633718300100444168) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1495239061920104460) (lf 130854635290686) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856716849)) (node (node (lf 46732801187861) (lf 8633995059783214399540) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 765688908372852748) (lf 3154468903) (lf 3154468903)) (lf 46734814781461) (lf 3195149)) (node (node (lf 50031738740763) (lf 128656551526476) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 104463671476246) (lf 105015642742935) (lf 105015642742935)) (lf 105784551419033653416149022) (lf 3473751)) (node (node (lf 88521223381137) (lf 139652607492186) (lf 88521223381137) (lf 88521223381137)) (node (lf 5704884293) (lf 122056797306916) (lf 5704884293) (lf 5704884293)) (lf 125909249589412) (lf 92369177608216))) (node (node (node (lf 918828892453732493) (lf 131952670539816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 6494019600652427411464) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448523) (lf 936859779073704010) (lf 14027448523) (lf 14027448523)) (lf 974931)) (node (node (lf 6641530511650192507012) (lf 126455917625396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688749) (lf 936825694213242892) (lf 62125695688749) (lf 62125695688749)) (lf 48934106488855) (lf 3490077)) (node (node (lf 18143888236565) (lf 1835104) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 7231979445490303877146) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140202699579599) (lf 3391845)) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839556) (lf 11140792358) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1071983720075411622) (lf 8043744270026546003992)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 936845487368699952) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973254153) (lf 7305793455477668479024) (lf 5973254153) (lf 5973254153)) (lf 62129856897103)) (node (node (lf 10805715085) (lf 116559775957036) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 108860778528776) (lf 837765199746654370) (lf 837765199746654370)) (lf 132506252353743) (lf 7986798647)) (node (node (lf 819742003801809042) (lf 128655075131446) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12282405043) (lf 104463537258516) (lf 12282405043) (lf 12282405043)) (lf 53332287348761) (lf 3506485)) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 891800693055733792) (lf 34638576148527) (lf 34638576148527)) (lf 15101198496) (lf 3359091))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012546469922) (lf 6051162634893771505672) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 129207314768067) (lf 107764890763326) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994799)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 7674521151578461880332) (lf 11611234469) (lf 11611234469)) (lf 5839151123) (lf 17114579134)) (node (node (lf 88520954929301) (lf 119859250413626) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170901) (lf 8191093041535610290198) (lf 12148170901) (lf 12148170901)) (lf 122060489244826) (lf 3440973)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371806279240076607646) (lf 792723700276658212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15772442819) (lf 3383707))) (node (node (node (lf 9887652997286160605188) (lf 100066832859176) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26940786663461) (lf 720650713075810312) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 936856480538820676) (lf 114912724082829) (lf 114912724082829)) (lf 202317723467824)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 792710506137124876) (lf 7449600047) (lf 7449600047)) (lf 102762974708232082422267924) (lf 3244303)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 999881586957287446) (lf 104465886920854) (lf 104465886920854)) (lf 140202833862875) (lf 3440987)) (node (node (lf 725166411895472272) (lf 8634112177562782056544) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747289283) (lf 7231979452087373643814) (lf 117111747289283) (lf 117111747289283)) (lf 13208400242012121219142) (lf 100065759117336))) (node (node (node (lf 1302673) (lf 8633886968994110799916) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 7674638242969750470664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 122059750096976) (lf 13893198023) (lf 13893198023)) (lf 1007667)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 122055186694156) (lf 97318524526761) (lf 97318524526761)) (lf 103367511405016791359471638) (lf 3244321)) (node (node (lf 1279039888305635348) (lf 139653278580836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325083) (lf 107762474844186) (lf 12819325083) (lf 12819325083)) (lf 9371954918371161194654) (lf 3539301)) (node (node (lf 12013887651) (lf 139653681234026) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 96768432144426) (lf 127007486173379) (lf 127007486173379)) (lf 13355992209000575549514) (lf 8265123213309972791320)))) (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 104461859749950) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663051) (lf 891809489148756016) (lf 1663051) (lf 1663051)) (lf 69826438291503)) (node (node (lf 11879456905) (lf 8412724198492798189612) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 999873890375893000) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132506252353681) (lf 1007707)) (node (node (lf 963870386419851410) (lf 125356808634426) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12550856883) (lf 108861583835156) (lf 12550856883) (lf 12550856883)) (lf 5973385241) (lf 3309881)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 999887084515426336) (lf 105015911309487) (lf 105015911309487)) (lf 6778806339) (lf 3252619))) (node (node (node (lf 1122313) (lf 8634085118581622439964) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 7305541231908302716936) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173263995074) (lf 8191246185913173721150) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 140203773452463)) (node (node (lf 12013756563) (lf 123157382692916) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 84671790792716) (lf 97318390243469) (lf 97318390243469)) (lf 14295916691) (lf 3293443)) (node (node (lf 720660063086346376) (lf 8855464078357723643962) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 91269531746326) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3391829)) (node (node (lf 10625473221738958618640) (lf 131955757547606) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235326147) (lf 107763145932836) (lf 15235326147) (lf 15235326147)) (lf 55531981545509) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 112161460944936) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 7231862342004387381256) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 130855037943876) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507124760752)) (node (node (lf 86321931657349) (lf 119858847760436) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 8191210129628363997196) (lf 16040468655) (lf 16040468655)) (lf 14295908548) (lf 3211543)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691323417) (lf 720660608680460314) (lf 3691323417) (lf 3691323417)) (lf 123710025162911) (lf 3277151)) (node (node (lf 1008894837687255184) (lf 139653010145376) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 117111747289221) (lf 104464745218086) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 125354526933016))) (node (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 7305766411889671651336) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 130856782774366) (lf 16040714439) (lf 16040714439)) (lf 111830139851395718072385586)) (node (node (lf 10256632915856673923090) (lf 126456051843126) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132503030833321) (lf 675621313871790100) (lf 132503030833321) (lf 132503030833321)) (lf 122609976631447) (lf 3211559)) (node (node (lf 88521223397517) (lf 1966192) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 738678305724858400) (lf 105015911276715) (lf 105015911276715)) (lf 1843297) (lf 3457383)) (node (node (lf 29139809902627) (lf 738667312957390860) (lf 29139809902627) (lf 29139809902627)) (node (lf 126457663250626) (lf 104465013653546) (lf 126457663250626) (lf 126457663250626)) (lf 131407411962059) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 108859906261062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 120410416455883) (lf 114361021104176) (lf 120410416455883) (lf 120410416455883)) (lf 132507192090799)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 24741897609229) (lf 7010429357724455305228) (lf 24741897609229) (lf 24741897609229)) (lf 1080987069898670224) (lf 69826438225983)) (node (node (lf 1677910025) (lf 8412634134196832010298) (lf 1677910025) (lf 1677910025)) (node (lf 12550824083) (lf 1071938082557329428) (lf 12550824083) (lf 12550824083)) (lf 12765696389844703002650) (lf 3506491)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 8191102056431446442020) (lf 140200551866527) (lf 140200551866527)) (lf 6913024035) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298467) (lf 5534689829625983565832) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 8781587032269226901566) (lf 44535388921869) (lf 44535388921869)) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 1474612) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 7010501415318493364236) (lf 3288719403) (lf 3288719403)) (lf 14698569923) (lf 3227913)) (node (node (lf 87971199107208) (lf 9371999934020294885434) (lf 87971199107208) (lf 87971199107208)) (node (lf 30239992635415) (lf 7453340372176197894166) (lf 30239992635415) (lf 30239992635415)) (lf 69825498701911) (lf 3539285)) (node (node (lf 10625756950164750401552) (lf 126458467762266) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161633475) (lf 8191291207615796346916) (lf 14161633475) (lf 14161633475)) (lf 1603345245796859940) (lf 8264843990133075312664))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 7305658325498614562824) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 999907975236354118) (lf 6376005711) (lf 6376005711)) (lf 958563)) (node (node (lf 117110136316053) (lf 8634103146174271488052) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 107761535320076) (lf 12819226791) (lf 12819226791)) (lf 14295793812) (lf 3277083)) (node (node (lf 981886983952629915) (lf 125358956118106) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 171527438139416) (lf 765696604954247194) (lf 171527438139416) (lf 171527438139416)) (lf 140202699612375) (lf 3440993)) (node (node (lf 2886000675) (lf 9371999957110039068772) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 8191246172719034187814) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857387704518) (lf 8265060162915189489688))) (node (node (node (lf 2214731789) (lf 119858310889516) (lf 2214731789) (lf 2214731789)) (node (lf 96218878664867) (lf 7305793433487435923464) (lf 96218878664867) (lf 96218878664867)) (lf 6510223437) (lf 15168323762)) (node (node (lf 118207768879251) (lf 8486457137089800208438) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961229026328744) (lf 7010483405318030360596) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 122060220809366) (lf 3260715)) (node (node (lf 88521223348365) (lf 117661435084876) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 96767761055776) (lf 1532085) (lf 1532085)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 55528894341157) (lf 81372115566612) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399685) (lf 891806190613872682) (lf 5436399685) (lf 5436399685)) (lf 130857656139946) (lf 128653061865496))))) (node (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 792724801734443046) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973270537) (lf 855780692129726512) (lf 5973270537) (lf 5973270537)) (lf 62129856929895)) (node (node (lf 5436088337) (lf 8412634126500250615852) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 7674737322161552801800) (lf 129204361715875) (lf 129204361715875)) (lf 7583965201) (lf 8523800663)) (node (node (lf 118208171532435) (lf 8855464076158700388406) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 7231979442191768993812) (lf 3691421747) (lf 3691421747)) (lf 5973401685) (lf 3391797)) (node (node (lf 2214846487) (lf 9371972922318135263308) (lf 2214846487) (lf 2214846487)) (node (lf 1417373) (lf 104464342564896) (lf 1417373) (lf 1417373)) (lf 15101313184) (lf 3441009))) (node (node (node (lf 10000375941) (lf 1277980) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 1071971068376105040) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 120410416439491) (lf 7453367415764194721854) (lf 120410416439491) (lf 120410416439491)) (lf 140203907735727)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 6493929530858903093260) (lf 97318390292645) (lf 97318390292645)) (lf 5704933443) (lf 140203773386943)) (node (node (lf 2214797321) (lf 116560715481146) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 720658409657204758) (lf 3557072917) (lf 3557072917)) (lf 122610245001371) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 131955623329876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196298398) (lf 93469494558756) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15772475619) (lf 3506557))) (node (node (node (lf 92369178402948) (lf 94569274638376) (lf 92369178402948) (lf 92369178402948)) (node (lf 1035927981531660455) (lf 7010438362724686807048) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1495237412451287052) (lf 7674737355146901635140) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723713616)) (node (node (lf 46732801122309) (lf 112162266251316) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 93467883945996) (lf 4228243499) (lf 4228243499)) (lf 48933972254741) (lf 3244301)) (node (node (lf 10404224882845128286226) (lf 1671244) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465887019174) (lf 7453367393773962166294) (lf 104465887019174) (lf 104465887019174)) (lf 105785658223678075989245982) (lf 3490135)) (node (node (lf 123705863938201) (lf 8634103170363527299168) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778626117) (lf 130852890460196) (lf 6778626117) (lf 6778626117)) (lf 15369535652) (lf 94568200896536))) (node (node (node (lf 918828892453707908) (lf 139649252048936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 7010555456314998652936) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 130855440597066) (lf 14027448519) (lf 14027448519)) (lf 974899)) (node (node (lf 7822122132367603810436) (lf 128654940913716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 999876089399148556) (lf 62125695672361) (lf 62125695672361)) (lf 52232641372183) (lf 3522845)) (node (node (lf 18143888236557) (lf 139653010145376) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 855768597501820954) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140202699579551) (lf 3424613)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 7010555475006696325162) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597587) (lf 9371756723147742019612) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 11812118576) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352457) (lf 7674728336952530599984) (lf 5973352457) (lf 5973352457)) (lf 62129856897071)) (node (node (lf 11879456909) (lf 117659287601196) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981860438178) (lf 7674755336560062316552) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132506252353741) (lf 7986667575)) (node (node (lf 963857191877664914) (lf 131953610063926) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12550840499) (lf 882786896731209748) (lf 12550840499) (lf 12550840499)) (lf 5973401625) (lf 3522869)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 108862389141536) (lf 69823216705591) (lf 69823216705591)) (lf 1859683) (lf 3391859))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 6272523563778688778248) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 981897982156300482) (lf 8781532989073698357310) (lf 981897982156300482) (lf 981897982156300482)) (lf 140203773485263)) (node (node (lf 10403111059) (lf 102266661453876) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 7010456379322219577356) (lf 95119232770189) (lf 95119232770189)) (lf 14430150867) (lf 140203706269886)) (node (node (lf 84122774184073) (lf 9371927876426256826426) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 90170020102166) (lf 99517816152213) (lf 99517816152213)) (lf 122060489179290) (lf 3457357)) (node (node (lf 53328528777241) (lf 125358687682646) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 96768029491236) (lf 13356277955) (lf 13356277955)) (lf 15772442787) (lf 3408255))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 2751782949) (lf 6125057697579801018376) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 114362363281476) (lf 112713566560397) (lf 112713566560397)) (lf 132507191877809)) (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 96766418878476) (lf 11879702699) (lf 11879702699)) (lf 12544308434414017740820) (lf 3260687)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 10067050518) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025195679) (lf 3473755)) (node (node (lf 1008894837821505688) (lf 126458870415456) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125907840311491) (lf 7305766428382346068006) (lf 125907840311491) (lf 125907840311491)) (lf 13208400242012121219110) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 98967589650476) (lf 1433745) (lf 1433745)) (node (lf 92919873962120) (lf 792708307113869320) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972619) (lf 130855843250256) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 7822230220957885309060) (lf 102266795671606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 130851279847436) (lf 132503030849709) (lf 132503030849709)) (lf 103367511432038939215052822) (lf 3227941)) (node (node (lf 1279038238836817932) (lf 1884262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12550824107) (lf 891797394520850458) (lf 12550824107) (lf 12550824107)) (lf 9371954918371161129118) (lf 3359079)) (node (node (lf 15235113123) (lf 139654083887216) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 7231979454286396899370) (lf 127008023044291) (lf 127008023044291)) (lf 13355992209000575549482) (lf 119856968712216)))) (node (node (node (node (lf 2483101701) (lf 9371783744745506291740) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 999903578733396030) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829174317131) (lf 108863462883376) (lf 58829174317131) (lf 58829174317131)) (lf 132507192090855)) (node (node (lf 14026940553) (lf 8634085127377715462188) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 9127526408) (lf 1417261) (lf 1417261)) (lf 1080987069898670284) (lf 1007675)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 936830092259754004) (lf 12282388643) (lf 12282388643)) (lf 6510288921) (lf 3359035)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 10738139168) (lf 105015911309471) (lf 105015911309471)) (lf 6778806307) (lf 3449251))) (node (node (node (lf 2751668233) (lf 123155772080156) (lf 2751668233) (lf 2751668233)) (node (lf 127005338443943) (lf 7453115184498247565320) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 108864402407486) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9372026984762366017742)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (node (lf 11879686285) (lf 7010483400919983849484) (lf 11879686285) (lf 11879686285)) (lf 14698602707) (lf 3482023)) (node (node (lf 720660063086346376) (lf 125356808634426) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228309031) (lf 6494019608349008805910) (lf 4228309031) (lf 4228309031)) (lf 53332690034775) (lf 3424597)) (node (node (lf 87046200935750735069642768) (lf 139652339056726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 891802892078989348) (lf 13624729795) (lf 13624729795)) (lf 1603345245797105732) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782921) (lf 738665111585325064) (lf 2751782921) (lf 2751782921)) (node (lf 114362968260748) (lf 111063962566726) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752)) (node (node (lf 117108525703317) (lf 8412724202890844700724) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 104463000387596) (lf 11745452199) (lf 11745452199)) (lf 14295908500) (lf 3227927)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557105689) (lf 8191093043734633545754) (lf 3557105689) (lf 3557105689)) (lf 140202833862863) (lf 3318163)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 7305793449980110340134) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567) (lf 1245208))) (node (node (node (lf 1695919) (lf 8633913990591875072044) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 7674701293364533772296) (lf 58827831877675) (lf 58827831877675)) (lf 16040845519) (lf 1859795)) (node (node (lf 10256777044239291973655) (lf 1490998) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 132503030833297) (lf 7010456383720266088468) (lf 132503030833297) (lf 132503030833297)) (lf 118211661586583) (lf 3227943)) (node (node (lf 10805813403) (lf 2080894) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 90170691190816) (lf 105015911276699) (lf 105015911276699)) (lf 53332690018337) (lf 3359083)) (node (node (lf 29140078370853) (lf 855760903269236748) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200121538) (lf 8781505956480817807402) (lf 126458200121538) (lf 126458200121538)) (lf 131407411962027) (lf 9371954879332323426328)))) (node (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 1071965570817966150) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129206509478091) (lf 11811881008) (lf 129206509478091) (lf 129206509478091)) (lf 140203907735783)) (node (node (lf 7674638256168252833928) (lf 8855473077860397006892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 666609716570521612) (lf 26941055082509) (lf 26941055082509)) (lf 1080987069898653840) (lf 14093884496544902529118)) (node (node (lf 5972893719) (lf 8633995063081749282874) (lf 5972893719) (lf 5972893719)) (node (lf 6863008549520194945170) (lf 122055723565076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12765696389844702937114) (lf 3522875)) (node (node (lf 14966579355) (lf 9371972926716181774420) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 91270471270436) (lf 140200551833775) (lf 140200551833775)) (lf 15504023779) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 7010429355525432049672) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 999903577189843006) (lf 42336231399437) (lf 42336231399437)) (lf 9372026984762097385646)) (node (node (lf 29139004497941) (lf 7822338320538517733428) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 738667310608580620) (lf 3288719399) (lf 3288719399)) (lf 14698569875) (lf 3260681)) (node (node (lf 87971199090824) (lf 131953878499386) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015642841255) (lf 7674701301061115166742) (lf 105015642841255) (lf 105015642841255)) (lf 53332690001951) (lf 3359063)) (node (node (lf 88521357631641) (lf 128657491050586) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 999889283538681892) (lf 15235375299) (lf 15235375299)) (lf 125909316706469) (lf 85772107743256))) (node (node (node (lf 774704907479523460) (lf 125355600674856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670217) (lf 7674593206973476683784) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 13288276038) (lf 7449747535) (lf 7449747535)) (lf 958547)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 7674737324360576057356) (lf 16040452263) (lf 16040452263)) (lf 1761367) (lf 3375389)) (node (node (lf 981886983818403986) (lf 1785946) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 171527303921688) (lf 792718202718519322) (lf 171527303921688) (lf 171527303921688)) (lf 122610245099679) (lf 3490145)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 108862791794726) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130857387704486) (lf 8855355973274968883224))) (node (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 129204361732267) (lf 7453367386077380771848) (lf 129204361732267) (lf 129204361732267)) (lf 7583965261) (lf 958565)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 720657310145576980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211594469526) (lf 3375405)) (node (node (lf 10805813389) (lf 119860458373196) (lf 10805813389) (lf 10805813389)) (node (lf 1532077) (lf 7231979448788838760480) (lf 1532077) (lf 1532077)) (lf 1585320401457250336) (lf 3539307)) (node (node (lf 88255274378863047984037892) (lf 891797396467007514) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973270597) (lf 108863060230186) (lf 5973270597) (lf 5973270597)) (lf 130857655943338) (lf 131951596797976))))) (node (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 855777395541000234) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352517) (lf 8191210149419573297200) (lf 5973352517) (lf 5973352517)) (lf 69826572574827)) (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 129205167055019) (lf 891787498916200456) (lf 129205167055019) (lf 129205167055019)) (lf 123709085573325) (lf 8523800631)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 855765298966937620) (lf 3959857203) (lf 3959857203)) (lf 48934106603545) (lf 3424565)) (node (node (lf 4228128799) (lf 8634112166567665778764) (lf 4228128799) (lf 4228128799)) (node (lf 102266662387868) (lf 882793493800976416) (lf 102266662387868) (lf 102266662387868)) (lf 123709957996704) (lf 3457393))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1007704) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 7674728344649111994430) (lf 129206509461699) (lf 129206509461699)) (lf 140203773485287)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 7231799293808627335180) (lf 11879686315) (lf 11879686315)) (lf 5704933395) (lf 17114710238)) (node (node (lf 5972959257) (lf 117660227125306) (lf 5972959257) (lf 5972959257)) (node (lf 11363716796102272647188) (lf 6272631657866327261206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 120410684874907) (lf 3457353)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 7010555471708161441828) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15504007363) (lf 3539325))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652258) (lf 675614716802023432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495239061920055308) (lf 891820484265033796) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 202317723713584)) (node (node (lf 83417800140907063963435012) (lf 9371864822732938641460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 7010555458514021908492) (lf 4228243495) (lf 4228243495)) (lf 12544308436063486623812) (lf 3162383)) (node (node (lf 87421711769747) (lf 117661971955796) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465887019158) (lf 7674728322658879438870) (lf 104465887019158) (lf 104465887019158)) (lf 123710025195735) (lf 3359067)) (node (node (lf 123705863938193) (lf 125359358771296) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778691653) (lf 792724799788285990) (lf 6778691653) (lf 6778691653)) (lf 1892455) (lf 98966247473176))) (node (node (node (lf 253969) (lf 7822230229749414133804) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 7231916385199915925512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 999913472794493008) (lf 14966989007) (lf 14966989007)) (lf 1007715)) (node (node (lf 7822230220957885309074) (lf 9371999930721760002100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672337) (lf 9395961868) (lf 62125695672337) (lf 62125695672337)) (lf 103367511432038939215151174) (lf 3178785)) (node (node (lf 15944730714125) (lf 128658162139236) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 8191210137324945391642) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9371954918371161194702) (lf 3457381)) (node (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (node (lf 6912925767) (lf 792726998811541546) (lf 6912925767) (lf 6912925767)) (lf 61030076801099) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (node (lf 99517145063557) (lf 11812167728) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477229061658427460) (lf 107763951239216) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 69826438324327)) (node (node (lf 14026940557) (lf 8634058105779951190060) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064430763) (lf 936823495189987336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709085556881) (lf 1040507)) (node (node (lf 963870386017198226) (lf 139650191573046) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170915) (lf 107762072190996) (lf 12148170915) (lf 12148170915)) (lf 6510288981) (lf 3227961)) (node (node (lf 6375858207) (lf 139651667968076) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705583) (lf 8781541979780278698016) (lf 69823216705583) (lf 69823216705583)) (lf 6913040483) (lf 3424627))) (node (node (node (lf 13221798021) (lf 8634058096983858167836) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707747) (lf 6493884492663606050824) (lf 100616656707747) (lf 100616656707747)) (node (lf 1053955576194228418) (lf 7674737351848366751806) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 140203773485231)) (node (node (lf 12013723795) (lf 112162266251316) (lf 12013723795) (lf 12013723795)) (node (lf 11611234445) (lf 7305604284502109274124) (lf 11611234445) (lf 11611234445)) (lf 14698586323) (lf 140203706269886)) (node (node (lf 88520954929289) (lf 8412724206189379584058) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148056213) (lf 7453232285785140805654) (lf 12148056213) (lf 12148056213)) (lf 120410617757850) (lf 3490125)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 7231979450987862016036) (lf 13624713411) (lf 13624713411)) (lf 8634112179769926238370) (lf 3441023))) (node (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 22542605918217) (lf 6272631650169745866760) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 13154058308) (lf 114912724033677) (lf 114912724033677)) (lf 16175186128)) (node (node (lf 117108525670547) (lf 8412697181293080428596) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 7231979437793722482700) (lf 11879702695) (lf 11879702695)) (lf 12544308436063486509076) (lf 3227925)) (node (node (lf 102815008776339) (lf 128657088397396) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421737) (lf 1071939182068957206) (lf 3691421737) (lf 3691421737)) (lf 123710025162959) (lf 3490139)) (node (node (lf 1008894837821505680) (lf 128657893703776) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182403) (lf 7453340380972290916390) (lf 125908377182403) (lf 125908377182403)) (lf 13208400238163494748198) (lf 102264782405656))) (node (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (node (lf 96768366002312) (lf 96766150443016) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714443) (lf 14898937944) (lf 16040714443) (lf 16040714443)) (lf 811059)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 5903633724897170210836) (lf 132503030849705) (lf 132503030849705)) (lf 103367511432038389123694614) (lf 3309861)) (node (node (lf 1279039888305586188) (lf 139653412798566) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550824091) (lf 108861986488346) (lf 12550824091) (lf 12550824091)) (lf 9371954918370892693662) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 720652914045222924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 7674701312056231444522) (lf 127008023109831) (lf 127008023109831)) (lf 13355992209000575352874) (lf 9371927857734559154200)))) (node (node (node (node (lf 1409392645) (lf 112160655638556) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1071961172771455038) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 8191264192615101841456) (lf 58829979623499) (lf 58829979623499)) (lf 140203907735787)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 1071931485487562760) (lf 26941055131685) (lf 26941055131685)) (lf 1008921229322190992) (lf 25502367860)) (node (node (lf 1677910037) (lf 128655343566906) (lf 1677910037) (lf 1677910037)) (node (lf 12282388627) (lf 999880487445659668) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3391803)) (node (node (lf 14966595743) (lf 8634103163766457532500) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866551) (lf 1071944679627096096) (lf 140200551866551) (lf 140200551866551)) (lf 7181492323) (lf 3187075))) (node (node (node (lf 9740061028098951421956) (lf 125354795368476) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875314855) (lf 7674476113383164837896) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 936853182003937342) (lf 1679437) (lf 1679437)) (lf 9372026984762366017710)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611185293) (lf 7305631306099873546252) (lf 11611185293) (lf 11611185293)) (lf 14430134467) (lf 3383707)) (node (node (lf 87971199107220) (lf 126456320278586) (lf 87971199107220) (lf 87971199107220)) (node (lf 4228309015) (lf 96767089967126) (lf 4228309015) (lf 4228309015)) (lf 69825498701915) (lf 3473749)) (node (node (lf 10625756950164884652056) (lf 123159932829786) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14161600707) (lf 7674755351953225105444) (lf 14161600707) (lf 14161600707)) (lf 1603345245797105700) (lf 7822122132363240767512))) (node (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670245) (lf 90169080578056) (lf 3288670245) (lf 3288670245)) (node (lf 112713499443340) (lf 936857580050448454) (lf 112713499443340) (lf 112713499443340)) (lf 16174940336)) (node (node (lf 99516071190661) (lf 8634085131775761973300) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 7453367388276404027404) (lf 12819226795) (lf 12819226795)) (lf 117112082825364) (lf 3277079)) (node (node (lf 837756402579759250) (lf 1753174) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405152774043533336) (lf 90170288537626) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 140202833862815) (lf 3375457)) (node (node (lf 2617548835) (lf 8855491123045232099428) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 7674728331454972461094) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631) (lf 139648178307096))) (node (node (node (lf 113261375897744) (lf 102266124582956) (lf 113261375897744) (lf 113261375897744)) (node (lf 10994736874783114616866) (lf 855758701897170952) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1712209) (lf 1859763)) (node (node (lf 87421443301523) (lf 8412634131997808754742) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030800529) (lf 693635712381304852) (lf 132503030800529) (lf 132503030800529)) (lf 122609976533143) (lf 3260711)) (node (node (lf 10537361557) (lf 8634031101774372962380) (lf 10537361557) (lf 10537361557)) (node (lf 105015911211163) (lf 765699903489130528) (lf 105015911211163) (lf 105015911211163)) (lf 53332689952801) (lf 3391851)) (node (node (lf 55528357437477) (lf 936825696562053132) (lf 55528357437477) (lf 55528357437477)) (node (lf 126458200178887) (lf 7305793452179133595690) (lf 126458200178887) (lf 126458200178887)) (lf 131407411765419) (lf 125354526933016)))) (node (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 1071967769841221706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410282221763) (lf 122057602613296) (lf 120410282221763) (lf 120410282221763)) (lf 132507192058063)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (node (lf 1351106279510458404) (lf 81373255860236) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1728595) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 112162668904506) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 130851816718356) (lf 1482805) (lf 1482805)) (lf 12765696388194831515674) (lf 3277119)) (node (node (lf 12819095703) (lf 8634112170965712289876) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 7010528450110397169700) (lf 140200551833759) (lf 140200551833759)) (lf 15772459235) (lf 3416479))) (node (node (node (lf 756688309946753156) (lf 9371999917527620468764) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 819750800968704162) (lf 666607517547266056) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 44535388872717) (lf 12751405118) (lf 44535388872717) (lf 44535388872717)) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 8412634130898297126964) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 90169349013516) (lf 4228259887) (lf 4228259887)) (lf 8043744303020015894674) (lf 3293449)) (node (node (lf 1269787) (lf 139650460008506) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 855766398478565398) (lf 105015642841239) (lf 105015642841239)) (lf 69825364451415) (lf 3408215)) (node (node (lf 123705863954589) (lf 9371999951612480929882) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 11006574628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369781444) (lf 9371648634557661675544))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 747672310840082440) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 1071965570348023878) (lf 7449731143) (lf 7449731143)) (lf 1007735)) (node (node (lf 117110136348821) (lf 9371972909123995729972) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 891789697939456012) (lf 16040583343) (lf 16040583343)) (lf 52232775721031) (lf 3440925)) (node (node (lf 981886983952621714) (lf 139652607492186) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 8191147086930162090010) (lf 1531963) (lf 1531963)) (lf 140202699612367) (lf 3514795)) (node (node (lf 11476967587) (lf 9372026978707803340900) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 111061815083046) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 127008761233574) (lf 112160387203096))) (node (node (node (lf 2214731785) (lf 128654404042796) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 7674728314962298044424) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192781) (lf 958549)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328720) (lf 7231862348601457147924) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122060220711062) (lf 3457325)) (node (node (lf 720662262378037388) (lf 123158993305676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532061) (lf 7305766425083811184672) (lf 1532061) (lf 1532061)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 87968782680096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 11409227818) (lf 4765294601) (lf 4765294601)) (lf 129207784521898) (lf 139648178307096))))) (node (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 1071950177655177258) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383241) (lf 104465416306736) (lf 5436383241) (lf 5436383241)) (lf 69826572574823)) (node (node (lf 9731940489) (lf 8412670155297269645356) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 8191246156226359771144) (lf 129205167022243) (lf 129205167022243)) (lf 132505178595533) (lf 7986798679)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 8191210134026410508308) (lf 3959873587) (lf 3959873587)) (lf 6510288983) (lf 3473717)) (node (node (lf 6375612447) (lf 126457528238156) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 107762877497376) (lf 1564735) (lf 1564735)) (lf 123709957996704) (lf 3482023))) (node (node (node (lf 13221601413) (lf 112160655638556) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 130849736343640) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 882809986475393086) (lf 129207314800843) (lf 129207314800843)) (lf 131407411994831)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 7453160222693544607756) (lf 97318390292621) (lf 97318390292621)) (lf 6107619411) (lf 17114710206)) (node (node (lf 5972893705) (lf 8634058113476532584506) (lf 5972893705) (lf 5972893705)) (node (lf 12148170917) (lf 6493992586751244533782) (lf 12148170917) (lf 12148170917)) (lf 122060489244874) (lf 3490121)) (node (node (lf 53328528793629) (lf 119861129461846) (lf 53328528793629) (lf 53328528793629)) (node (lf 1144019320927797406) (lf 7231916400593078714404) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15504007331) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 98967321215016) (lf 42334217805837) (lf 42334217805837)) (node (lf 1384489) (lf 7010483398720960593928) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 108864805060676) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792661942320)) (node (node (lf 86321931657363) (lf 8412670159695316156468) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 7674638245168773726220) (lf 7449468967) (lf 7449468967)) (lf 12544308436063486623764) (lf 3211535)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617260679318) (lf 7674755344256643710998) (lf 100617260679318) (lf 100617260679318)) (lf 123710025195727) (lf 3391835)) (node (node (lf 123705863905425) (lf 9371972933313251541088) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042086981) (lf 96768163708966) (lf 55531042086981) (lf 55531042086981)) (lf 61029808136231) (lf 100065759117336))) (node (node (node (lf 1216014783430770704) (lf 8412526040109193527340) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 96768366002340) (lf 7305703361494888349704) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040730831) (lf 13959364688) (lf 16040730831) (lf 16040730831)) (lf 1007699)) (node (node (lf 7822230218758660702340) (lf 131953475846196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 1071933684510818316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103367511432038939215151126) (lf 3211553)) (node (node (lf 18143888187405) (lf 1867876) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325099) (lf 882790195266093082) (lf 12819325099) (lf 12819325099)) (lf 8265145767599913156766) (lf 3506533)) (node (node (lf 15235080355) (lf 131957099724906) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 8191147095726255112234) (lf 118211393151171) (lf 118211393151171)) (lf 61030076604459) (lf 9371909843336049639448)))) (node (node (node (node (lf 106663500726404) (lf 8633913981795782049820) (lf 106663500726404) (lf 106663500726404)) (node (lf 125906229469349) (lf 104461457096766) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477229061658411016) (lf 7674737344151785357360) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 69826438291535)) (node (node (lf 10805715081) (lf 119858310889516) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 114358336749576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132505178579089) (lf 1007723)) (node (node (lf 963870386419859607) (lf 116560715481146) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12148170899) (lf 891794095985967124) (lf 12148170899) (lf 12148170899)) (lf 53332287332377) (lf 3277113)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719070564040734) (lf 936836689329520672) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 7181475939) (lf 3506547))) (node (node (node (lf 7231862348606289805445) (lf 119857237147676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774371) (lf 7231754255613330292744) (lf 127004935774371) (lf 127004935774371)) (node (lf 1053962173398221003) (lf 891817185730150462) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 140203773452495)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 693631314334793740) (lf 11879686309) (lf 11879686309)) (lf 14295916739) (lf 3195139)) (node (node (lf 88520954912905) (lf 123157785346106) (lf 88520954912905) (lf 88520954912905)) (node (lf 99517749035156) (lf 747680007421476886) (lf 99517749035156) (lf 99517749035156)) (lf 999919527894007962) (lf 3375445)) (node (node (lf 53328528744465) (lf 128657222615126) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161584323) (lf 104464611000356) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 3473791))) (node (node (node (lf 112709673787525) (lf 1376296) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670247) (lf 6493992579054663139336) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260804) (lf 122058944790596) (lf 114362968260804) (lf 114362968260804)) (lf 16175186096)) (node (node (lf 117110136283283) (lf 8634058110177997701172) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 855760900920426508) (lf 12819243183) (lf 12819243183)) (lf 117112149942421) (lf 3162391)) (node (node (lf 120407194820755) (lf 1736788) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691421721) (lf 7010483408616565243930) (lf 3691421721) (lf 3691421721)) (lf 140202833862871) (lf 3211615)) (node (node (lf 1008894837821472912) (lf 131956428636256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 855775194571587622) (lf 125908377247941) (lf 125908377247941)) (lf 108203214782563297027211302) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (node (lf 96768365985928) (lf 7231979435594699227144) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966972615) (lf 15972810840) (lf 14966972615) (lf 14966972615)) (lf 679987)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318390276241) (lf 7010438369321756573716) (lf 97318390276241) (lf 97318390276241)) (lf 122609976631495) (lf 3162407)) (node (node (lf 88521223397525) (lf 1917034) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550758555) (lf 999883785980543002) (lf 12550758555) (lf 12550758555)) (lf 9371950412022486253726) (lf 3424615)) (node (node (lf 1351717) (lf 720652914447876108) (lf 1351717) (lf 1351717)) (node (lf 117661570228418) (lf 855777393594843178) (lf 117661570228418) (lf 117661570228418)) (lf 13355992207350703931434) (lf 8855446045267516456984)))) (node (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 13154345028) (lf 125906229436549) (lf 125906229436549)) (node (lf 113813212455107) (lf 936845485422542896) (lf 113813212455107) (lf 113813212455107)) (lf 132507192090831)) (node (node (lf 14027071633) (lf 8855464070661142249516) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 130851011411976) (lf 26941055131661) (lf 26941055131661)) (lf 1080978823360118928) (lf 2089087)) (node (node (lf 2214797335) (lf 1523770) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 9932832788) (lf 12550824099) (lf 12550824099)) (lf 12765696389844703002698) (lf 3473723)) (node (node (lf 10671579287) (lf 8855464092651374805076) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 747687704002871332) (lf 140200551866543) (lf 140200551866543)) (lf 6913024067) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 8634112140179386712092) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059360931) (lf 630578720528236552) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 114361960628286) (lf 44535388921925) (lf 44535388921925)) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 128654940913716) (lf 1220629) (lf 1220629)) (node (lf 792728653582860428) (lf 720652912099065868) (lf 792728653582860428) (lf 792728653582860428)) (lf 14430134419) (lf 3178761)) (node (node (lf 84122707067016) (lf 128655343566906) (lf 84122707067016) (lf 84122707067016)) (node (lf 3691307031) (lf 7305766419586253045782) (lf 3691307031) (lf 3691307031)) (lf 53332690001999) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 125358956118106) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 936838888352776228) (lf 15235342531) (lf 15235342531)) (lf 13134604253569890156580) (lf 7895909108658213191704))) (node (node (node (lf 112711552835717) (lf 119858042454056) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786647049) (lf 7231871349203642138632) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968211596) (lf 114362497499206) (lf 114362968211596) (lf 114362968211596)) (lf 974965)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452267) (lf 882782498684698636) (lf 16040452267) (lf 16040452267)) (lf 117112082825364) (lf 3293463)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 171527438237720) (lf 6494019610548032061466) (lf 171527438237720) (lf 171527438237720)) (lf 122610245099727) (lf 3408225)) (node (node (lf 2885984291) (lf 128658162139236) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839618) (lf 7674737338654227218470) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407143297191) (lf 7822338305145354944536))) (node (node (node (lf 1140957193) (lf 9371783753541599313964) (lf 1140957193) (lf 1140957193)) (node (lf 10994736881380318601250) (lf 104462731952136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7583965263) (lf 1728691)) (node (node (lf 100615582834835) (lf 7896161326730020814902) (lf 100615582834835) (lf 100615582834835)) (node (lf 797232803100295312) (lf 84672327663636) (lf 797232803100295312) (lf 797232803100295312)) (lf 122060220809414) (lf 3195179)) (node (node (lf 10537361549) (lf 116561923440716) (lf 10537361549) (lf 10537361549)) (node (lf 855786745484361882) (lf 792721501253402656) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 55528894308389) (lf 9396248588) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575865442498) (lf 882798991359115306) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 130857656139978) (lf 126454038577176)))) (node (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 114357464399952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129206375243971) (lf 130853695766576) (lf 129206375243971) (lf 129206375243971)) (lf 132507192058031)) (node (node (lf 1812111379) (lf 128654404042796) (lf 1812111379) (lf 1812111379)) (node (lf 1351104630041640972) (lf 6051207673089068548108) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 5839167571) (lf 14093884496544902398014)) (node (node (lf 1677893641) (lf 9371864826031473524794) (lf 1677893641) (lf 1677893641)) (node (lf 3557187621) (lf 6272586621870053474326) (lf 3557187621) (lf 3557187621)) (lf 122610245066955) (lf 3547567)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 7231889378995314442276) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789635) (lf 3441021))) (node (node (node (lf 83572548509828) (lf 131951865233436) (lf 83572548509828) (lf 83572548509828)) (node (lf 1035923583082487970) (lf 81372987424776) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1495239061920104516) (lf 1071961172301512766) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1974385)) (node (node (lf 46732801155093) (lf 8486421107193269551156) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 7305676342096147333132) (lf 7449485359) (lf 7449485359)) (lf 1744981) (lf 3178765)) (node (node (lf 50031738724379) (lf 125358016593996) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 8191210135125922136086) (lf 100617327796375) (lf 100617327796375)) (lf 52232909938719) (lf 3424599)) (node (node (lf 123705863954585) (lf 131956025983066) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1071946878650351652) (lf 1613893) (lf 1613893)) (lf 15369781412) (lf 92369177608216))) (node (node (node (lf 918828891648401540) (lf 128654135607336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 91268592222216) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 130855172161606) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 117110136283269) (lf 8634112153373526245428) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 108861046964236) (lf 1450033) (lf 1450033)) (lf 52232775720983) (lf 3473693)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 96767358402586) (lf 34638576050203) (lf 34638576050203)) (lf 140202699612319) (lf 3375461)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 114360350015526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857387475110) (lf 116558433779736))) (node (node (node (lf 3288473609) (lf 1409068) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 882780299661443080) (lf 129204227498147) (lf 129204227498147)) (lf 7584096337) (lf 958517)) (node (node (lf 118209782161559) (lf 8412724203990356328502) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961228892078224) (lf 7305649324896429572116) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 999917328870719638) (lf 3522861)) (node (node (lf 1302559) (lf 8634103159368411021388) (lf 1302559) (lf 1302559)) (node (lf 1482925) (lf 7674701306558673305632) (lf 1482925) (lf 1482925)) (lf 123710025113761) (lf 3375473)) (node (node (lf 95119098552483) (lf 10738376736) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352519) (lf 1071950177185234986) (lf 5973352519) (lf 5973352519)) (lf 1071985919098699946) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p35097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a161c68d0de1012e03c804a8583007401f41438586050a0ecc2c103b11e363498d4a8f0f1a34683477d8816335a2f7c68f0bdd17ae34785ea8bd31a3c2f4451b8d22146a28bc6910a2d16de33d85b68ef311f421f43258cfe0c92264c67d0991133633e84cc899719f426544c78cfa131a34dc68d0d350d8634983608a3b1a4428e45198d2214621b2c69306c90d8e3498362898b19f4262469d8d1a1a72350c68d0d4116e633d85b88b6719ec2d945b58cf616d23b7c7930f191d8e3c9876e8e7f1e4c39f47238f261c8a3aec7930ec51c7e3ce879a8e1b1e4438646eb8f221baa366c7910d991c6e38f871a8e171c7c38546ff8e3e1bfa371c71f0dc51d6e3ae875a8e9b1d743a647438eba1d0a39bc75d0e6d1cb63ae872c8e4f1d7439346e18eba1b823b9c7870ef11dc63c387708e571e1c39547258f0e1c923b2c7870ec91ac63d486b08ed71ea43b947538f521daa388c7530e211bb63a986ec8ea31df43a8470f8efa1c3a357c7970d5d1a563d286948f3f1e8c34a479b8f361a523ccc7990d291e3e3d086948f131e7c34a46718f1e19c2358c7890ce1000635880008d5f1abc0004189814206226aec6911ab91a7e346869e99930ecc66446fd8036021c01f46e585ba352236cc191025234ea369c5a9001d09de3c386fc8317022415a805a8287062c1af8277028515d636981b080cf019c2ba86e484ef1b6413b4d858ad615b46c1c4b30a591be630a86aa8db31be436c4d81812e125a596c333066a2cb26bfc19b1aed35f6005800307b932d600f8cb49af703dc05a4d7983b60872653c021194d116616b863c80cf021422c80668d971b2c0334d778132119403a4d758da606da380c2c10e0135ce165807485e70bcc03a43a986820ea26b8c2cd00e935be232856e8bcb179437b4d6d802201323c5c79d0f1619c238ec24d002600d21c7c067071e1b2c3be871c8dcb1b940db46c78002019c36386ae9ad706741a14d6985a218f26b3c1dd04313596168864c9ac7022c17b4d618052076c10c4d5f80d20bda35cc6b90d85357625385330a31356e16783a49ab306641a54d578f561c563ce87148da71b4c37446f98efa1be2115c08b056208aa6a0c0691a81355630085e09aa71eac3a3c79d0e8d1cc63ce87309aa308c41a14d4f846a0d0a6a6c19d068d1a7e34185390d3d352e183838b06c51bbe04486ee9a93119c03a4d39803a010a64bc0871a911e9e0348d308f2b023c0e446f38f221bca35cc7910d711c4e3d487128d831e5c36046f78ce21a5464b87888de31a7c362c695192e1e9a35ac6b50f4e333235fcc870ebd09d63388d390ebd08ae012805a83b3076411582750de21e5c37b404b8302058c033804b0d8a1e5435f4d498036016a44dc60511351b2636480669a8f15ac27b4d4588d615ba115c1d90455335600e8cd49a87007c6544d41803a00f269fc46100e9334e66980668da71e443694d3d81020b9a669c6cb19a603c2377c1791a611ade35b86ee8313062407846c78f2e1b1a15cc2b9010206c4699c0670dcb34cc3724d3b8146042236ac6d50efa1bd2367c6cf0d6f1e5435b4d398f521e2269bc2d9068d34d63d587758f3a1dd2111c2d50519086e10d800504451c060ec822885cf0b9c03387011a671e543624d318046016a697c2d91a5b076c11f47858c8a1ace35987849a5714c42c24d29800e349e00682189a4b008465442fb81220bea691c475089d3486237856e874711bc2c043a1874601bc1d04d1f8caa119c31e4d1d8c361a9a0f2c1e503ce19e268dc1ab0af1346607f83469a2f014422b4d1580a20efc22b4d13827e05a2381c79d0e05344621084529a1f025c0e64d0d8d0e0f942724d0b83420e94039856c9a071a542bd8d030f353426665800e9a0f1a1434f4d058aee1cc4681c79d0ead34062558cff81a6134a666c68d0d3d1c1634a8ccd0e0933f623a864c8f1b1e3433846dd8dba1cce3c9873299f71d343ae871899f31cbc3a2c7a90e8933de04a82f699eb1394397873b8f521cea679ccef0cf133c63c9870499df002400585ac99db07ac16b828a99d70b541444ce985a60a2a673c3cf089d3396210844e89371a3434d86430f4e1ea43bf4493892601b424d4ce38cfa140c24f84c499c3000c00583d899bf07741548288995f0ecc6574cdd88d20ecc2194cdb8252336605180e099af0ffc5444cd5811e04bc01f4cd38efa1b52668c67b0b72333e34a8763199b1e4c3cf4ccb83be078433c4cc988d20fba663c46b086533161bd893a9987023c0c8812d03913306326865505a232fe2398074997b02a425e41d18ce613e20e5c1d100d2072a65dc87f19730dec48b4cb780de073265ac09104c60102659c09505f932c6168863a995f11a42154cad841e170a652c3ad194932ae231856987560fc22b2c56900e21592654c0930081329e049803e994b111c651c4610855328623183ee993f085c103800e993b1a4420a8c9b8a2e326634a8745192f1ea43cc4c9585ae0a32649c1e3051117b634884150bd91d863ce876099230a74647c6950dfa1e1c3d04c8d8cee322e11a834699131a4420a851c990f1ea43d34c858166055a641c6730bba1764640c2db047931fe25784b1001d31f60f182d3048931ee3488533094e145a63cc50708f231ca63bc9550a0e258263ac47b08fe25f2639c3e50819) (ReplayFast.packedGroup 6 0xeec2164ee58a9e1e8c6e08e351d5e3b942c086d9067a12ac27b84d10ba232aa789c78f0ee617a238cc7190e9a14623a5c7730e953c466f884529e1f186c3524f0d895619e2785c3c51e13163c2d94f0781fe3c1625985271cb613fa781c3c30b65130633584c10b6d39762ce86cd1cba17da780c42108a93bfe2c685b3087e1cb43b34e538b7e16f40168e529dfb167413d85f89df7011c77cc78f0e5611121f0c58f07c217a277bc5350a2d1de63c887789deb180c2ca85e89de7009c0314ef18eba1e0a2bdc5310af52c7e13980ef163d3bbe34485950ded3bb633e83071dd70e2c5554b45870e2aaa554c47b0c852a965a28aa9086e2a925a2c43908762d12774c47d0f39000638880008af339f42bc4ee783f20c92772c4ab0a9e13e2771cc870d393b861c58bf29dbf19c476ec73709893b6e2638ed98e6e19c276bc3db09ad3b56300869c9da71804768c3870d4d1c1e3b287068dc71b8c34a4ac585320a545624ab995720a5c5d24ecf8b1e16d2766c4150bd13b2e13985ea9d93105428b4ec78942131a762c49f0a0a131a761c6931c4d3b062c78273082a17ba39cc70b0e713afe256852c9d7b004401a4ebb8f1e1acc32147178ee61c5a3c2c7850f1d3ae63c78e058eca16ca6d0c7730bd52d662cd8678969f38142f54af98d8a1a72323c6b30c8d2ace1398b5895571a4c6d04a9995562a6457c816515652aae5558b4e9d6f1c6c1b14eb596c62e040b18ace9d671acc3c74eb19c4e1312757c54f0b053ab630a865295e71d8438f86650b692aae579816715552a660b0816315312ade0b28ab69d570b4c0f1823e9d53009c02f4ea78cbe19ac272456981fe12ac26884f909f611bc2b44ea58d1a183438f87ab1d3936861398da09d4707a40f586789d43395c1c1805c9d3f2dec0b18b609d3b1a0434e4e9b812a3a660c980749d2f025474ac19500e93a4e23883f49d230b2c1518e8f83ba0a22746c00b1cea31fc0714e8b9d1629b41298bc69d17093c12d8a5e9d1312d41db86789d0f163c2db4d539aa61462742c4710d493a0e01480e69d03175c1224e7f8d72012273ec75b0f3d39ee16a80749cf300b40074e778a9e0e8273ac5a50cf139ce0cb80ab022139c623783f49cb711a472d4e6f808e111436fc6df02d539b63a687b10e961dcc30285e90cbe1a6a17fc08b00bd0be617f806b05f12fce139860517e52cbe19a8b2e9cd716342da4e69893e14042634e678b9639963a9875e9cc712cc29440eb814a0552072c0eb00060392730c6730b79397e25684d09cbb0b5c66f4e5b87660fc21f0c5b30eba1dda1ebc3d7000e0f8272cc78f0d66192272bc08d00bd3956013844b1ca70eb41ec4e518cea1702727c5350af1393625684d29c9710846f04e49895a135a723c4ad1c8b0f3c26b4e43841e0cba720c0ff09fd38fe1848e2a9c7b12ac26a4e3b991e0a7a71cc78f0ee617ba71bc6730b7e16f401683af07b138d625584d29c670c241974e31884214b2717c3cf0b8138b624585889c5703fc1a24e29898e389e39b879e9c4b16742fb4e238842149a710c6e10f3d387e3ab85769c3b0efc2684e1b81fe13e270cc5a1001d146e29a851a8dc71b8c0b54e1789421d2439984c69c2b0b541d24e1381b6135a708c5a10b3e003a179c4ad0a4d0bae17582f29c1f188c31080751c1612442c24e0d8c4601d2705c1c5037a01d2704c2dd0c6d381e1df844e9c0b1dcc3c746db8e261b6a701c2810bf138062ce85be9bff1e64182871306c937f6395874a979b0c141b24b3988fa1102596cb39165a0cdc5e64dfb88ca124403a4df988da18da36fc72b0dbd37de04480749beb000c10c4df3804e01726f8c42f08660eb422b4db5812e36d26f7c5a30bed37b600d805c9bd7119c31b4b39965a2ce26f4c5571bcf12cc2934de5832e02ac0aa4de38a423212373c33501e106ce02486e70365378625985450a4d377e09d81089bbb02940c7816f02a9376e0aa81590166149a369c5ab0da517462e886789bb3129c6a584e89baf16b433c4dd5859e0bf26e9c095039137461db83b50cf1373e1c080e29b9b1e941ec4dcb88c60fc26e4c4ab09a1371e66085808e3b188435246b783aa1c7435b82289b8b11c41f847058e0a0c926e1c19d00e937062a786a89b7f067c0844dbd8c561a926ddc59d0b7936e630a85fa9b6f0b4417b4db58afe07326d9c1a1073d36c613582f69b5f0b3c0d08d76997f068465f4dad812200fa6d5c61700e936a605181108dcb067437246e78d821b9a6d3c01f008136963d283dc9b47000c01f4da19b320d826c8c4731b21367e19e8678997f0b7465f4d9d88de3672366c59d0bf9031602480c50d9a1b0a6cec4f507e91c0623783ee86ab0d543804d918d4636426cdc30506c1366638987989b2f0eac1ec4d95801a0f6a6c9cccb0439364616e863a836302040d84d8f8bfa16742d582209b1b332c1104d8b874236261cf82dd0d491bd60ce8d3a86ab1bd438783549b0f05ec02d43a78d460b741d346d5999e16da0c4c7010daa06226a5c7430ce1341e043804099af0eac1ed47a9811a113402f47a587620ebc33c46cf806a1b3c0c447a38a9e1a923d0c6c50d3502160b280848f3b1e7c3cdc75b0aed1e5e04b84948f2711ec21f87918e5a1e7a378c3c10989062e00f803e828700940bd818a810b027c0a14067810a)) (q (ReplayFast.packedGroup 6 0x22fc1bd90710d1e41cc02386e3027a14a41dc906aa0e719f4347878f0ee640b4208898d20d2260478986010c9a118421683bb0bb2261a838c411110a2264833c67d20cd41be0fc9024a0cf0f1c83348bf917e41b67fb906ba0aa10b2834c5950c1a17a2833c68f0f3e3c4c396860119fa10fa45ec09905ed219e45e886720cb011c831c79f0e5a41861e08442a0bf34d42f448bf916622fc82ec3c70b1e1a3c33e8eb8918b1d742d948bf91661044816867d118a22fc78986010c9a177c3278461013210b46b883b902a214a27dbc2df1f6d416e3ae8f02a0b31d74557505788da01d282ac46120a711b432650518cfa21a446c88c1078e413e023879f0e5a110a826c3d90b811c1e38383248ed31d9c3b4870b0e6e412e192866f09954126046805ca08f1cdc26648bf917a22fc3068f12a08b0eec2d65043885a41062308fc4a07f12ec0a98528a07b1184216503b83de334281cc7090e161cdc34a8667099540de1ca86a8a06b389c2665033878e3cfa818c3111ce940be29c8578a05b0ecc234842ca05711b431e5029878a2072813c4a70ded4096347858f2047333c2da502185ba194a789c68f0b1e3c4a80fc06d08654076066800ea0371d7474350198d0614f416150178866118422b5015835639f2809c0cb1af51f463e8881c9c270f4470950118eee1d74784500f814a038246dc67b11b537766ee858299f733ec1b2500d886601c4084500b83320e92804c7471c3d401e25a800ea00b133426283230981400e0dd8074a0030eec2194fff872a1ab27fec2eb0ca53fee12585ca9ff3132c7f9c7370ecd3e5e23682d71fe538e671c86590cb617bc3a5851c9c731e6471c87451f2d3fde1dd83ad0b793fd60f581dd0b7d3fce148800d08653fc607f84fc9fdf19cc27b4fed832e02ac0ab4feb877e17027f4cf2708653f9e710816c9fcb163475c4e178a1a385c7eb4fe38416170a7f0ce2709953f7e23f8e7c993332647eb4fdd8b2a38e27edc6810c0e1a6a7c3c58f1f0d3f661c983449faf128477b4fd5898a13941fc85769fa732f433c4fd1801e0c647e7c4b70cf131664e089e513660f942998c589f9b12dc08284fe9f9700b41ee4fc9939a14d44dd4fc7891637c27e2c46d0ca53dee7bd81389f870a943294fc187ca17227dfc76f0eee17ba7dec3c519c53eee1df847508ad3ee61f785e09f6f11d43294fb587a63ece10a85c09f631dbc3bb4faf8cfa23227d6c6071d393eae0c780749f530f4c22b4e398d1e38e27d3c3c51d0d1f460d587d09f4b0b5c3284fa38cf63e0a7d0c47f1cb13e7e16b864e9f3b078c16982909f37063c0e64f838d1e163c71c4dff8d2637fa371c67d01821b8a7b1c68d0d1e23927a9c50f0f8906ce03c81b29bbf067c6ef4ac58d023d4a55ccac515713bfe1e18efe9ebb024c1604f4f8cea3e0a026c01700992a2e5458f4e9d370b3c74d4f2383363d72750c08b1ec53a060c88f22875306741d44de385b63a021d3c1a1074d36d60468ea09adb06546da4d0780ee35b2162c19b0589006e00d8d0699db066c6f145f38be633b2649c2d319253e66217842d095a0eb426b4f978cd614727cac14b0a553e4e035806d051600342164f9188e60b5c03a4f8f8cfe1a4c3c74f8d83f20a7a7c5c31106853e2605f8ec49f0f07dc2da4f8583ea39aa7c1c37706f633b26c3c0891b0d3e060ed82409eff19d42ee4f7d8cee0d1a7bdc10f1b5204ea7bcc08d00c13dde23682d70bea18da7bac47303421a8c2b54b518ab2398a55bc02901d12abe1e38e86947b2abc55b8b508f631ec4522811514793dce343868313c93cae3d8811b1473048451c4a89813202542c3477d8b36176222ec45d151e1df4549445d951211726f6c99f078e261a01ac011006934862778d208aeb16e47788644858b02cc7954229822e02840b180790ae907560ea82c50451021e0438dec9ee30074051812b01c53dbe0ee821c9edb12b42944f6b833603aa7b4c6790f4a39fe2d3800e99d3078c674403580ee39fc01a46e7824601f401a4575830615d43734f678d4a0e927b2c5a9083e17da79ac007075a3c9c1848f348c6b076c12246338c6601cc31a4e678b1a39ac3038e669ec70a9c7b0c02700b52bc651e811915e11bae282850913251b0e010803e83f71b0c37581fa9ebf12842624e7d9cfa15f27aec52302ad3d6e25e8678955f059c0b08aae9eb316f47abc67309ad013614d804c9eab166c2de4f538c0e17227a8c37d02ad3d3e623840918b52a2e1fe840318992a26201840118cd1ade12686b6946b2a241fd8a8088772a2c21d8a3488bb315c2058c5a858f166c2df404b88ba0b1c00b804a9e9b19cc27d4a6d94da297a7a5c59b0b813d262c685b29e8f19bc33184e49c8b12ac7224f45884217da7a1c1f90b713d0624f8d0c9e7f127c2624249849209345354aed895613ea520c11b14811ec6091811f02322bb23cdcccd0f361ec2536c24914d93cf62cd85dc9e77087c1bf821c9a971a1c6a58d0c9e7319cc33b81ec9e6f0a441bd828a9e6b13440734f338042010a798c007001a3cbe63f84d487530b641d44f2d875a10aa795c52102b93ca60f2823c9e4f12d4792c3bb0cf13c8e094810a9e4300ac1ed4f1f815e13cc0884de9883237a278ec3d50052170278dc17501d53c66233858080b301642294f17812e160a78ac46d0be2) (q (ReplayFast.packedGroup 6 0x41966658218a0c718142f4865f0d3926f634686911379228634888a0888311f4023844093e3011c4f85061801e0c5c7b4505d83f2334282ac3e51589414e34684791df541460d58578a0970eb4218504789ca1cfc3a44339867225ba81cc46120573fdc216502985da09927eac23707220d227e3c5a10b793ede25385169ad307e46b44f89999e3c2267eccfd0c992bf6166864e929733c4466c66d06490ce657e88cd067222e246fc5a70cf10ce619c8afd11be19fc2088f130c023e24257894b08653e26208867f1e2618042688f83888e19327b1c0230116016a76ec53d0a6a26a246fcafd11be259a758c4790aed38660698f589c2f0c447864d698f1234d6678875d064a25942db4c998b42080c2df4afd95fa0ce464c83cf1cbd32668368afd86720dec45c8967095a19fc347887f03f21e243ae8afc95ff08bc2d381ec95fb387474349d9895a134472683ad1e4125961df80b709ad25663bb87630b9523e625688d3805a00a426b43398672253a457c31106ed219e8348d35116520f63b28f8486730ce44b74831878a3c2c416cedd0ecd2086250880b893e269a19cc80b0672237a405c339101623e4469867d082220b43008820905b10cc1d686ab072e0e6403a848f0ca6022c22b480b867222bc19c880b10ce104441e837d0d1a19f44188c99105920f61be883c929b02fc26348e58b1616f246ec3c710f9235628683c50989234e243905290170ce440588af911a0dec457488d88c22232467c3c510f9202e19c88df101522ce30686810d352286250887c912708d47c5480b86f6219c19c84111016224c49f88a0914f0c8437b48a18d1e19f464c895e912724fc4ac480b8cfa202c440906f12d1202e1be880a90cf0ce446f8866911b122c217486782be219c208833906f6229c06088a120aa10cc217800d0016001c1d6822101d2224c2458965111a07e41e28afc9127415421983ad0d1a030466e8411115e2594446867d03f21e2457f8afd19e21ccc192866f07f6131a446c0c1111a385c44948afa0aa22cc21748a18cfa26f44ec88a10d2207e43c48cf10e660f1482548a78cfa10444678f6311ca22bc3cc87451fae237446a48678672237c47c837b10ce0ce44a688dd114d22ce2c290550866234c7e348a781821a3c33e84111ad23c4c3c486010e66229c4594d6988221a3c33e89c5193226da4a6c37b10ce25344ef48dda0aa23724a6c881114f07e41e288a68dff1a3c37f494b890e19324a2c08900b524fe347872891f30ce446648f7903240aa46ec4331f8e122c2c288d3800e361a466d055085d219e347867d0dfe1a3c33e83390822219c3cc874511be233446e8fd710f6234a46fcff720aa10ca433c68f0cfa1044218837b1fee219a45ac75d1cd522be7b190508d63127c35848a781821da47434825a08e1d9a221c68f1f050da629c869a8673110c352860106720da44a690371e1e1044453894b128a16543448824914f104447c88f70b2a1a1c412c3e50bd21ddc3b185c88b9f0e643544339888625bc208833906d21a9430090371e1e23cc4b583030d1e19f42ca86890bd21ddc3b7849f12a90ce61b486a50c0240dc78784110d1e19f445a88a7115e1654344849f07ca140c2f487770e7e1d8c3b784e90672173a1b4cb5106d21aa2410cf1312cd207e17a8654903716543068fc0900f170c2df83d31c31110e4a7844310f6201a40ccd650ca9201e221880706fa40fc49f867d083a104440d8821104a1a3c286879f0f1e25243b9881920d212cc46f881e99fb35a432a49498eb61d0c39b8683093e14e47ea493f888621ec49f494186220d1a49fc961100e22e4060897308221a3433e896f0a1a1a543cf878f0e161cdc3b984c720d219bc4b5906b0649237e2cd82c70b7a332c46cc3d3001d230603781c890fb19f4758481d8cfa23043cf480790fa0dec46c837d103a1a3c33e8807100607e43c7876520523a1a46cc37d107520761be881c90fb21f44b748c18e6e3e2243ec68f06f6110c43e867d0822259c78987890c021d7439988c1018222ca462c48b0b0923060fc8fa6917f0f1426548b3878a1334286864d09162252456c13d070e0dda43ec8e31ec61ca4459487b89161602434c67706ed205e245864c902b0bd417680748e5319f437fc7890eba3c2a221d06d129e0df4221882108220df440e90671029110e37f837b08861ca40608411128221f44b2804720711ca61bd84110d1e19f43cf872d0e52419c4a14729927e21ec023906088873c3c2088817118221a446c88df078e011c2c68443118a1ca240bc8ad20ba22ca37fc37d117e205c45f894d20da22fc1bd86fe917711d4300865290cb009403146ff8822219433f84110d1e22243cf872d0d2a1bfc4a481f91e2618044bb804708823edc15048658d1e219445d88c7008e19ec789879f0c021cb467e8440a0b7416c3c448bf86fa22fc410837d117e40b48318ff7085a11b43be868f0cfa10443c78773104a41a440f506386f622fc208837d20c61a3c40a8f831039418e1be88029f070f1c33e879f0f123e0c396875d08860a6455748bfa0da0dec45f9065018219f4208889f1312011c81c89d90d1a418a81cc67d03f20f1c81c8443064a1cac334878e9e4b0ee479250658cfa10447b188c120ca21a245fd06d117d41c63c7877320d141ae0f782c6917f) (ReplayFast.packedGroup 6 0x77c86e4af195e2047c08a8a44a39f065c0558108a39b167472991aaa39706640ae4df5801237d28e4c3ad001d471e712859d231e4136002800d209947160398288a3870b5414848e391c621aa8e0c3b9085546fe1a38343033a042a8dec6730b8146ee26b80d3121d46e68cd90d59f9e43528a1c6770cea450a897c069225d45267d7894312b622e448b896b129e0f04182868109423b7a7d7c67f1f5d3f1e7b991489acb0e046b28fc70b8546de07f8d19236b0d148d9c2d9047d3f1e1c18d65004a3f1c10c5095a12a14b28d8c2dd0c7946be23783f0a323464445251ad89fa42328d5c59d1c4a17f40ee918ea3370c2433c4c0f88523892605d19b10fd29a65348c0b07fa303a6a3c06f00e60fc46a351a9897605248d49127a17214b2405d127101546a62948149001d469e893880b132146960a3852898b3159462c51858caa461432751a3a30619e2596c415165946868c68678a337466c4a7519f8ed617aa8cec3ab001d466e47989171dda25ba6efcddf026146661828aaaa32f0d1c8cac0af0cf1464e0358069074940d633e903491c722ac13988e2a32327a4139893c9acb0e0c3d491910116359417b519187061ea432a518f8bfa18641444d678b3a17f46b385bea31b0c34187800ea3070c4c8c1518ba30e194a3d4c0270f5146260cf8138a30f01ac036863c8d3331bc61e869918d946162338494a3070c54007518188ca12528bfc2db047d45f62328650a2f71a6c340896aa2f30b6c12250a1922e0e2c4795099868e45e41a1495da1424264289899292af258c4ab853312b945e616a819d074945de49b860d126906ee0a280c7037605f28bac4b7062a19e28b9cc7f001e0334269517181fe386c27e84b507e1316662c89d0a2df03fc1a4516d89ee45ae33b8342a2d319fc6ff4901920223ea3f6c94f0a1a25823f4c9a50a1a27423f3c03f04c91f8e23d8c728fc31f843f4853d0fc51ade3f685330fcd0aee15d86b6a2cf00ac1ec80e706121e92487c8b9109e0d4c3e9435191e6213c1a887d291db243c1c588ec814f029c0548678839f01b403881cea2cb0c541a150038382400a8b1c193074935361a18d4d074945860ae817ca2b311e48ac515f897614a28aec55122b7041c27f5159878214346245157869a22e28a9c4b90859453e8a9914ea2ab268c3fd85051361454e4aa85050fa537c62298df1082e331a8a8c4a12265453e4c7850b0fbd36fe27d8dbf09ed45362c78f02a29712242b751498d0226b28a3c89d03f223828a2c1f903ee21128a1c3bd210945061d583f2a27f163c2f4513d84da062c133513b8a9e3c3a89cc1c31d5d44de3018fc0a26b07d46685133a1921e62898c6830d0a23f26a9c6830a7a129c6a9869aa25f01b42b7512d84ea39aa895c3972253188c3534e0f9c1e1a92893c4a1094e263a812c60320493226246848500e91d2e3a58c888e0f07e43838e869ad319ec6b450798d1e41e2892c673095e41aa891c6791cff169473f512191be003a836c3bf20d9447e1e484d6a23b12ac26b911b805a0f6c006821ca23319bc28c5117816e445283ed07d117144561df84d8a2270804106800e8d631ac43af476f86061a143b75111896a39d2887c61b1e1e193c875cdaf0c9941662b086a4a04b19ec38f8799204a1e043b58645052a4402808d01122013b8e33d868f20b137f68758e868ce31a2c1818670955f3fcc557477f87c617623a8cdfd087d1b2e771877e8a831b2c3a88540a21b1a0c253853d1aa63332885c531058544263938766a0ff129c83f51078cc21462882c47d1cf91f8629a85390fc1440e29a8952a203163c2f5489b8c1a226a7c4c68f1f1136863c7858f1b4143fe2ca86890c06089c2e550fd8aba106429550fb88d6159a87cc46d1e4a10ca87bc74b0bd143d600684bca1e7132c7f98f08a1e307e47354ebf82963afa877c415087d416682c8788a1db1e941ed506f8cf641ba875c7450ebd43a66e883f6a1cf19ec81250e59fe616e2871c4f909f611bc2b550e188f610fa86fc2db1e5143762de802d0431436e036856ca1b301c424a50d787ca316a86ac4b5193d434e2088d22a013402428b50d188d610ba867c2e30c89433625a8678a19711842174e078822381a864c7450a3134161e084790a1a34147af47498e921ccc7af50c78a723f6a862c53109fd430e1e0887ca183172c85fc7530efd42f60ed85dca1771a3434789e8a17311ac21650b78782338a85ac4b320d542ce347871ea163077483d50af89421054262c50d078211e4262843f215b1cac39a50ab800a00341ec50a989e219e2853c02104d126f634789bca14b14c445950a38422170a850c5112131427e66e84f69f5301547d4509d800e01541e9901692031434480509b8db213e21a6c8f3069a213a795cf2b0f6142663f8850d0fbd425e2328419089d4256235856ca11f127c43e508da11e143484646eba11e14343ef86eb131d423e8478992a1270fbc2ef5091891e114a847c50313514236283898ea117165430185eaa11317742ec82330c71421e0368566a10b0c5c18c800ea10716840f6507da0fa23ca840c6910d1e26ea83fc533193941f61a787d2a02f405c22a507b85960a2a83cc7990e8a322283bc677072a0d1283ac3ad085941ce18b85a10cf1254e29c8952a0db1274268506b8bba176c833c47107dd)))) (q (q (ReplayFast.packedGroup 6 0x326402f81451ce60f2c007907d230625cc7e78fba82e7460c7e7414580be05140b8c3cf1c310516279805f1ce632640b985bd0ce619d42cf8c0b09e605cc2de859f0cea19cc7aa8c991afe017c739800f018e05140b880b501f20fcc62c8fbb8aca365e4b0910318d905c606385bd0b3e405c05581710269302e00780c722be052405a852d01f203d420c856c82e705cc2dd86750ce6017c1e5837d09e635fc40380c71b2e02d407b8c0a9b2f19d40558d971817302c4b94145818e19d4339908d01f2438c0a280b49d9703dc1a34d97868e0d14118900a937b19dc1a2417389e616fc02f83cb06fa32646bf8e73001e365c06381731d963eec84681a513793eee0be813b089a098c32a4ecb818e03e4765844d028619541318130937b26f48c180f7026e097c1a349bd9f5e302c4de896112ae15e27d8c3ed0c3a17626cbc4bb029214b472a8447083220646cb4173818e02ac0b981349d9703e425b81bb21c535fe02f859d1afe0f3c2de4e7387a6428a6bfc4f300be0df464c859d0b7a16fc1e991ab1caa111c20d8d7f1b2f47240dd807520060bd48e34d7f85da1864328405f870613cc02f8c99242a10c48b94d4da3063c32262c23520d510c62cf83cd0b79017e2798c991c6e017c7aa82c71b2e0844670837d06363da20e7c9b30a062692096cfbb129d017e27984c506fa35fc8e681cf025a10c402f864f0caa461c24491f92279017e1be8e3719320bb402f8d4d02e633843c8d1c90a5910c6262812d09e60df46bf91cd039e3ebc0e1805f0862378485d895512e625bc4a7896b1172245c3c88f73093e16541828fb08f231e444b7405f86fa326417a82ed00be35348fd8ce1239247c2096cd7f09e613141be91cd039e39cc8c5864f0caa461c244863d236201bc118834904da44f407b812d02564582739c1cf09e613141be8d7f05da353467082f500be480c27984c506fa35fc0e782f505da353402f91fe9aff131483e8d7f1d960df48e68431038638dc6f0852d1ce605d409a4ecb9afe1314327837d239a180483e81c31d9626f47d789730d8a45ea6bfc4f3098a41f40e783a905da098c8fe469986361e921d4c5c30b7e167c1ec41cf89e608448518027004200ac1378d7f09e6326410890a3004209bc13582cd048a0bd42df859d0cea00ac0138007000638dc1be81cf23a604dc84683a9242e192c8c0869912e5485e3268dc508b948561ea90a29a9b170c2de825d1a99484e1a4825d0b7e484633a8344a41f1684101920d845a07b2905c03f04d5462e02f8e57231548261a1920781f60e92902c4a10995480e0738d7f85da0bd46bf81bd1b8e382a8ffc2ed05ea33848ff83d90b3e47f413185bea40316544b551fba3f605f28ffc1c3004200ac098817d01f647ec0ae4dc78912371a6bfc5890b0635fc0be51fd8386162409c8583033e37ea8fdc14700ea12242a385849017202c43e51f9846218f28e6c59d2399365e163859b046a17741088d96a3b706841d251d381fe0d14815d1630261073e8e9863d1e2a40ac29381cea3a7476c8e981cea3b7125432651d3a056193429384610929471e01d809aa37700ec13644f3870613ca8a4cc7f2345418625684b102b941362d082050b7d353633a8d4c839f01c40e7916081cf00ac07349539dba254c4da502ba3021934239863ca01316848264d6586223462279c38109e635941e791bb079e39826b2c4f31aca243c804837d0e9140262798973121e34044b0868d1172250c4aa8c770cfe11e4693c5390f391d2606981c30b0605f416284d289e71d241c082c71eaa00b42cd91571a4e37d40ef821904720f2c1a383430bba176c835810709e6187c83083a48e930e043a44d2b955626ba3a4cd6522ae1d243f6837d121e253c0e185890b0612446958fbb8a062552695c1c30a8a03fc2a8813923a601023a4c7491a56122c48781c30b1134ae3a4837d12e6476c487902b0386253c4b7868d12d634ac2ca8de122913b2e29885829a5725ac8e38955093e338c39a872f0e4a1cec6398d0d159311d46954749a2ae25cc6b28961121e253c26287491d96256c56485310a723c1c4aa4ecb8a6a2b223a4cd67082210844ad84a10a6a1d247dd90088e931d247eb44c592e61a347d784c506fa25bc3c787730f2325ac43f89170c1a165476544c5929e25847d78943238e0df426284110f2147de10c91f583b634626ffc2731bfd47ce1848e74a3e300ac0ba83d9075e14b28f7c61923ba194a8f6c6190bf147ae139829ca3d31514731502ba056474482051e781a639328e3c94f0782250a49cc6930d1e24e2495c6910d2624aa798c3cd1e613f1630985f89c3f1a7c4654ba18e3e14c470f4ac98d1a25bc4a7896b116619f43624ac19926176a3c8d1ab238d131623c84c5087e199c3c8443188623fdc85c8e370a4e410481544319fee10c421984871f892aee55d8be515920a645d44abb95760a5414d8ac095772aec14b8ba0a3cb460c8ef51e388ca15b27c1cf830b85457e0a4915ea3c30b2c14651df896619e28e8c07323a1477616582d10bf1476e2ce837d239b47342df51d985960a22693cf551a4e0b1a86cc06921b1065e0cb810a9acf16742df8d67005a16f26afc06f1abd349e0168d2707b1475e8c991d5859e0bda8e9c00301a245826dbd1871b6d474603682f6a1bb077414741df8cea) (ReplayFast.packedGroup 6 0x96452f52bba38210ac95d8678a58306fc2c1484d83be086a3ffc7bf109a06ac3ff41b38162055200bc01702c606ca95fd1dd254718643274d53827e354a91dc3dd075a114a8cfce5307ad43de16392a2947b19cc91d41fb947a07ea7eec41521ee145a789c67b1e2529861398fdc949b19d42ec46fba3d609cc8cf86fa945b08d41364a2b808e111228cc4a70a3128a65158a4d14520a545164a4d852e0a645274a2b9456293414d8a60a4e7168c9394fc38c2a3f0c8fe52bd9cb6372c22952bb801a002c18d52b9846a0bc41334f57879e3d5c71752b7801612e495ac52d249a149a959c3c9083a1152958c4190a8e149a7d9c3d51f654abe2d082051c5d4ab62ac86a4a557178466485f69a0f098409846b98d72341a954c41b0bed4a9e0c98344a54b11240468461092d22d645a878884eb09d42d94df3889a37ca951c24504c94a860df85510b054a7e2b0871ca53b12443f0529b905202fc40446238c46193a94cc2ed046209b294bcc0b0c994a5630f8d488fe7187c32747e1838e162235bc7e10d6e1fca949cdc509fd4a46182827306c94a3e342868d07162be2946c5a30bf14a2e2d192898c4a17e2943c1a10acd4a160fa8ecea5070e7408552818772147c219527f814e003a93ec343068e06748cb8f0d021549ee1ca8892a4f312b426992778a5a49d67b58526a4e718942ec4d95800a3652938c02300c549be10585bea4db0f3c268417382e6003a605c473181549ae2b186a8978f12cc8e04a6d849a29b452a424d978e09441268baa978f2e6c12b8bc6a02712b41888153202549a6255926781fe13ea932c4ab1c35498e71a92618056134267acf3f093e33d2883c38b060e0d82764c4a71d91418e07f81369f8b168c7e24f17814a02a4294449b8c0e1a0424d496d8916113a489c6131bdd23c616b8d488f5f26b43fb8505133d1b164b68913071623c234ec6330c6e11cc354465985ae0a4232bc68f0cae1dcc2f490630cb21b1232bc7af0f1e195c34e4e3988c60fd2631cc63049609545e34c639756093c5cd4c538a6a321c3a291070d352f763478e3895eb3c5c2c04a9b8cfa1c7a2e3cbdd18a6171c63141fb95362bd40b18afa809b005c14d81fb0099291608b8123024a291292fc00901c1496e2ce925aa4bb18a414185f8a4b747746bb52599d460a221bac19906ea376a92bcea319d549560348071092d494e0578110a0eb118483a525182aa35d60018d74a49f0c1c1b1524d83360552087c19f021d492e016800f079a48da924c5bb246d35d600583da8d33003400586988307060c08b8d7501e12f2e19b8bcaa48f007c2de821e854f08ac15381ec85a7078c169823c832f028c6a08108815702ac0cb4cd9803a33626d1c10f021a01a46d1446988d20ecc1fb5245875a42e222fc45f08b615da921c5490a514906051810ca47f0674087523d81fe04e291dc61b0bb148e691891831a3148de0168220a46b08e410c5233841e0b1a918c5a507d617728fac30923ea46da917c20f193232b42df832f076200ac064800e877719cc294852d077642e2916c6a50ab248ae235842aa45319dc27c4ef188f60f0c3218ef10b650c8624f8320a44f1a3457c52258b46176a911c4570932106c22a52218ee21eba90fc2db04cd1afe7d686bf1cd5487638f876ca13f331c84f521b805a47226f3c5591bcd368633d8da0a02b1a4c80a5219831e055290bc1e50481482e10c837919d507ae146828903d617da901c59d0bf147fe30a864ea3fb18542fc4e038e621c82367c5a31c05004603b80110d9d47ee20885f6a3f304fc6ae51f1860a0d8a5e5c3351795474e06084cca39b185471251c78e623cfa7cbc5d722fd399e3408e6680f717d47cb404d80f60132495c68d125524e6346893891b719fc46d4e8181463a02746c00d1d193cd61dc8f349ddf1a3c7774067830e019a6d8c2d11b61075619981d485530aa466f90dd04420b5c712518b803e34228bdc67b0e3d2bce33d8af2a2bf153c2c2510f80563384071403387ca00cc54250978c621a9a7f7d10f1a393e0e01583d89a93025c6a44e0d8c4238326cbc4190a4d1b7625080bd098e1b746894c0b85a23a5a472c5490b090c863c48733098e21f419083bf11ca1bda279c5350f0d0516035806d0c71040e2fc8c930bc1017e1c0838309e6017c081848b0caa0bd42c08589037a3302081c4f300be39cc64c8103079e10c42de8673203a135a081c14509e6017c1be8e731932302c7aa85bd0cea167c6cb81031f06003c8af90970ada067c83e8d0b06893e0e7a6800f020a41f2081c05f18163d5427985bd0b3e365c2ce81451ce6405c02886fd020642346a3ca8b1525040e64c85bd0b3e16740078d970ce6170c6a38fef22063d346638635227a040c6bb844e9b2f396c6e5844e98170514279805f1ce632641e5800f181619cc2ce859b0b7638646cb915f029246bc2968419220615b4037863d1f05440e0828f4c9b2f19cc0079103211a15946cb8972a2c3402c1a24e199c3201ac176803f04dd440e6a38e191f77041427d91af09f13866122920b05ea099a605c4f31932017c73981450796003c2df8c0b0976457c0a4852d088e106483e918323ca38642b683f300d2062c22e4c0b89e6326402f8e73028a0f2c007907d23063f3c8468c0a9c3313146bfc23518b304141a34c0b89e6)) (q (ReplayFast.packedGroup 6 0xc2486a516799c2459a76fc67d1dbd465e18a91968553077415450b5800646a2834c4b92169409634790248edf19fc3b745cf8abe173a684c31311bd310e2919068950700a46844a7f81c203940158e5e94fb009c1d6844b07b51bb623086ec94f3148c66349ef93de29fc20183ff07f629f24f7c9ef14f210242028a8294f3310c2058a7893df27bc62253c18cea4d2a9dfc0db019a39fa9decf0f26be34729ddc0d91c69434e2bb90d30a2d44268848c78a06716348198ff3266545b61f1822522d905de296817708a540761e784310b7a19cc2d084d71c2640729dcc7990e26493a9dbc3c519e94eb629c93aca76b157438e53b3847207b29d8c67d1c514ebe2c585b29b53494c6d484d2a75b0e2c16153ab846208d431b4fed9fda4bc29d4c13f22654a7633e929ca74f397c83a82f2a74b119c3e553a3a4ca4e8671a84ab2135416e33d858d20b54e7e0138d86a73b12bc87d911ea73716342e4539980a637c25edc22717b527be4f78c54a72f12b447c8d92a72b2bd424b8580a7270cb407247918cee0c4418981550f2105a60608168a72316246928132a71f0f5c9c6c3dd004e114a9c5d38b13c618344f3538b8c0a181c4f0538993ca27ac30189e8a70f157c29581990d59323e0238c8f05414e163128deea5070d0c9418346a5cb4b9415b5297884249dc25d80e30056008c78052218b1a3f6c9108ac4964b17f42fb82d70c751b2e365864295434a5c32a4a9f964a2a7c55046d9895a38d42a291e91bc2498c052907509f2161c36c8de509ee0c447b48e5aa70737d455b509ba136160a9c0c28703d94dfe1828324a6fb0d141a382d925f54dee16c8244a6f310543a585e8a3730c248dc537783ca45fa8fbc0ff1a524c948c191f68f171a4c183878a9e0f1564783457b8c0219042bd86aca6eb1564466c4b31c451c0e0fc87610e0623342da53738a1a0f148024ed58b16197c76a85f8a6e34c343398e30a6df0f1481a536d95e2176a819c50120654dae36985fca6d343ec2d68cef000a03829b3c2f10c9d4c2e28385330f390aae2ce930d25f23c040ee802505564c2a9b2c553263318bc35251198f561c543a3911906c52e962359318968705540ad819b0a4d29ee53e843914f52cce5528b42964b011454f8b2505362cca531cba504b2298a9b1cdd107dd4d86002800901c54d7e16c8db2918301ac460535d805636929adc08900c14d660138da4a6af1a4c38f4d899b121aa29aac19d05b20e7a845c273211543ce1e390f2a00f02a480353538a9a161c23184fca6a303649a7c4d30e2f19dc25784b122260cba2f5c5eb0e2e0d82890c30923e6448293ad2751b05084e10985c09c433884689534d814a055a824c02320910176044802300b94d2e6e883f2a69312ec25c8c9ea68f08d468c916f01fe359433b867509f213ec8c9846f03420fac03a91a3059e00e4992826494bf297c129824b14a946962a591a4a68b0034144828f05ae3d929a1c4211b714d062d5930ca67f0024001821ca67b007c021533b88fa190a99cce01005a36ea99bc6150d4d4cd625584af0989188e17686229fb303ec1888fd89b5718646d55333878e16ca998c3d109ad4cbe18480d5065d4cb62558e3524d2134406b80cb07d6460c7b4532b8cc219747145329861238ac1bc92a107494c9e2d283eb0bb14c96014801f026d4c8e1848d18a6430c2498fc59b23720b1a98ec37923254c6e15b837b00f6114a98cc3ad08654c5e23d8ebaa53b02f471450fb8016001c07050579146225423e88849d2b0b6c82b4ba388d63a52561cba315962af414a8ac2a0d3066c87d4dff8cfe37fa4acd0690b2a25627f3c06f047d27be53f8407150927b64f689ef1fcd1d4620a87511d912916967929d00e929065228a40a62b12ac9364e3b808e38ea989c6030c854c460d0856c85030a042fe530f801e16ac143930d884217f2985c05b00d60234672828aa613003c63f911ea60f113c982c4552607023402d51518d2219f48a84e9992a61a6a578c67506851bee30185950df528e610582c68fab2bc408d812714711f2e16e8e988f8f1f1c3ea838b0f952e8e5d18be905322eaa5d1c29b052e2e8a980c2d10c960bf297fc6330c7611b42fe52fd83b639e2376c447092d1af637686bca5f7079411f52f98b3a170297bc5f50cb14bd62ea8678a5e7174c33c52f186f633a41bb52ef88b60b2436452ed9d460a42975c07100d21262940c5f925010fde23883f6a5d306740885195867e19e43d280af18fe12f2056c0ad23294b9e0488074a5cb0dec32c52e39ba2328273cc7a51cf14b860cf810aa5bf076c12f823ea5bb076c79d52db88d64a0296cc0fb068941d62239074a5270df40ae517d89a633fc0754b2780ea38348be871c96470bd432a809304dd29fe5918a7f08023122591c3f907fa2a32493c68f124d2446255929291df0c1c555488184ae2ef2438c8ef07162442436c86d10e20e2c4404a49a5b2090a520ca41149204645914a41824e2902551d0a112e52a7e54f8299052a2a8a54fca9f052e2c9a96cc63504dd4b5e4a78823018222e296ad18306894b4e07e8136924f1a4434989269f2f11c47cb85d7001a0fda968cded13a5027604e8cd2a59f154c38e52cd805a0f7a965c02b01d14b261a292c7833202d2962c02100814b0e1d683dc9737184c9124a5f9736) (q (ReplayFast.packedGroup 6 0x24f29ebc22d04c94e8e2d5827f0bf128ee63e85f8822b046408a8a3a95df2bbc08f8a429ea33d441bb52bb9926088c1a14f27897602d21b9c19906e606ca657c5a90b564d521b8ccaf245603fc2d48f270bf20dc495d4eb986720bca0e8ceb903a14e6e020806b04792d0619b8b40a4ff007493f4e63829e156c7315389818e05f29bcc50313651afe44c88a3114a1afc44e40c58b5210a42ff409f813e05940624c0b8d4e302c354532ba79a4adc8c652efa7164e22972c48b0caa114c0458f60a5370f1c412933289bb137426f8b36a2a319d42ed4f6188a63d842274fe3894e3e2609f93789c070b1c1578654881b140c6718e03081938a62c68f029c4309fc2d5920c9be715243544d4b8076099269ad3630bc1346e93686731c5d22ee28384a70a66352a393c3e50d0e1d7c3b387530e4e4e6c45d8c729a2708b41354c53862a35ea28dc5ab03d90d8e30a86a4834b1b8468981a5026905a63408535199900660b4896106c600644ad436398a625c469a8363097f0bc41058e010a36193a1b1c4bf129e0d8c68d884f06a61f4c2b4834c9a6b259c6298971070612fc4118293197604fc4a7869106c625ac2c684ab1a360a4c65d83050cfe1e7c3c7878922d21b843b28d3504e216cc0f781f7077e213c26b82f1016e0adc022816a98a712fc4a784ab06c625ac3488d1b0cfe314c4b38e1d1fc9314e1c1836310460a4c65d813f12d61a4468d867f08fe45a475d82710c02180c901896e897f346c1c1837f052612fc33f8cbb10464b5c25146dd8356143c36e45e78cf64d5a2b9c67b1f11146e1c1820b1fc619548268df286c70dfc1b188b88947128409f869322a238a42b98e2086c70a4c65d84a30032256c09f816912c20d8c4b9829319761a4c33f91690f3e1e64138874d18a6146c30085e7251a25ba1b1c2931976128c00c895b027e0c14349816912c219fc3cc871306c60e1c68e86a712e2180423f8ebaa02b11fc80a4e55855a0ad42e08e550bf9493e2558e3524d24d541d584d0a143064c935509b811e369a810d183001e16ac7864ebd87e2456a6f9cdf325c93abe2a786a91d5e386e0c98d889aaf0e94167902088c70b741d243a388c60e8a66dc087056d2bb6138928c8f2b002c00380e88e3319d43398105016912961c1879482d30a4c65d84a506f60dfc1c1801902d2372471a8ee5235212ac411895b12e604fc38c909b11e642846ab4719a2ea3c3407087192305129625285ab1c3605a46e483b11c6a46a42558ebd001d129670d81691b920ec41bf83831c6a46a4255924f0b5a4da47518ccb25424e8c94d8aed24d2336c2c48df309494a6e9d18dc9076246ba927c4ab1c223af605184f91d7346bc7a64e1b82d237242c58d1b06f600641df8ee50b3624ac4b3867f1d71346e1bf88b88e330eac93441698e32160c1c1837f02d20e340c8819324520d1483e4169a5420dec1bf838300321c642c181a515ea16041498d1b09fa118c0b48e1b1aee01d20b4cd3702d1346e0d280ff1a3605a66e081689cef18a46f7416982d225ca38cc01912b61c643c6c4a1129d1c6665c837f1f5e00641bd854f125614c41c193a910451b6e09f84a10e32493a0b4ccbb104622e44ad894f11e604fc0b486db0f1932be65791c109f535de4de82d91ef91b1e8c186c69a6f39dc6c54d1b81fe1b943d183a094ff07fc104800e8f0f338496546c79a6e4b52252c2b71aee0ba48ab407780ee3af2251c38310450e3657a81c90b0502ee1c6929b017a02ec464438d8fbe1eec06087c480330dec00c838327b107c62a284b309f100661bd838300324f844b9401989664f5c2948d8306f60e0c1bf8019117219fc346871f0f5614c42598e4d09a20eb401581f105861e1c34088f312d629fc8c184f525e907c61c393ed2141006625985290a620e0c1bf82930fda32ec7d7868d0f121ccc678871f0f561d5c4b0882311724b5c4a785790aee346c0d68e2926fe4cac26681a7094a128c161869b00320e2c1c692ef08be1b1c38681f106b14fbe05a8e7ea7db29fc27a92d4a7af0e0c1bd93e112e60dec1c193d70ab606cc6f2813d06fe0a4c65d868d117219fc3cc87130f1a47c4479838706894f5e259838306f64f5a77ccbd103b22fc254dcd990f1915f654d87570cfa0f0423c850d206a15f40b38ef899e706cc6798154a0bf417c35053eb803e04c29f4c9cb139a22cc4e853e7891619529f2c59d24dd4f662a293d8a7c7151443d53e1896615649eb8b509aaf14c43c68d570f0d4bd697a8346a7bf1aa40cc8d88a7bb35d495a4a7f9c9a12cc93484fb014629fa9edd3551c694f662598e6327af379427c53d598fa091416d9202a7a714344e653d19e2a149a39cc73906494f3e8f48545243216124b4c59d0b7e394c72e487190e225a26eed1e90a8a3772956c61525594bb633b92ec9d0b15847424f9d8cea19dc7518f9d0cb2176a9e6c0b102b51396253853d09c94f2e1c58786a79344c4345890ca78f129c8238ec8a78b14cc23c8750a78711f43a853a585e6256a9aac0cb01ae003a980c09727492526281894886d31a0c1b452b7883a4ada85ac009216941a633990688edf1a343b7526386824d5292ec099260133660958cd8a493169c92e4fc783c249220cbc12b032d075612581d482f31a5c7e3405d82f201728d4c4ab24c537ce0468df2a1ab) (ReplayFast.packedGroup 6 0x1f2aa59c54f27ed52c6067800ea53b127c94e54af846a3b2ca4e9120a6db0b3c168936c9d970c5476554ad82923c9aa55c631295318bc03a54a791f23632a52c09f2241528e07b800ea943465c8df4739893e030439c84c6a93f08b4100826aa93b0834997549ba00e19e2a4cc4b52245525e05280e2a2330e2c2798535027e4462a4ac4290bed524e29a82c2953704fc54d549181b23932314c6270c5201d267dc27319f5523e751828ea91b0c440cf819b25e20d2a4f6c04713d9522e6ba8f2ea91309cc7df5487827e129c3a54cfb882a129c09f8cfb0a3952162aa92c0a733154c9cc4ec19cf20cba3a5c74b1d81520e208852c9b7b4cdc3528dbd1b7144fe31285a3227e4e1234ec69d0d4d44063af876b220152062559122a8ff13641df8cd0a8fb14c49fb547b98fe134a9fbd3f70d4951de06c8e32a3974cc40074f6785d20bbc03a4cb780d632da552c6ab03263d9a519c6250d5928be0368071039115862b08074858b0b148e5443b8da617fa21bcaa5023228bc21d8437087a28ca8e5d4770d5105768e5815d28f3155435453198ac24c62a3bc2f32395340e2998d029d7f108475f54758736425a984ce13261151ce4ec82f2a8e3325411186aca8df067427f4dad84d636b4133533584d6099c0108dac9b6b19cc99a4d3584ce4b9c13547498ce619dc69a444d8e9233fc06981c309b216242c18027089a0b146da546d81160182a35c3951b8151a62d490cca89351242fe546781560d12a32c311072a38aaa31c5491c45454e2a4924322a614aaa30c50110f94d0e30a8421268607ac16a9336a8bf1aa41ce8e0ea8bb1854a16512d8b1a1a1c896545b860e163c13985ea9bb7376c295545984e63e8a9ccc48b0aaa0bac329861527323832a2bc675061a515699b8ceb23f9514e1c391f085230a4432c82d50d4d513e7b0944f00b55146245887b0b1237c40448d871ec2513e0038cc68207168c08154258c2a19323adc7990f3e22843a2875b077e434a89fccc90205381e703913e9ffb4b3c6fd8ffc9b7b0b540f58dbd24ad36e66dc942523f9513620a83e09b5f185432691ff0d4a36bc99b544b9ebe33e428b54499b7a19e287ac00921e936f68e081831b79511e2d186250bfd409e2c69026a88b0f24987c3d1261d510e71881510842339424794051b560a142fd5441809e114aa1fc3d51e3a135aa1ec0631de6008c26b543b80c63bcc01292f89b23108498685fb0b463642a1cce370a4d0aae1be859d28720aaa1bac421261a0dd42955439a61a0f4c143836b23e550de7298526a86b152433985270be250b2987c3db1c62054c98754338da619e2a18c54927ee50b2a17c1c711c91b3e31286cea85b1524352542b8402444c2d491f2a85307347bd54278c5a1a9aa12c5a92455508e31286a4a84315242c1538da71a3392a0fc55909f1326e3488c9aa83b0f24268541b813235c253dc0a3021502b6056810a945f29ec5174bd587fa2f5289bc595226d506624f93b0837314cc9d441b589424a72032c1b900ca06d2a0bc3c50b1a3ef47f9cff30b65505628a842aa82719dc26b4db59b6a05f259fc6910f11137e26f8b3ea8230efc72f4e058b1a38125e5cbcb166d293e1278a4e96630cd41998b3096832d045e8540f893e3b7aa06cf450ce6388aa05c25714b9502626f8b3ca1bf19ec7f24c85895a3212620d2ef1881293633a86770bba437c52654078bee17f416b9258a80b121c24780749eb30f3c7ac540387ca317aa00c15307094e6e04792c509b14b7e05384cf15054a4e2d081db0b7d49ce1ce926a968f0e5499b477d8a7a3b222e9d29302f9097e16383dc843f007c0ed825f00824e6c035806d25be087c2ea94010756460c0b983ee843f076c00f825f2736010403592df0efa174c10f8b4706f2007c020830923e6491c33c8c7f012601b400d919324e650047888dcca803007c57b5195989a316c1fc8c66968f007c0ed825f00821df49cd806b25be174c10f830902e647cc8ca8af78b7a3cea10fc01f03b6097c9cd804100d64b7c3be85d3043e2d1c886821906f62bda886c3cd22912bde0ed825f003e010403592df0efa2d1c9cd933d0ba6500457b933d213602dc09a4af795ee007c0ed825f27364cf4020806b25be1df42e98b472802443484d801b026a49fc5a58b9315ca1e94114833b18792bde0ed825f003e010403592df0efa2d1c9cd85d328061e9473c867924fe02cc57b5403803e010410c806923060e0c0d9879515ed4fbe281894ea21b007c0ed825f2736010499e806b25be1df42e9909b221a2d1ca00821f0432500c3d293eea807460c18a813508620e0c55b5401867e03fc8f99194a21b024c18481730cf231fc2c4908c8efb007c12f804100d61df496f41838a3e11ac8e040a1814202040c14c31827e443232bc6050cad138e5bc8acb02c62d7a270c67b0cfa26620b9d0cd02e5137e27084e309be30ba270cc3109c230ea9f7d27f0269491e1848344a3e719e404fc4bb0972003a00ac015013d2d1e00f821f0b36491a599c3b923e52a9e33993ee954b2a945998aa7087a2d1a9ffc6a70add1df60ed877d1af20dfc10f4d418256028c6a0810a8dcf096437353fd8b1206542c053fb8b3a39dc59253f9899e32f29fbc6a90b064c042c053f5956e4b2c2e053f38076071c04d53f18922194a9f6c68d0d26))))) (q (q (q (ReplayFast.packedGroup 6 0x4abcae2d4d524d9570e218953eaa7b1364adf939b2a7957069d492e5102e4f9c2368815086606fc2a588c4ab7f134c09d8137096206fc08855bd8d1e163c13a522fa45e083caddc6750b7d55d61e7895f223e55d426b55b9a752327c4035127895a449c7b655b7877e15caadac59b1e1956ce1e6918c933b331c19c40cd81b603347084975933a38a44ba5511aa22038aad8c47f262556be72d8de68ac3158c2b042cd859a0912ad6cf3706ed54e663f827d1e71257e71795391ead1f463e8895e9c3719dc70d5577a03a55da0e8c59b03a14db6166936ca91b0e4ca4653998a924e62272c68309c94a06235928081cf133c073551f8916115a9fcc3af27f11b9e00986e6a16b002c85a53a98b3e547a88fc4af223d4c2e34993a8969f1a3c5a752758d224c2a79ac00b1e691e4618a879092b318344ac520b83ba482a86ac67321a936863478da0a2fb12cc93a5061a0c245f2ad5c309236d44de3439136ab53008c80b55a7986629dc1fe8c28ab4319d4ad0918ca9f353cc216807101d653e2174c2e904cd0dce33b8373248556963d2802b07bd42866e08d37214249548af525180e24942a61c6790f4a133c7c14951895638d48d480cf2245015602a802e91db23b44a853bd9e1e186c9de94c2ab4739fca7855a187d61782acfc4b3224556761848235068e04148889112ab3733745d284feab3319dc88f8e1aab2f12b42a493df2485386e18694b1266246321aacbfd06aa2f824fbc5890dd5246e2a488e510e7386c3544417882e4222407c6930d1e21cc4fb880f008e246aacac4af29611dfe300877eab1b08bcac6416f82de161a17fc4af193d0ac615882feab27043492084b109a55646253853d2751563e005842cab1b09f40f6558b8d1e50629e3c533278d38266e08e090f4518e62338638ab13067c0ce86a8ab0f158c352558582a214b2ac1c3390a552926524826c829b0c641cc814d06ed49ae9358e0d0d4d52262ca8415291156061cc926aaaff34942e1557d845e3ce285ec3c71dbd320e85e8c82aaf719ac2db5579999e3a1aa44c30729110576023815caaef122c1e793e708ae08ac2e155758962327aa60c53129810d961838273027e0d920b5c13d02d50dce2a48372aae744bc2c2437386e61aa2ab8c5311d714f6e255941d27b5057605e8a9c828f05740a385491b1133ee1838cfaaadf1804327556d813e053c296556b80d608cc89e549b9cfe526aab4ce7f0bb518761bc83a087db18741f685deaacf067c2b35565a25251e4522556381ee3b2c10f813690e71a4c3478872a7a319cc2a493d12859558603682fc99b7336c137550fa2524b3ca878074aabf0b44136555d85de556e01d826ea37720548dd52d9873a4b62aa1d1972a85556690186cd2aaf18ac2155555814e038aaa9c0af06893cf62cd8f3d075641aaaa8c69d2aa21a9a48ac6930d1e2452aa8c2db0695553e33a937caa9b49cc94f9129164601d2aa5c4b71f7544a61cd9128aa6b0f34a9a554998fe1342aa3c4b12a8154a62cd82351e7a54a42625545813e149aaa1d5292a833264108800eaa7f31fca68553d827634942c440e78152039aa9dc12b1ef954e62cf85a1296154be33a867326fa028c085806f033a54baa9bcecb193d54d62cd83d5229154ce51785849c0711cc2c04b6f837e04c25a4c81727ce122c5a48b6f08da33f41578e0096df122c15984529693122c7014ae3892212246e14a918b3a45d22b5c1a10ad5004652086b715c62a445a4801116dd3e96755917f0bf10b2e14582cb1f4954c6082937c95fb08fc8bf8afcaa5f168411f8af09dfb08fc8bf8efcaa5b03ec1c98348aa5710c490a8c7f26aa460c00780f7016a3e6e09a813700763e6aa94c3ab0b79549e85c8338aa4b436468755198cea5462a91c3d51c2139861e78e6124d954860078e112a3f0f2c2de551d993e167c8dc48078b860f2c40341df83be16faa8dc137213604d2a8cc347068a4a4c8d95517a80a19527acc431079e3d642de85a126a907462cf81d0aa2b4a4c68c551380da01c40e6551199de029aa3cc39d28f1543e40a950d89221952226c37d0899542e24f88dca0e3105483848f7902e122c47b92e4aa131a4c43e550781824ec2a82c81500ea540e2478654aa0333bc8ba4cd388ca1932254c4a919a553fe86d8f60a9fb0034003821ca9f702ac1a454f99eda11aca7954f78b5617e2a7ac1eb0bf532a609a8139003a32a2928ce4924a23db2a79c4ad24ed53c663f8678a9df041c0d150db80d2436aa76c6130c9953ae2568678a0f304fc83c54e9a4c2003aa73c01d09ad471e8e387aaa9cb03ec1a454e3873601d2a70d33f0979537e1c8839300e9537625c84bb085a48642954e8d800e3a32a6dc4d32963037ca5854d9a9aa535e26984d107924d52a6ac4af18fe4d541e884d8a9a7169ca6953bf8ce64efc26954d38ce61694a68d35509a5519e1888f8b28ce4bc29acc44f26b2114aa67c5d709f9533633985d509fd532e0df8138a98f46a4a635261a4c2134aa64c48b10f62a8471654c787b63722853c02d214d454668c923922de25048a880390c36187c1359163005204c2a62c2350c363c3ca61c5db0bbe169438054c188220bca984c0d32611529e25694a6a97f00e413554bd807628b2a5dcd79294152e6052815a89db0f8c07684eca96f0eac2ee54b5838e) (ReplayFast.packedGroup 6 0x264c4d288fb1322248c88c8828923f588443bce6b1d0e2782409c68d0d2627cc409891f008e21da5f6c3d7092631d46128bed2c0a5884b1195f294a717f452985f6ac470f041e28980ac430f0c1e289769a573bb44eb4b65924a34ac4454b0792662aac44c4a7594ea2222568d2f92392501a509c90b0aca284c5b28b0715a205944158841203220ba211d11f12a64ad42118f98ac3f26c44d1929d107d53364d989a5253a2102a63d13115f149563fc87cd0ff61f0c5f987fc9d6b208c0d5c1ab12c12fc65f88c07052e2b4a61ac58d290d30be75a8abb10052dfe4f289cb0a7226b2590c3f918512a6e5908a9a94eb26845558922886f10dc4a14a4387421fac551811b82362cf408c8a748237046c0938a4296fb30d453a8401185d10ee92a849700e60a2421d4b3b93b253ca507ca7502462e02477c95d0f861f343e487f9141e23ba59bccd110e12c864118b2107f23a7c5664b2196fa045c59b4a9b9676045c5bf4a47948e048c08b8a42948f2c8408c8a4686170c2c8c693451535521e33d9022a8df0fc46e28e5b00e653d27e2ceb50f652b067e285a30c262b028c7d18f0bed254e0058952a38b1f1c82c509580de01a417e4a9995321eca1feca7507fa30ba6d8c06f00d20a247e285f9048a36c413250598aca1adc61d4fc980de0bf41374bd387ea47145e94ee19d9e39ac4f047eb8ff21eec3f287eb0f9a1fd43ee94870f85306641093b097bf18ac82c49298d221a4c4944a9b8cea265c8c649dda56e003a4eac289172d271e4148991124625dc7f1898e92a710a495a47af8f5e254a4e1c677034251ba4cbc41f0bf9260e84a85288d971b2c3fd450f8fee267c28789ca836b20e43fb899f036a26e24bfc9871c7620e24abd4cd2c19254e4dc8ec7133d24c623e8e58921324244ef492d907e268c4df893b0ff61b744e7491998e2242e4a989569207228c4f3893b1216268c77689ea91ff2f841278c1a91eb30641278bde9107246447a897f11063bb44c148979206225a448c8ff125a270c4488ee1138d240e48189dd132e2754776893088a337241d594c6811302242284909906a26dc4998a9b12091b6e4f489091f921b6a4ddc9bb1211587663a898b08f2273ab0dc2dd1b852b861f58a4c8fb71f6c57052c788ca125a150c0470541351e42b884b10a620043e086dd10b130b6afc885e96cf1954327848f090e0b7437292c700e928d651a8d4694e305945b34407ac3629c41fe84071859586e6128a6f08023082b0cc7a308ce3822b0bc7bb0a2220a2b0ac5a32c1b3f3ca4c800e9813101c2008c089503168c7864409ac1a2a042048405151d2a06540840b1895584e44485110f8558462278e5b13dd305e9188e7f234130463e0851310b12096412889e94d729ac60b8401182152a62cd952ea12f425ca5486a6ac1b313463384071525419e21790d10e39323e65090670c99040e30981028d7b31346a386bd15252d2e2d385df03da0b5c31c4a7383ea323a538ca7107f229ca3f7cb93022e2d2a3edc40b08022b723ecc7db0fde11ec3ec4bd399925832533ccc91d2638924ddc92713d2275c41d89372c2226ea532c7e50fd614f43fe4a5794ae093c5e98a6714d20fe453256118cf62a6a3edc47908fe1f6ab07c2611efd10ee24b84671a7e10eab06ce930bfd502e63a898b134645644e74bc59ede09425cbd2ff0bf1294e16b828884a31b4c2fc4249972e0924529825117512e5e5e2940b172d582e0159554ac13294c5db840117652f3e01583dc94bb2974127825314d5297652e825b17892cbe597833706662cf2597cb2f179d581e74983bcac0b26841e08988a16326bc28189a0951713843cf89af134227344a489e894af2a2c52b46db9076268449b86db13752f5e6268a931a8e101c71c8c6697ab002c00380e28d7b101c6508c6683fb1af40fe42a3854642c2412c889104a226252dc07327fd29666e8800e94af296c52b83f914b12f4e1298a8b9516101c2008bd295172f545eb41b794ca0fe4533407d80fa06da51aca8b1469580e3e0850b10a9320e3398c82ac0321541f2885cabff26c44df853d13d51b2e3f287fd2792181436555fdabfa144c28387e4abfb1fc428589a8abf731bc60d864118cd48fe33a83bc821f48fc08786a8abf3214420a8856abef09cc5a755f58ea61cbaaf9c92104e6221a412c3c5104a3c2a4fec8290fbe264c0d589fd1fbd57c61398888abdf11bc1f792b70acd57b61e08efaa1cb0f148728fbcabd719f43c78765078a57a62d9866b10f94a6e23d83c108193d5e2c6929a83e303fc0f84d4d9c223532673cce71ead351624593990b090b1625882c499cf0f3c7989017004a3cbc957805b00da02342198ce68db321ec245896d27fa35120b7ce351b9237848f485450db241d40b755e7a8f23c242a4942d1bb611b4216915300160552784c3951be5381e3b087751c0e3c22a17d47926ca51d4644942f00e957962458df110f5578e2569127075a14b2af0c311256e460aaefce751cfe468a0a3c14722a55776377805b2bb712342c455d985b61a9aaebcf571c5e032c06b8e10abab083c7288e42a827504c197557581b255d2a0fc4b3283d574e71a953ca89f16cc33584caa7c738b424593e310f6071ca278df0aba338b4377951eab9f166c8f955cd838638b2ae5c8150ca557261b98678ab8f)) (q (ReplayFast.packedGroup 6 0x221e49c8cd0906f24cc13988988fb324e4abc8b068d8b1f643768327041a083c100837f07020de441b8bd31b4a07bc36283e707422c84981922300d60264438c09314911b1643886c511da39ac1e28b370ece1a34333873711aa258a441c4211c4655b48f194fe906f0c9c106820106f20e841bf96150b46294c2108b83154630ea3ecc6ed064e08341078201065a07bc1bc83a106fe0e0424988650fb224e41478a130c6626145e983d7106e225c448888708fe220c1e08c2497a71bb45c1c32d04020834a3d4985930a21c2509c37f06f20a3c1d0838115462fb463f8f2f1f320f6c6ba8b430846526450947d986fe1bb41078493041a08041bc83a10fb2283c5518b2107cf51bc1f385a917a5283e1ed8d75239216a4b1747d9841e0c9c1068201065a0de41d096150b462a8c61b8f2f1aea47242fe8e7719bd1bb650786ed065e0c043ec9599170618cc1bc8a118742284261fc45708aa4bac0498d3e97070de449c837f058e13846958aa30f1229d459ec75d165f3c2c9e995ea941f0e041bf87d90dda0cbc1858b2f2b320de433b8675280e10849e68a0e965f325c01080372445283e55183a11206009c507813b196e32cc1374a0f839625745074903883600bc0278fc90f8f01d48ee826e8ddb0de41d087c70dda2cbc4818633211a4bbc5518c3e92072cbc37687c70fb20de41bf8381167a032406a86d31206325c01d9223132e003c64c8bce92071f643e3837907020dfc3768b2f167a035406489030da6099484a91dd022232cc09c4b3d839649043758bd526c24a5c59e8a41003a00fc50a806b179e16744ea4b3d8742471250acc971eba115a376cb2f0f8e0de41d0837f0dda24e431992ef1546285457787991dda321c74e89728ddb2cbc3e3837906fe0f9c70086ec920731f448146ed8f8e1f641bc83a106fe0e045518b3d0192035436990592abe100413795a70bee02643764b3d92ba30f2597c7c706f20e8406c80df019e36b463e8903151718cc508caa31881240e369825105b62e5a3e3c7d906f20e841bf8381058e240c3e3908d09c22a8c5088b3d1a562a2c37f8b2f22312cf684682c71546168c59e8b8320b3325c01d9223132e2f3a5c1cb8328523dec04a826e970742541374b3d8742072c920929717022cf408b905892070de416383290fb20e841bf83812c864d745518b83127234ac481904b01920354a4c959f001e405c1178c971ec60992825c1cb12ba57ac4fe4fc5abd6253a5c1c2c726ba168c33c84b5096652e45c180d52c2a49241178c3904ca325c01d845708aa4bac69f4c399ec60bf404c84569707072c4ae93612aaa49fc0118a0f941e3f123ecc37907420dfc3ec832f0cee2e0ca478aa318720b1c2698bec9f33412c92292511f312fb65f6890297071f64197867706f20e845c18e011546134c61bd08d186d57ce0888130a0af47741324b8386f20dfc3ec832f0cea19dc187830d09260e8482b83e713aa47742698dbf2be62a8c5c155f3a7aa2b4401c8264a0af0de41bf87d9065e19d433b94070822124c1d08381058e2a8c26983d709c24fb4b028c2518ea415c41f904f13151f661bc83a10fb22a8c61c82c72c8a57ca61cc4930c664bbcb0e8c38ac8b0de4551849307420dfc163964307ae240cb028c751849590e19496419e1a037c0678e7e8fb31f6470095f386f20e843e3908d154630de1eb9605184d1f1e1bc838101b2072cafe92410f8d1f66249837907420dfcb2095f30fb20f9c5c1859d25f200ac1ec90ab075a58ba5c1c3d716410f9e72d946f076e0f9c59247d9ac820de41c080d90396124c1d08c3717063ad43ec55f3ac820ca41bc83a1058e2a04af9564186f22a8a752c7f90fba1fd477187de95df26844d28ea5133d045608a8aeeaae73d74ab9563f97d62eb414c8acca2f355848bc8266ac7b3d742c4563b954624e45839639a98e3c4c4f447ef934650644d847c787421fbc3e38c3c8297052c25c84290a593bb6776893497df4234613917717dd3bb644e89e113ca3bb448355f19342267c30689a4a2ef0f14490499ba2ee24f24cac57313c116d62c685c91cca16d2490c9a12be2248a443c921133626545f98886ac6f0f144d0563588fe27322d2c5a50bb148fe33b923e964330cc5908c36ac67083c97c4d2b9266277c48288991a562662260c78f206a21f43b284c0ac631bf422e53458b52265e9a28996ac5f2c9403989d4ac5b01ac036863aac574fb4b14ccd112cd463e2d4918eaac30b4417e555faac20b6caaf55618c7655845244797892a1e5cb13c03b027525d633d8974ac4b024c51a51958076071c09c47a18d1a1e82623c5df24ba09b2202d195080a312c1ff8c46880b10141fd8c56877b10a41de440194ee30dc2008c32806b29bc5668e9f00692cbe4d18605134902865b18b81167a300c59780a0921324ac48456218eba3d22628d2ef0c66314261dd08d0aca242c61d55f387ae124caf99605ac42588c4cc55f3ac3a309288cd4c713492c1e5518b06a0371e2480d9118aa1742ecb1085732231272609f8828930b30d436249758cfa2814af98994882f169466e8416906f19ec3c4875d290e39ac2c78837139225d42be8984859b09bc166826aa23326844c4950b135d2c1e499890513ae0c1c5834fa7801610a44f9c09f25691b6e9f684e10db61e24484875d1f4e) (q (ReplayFast.packedGroup 6 0xd41c081ef041e0ff420881d907422a8c0a18461065a04549ec803719924adc24685c52225076627089bb12120ecc8bb8fa2822b0de41d086c5006a2a8c08d814307fa0dfc86e8327041a083c100832d0702105c04f8115006e332424681d8822b15148f48de5022a13fc2e89254882f118466e90cb08661234005949903b1050e590902d19ba332422b8545028616121fecb8302350ece551888713ae276c32b89de828b0eb483a8ba52a6610ca08dc6c506f200d455183a107020b1c0a284e102360efc1d98417065e19dc18792b507f9105e1eb83bf09c20e041bc8bcf256e0ff64dd857312110ece83a83ad179e0f741978003004219dc1ad8109037e0ecc088813687674f3c84f435ba0ea0d6c664914f16f90d6e1d69075279e4034acd411b858e05142708379006a2a8c1bf83810766046c197867706020c3c95a89bb12121bfc53a411b87660b1c362814506f200d4551837f07420e0408d8c9719aa1154b028c23159a250c21c8c2501264b1c2c1411b86520b1c1bf837907020c7412383fd0236044c06a930308aa58145378acd00ee1aec387835a823702dc1639361051e046c01184552c0a58fcb09882482374d8414780e3014602a408d86ed24a90ff605b82c7089e58141378a6f184a3d8c8f0840b2c7e20921d9c2c7028a0de401a837f07020ecc64b83fd065e0c043f584610126125c4488039231a107420b489187660de41c0837f0d8a00d41638145192e0ff419783010fd6024c2308675007e001c21993d9199242223f5c4e1154624e41d084572c0a40b46108c25160e29d41ff95ea87fb0dfc1c083b30822051416386c506f200d405b8329003a33542c48f5d08c2024c0648497086e332444892b7001e08bc5a543b38d8a0de401a8aa307420e041fe832f0cea0c3c20092a508c200bc8c683b3211110062038cdd279e33221fec411028a0b1c3628379006a2a8c1d0837f070202dc19483fd08c2100406480d51cfe10dc66487eb11224adc007822f03da4784132489189c224e44dd89091f461e7c4908737104222fa3f5c4e115460e84b028c2114de2c1c201950a886f567c7f4440188c211d455183a117aa40f4219848d0802490421b4401a3d23f2478d43fd880e40b41378f6308ad051616380350d8a0e041bc814508020ff43e387e7865e19dc26947c781b23354b1e43fd86f22a8c1d0837f07020ff471a832f2b7e19dc18792b5021a0454acc87ea87fb0de4551837f07420e04b2180df01b24904a798a432bba046c229847507f910061639075075a1f1c2008cd50b111f1e19795991f3110069a894b127fa16241178dd304c9051616380350d8a0e041bc8dc9028a504c06f80d929e6100401f8cd52ae510066e4837915460dfc1d0838101be036492094f3080211d421bc11b07f910062278063086e1faa0a2c6c51b920de401a8aa306fe0e841c08cc926a210040a286cb8e2e135a0a2cdc91b46325c6648aa30742037c50a8cd51eba00fc2c281451f263dac54d925488033724203847507fa564c08d43fd8d961fe201ac6c506f20e841bf85a311da1f9c01a832d0402083419388972c2a33245518037132e106c88983dd164212340ec840107f9171662384018466087c03a80f516dd0ff61bc83a111da1f9c01a832704020834b0a837f112e33241c08aa30b460cb401b899707ba2c8498185e30b8a091c1fe82630bb64bdc5f88ef887fb0de41d088ed0fce00d41938201041a58541bf889719922a8c2d1832d006e265c1ee8c47164107668a7896303160ff201bcaa319920e841eb8b2108c2125c6c0809302760f5c1d0960512c500d647687e706f21b142d1837f070200d41978677061a0c3ca0388910616106c21093cd006e00e44818ca5021206fc0e387c68213377c2c240378842168c1d08aa3006e042464985f91bc607646528021080107661d08c2882132a8c2d183a103b229f40108265212a477465981091e562a620eccaa30b46178c2e283a1048e240c5e48c9703b20a2416b9224806f2a8c2d183a1077e240c01b8975192617e46f18dbf229e30f24bac97524491c8638f872092eb5584133489186f223b43f3842587ae0e84050d605154630a201ac8ed0fce0de436285a30ae20e841bf8381154600d44cb8bcf084a032406a800f249208bc61c8265192e3dc466a8f0108ae52e464480a1254204b2212c5a3142a1094119843b987209ba212ca1520ae224201ac38106f223b43f380b715460ca427085a307420dfc1eb803501920354031881312ea2b34212822f03da09c43c7879f0d2a1d9439b871b087616cc4c08835008e226221dc66b099619b41b08922884b018c2d19615001e3e9c21d8c930bfa17e421291c125e510ee2f185c5048e2f240ec828900d639dc21d8cc916410766b1f81d917d525d64769604806b23b43f383d706fe0e041bc8aa30652168c1d0936117aa58144b180350cf2324c2fe85f90c4e2f1a4b1d14f184d00d62d182472c1a19e493f802309660994a5c909523ba47646598d3b2c7e291c01a48ed841e38023f3c7e7269d225e2d18e771d1e17f23f3c37926a20dfc194832d01be1f9c1178dac912330e450a82648fcf168c63f86ed0bf2324c14491d900d61f9a376d2f31b591b161bf86ed041e1b141bc8201051e24e40f783a115462f4c4ba8d2b0f1e221c3b28ecf2c6d) (ReplayFast.packedGroup 6 0x58141eb83a30d8508be1bf838106520cb406a80fd2b4e0f5c200825e81fb374464740f586fe0de4560838127c60286b0283d71851012e0a1837f06f2012c1fe84e1154603d449c8d2b0f121d740508aef1dda0f147a440a186f20dfc07a893902860e0401a804b07fa13844b987890e661c7c3d583a1154634ac050812101fa07bc100820d21ba1b6c95b89dd07ba2fbc73186bb0c9e195430f940481fb0e041fe84e106fe0de41978677060219d4186830f14ea3ef45b28fb1045e325c01c918d13ba305c1f593271e2208cc30094050d4203f4862422f84de4b4c40a40f586f20e041bf80350286012c1fe8aa3014204841d08ac106b6068c100820d064e36945909303091e115420f800f2b4e32d43278dab01ea04d46b691ad1879068e19786770cea0c341878997280e003c20d80391b6220541328c7d23da0912025c121245e101c1bc837f02862a8c2708425028613841bc8407024208bc01d8cd502560dfc1c08c97006a0cb455180d501920ca4050843507420d6c6d28b2108aa3c0436994b9257e34fc0d185310096193c2fa8c2f12021fa434282c280972c84130864b009630f448083fb1795101e1bf8381045e325c1bc803502860cb4551812101aa032419480a107422b0491984e11a56101c12f9499256e30ea203c93908ae11542438411086e58e45f7860123c2193a117c32d045e101c64c82cc880f08bc1bc837f006a050c551812101aa0ca41d084e1080e109649c8d2b15de1e2477683c52c41101e1ad8da52b4d08be1bc838102860cb4551812101aa032419480a1074209ac11789dd293630ea050c37901420ff40a1842481430e040a18121006a0de41d0837f065a032406a806307520f5c27080a100761bfc5518813080e0d6c590849500e6118430b81eb26d51bfe1eb83a1158246148f08aa32c0a1b0eb1f887e814302841c0837f024203540318143006a0de41d083d709c22a8c40995a706b6101e58396050ba10d6e72d946f058300348c740a182860de41d0923307ae02820a1d35102431b0c01a82c107fa101c090837f07021bfc2458143192e008491d4143806a0b041fe84070dfe122c1bc837f02861b0c551812107420e0471688c1145e4e7c22983ad07ba0014001820d048a0cbc13286770cea20546d8835a8dff0de436182c107fa2a8c203812107420e040e5895d160a2e0408e87b302ce05845678b63004e4cac6d246c385824d3a1fec20f07f9130e197830d0599101e0908143006a195c20383d72156083c1664407824200d40a184070cae36541668d75064e39e2203c20f242a1f1a1d1c86516460182090ccad0d860b040a1803506f20e841bf83810f9e2a8c090848b12da396c590412195461f3c1d18c97074230f46148b0915a6584cb0b84c30242011c3eb43a395460e84ad384071cb60e8c1f8800d231e1bfc14781ef0e1d1f6622b8c972c21101ea368f7900c6194c20380071b891f3e1d081cb154625745828c27170204743e883c50f9d1b0e26c82c1806a050c19682c100561b0c3e3cc991c311b0e16083810d861bb65ea8bce8d870b040158329028600d406784cf0d86329c01f82f50ca650cc8c346c38582133c1968143059a079499a45d18f1e38144ca42c1865a00d4160801d164600fa160c32d07020b049b0814305990b0619680350286037c6e48b23007e0b3400683f31469062e6e495fc828700d41bc83a106fe0e045608aa30ba21bb40a1818b0d8a2c8c36182c08d8b083c10683d707ba10061d692e485832b04163832f07ae19dc187835b25c9062e1c0832d00562f5412f414386f20e041bf8035158217443768aa3074232b41608143192e547c20082632a1a062a200caa30742581458184e1065e0c047ce8a750d8a02f44114143995a0dfc1bc8ac1080207bc37f848b0286113a37fd6050dfe3a92200ccad06fe0de45608381065e09bc1878f9d0e1e51b42458401089d1c3ea8f96050d8a1bfe537811f16050b06656837f06f22b041c0832d16460b049b0828f016e24e41378f632a3e58143628a6f17d6049c81a89208ddb2a8c1d081cb12ba23bc75a8b808d8b1f0c3fa87dd078658fa32bc021194e207c01f45d18ba2195c9a746bb84ba0fb440a465786fe00d41bc8ac107020ca4196802b019e48cc5919335007e08bc00791c929020f24a79924114851746365832d01be36b4117843883934ff40e485888b8b477417e443981be552220bc58b290d04566598264806b00d41bc81150871046e1d183f4822b105c08d8327041a083c100803506f20dfc1f38da5022910e63198a10882f2e0c08d41d9a3123dea025cc2118562eb45668b611792012c5bd411b806a0de41d081d902362a2a1fed5bb065d0ece1ea95b2823738041d9803506fe0de41eb811b065e4d145e743b3806a1b141bf811b065e037c06c87c71b5a0b34aaf8c7d29ed076601a837907422a2c01a837f06f20454a37800d07cd046e1bf83790cea0c344ea806b23ba45e451d8266822b0e845518037985230cc1fd8c3c806b00d41bf838106f2046c0f7820f041a0ff42708115006e0efc1ee92b70fb226ea01bc37907020dfc01a811b03de083c1fe8115041a00dc983411589c258144438b06806f046c10786c507fa13841bc803506fe07bc1c0841103b200dc10f93d91992177c300963a806f046c1bc837f0d8a)))) (q (q (ReplayFast.packedGroup 6 0x208c4a186c313d9368e33c8f15256936060ac81991af7066c3544d6b801e401c05184f89aa336cc3524d2b819203fc99186c7045a0eda68fd01700464c0c02d844f00da40020ebd20d001d01361078e3301924c8c116800e80270f2c1078e3300560c244af83812c16038c0518dad068a0e742e2820f12be10d42d78247229e2ef45fe81d70026098437e8c1b009a2b92009c20f177a16bc123831d04de2a4c6e980131725344601583a88dcf14c43d045c58ce63eea0fec02b0cf255540538bc7045a346453781ed097a171475080991a21004e373801303f9337e1e694b099bb0ecc7864cd78f4a3d6a655c02b0b3a42ac670900715a1329e197867727c2501c5ef8f2c991f4724144862d1c4931ae11a8b9a98bf527c0074c49a3260d0a613c309001e08b41a18c27068d013e1c0830922524a7c93993e12a023fa403a8815280a114c2278c97009e0f24007911327ad311e7199501222531061849129253e49cc9f08fe9280a4d6261ec2f51ec130ee06483b6986f1f3c0e44c33845a46fa617c0df019e290a615c38128625142117cc2b045e1f3e17a87ce9857016c04587ce985323942194c27820e355a612d1df208a3782524c23104ba347c5244b058a9e2c121dbc309293a38fc07f91db02e6401c00783b709fd308e8ef904522f9308604f8b80982f0d1c095826a97e316b47e94bef97da0974118820d061208040b986730caa0d6c27b9405033e3d3236cc48b19ca1b625f6c20d04020c240b983470b5204148894beb9d962f1a5e9cdab0bf12eb632a940501f604da5d2c3db1aea47248c740b5861238fc99180ff175a08c406484b7016a0de480543bd813e0ef2524c25d0c9d17c6184838106f238cc9b08b0714922fac5d2936117a617c40b9960b0046115a5f5c2310bf217ec326848f1a7e0d6c0838f4c802315940084bd388a6113c0118da4974b3d745d24b0786120e041a38d6b160d2f2e3398b81242237945e4d2e10a512f1e3698997001d2eb6a4e8309264608b43698172974b49741374b83a25e15bc65f94e49493324c67591d914920d22545c6d315152e0680591db0a512df6007842926d52dee3699495001d07ae71993370c2a44a41bc8309293a03640648251148e324c92b81eb001a346459084bc96c700d430a9587253e20548ff4b61806a18543268b370fb62d2e30a848b090e4cdc94386a48df3159c37c4b3784024d0c59b8429231d2cdea2e86150c9a444c06483630aba1e5a590c363084e157c40a8d4b00e92c2606780df001e1e9421c4b0786120d0c71983791ab629ba582c38d0b06041c9534b03845a099c569d09523c2356c57881ec959f0c240649563065d2b361cd8d5089e313c41c64a9b81523eea54cc23123ba099a545d1f3045a42640f64a7da8f2153c1c64a75a8624f843754a6f868e29267b88264948f1b4c0078f250bee17f43168288948728440074a3ba25e072238bc7171e5e19e46778ec0946f12b4a758a37208a49da51bd4eb1c9233bc73c4a159c66036406f838106122844a588a13845a36b2508c3c91e4a4c1a4efc4ab1c3927066bd8345073a05624ddc6d30cf249f41168c7e92130c2494b8421065e080452986731c62388c6f289092421172e2c685ca932b11cc59249858b464aaa4bad303089d240e48189629107027c44149639be651e42a4942d073637e46ed493988420804529949d061250ac04f80f72422388c484d2571b21240e18494790a9250b4a1a8ddb23e63ddc100920c920350c401a48ef8c4a168c35286a7110e1e8c2aa85e1073e332416a9446912318942d185db110f324c94548258842393440fc4ad01ba49da409ce491b2a35d41ed802122260b323fdc4ad12a6168ca75830d29b51fe6a1a84ad2b911fae30a92ad1b791f6e30a8dbc86eb1524a1a83750d511f5e4ec92788f9f461c9f847b38d1a1a444e044cd9d8e13341e3897a8e1f12aca0e94b11c691bfe27e914e8db7396c17991af1d1239c2362c6d329d51b0e75a87d28d7713449308cd683571a343e9882312c225540d5902e886f25bc812887e884b0f1c7fc9332836b143c0da440bab22256a203c9b30ffa269428283fa8803169cac643fba99a1ff21d1c5052539097eb0f87fa8347102c2018c6b1956317a0a1d2e3146904863fc87fb0c0a1ff207ac4d31c6a4492050d40b2c0a3122025cf9927b900de3ed8a36806b04849178379006a0484025838106fe050c0d18c97007200ec11783d715460e8407a80a104be00da117c48b08ae4b0c7b041a3806a048402580f501420de41c0837f02862a8c1d0825f2b4e0f5c362822f034623da12fce931c721932117c32926b902861bc838106fe00d4090814300962a8c1d092a1045e0282119cdab0c9d08be9f1848b0b1221ec0e3854d01fb36acae540f586f20e041bf80350242050c0258aa309c20e84560893901ea03f464b822f0d8a437465a951f0c9e58143008beb298e4642117c37907020e8401a81210286012c1bf8aa301ea03f464b822f065e08cc9f392e51992583a119c3a1014108be66a8e2d0b0658141eb8f6b159a309c74f882b0a0620a207ec379074200d4090814300960e041bf8aa301ea08bc19386c501fa569a117c379074200d4090814300960e041bf8aa301ea08bc560832f164609ac1878f9d0466122c40b92e5021206fc74a42338742) (ReplayFast.packedGroup 6 0x19ec2e84ba59c2216fa5b0cab100c200d4719820f16c207bcb028b0c96c3018401a8ab11c66083c106820103de3cbc1df8b0d92563dac4b3479789c21e3c3b289670f2e39ac9684ab1961a52e41bf927115612c3603080351c6623b458681ef1256259cb028cd0964313843c7962b0eca4b4473589668dab19ec36a4b0d80c200d4184810d019e036406f89ba941f14f43d049d581be00d406c80cf0da60dfc507820113da275403591dd2279283e01a837f1b5a27b6116823113a9043601a837f11da38cc100820d0d962e94507406186fe01849f08061021a1fac58689ed0ff12c3610783fd195a16fc0158c990cea337c6e6410d821a2c3448a8b21166f208c4a189610afa253a417c829114220ba590c06127c22c3448a8b211c0a1fe2590c4ab041e2c8406780df1c2233742e04b21865e0ecc26b4b0d80c22c3459b93e116412cde107859d2c6632ac6534b0d80c24f845868b219252259c4b5905b12852c362ce8cdd2c650436030854f021a362c70496191d0a3fc4a99410d80c20434a3c8bdf1b821e8c16e854f03d72bd403a410da1420186086806101b207ac06a8b0d12ce24547024b0d841e0ea2568ce110b81271e1df9035129d24064108fe083d70dfc0f5443f8c2a354499b41eb821a018406a843f12022c344e38b3703d5271e47680d919f5240621f810d00c2032406a89010c2a2d841288b7b0da631f41418b210bed247e4d589991cd22712480c43f021a018406480d901aa50c467d820f0b3a58cc6de90ab075e2b42409c30722591e5e3cf878f0e6e1d942db866b0b1a132c4cf443f821a018406a80d9019210fc0b1d4b924e20f5cb028ad910262da40b18b87025e3a7c204443fac663d5c8558c8e80c304341bf8061087e0c2495d949d1c66390c3cb8f772bce07bc2708915269642346d2960520362fd23fcc98113ae24cc41a89b7106e04fc20a8bdc8f2f0434030843f0612527471982010f2e36041bf80631c861fe23cbce430e2d10fe48089c7087e1e5a41bc83713ad1e5e08680611dae3ddc1eb93b507ea1e5c202443f821a01844e38ed71eee58141eb890106fe15241b9832f03de080410690dd013e149c208846917ea247c3b3872d128610fc23a88e50c9a071c0df8e0c97eb275c49988991356274c13983e517e9240603089c71dae3ddc4808cfa9eef12b40258e489daf083c72186770cea0c3c2e092b5075a10b4922846d0d4927b64938e04938f01847bb43bd933e16544e3406186fe04340308e3313da2cdc030810d293a27b458688ed077a33ea586d45d120527b61bf80611b02043447683bd293a018c3fcc3d72c0a204c5868b6902ca2b621ded49d06120ef43fc94ea877b0c244f6415d877a003a030c06111da0574086816719f53a264b3896b128625544b09033129d377e4d6899f0a02272a67dc3d7211a124c0504061920204340ae88ed06fe01820b3c37f28ae2d841974061ac0a0f5c0308b0d15b2204c0b38165170e2da40df8158902720e44158829282e20d20aec15d19f612b44a9881299f70dfc0ae806113da4f3455849ed86fe0cbc100820d1b6651243fcc6730b523b5a3e4c5fd0bee18b4747415dac660ecc721410d9d121fe408695e702ba1f223e6d4f91e4a53ca3e4ce890ff20434184837f1c6608041078865146e1f32086c10d19f605761bf80b724e227b2086c37f1d121fe448a8cfb039639343758ddf12ce1f240ae8c9700c6000c0864ddf841e0cbc33b8675061a0c3c2e092b51bbe00848e44cfb9d121fe467d4f83868a4b843544f7786fe27fa5f8cbd517e13dae33d8ea09d133a243fc89271eb738144b34ec5861a3b12744c20f1d120ff488785c29df3459c6564e89841e0ff42df9215019e38423fcc7f906523be4744837f28761f327abd6331e9b55641d686cc9df31fe4184830d064e0ca4a098ec5848a4cd26d8d4070bf2504c3158f2c8ff31fe4744820f2c66443c19747f99b620dfc76280b724e21fe44f64ec591da36c42568953065e392410683da971f1b0c5c74db19d8a02dc77c8bd51b7a36c277ccec5019e037c4dd8ec5065a3b141bf887f24e2033c06f86d31df20b346d6826118fa2b0a77cc00d1dda31f46d64eed84a2555c2fe4ec586fe0cbc43287cd06fe0cbc100820f041a1b2c6ba8a468fef0fc451a47cd82ba1f4a282c5050fe91f263e487cd060e1fda75ac92910fe23cc4b58943129e245c8d3895b12de1a2433e94889d4b2554762894e9d43333c43b47f78f921f743fb87e50fbe1a242c6849f21793a7e71c8a34848b09149bd95d89d130f5c8a79605189933eea108549145e53748a985272b1e48624ffc87f104623cc4a18955122e256c67d896e82bb21fc411894302ba253a4f6c1cb13d91f460e5867b0fa227fa030c86528da325c030806304d201ac0028244956321fc411894312b6245c09f8047156114164cc89ab104214149d8405d80ba41242c44e198aaa0e7a702c67b0f1e1d944a18f031c52163c4f0443792e2259c21b896a9bf3227c2b988989bc7325411186a69bbf072c08687cd0fe21eec3ee87df0d2615f23d8c95d0f61043608686eb0f61362e7048dc10a9e01c46c54dd392b6253c251c4a312c127b64f6887e9b8b221444e88891eae22626decf832c6536ce1448ceb00de01cc31693ff0d5936c64b3914f12d6250c7ab894e93db)) (q (ReplayFast.packedGroup 6 0x27ee4c7899123f2264a4e3c923124a39a449748d991b220dc4e349c98986097a4e3c96712d62554a0b894e89870cbc18682450986099c01d89fc91b320dc12f80d90fce07bc49486cb077e58a23f3c0d90fcd20de12f8061041e55d418580b701aa032441b8e01122a50c48468e11138e170241bc25f00c255d4107830b01aa032456886ffa97202dc1df91410dfe24a43c48733129e209641084ca8dff19f4491899f131e26441f289c913f50c2e0308e432baa0c3418783cb11b1097e03086ff04be2094185883726ea4adc44c8c46906f0c2c494882504be1bfc1848b0517d91f4603a8561073a53ba185c82504be1bfc1848ee527c20c2c786892903de162c3e89487126620d43fa89db106e2712412c25f0dfe0184107895f118238cc9f085c597aa171468f85c08b8b2f541e9960b0b8a038a12fc6ff0612018412f81ef0402083c1068825142a2424512d2b70b5a47ca50ac4e113ef24a4496c967199e2f72412c25f041e080437f830900c224b44128a36925b097c10781ef0dfe0c246c0934b125a27dc1df832d0d9522d6411896b12aa245c45a895a93ef24a4668492d926620d44e989b7135622d609f835b87ca2db212fc6ff06122b340308e33016e097c185936117aa0a2445a890914ea0d6c48a85ad2a221274b058023276230e455d8888916b2f5405b8929197a19e42c588b50dd610e245ad4791912259c49484e1016e333c2d983bf08ae1bbc4fb84399832253a185c6ff142a018212fc6ff1c6602dc1848acd00c2257c460914f122a1a741ce80eb14f60d1c45a81cb087243f49d5825f03960c2c52082611eba57ea185c30b0f8510e68a78439125922d637f830900c223046f18e3312be2f544b18cbd0cf2004c68f470f991237c20dac4e11252259c45a81b48dff1c3c54586ff1d5e257451293e117db259c825892c8e1f2a2c03084ab169a08043874bdd9cd625aa5a6cb4d01be36b45b0c1e504892d36a098ec5065d2cee4b38abf92522ac6a43858d12d52a2e54581cb0d8627ca545c6ff286203ba4fed5611baa1a9a37fc061041e257c37f88c1122a362c0e5895d27c221fc496896f036a27f42ca86030cfa57dc48b48c1841e257cb19859d07960f4caaa8a2f065d1bfe030820f12be23044b886ff10fe0c2e03092b7041e257c0e5914f06162454517832f016e27f448a867d0f321daca0c89ad124a422c4d74a2f8cea46341e985c08617083c4af9633252e0f4c185832e8dff25c40e5914f041e24a437f89fd016e2084197887d0cea3faa460c061041e257ca188929118225bc3e988f312d6245c4a78821017a3a9434483070b2a19f476c48c180c2083c4af96330b3a0f2c1e9918d065e4d8452993d5088e16244608cb319aa09924f9d5fd17251e5e517879691db16ac52348378a264052077c7d312aa142c0774797918218dc55240ef9252259c3e988f312d6255448b895b0cf61a242c680ef07ca0c1c6ec46ff839625c44948439983227f205ec8230fa602f44a74061870201821dbc21f189200fa091d2ef0c662a5408c8123169a3a045ca40a187ae124c4ae80a080c30de4030435ba4ee411433c410d9bca04044c140618872018401a8309021a1bfc41b835b0f2e540444c83b71a312266184936118451e5e01a830923be12cc1078b0704620eec5c08de506890d6e030803506fe10e40868837016e1bfc25993ed11da1e5c59b835b23d245740754837806a0c248ef84b31c66080410787cf2a02411495a47cf806a38cc106820106122fb4a158231020a30841a2410d80c210e401a837f0f9e5274031810d157e58142708ab10192226454581ef0402437441b89f2951722643e78061006a10e4a4e8309151608b41188c21068a37941dd91f29517018401a87cf021a2c1a44cc7cf00c200d40868abf27da226454545b587ca16d2545c7cf156203240308035087252741848a8a96433dc41a44ab180c200d43e7810d157e2ac2586c2dd0c9d20de9f684691d4220da55fd49d0612083c72180c91b9a2b42086c43900c200d418480d9021a390c7bb47cf80c24fb437f914f0f9e0f5cb028abf016e2f541f98c45206a2bbe4c783e5133d2afe37f8061006a1f3c558d3ed1c6622660f78b208f9f1bfc0308c2700691bfe21c86ff0f9e2cea41bc981106a22644d589d3106e011c1f28abe8f9f037c0678439041e23b4a7c83cd15a11bfe21c84ad00c200d4719810d09ae083c02544cd806a0cb4583443980c200d45b08bdd061210e468c80c9076f08b411883b68873018462f843907ae58145588c5112ce00d45ee830909c22d8405b892b17aa2c340f78b0704622cdc3e78c371b96122403a879f0aa2041c39b83450dfe13341c38aee8f2f00d41bf84e12c0a1e5c3c781ef0eca2c1c4b393af13d9317e21c8061006a2f74184820f065e2c1c11682311876018401a8439184f083c1848ef9065d281e33e8921140d2fd601a8c271eba317a38bc3091c660804107820d0e2d2fc69b08bf097bb2ac40308bf5041e2f725facab100c22fd45eecc8f17b92fd621c8b611a2232b221cc439065a2d8251dca3b0b0110e6030803516c22fd4653822d0871329e5b080d901be36b2647c967125619ec5ef871f02f21db41e189871312206c4bc4bf580c22ac45b080cf01be2e941df8bdd97ba259a5efc98d20b627925eec92b0ba3) (q (ReplayFast.packedGroup 6 0x72c84681d682cf1bb4ae840bd809e01840268013006a0c241bf8e3307fa08041068da5178e02f45f5823104ba087c5d640bd8db2220c8a78565121602f458a404f809a004c0b3804f01be033c03093bb006a0dfc1848a1117e9059e12f832d26a2004c01a825f0532013452480610402059c88f85ad0612528212fc013006a0dfc12f8e328533004c01a837f00c2013c06780df01b22f1c1008a1283af159448586c3172103be12e93e6809b004c01a837f06124fb4026863325de4aec0eb8a0701de07bc10781238f121d74770896681df03bc0eb8013006a048c0268061160e08b4118828f17aa0a64a88889907cf00acad442998026048c077803503ae2c1c1168231051e0dfc026830925de18cc03085c509662e041a28de523d2072c4ae86c317290a3e61d803483fb2a6c071412381de0cb40eb8123002600d4026837f06122c0c14793ed12ce4bbc31985d122ee3002091c013006a075c077804d06fe0c2403081fd256e048c06480d5001e08b42d08ad303da09941118b2082474bbc31993ed26c2453c14783fb144e2efc5ff817907ce008c00e8ae702460a643e143e781c61b9c78b41fd802600d40eb80ef016e07f40648a4083fb4fb48a7843883af03bc19680ef002600d403080df019e0364184837f1b5a08b45214167841e257a077c04d002600d41bf8e33041e10da026c013006a0c241bf80ef016a01340b384cd046227b433981fd041a075a0fec013006a0dfc03080ef009a02d40b384cd13da19cc118830903ae00ac00e843a83af4d8407180a3068a0e940d083e722b5059e18481019e1a033c06f86d2809b00d41848e330f9e080410681730ce61b4c38c804d02b103be0308013006a0dfc18480ef13aa04040b380c901aa1b4c4f6899722262a646d28c3904cd059e27080b727da4a5c4b887890f32101c3998c870f5e3f6c7528a648203004c07789d500c200d4184837f041e58cc2ce83cb03f903be009803506fe0184719804f01de24e448440ef809e004c01a8e33041e07bc50a404f802600d471986cb041e0efc0f7962a809b0404964401386fe018402680ef06122b340b381d724e64a7c38b804f00263102027c06106122b34939929f0e2e0cb44af804e8e2f1854a0295ca83af059c0778309159a018402681d704be1c5c95b93b5065a004c3ec80c901aa4b6440a800f045a29ba3ecd511000600ac0118f8308ae11541ce848f1a7d1c5e02680ef02ce01840eb825f06124aec0098bf10192035419683091b4a1c5c0078f25260a4d6238bc00d045a347c0f64013809a03bc03081d706124aec9178061002632b212fc30900c2036406791bf045a30ba0ebc309159a185499b839d03ad072653d834682cf03bc1848acd00c2013471983fd040208340e4816724e6097c251d501106d097e30a81d7a80a19320e4d3431449059e0778e33041a01341fe830900c2059c38b8da52696101498190171e4a11520b3c615039103be02680ef02ce4f845b1825f245e075a12fc04d01de4f845b1816704be075e4b3894f12520f142e8416781de4eec2558167065a2d320b3ce3501df03bc3ec80b7009a01840eb9343122a059c251908d245e253c9b789668fb3059c251804d00c2075c9a183fd129e13844b392b701de42343ec83c503de083486e83dd122a2fdc26089208fb30cbc18693b5048a463401c813b04ca40a474b887283af1f6407780b702ce128c91784e103ad1f66251816707fa253c41089671252423446747c796162b5c538882e89474d4407741c9969619320b3c0ef00c2013424581670a9216020b3d22f26a2122c0b38581065215542a988150ca6185487c935882cf122c0b381c912da547c64b830b0016001c4a281088617331c21988c500e6188455241c9a45e4d4424581c900160eb42298c97273e04220e4d38f198e1c7421940ef80c203bc95b804d03920c2c375825f12ce253c1e284a303961b0c5c244a387ba0014106802105990c2e0268061269e0ca4077881f0db6397c223865708b903be026825f01dd072602680612862122ca2881c90c2a0bd49f8425f80c2083c73987c6809b0dfc02641d792521e24251879e809b018412f81d706160c24991949d045a1f64064804d106f05cc0078bc7208a0ec4983404da93a0c24026859f21991f6671f839d01fe5274991830900c24eec7198e43043e369409896110fb2343a185c1d727c2097c0eb93bb1d5e0c2c05b883709c2245c6e98822906f032406a80b727760ca410789291c22170433c83bf093a20dc33e894e906f1e2439984cb129d130e28690348617097c0eb93bb0616138426181ef27c227da3ecd35128f252741848acd00c2390c6448da50fb1075e12f8837293a018446c92b712062a2c05b80d903ae138448b86930f121ccc51b891e83af0364064949d061201841078e110b8207f495d81d69517097c41b88d900c24adc71982010612390ca4e806123e6444c49c8cee94835274184820f139338444daccd70b8120de4da832d136a07bc41b89c9125b29d4270892c939326d40f788d9106e39241df8a752c5126d612f89c9016e1f9c46c8837136a290453ac693122d290627087890e6625544b08e69129d28de84683f32bd627f65778c5a936b01841ba843689471ccc3a689c7106627ec25189a6906720a44158e691065269e4d38e691369) (ReplayFast.packedGroup 6 0x85c21d844b09164b94084803f0a924d244728419094614a201fc03f06150426245800b075a547c00d8d870211112e008953d089613363ed89fe8947071c40c8faa807f167401f443b80220cbc7c080b505f2125421d84a327523a2c64b909b1b4e01ac034806d091a30a400944a388760044a9e8eb5089715249a493d1286d10ee008953d0b3a397421d8e5d05f23e042518dbb1d16112c84d8da712e221fc03482e302b2138c41144a3aa7a39742ce8e52892b0044427443b86ea394a21cc8f312d6255448b83070d1216343588f84880f216442a850110a50ff604c849487f73794296852b0abe494a1f3cd6d15410ef630a859d240638941de842700d612548f743bd9d1e402414443b787ca2f6a1b2c61523fe19348e88d5f0132475437c43299252256c4b3884f10fe23cc4b58955122e129c33d81f5102506e6494895b129e208c4aa891712c2469c33e81b8861f4cec4a1430da67e2f1214cd11b1c910a3e2108e5c84f70ef44d0425f85c61bea107c65304563a4422b802d04a102862ce80a0835707ec411407baab248ac905807b0d550516103821728f5048679894fc821b007c3698f6f1dd902d6008835081431f6c01fcb4b23fa47bc7474035805a1362008c379070200d405a803f00220c2411a8347020a4c8c919837f2b3a0434583823514de0d1c0838acd26323fbc03a86ed1966026461c915f0141043606f9480816b004401f80352b3a38ca01ac381006a00fc9f0837f028a02d409081ab01b224a4086896709c2253c59e87888357032406a8035007e00442d18625110e1784ad0912309de1a920a2c0351d5e00fa090c929016a0434090814509c21e243ae81ab12ce0836597894e83570dfc01a803f0022168c31288870bc20fac94481ab061a0c3cad091d92226080601c826e83570cbc7e79112828b38d401f40b5806a00fc05a838127c102d61bf8381016a05141008329035502d601a803f00221e8c6e088ef0c020e1c08680b484030e041078121028b0434008803f006a05144948bec82430dfc01a803f002244ec3d18dc11a6e067484a819902420c3c4e183eb0bae444c133412180220cbc100820d0241083e086803f041e259c4b7857304bb0efc71e422f865e19e40f78416841f00fc255837f006a00442d18625110e2a04ad0830d2b3208346d88ceb0d4d07f66e091e9033234da0d5c03f2c8200420a2cf0f1a3a158c311839e82432a9cb06403f802200fc0908145006a0c2411a8347068606741d2807305ba06ac3a494ae83570c241a38343033a042c05584bb130505161bf81ab028a245401f810d12ce253c84695ea83570e041bf81211c9a048425681fd291e043406780df103e06ac8c692b713b107f609087fb0021051689f801082430e0401f810d1252259c33d87990e8a245c411895512c2043e8fc895a807f00440878309046a00fc0a281210702527476581d7160e080404f95de83af50b4a1786252bcd04860a2803f0022043c184823506860d1c0ce8387294246fc0558a7b0ce6162c2d183bb0702490c2968529122a356c208853116ce101c4b7905f024218148aa961e828b00fc008810f061208d41a18347033a0514a4e8ecb03ae2c1c1d291131cfe0b746e885e083af0044087823506120d1c1a1803f028a3b2c0eb9365159a0e04919837f10fe208c4b3891712b625bc8d3813f03fa1d2c4a141fd833a370c64487e083af168c3128d9f0bc20ed425e4145807e00440878309046a0d0c1a3819d2466528453d8e3303de259c2c5892909c2408a01fc10f0612004411a8347068606741c08de5028a12b4a489243237e464c6ad8003007e28b20a2d351028906de1df903a828b043c1c08011061208d41a18347033a48cc1bf94a1237e29ec33985a70b46000c71984d7291605140db8d5b076e28b20dbc23506860d1c0ce8acd26ca370c009808b192e28b2087c381002200d41bf9233021e50c4270913f122a1a5438d887f104623cc48b895b06ca25ba087d351002200d4087837f227e565c6c08de310fe208c3e988f312aa245c4ad896f027e2c7a0d5c0111cfe568c33c82012af9059e312928d28461a9c13d8e1880c34d94030410da466004205ec6a726be176a05ac87f12ce23cc48b945b12dd01862a493df22a5013e34385b4809b29a460481b680230de400840139912114a008c38100c2004c01a837f0612013c008804d016a02f4100820d094502f601a830900c238cc583822d0462308c147951117aa0f9a05ac03500c2083c2df8e7307fa167c69581fc809b004c01a8011009e01341bf8061016a23045f785f080230434196810d016e02f4027804d002600d49f68061002213840b3908d0f121e643998745138e20cc0d580c901aa075c12e89dc83af30644fd41aba7da13840d5416786fe01840b380d5045d00460098035021a02f40278061009a0dfc2df8cad1ce62c8c47b8b0700b64234118922f0ce60cc412380e3292e195c0e580a300222e04908410d817a013c030804d002600d41bf830927da38cc1fe8201041a1384117908d03ae097c4ee809f021a3e6c793425f8f32321c48593e90f3a11d4326918700b63d842368f1083af4fb4270822f035706ac1fd40bd817a0cb405e804f00c2004c01a837f03ae032406a8bc704bb08b458341d7809e01347008013017a0dfc030929702ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32240098df70b111dd6a1886d900221fec3ba87c28ff700fca3c87e7071a154c18490e90db219cc056801109b20f44021845d0afe1fd679587d28fcf0dfc3f380110fea1fec37586b129fa4b3435ed33d0d791fee3fa87e70db20044a1887c28feb00fc36c87e70ce638cc1848011294200d46bc47e78db21f9c01f86b1042e19cc1848dcd0b791f9e36c84af0962327c35847cf8f9e1ac23f0c1ed18fd1f6660d8bfd15ca07ec14b88028f9f34b4a5047c38d621e5ea7e94e08b0f1e5c2c34775807e19cca3c80ad0b7e081c3398309002252846bb823e8db30dfc01f86d90f860c2446f86b10022087401687748f871b6400886b119960dfca7e821d052b007c01685da84931bac0e582490ffe210c5b88b75052a2dda3d7c07108591dd618488df0022087400f933f25061dd49318f828eeb0c2497a8a348e971d2417b8b268dff004437f474980d2421a37fd2f322fd1bee0e587ff17251b6601f83090cf22d6436c46f9a2fe1b9e8d986a68db300fc18486b10b761b649a58a348db3004499e46cba6b63de42c446b19c6600fa345c37f0d1510fe21f89d68d170de401f83091926378c31886732941195ea11851f270918c692b942724b118b67f289e08be34d7451a45db946a372c20445c5900221440238844807f0de401f45b5913e222cac588888ac70ecc4b844ef99ee05f2271c41b00e9133606480d5001d0fde23483f6892b0fcc24a84a39a86101224ad08d17ad10fe4d589b7138a14cc21f444ba2023b3a21fc9811356276c4db93c313890fde1fb85fa8877250c879894e8873214c422880110a230b442d8047078e2b521fdc94312de10544ad439f850a01d2195ce8b109d0ac66658dd6851f18b43158074842709cc106caab1da62d3a0fec025056102d642e884b10b62114616885f0cf6298201fc381007d01ee00f8e8a807f01ec7f781fd007e02d49dd837f129e25bc43f891711e619f4183820d04e648045a7420d8c022d1435341fd80f610fc99b82cf23fd02f6751829080f725c403d803f002202f41cf891512ce19ec75787890eba0fec10640bd80f600fc00880bd122a213c0fe832b129e19f4757896108fe39641bf83b283fb02f448a81fd166e07f405e807b0b3600fc66e82130022213c14783b385c621fa0fec011109e02f401f81fd06fe36046f182f907650cae2cd8e2f1c8a0cac786428f80220be448a849318ea282472c40bd80f6166c01f80110c4a0a3c9018e25017a17821cfc5a30c4a0a3c2ed40bd817a10e416a9587073d10e61f585a3146613bc33c91a1042e28ba147c62505a64a3205ec3eb0c4a48b203dc37f12e202f4008884f12d601ec43f40bd92e202f401f8011109e0a3c9ba8961125221fc1718439129e19f47d04439807e0fee00893bb06a10a3e00880bd109e0be448b896b12c221fc47989430d26089c171847d1cb219ec501828f12cd066613884110d9902f6757803f86fe00fa030c999106a26ac94e87f4807f00fc9de80bd00c225c4008884f10fe0b8c17c908d1835018600882f9007e4d944488de307f60dcc2a4891b00c21aa46c4819926c6490c2958449190610de561887e87f722446f182f91b02213c4b883b390fe0b8c411891712de0fec4ad40bd817a3fbc01f432983ea521a05ec03f002202f41a880d91c920ca49cb87e68653166c1d994ea817b02f41948495086e259c4b8891510fe19ec3c7876505c607d472c8ecf2c6910de00883512aea27fa05ec03f26ca00441a880d9290a36a426984d91b1219cc9c881c7017a18c403a43fb84e604fc5ab43bd84e63682194c891007d0a662ca8f88807f0dfc01f41b9878e3f92050c0a111fa1a1c48340a18d121a2c4d6403f837200fc008832905324adc70d80a086530ca448a81b91eb50ca619481b9002200fc33b921728ae0a64744801105f24e5c1ddcc63109d0ca601f8373053306e40088328837300fc19395ba8213391c67340a189c2259c4278917129e1a4c084403f8372028414c803e86174d0c1de407b80f625ba14cc0b712c2255448b894f0cfa3b0c734428fa52609020dcc03f002203641a841ab9c2253aa050d431007e02d406c80b70142249c4a7816392aa043628194188143004401f80a1016a03640b180d51b4a043400d93032c21043601f80b501aa036400880a102c64d141f98da508ae12340208a34814300fc05a832d2862036437f85c280f70b8c30186450f021e0c3ba8763211643fc475403f816a0cbc01f807b0141042621c887e814307bc496407b802253f499f807b01420fcc08484ad1c924ad422386551032357c65a8cf72be504260ad88b481430284266407b80224cfc0f7807b065212b472492b5077e108448a962880f70044050807b086d0286008829880f70be4a7e933f1f0207bc03d810d1d1501ee55f885a807f00fc19780b50022081c10b807b02120284846951b1bca06e404f852904be0f9c0d5425f8036361c09d41b9a11a4374411895b10fe245c4b7813f1565028630a859d01423d141de410980f60cbc10380b52aea042472689fe82131674a2a407b807e0cbc0f780b5002201ecaba884f03720a3c4b8887f12d6245c12f896e80f701ec19780b5002204244b4951b1bca0fec1dd8e528213393403dc32f0022085c4ff8e5d12d23cc403d403f865e00fca1881ef167500fe19780b50022) (ReplayFast.packedGroup 6 0x384457b409b8b76335a030c03f06fe38cc184801100c253ac9cb85bb1c91018601f8e33006a0044030803f00260c24719837f06860e6c74792d91e761b640f0809b124e02d40e486a525021d242b384650369072601f801300220c2496c8343073638cc1bf8061013602d449390f90c6e01b423381b59ec213641df85d1087d02d626c911b27ee097c387409b802600fc719806100223cec0f0837f0612048417c834307363a3c96c8ecb02aa0c3414785fd1dda0fdc3518af509b2097c223845d273631dc3ec4061802200fc0098e3306fe0484a9b401386f201847f7837f00264f840e494b9002200fc17c8061016a08ec0099319036a072c124801d00460bdc04d87d085ef07241248023002600fc1848061222202d4649928b0056405c0da8492849300fc0098061016a0724124955501c617548814249807e02d40e480610472004c1849111296107261bf801327c20bdc35880b5002209246bc8025267e324c0e4815b0396004417c895d0fb10bde05a806100261e8c6e0854f0bae498c27e4249807e0184009830916b2435435841c980c2004c358837f039102d61bf80611fde06d40098061016a07244ae81b5016a004417c933d1d161bea0e4c03f06120044ada84ab0db2037c0e440b586fe01847f780b50d6200440da838c816b00fc009806106123c342d3911129621ac2030c01100c202d405ec1db1a5e45fc35340b5816a018400886b126c21be205ac01100c2004c01f83091e1a12ac0f386ff0dcd0186030832d00c202d45ea834b0492004c05e9511003a00ac94f87f6817b02d4030803f00260c241a3810501c600ac2e140b586fe0ecc01f834b0492004c25580bd27c24a7c1848f0d200244a49398061002210ec17b92e71ac6424452f80b4887700fc894801324e6545c00892711a72297c5618842876700fc009806101be033c1848e111e190d2e01f801304924a7c89492730c2a01d48ff80990c9909261bf8061065a0044124801306960ecc17c8c6318210c3e451889f113a2254301830e87670be447f86fa871b0be469c895d14da1bea1a5c54f2c32161a124c01327c200fc0098061061251a417f8a7d04910bfe06780df2041092600882f918c6351a0dac03f14fa004a030c03f00c2004c35881ef04924f8453e81b484931ac401f80130492507c082951c84930c24a8e8249237101861bf806084931c640828159073a0d2a030c013095600fc1848f0d00221ac40f08061043a0726998911c80c3004c255803f06123c342dd84d680270de4009832d007e0184894801300220bfc9b081c91fde08fa0e4c37f0d8a004c17f9361007e0c241c6803f00260c240088d390492357c0e442ff802600fc18483b31d1a0bfc11c94b08767004c01f80612252004417f823f001a1af40f242ff807e0c2400980cf237d02a63f0867880c3004c196837f007e004c17f80a908761ea41848775016e1bb400886eb05f2213c48a85b500c21fbc0fa83b317511bb6a188013007e10ec18482ff01521dd43d48bd5197a19e43768d1e8eeb2f542d192971fa51b1601f8775002510ee1bf86c501520bfc00980b700220be49388c93251610ec3758505957616d221dc03f061202a43628c932516004c17f8bd5016e579c65e8b59124e469c282843b12dd1b161bf86c48f53166cb0585c08d8b00fc00982ff26c20c2400882f9071a1b141248d41068d0e361448ceb07191dd618486c5a8f207221c6c38d069502a601f801305fe4d841848011015208fc8d9806f14f60d12054c013002200fc18486c50152028c9be46c5807e0c248df42ff86fe0bfa1c6c06f14f50bfe01f830900260bfc746838d0ce652c411c94a0851b3254146822328e201bc52d438d85fe00fc00980df019e448217fc2ff071a072c00882f90026037c36286d909a23cccafe89f318362a4c44087fe8d8b004425786bd899e34e42ed42ff807e004c067830905fe1af47468c9f0026033c01f830905fe1af45ac84cf1e950bfe93682ff1a351af600980df019e00fc18486bd0d8a1f3235ec013019e00fc18486bd0cf212bc64f8013007e0c2435e867927f2170235ec03f0d7a004a1c6c011007e004c06f80cf061250c4a3c838d0aa634e43ba9363146a4fe47b447758022004c69c803f28f2033c08594310eea4fe425785da8eeb00fc184801126f91b660088d928d7b0044a97401386f20dfc009468ba1ce25ba009c7e70db219cc345803f002647f461586bd1e1e34741ce95ef14791af601f86d90ce6004c894830900221f3a009c7e70db21a2c01f830900220be400987750f621eec37587c3256e12ec35887fb0f5237940aa839d06964bf435e47a98dd61ea23fdc6b1002200fc36c86730f620c2401294ba8f87004436c87e700261dd43d887c30f770be433984af09b20f4479995fd20d61bec60d8a931af222023d8c6d90d624d243ba80130d161b6433987e725120424008803f0d62085c99e895d03960c243fd80b3015e1ec43dd81fb00b64c0c03693632c611fee34586d90ce61f9c3ba9289021200fc3588217061212f466b8b3312ea11543f347758026072c00882f90eea1bac5c98c1b0ac61ffa3d4c1cb0fb11dd601f80130396004417c86d90d160c2425684b109b2056c79995fd26961f643d4845c80271f9c36c86730d1600fca3c838d0aa61dd4944947525b6)) (q (ReplayFast.packedGroup 6 0x37cc472839b1bd51a762a48e0e8caf2aa487086378c0247ea318d2f90b3a0f541e69183137612c433c42d786220e5435395510d3a03dc16b8f508c5f0f9456e4627a37a1342309c311072a40dc353948d08e6159c256901320e606d41ea8e5e8be34f842ac8eb88baf4be4548843a8bab054caf145d18ad20d522dac22d270116968db890e867b0cf427f4587892a03dc70845638912117227eccb7022913861428bd2819b19cc06684d6892b19ccaa7443f89560f347dd843b87aa0f346a64439a4f2393472f83ad29f110ae255926524d246bc1e684d087ef029c9fa427d84fa45221d9c2231c910e3618993b286cb12ac07f90e286ab38d48d484ab21f63eec070434b84de0ea401085c2861f03fc09b926700424672185d5190b7d0bde566869c857703fc0e84295833e3db213dd0a90689097e30a920284930efc63c4223a1f653e20f6c4211e8a0a04592847300e2376a058c421261a09fc007809f0a5a02c433c40778d7201da0e4c27f27461b34313842a832306fc0e38daa822304ec09b81910221048e962808f026904862108f45164a58b42338f60817b37946ac80ea816b08e49d9834722d6026e07d8e1480c7474432940619992040a01fc6130b46193c95f88bd29d900d62b1884e80270e041bc80351fde004c01f8061006a4a7c07f9323277644a418492d9002256ac755807526fa079c25991fd1fd24a4c0318097891e4d62031c011007e004c01a806127764c8c94f95ab23ea0c2407f937d1c660dfc75581e723fa12cc7f494b3252602dc24e800500c656943f684e1124e10e43fc93b10f1e267c41e888880c300d47f7837f0136018400880bd012e4e5c0f784e1016902f601f8013006a025c030801101364cfc1849129017a47fc196801f19ee04ea05ac9150245026e01f8309006a025c9da90e92252004c96c8075013602d205ec61511da0d8c2fb851f0cf1025e0308035007e004c1848011017a4cfca7e8097024212f41b282b08243004c01a8097007e0c24008912925b203643a584d90d4a1c740908d2525ce1952090c13b19ee352432a40bd807e00d4894830900264b640088e3303920d1c09580970e961c748748a35013700fc184801300c238cc06c935c812f00fc89483090241018601f8013006a44a400880bd1a5a3b2c030803f0612085c10381b480c3018401f8309006a02f41038217002600448948d2d1d96291c52c834725b21d2c352860121f207b404d832d02aa025c64b8cc308aa325c84681fb0f8e09ec1e08826812f04ec0e6809713dd07b6103821701b251ea090d2d9148902f601a803f002644a40088061017a4a4c11f40bd807e38cc06480d9265e0c2405e830b257638440f691f2817b00fc18489c880c300fc0099565006b0dfc0098061006a00fc99180ff0472004405e8121264a0872090c03f061201840098035264608e488884cd1c6502f601f830900c24c7c01a407f8f46153ca67403586fe01fc0098011017a087c01a8d7901aa00b409b8a3524c63e5c353403580fe02f401f8061047200d418482172b9d02f6008807f017a53f401f80131d96018401a82f9109e3a2c834918a817b00fc1848061006a41a45ac403586fe01fc196807f017a087c030803f00260c24008822325e600d43cb80bd00c200fc184801300fe087c11192f3006a2b3c0904035802212c42578c9f006a4b72111c6a724c604da05ec0bd065a01fa05ec03f061201840098ecb017a004403f812129fa12f417c918b065504862cd809b0b7902f6008803f00260c2403f812100c23b2c83586730b4e39e426b407f80c200fc0098e33265e032403f80bd0472529205ec03f00260dfc71980c9265e0c241a180bd061239fc89081ed013d02f611186570c6101fe01f8309002601849978e3301b2032496c807f047208ec73f84cd19ae37442d2862f00ea02d6b12840480ff0dfc00882f90775018601f80130022018499191f51d5638cc1bf82f9086e325c377923c80c3004403080bd016a018401f8309002638cc06c837f039250c412492b700fe4d742ed8c97187d092601f801300c20724a18801106fe0be405a8e3301b21384755927115860924407878f0d660c3a124c0b5002600fc719830901b2569403081c92862032499780111d5609448bf8f971b46079c51a85fd1a8209240c191ac849300441bf82f9016e49c45618dc4839338cc06c80110392498c353917f21ea07920e4c3090022491c9be90f5236502d6030803f0612004c96c8011016a34bc1038d2d042e491c8bf807301ee1ab464f8e1127fe12e433c40b5807e004c719932f01922e9203fc237099901860098061016a0cb4008803f06120d1c09580d902260cc452f837f05f207242038bbd18362f84549807f0575072609593f71b3a17c205ac03f0612004c1a38061025603641a1839b02260cc4008831d06fe0be405a943103923a3c745840706a90726009806101aa00fc7658ba4816b00fc0098309068e018409580d501b23b2c05a82070136296451a40b5807e004c184806101aa036476589c880c300fc0088e3306fe018405a94fd039250c4124802d092909261ee849483930044009803f06fe38cc05a94fd00c23b2c25e82950db102d601f8013061238cc7658207042e02d40dace1123e502d601f830900263b2c7198061013638cc10b82070022) (q (ReplayFast.packedGroup 6 0x1e2439f8d0d0b4e227202ac37d1256034c517805509b216bc00894a7125206da02ac37d01a613642d7855d1252034c88f805523064b6468083bf19fe19cc63f822d1e7245ac14682d500222a222aec0d3223e01548c18acd25b23924256855d127253ac5388f6900ea16b401d8d12925721fc1be8a2f23ce29f4069892b09b12a2e33b8673046a32346a789c9240d24ae49581b6929712c433b867307a248dc97e894b03ba45ac7be841b0bf2464cb0d4a7d86fa015453e809b18fd0156069803907a2015204dc22d1e7245ac04d8f7c94fb34042d387b30022034c26b83bf1511265e4cb8678893715944858bc103f223a447388d711c211fc24d4a7181ee52b251bce23084225124cbc5ab132d28be43f8a7123ce28bc1be89290fb60044680867b146e235c46188cb11a241fc45b4a2f81a6134c25784d91a0216bc2498a2f07b6450401c845c945f0044517927b14fa0efc2b98a64951319ec82e8fe511c129f6680888694cb24545324a7190fe004453887b3117228de33d878f0eca41740fc8e6b146e29ce1e1898694e30044069867b1c920efc1be93ed1fca417451b88e094df373c7194a698d1a2982532d05d116d29860fc892694b700a41104a4983f2334488b89278cf6249a1bac39528cd0dce958947906e63c241ba942d248633cc6f2861b27560d1a4b2c347014646fa381c7610e0625947a141498956384c718814b0292408246cc31311b1083e1bc848b07020044a3b9491267e38b4a288191041d291eaef8e7f01692916ab2848b29b238b443d93fd038e3d842358ba30ade39341c281291fa92606a6c822d062651e4566834719122602521c26704d6290401d84d31baa45aa520c26704d6336401d8dd50691260609485888b6b12b44c085b5206234249aa45b5895a260499883112bbd018603089128b4f034c88f82351b6a131476585a726110b561c682d50b6a221c1d24a3d8b12452c2c14a3781a608d407a4a3398fe33fa517c0d309b101de12c8076944f460c1a183450472528a00dc01b1b4e024c22b4a25846a48c46d6918318b229fa50ac6c706c9284e11681ff04cd284699a826b29ce36b209bc73711a9048e091813694131f3ca69906b04725362503c55327ed0bbe246805305de4fca2b5c209137911be268953b09b10ba63e7947927ee154c4f68acd05d208248c142e984620ba21b2c3a523b601c475e4195a4ca49a423783650ad606548b7821f2479280e0078c7f138126de765800e932f26dc4cb82311d9527fe2ae95e1159a4b6403a49bd807226f24e0c31501ee032c4e049f79a5e0d1a231c3470686178407d846289f303fc64684f90a9e4d1a4f9c975295527c603780fb25da0d1a41bc491106e2b8a4f7d12912ea18547658b2727461a945bd874893db322403a8f6700a64fca4edc0fb16dd27665c188c493ab04eca92951307ea10123cbc2351d96534c53f89c313922754188879729aa19e24eac3a522c603ec4e349c980e60b747dc49c7846a0d1c09c80392305270e11a8d4f22d60c4ca684981895a4adc684935523950ad61789129132a25d44c08ecb164e50140ff8209056a003c03692b31e2126f602b80d707a200ba4ddcc7f29ad107e1e48f65083e581a4dbcc7f132e0c5407b80cb22c2314a4cbcc7f001e50cc1e48f65083e3a4c91f49958c2a3ab499b86a5034250124c0d12904ca25d401d8b2692eb0e74a724959874a26f24a9c3951f1507160048313186506f604a8faa81fb06f40e2817b08a6106c07e494b844207746c7414b82964d124a2c9950bed24e62568ebf0842384c71881490da6501a496c7cf22e5249e3c4894b290d1576256855d1b2d119e20d8467089d247e7b285f9050e003a48dc28f2551242671683e710f5241e06083249207093c733439f8cf607e4648408d884233947808475011a190c300940d270e17ec2ae839e829f122c2108ce508a6009c02982b3055a194c9b8936b029e36aa47fd30f288523f6256944519c923b6210938c91bf365491b47f7862e1fda46cc22d1a31233e00c8384918318543d143b38a7a0eca1cdc39b04621a9c1688264917751e414786a50d4e154ca7147f99c7e1fe416c9322916b0f1c265445188a249a217fc2ff1c6922661ca8d1d2b0254040ab48878c4a08d44c246cfa8f218543674883895a4f44ae448818b46468a367d1291ffa1a920b3c6cf02cd21ce346905a90871a343c4483d8b1a1d743b18ffb1cd520de03782d517a520d62c681f90d26521a419c3c319a120be0fc89f09043129c985481f85c629ca409c3051ad1203e2c69054900718943d147ff8d1a3bea3fdc6031d75125e04984968ff3004c994440183fe10023fbc5ab27011fbe25689528f2f169c3cb47e78016552a3f0c0112b551f6600891f4871b169c1c647d189b64f223e7c4af28390dc623583708f9b1a3c83847c78d2244ca13ac67b04e91f0e34193ac8db31b646c647bb8cf644b23d8c59d1ca91ea634888ba8f2f0c5cac647758d26437a38cc07327f51c3e34089588dff09c47c643b3894e3f72111c6250d4d012e256822300960eca37cd46d1ef21952377c31120ee2d62376d12f15111b9e2568e5f1a1254d2362c4ad23450cf68ef84b306791af67658e108d734724aa241ab879a0f548c190b503551ac6256942d1be615243588527073611b470546b1a85a) (ReplayFast.packedGroup 6 0x21c71e84fd078616e40f7826b007200eca5595688313015c054867b031220bc1bd82811c920a34494905b09f90a061df80570312393449482008313004411a88870c4a37bc8b78e4d06e2499202bc0a90312447c140849b1c92135c80b84b100ae29fc007837b0135126e1df8281084715cc4b742818312447c05484e307a2460c2da89ba840319ec7f2896a831302a40c48267105e0154140849b217619ec3c787650b5e0efc6ba8d9510ee07bc10083db18fe0dec21182b284030bc4100428181520624133882f00aa0a0424dce4906f60ace33d828d0f6619ec3cc874520b615b2140c5af077e35d46ca849b0da6003c8e482810fde4fb433d82b289370bc4104820084cf0bc411a8ecb04ce28b453f803b223e46120c4c0a90022062488f8e350f2e126c331489d83fe08b4a9c809a8cc718cc97790bb163a13141df8e490cb3159448c449b8152062424d84e28b6b07fc71044e3a23e135c33b84b114fe26f47108f2e893702a40c4837b27da447c71a879700220efc1e89183093615944858b1b098b19ec6688fe50646238224dc4ad132d06260c4882f0022124c33d849b077e39242b287b312160a346348b1b0b1a31d4a43832311cd126e33d8e4d0f660ace7f2828c831302a433d8235268e3b2c72687b30f1e1d940c480870566126c26b42b3846a082401c802f05660992043c055046a3b2c05485af077e36542dc81ef04d600e404383db1cfe31fc81883ab1cea1784b078659056d06267268235268e19ec4c286010311126e2578a8b14fe54e20c4c90b12e61e84341895481530154054818900220e141ca8f8b050b08b4a6c41b79b6a13420c4c0a900aa004433d84c50ad2126c2da85650f66138c05b80d703121e3c3b2828506724c1c1e481b701ae4c1c1e49355045a0c4460b42858f6619ec3c48cf1121620fc45c832526fe198c49e899b0f41062627180cb01ae126c0548055098a15a46578189123e185c142935518fe107a142c22d2a5a46ec14244e38b6a0044271867b0f661e3c3b2896f107e445474344e3893602a40c484d30ce63f6414282f52a050a165e98dab050a138c2fb418980aa06222dac0a90936015426285690022393406b95e1113a24ac75c85b521b60f2420e8d3108a924ae06580d70ad2228e4ee80bd845a0d0c05e8d0b1ed922762568caf0b6120fe45c81f910fd16d600890131d72003c86d822d2a5a15748f18a791ec116c67118f45261a38c486d819b1f21126e0548055098a15a400885b10b6a02dc33d87b302b61e640f78c870936225445288a31116431c44e45b580aa02a42d884c50ad200442b2867b0f66242c3c78b1b0eca2f740f78323093621aa2d8c4c51c9a048400890bb107d04866578120898b08d476585b50022131405b87b310fe298445c44c5846a3b2c9a3911f14020f4473f84c4831300441c240a980aa0624054456d92f225f448e882723f225ea0c4c0110b6215b40c486b9210210f20c4c0110b5e16c42b68189294e0e149da8311072a173c1a28815025609ba2d8c1890196035c73f8939298a49ec00885b1125526e636c8a409273236493483eb26a924ae008867b09fa0f0c44387db8ae616bc5328df88b63035c49c4189802206242d846b9968e1f6a2d8c56d087a39344948b47210115b6249843d2c3a28820c4cfef1c9a19ec0c4856d1c7a13f22b6c01124f63934494867b0f1e1d941e1887f1e8622e227ec979131625f44bd8c7524e90626008927b046a3934494867b0b5e1e3c3b283bf11be16cc2c58189007200ec1ed83ab05a9062627e813a82b719ec3c787651cd6249c47040a980aa0044054818902b615b42b485b08adb15a42d78e5f095a032c06b8d950d7247243eb90db230256142b684730c9910f64c1843d14e5056e06580d7002216bc11a93471cfe36d45cd84c50bba42ec006903119920884a79815a831302a402a8011031239342d8882f91b212ac71e87e7061d16c633d87b3051a10f633d878f0eca260c73585b107862212146c28d13950e7e346884111d22294417898c831316bc0088235268e36d45cd90bb087a056c46f8a0082b7242c2b28011046a3b2c0898247066209ac133803900760b7c9b68e7f2ad213142ee8471206201d40ad887f117203ec0fc839f16522e640c48b52887b00442d794a7125502a602a8011087a02dc05489b90f66260c2b4867b0f661e3c3b284930aca242c43f8c690b6231d449388e6937316bc00889b911be397a4dcc011137220fea0889828153032c06b85af00224d1c73f80a90442003426240a9802208d473f8939107e0c444498367015124e625686c520620e1221ec49300aa16bc008867b127207bc46f88651c7a39242b2890b0f661e3c3b28a010b7231a45748e6b087a261a500cdb509ad27ce2578a8a9273004449c89b913060efc71e8e49093621fa4dcc68d140223a40fc88a4930719ec5448fe5113924e602a892a8b6307e42d88f03118520fe33d87b30f321d144858565092621fc45c81f9177231d441f89cf136224ec8fc89be925708d42d78011070a0c4426c87a50b4f52fc1ed455d895a260a02ac38300a90b5611a89f30bc10a364dc8987135a11e493a41b783de00442d783bf1f8e48dc26281dd0bfa21da02ac0110cf616bc517892b00aa22540db888f294e15720dbcd011116141c34884a70a66)))) (q (q (ReplayFast.packedGroup 6 0x181c75d42858e722102140d2d72831021e043805504c30f144a741ff893e1a1c76f41eb8842501a0f0c4c10cca199c41685b6810f015400881ff129e021c4e581e121be1dd4346892f28ca27420f0c9cb211a07844d4408783d6143404341ff80aa004411a894f03fe235c1308d65125e1a4c82e8265803221fa130d08d127e57ac4e6868d110e27420ffc67b03d61e3c3b2850d2bd107ae33286671fe623520f0cc4d07ca450462d41378a1a07847a48667026e1d9a0f0c67b206a0c8c26041a3a90e0c8c9d841898d2633120bcd313025f42fc89b41218a1a127c29c8d0c81530a7449083c7131247ac48e40878cf61e3c3c487650e663d244cf900511c1015e50b8cd080ab01540088057089a559404394d91c5a001411688d9148a0bc40ff889d04ca04bc269408780aa015c22695650b5e1144043837b05e21f5c0c480a9046208d409092c10a62193c30093ed0cf62f7c0bc87a081530bc42d78a1304da00e4054947a831312247018652810f015402b95650b5e1144043822d046208d40c48677095a12bc63f934b26aa00e44ed85630241062602a8057010e08d42d78451089a1b2c00895650cf6134c26888df073e0624130812f0b12160c23a8531077e068c0bc956f0f41068e42088a51df626320c4c18904de0bd46e38814831303eca6541218ade07aa043c5af08a2559400880870152048426888df04d504862568f7d01f604a451e40a988a255942268011007604bc66c85830b120d240d08489024215ba043c5af0022134c26c84af11be169a02bc05500ae021c174856b0f9e53640ff8383113a0aa42694087810e01549fb855328f2015c05480d7031208b4118935518fe01d4268919507620cfca61418980aa021c9fb855300ae02a40ad94791ece09b20adc12f092e162208acf6728ea52f403a40a9a8f24fdc2a984d30cee12c42578acd14fe557403a408780aa015c043867b0b5e0e0c22880a901ae04549aa8c7f09a20efc1d8815b0f661e7c38f8fe50ae61cb43c0898713c6195c4f0415b89a21f5c18887a482431f5ca39854729bd045600681ff055102a600885af09a6393426c84af0f660efc8a083db098a2c4401c8b17080628fa043c5af29a608d427c808701ae0a9c4f986bb0bb9021e27c84d306f627ca02bc05500ae021c4c0844d015253641168057016e004452181ef022a09b401d8cd908de0d247be83bf02421ecc0ad4121a5620484a6f87da822b5364008844d045a02a452181e103de236402b82df212a098c08a86ed1baa0bf4ab0916b00e64774268856f25de0efc63885752bfd045625692b10242397c65892ef18de068c54b40a9a9b22364504408780aa015c06b844d002216bc04394791dca4fdc2a980a91ce204540c4822d04620884aad807483130044520826d11be125c2024115802239c408a8a412836098422e41158022237c1318a348153004493d8384810f01540438057089a00442d780a90f6610f2054c0d70fae397c18890ec810f015c06b80cb1cfe08d427c844d002216bc04380a9145a336464689b8817b0eb4a0340a98dda3754ab0916b0d761782043c4ad0d8a40c43eb405789a619dc02b947927ee2b342a98075038e589a02bc4d91c6a134c22680110b5e015ca6c8a09045a290c8b581ef03ba0e1c35f808704da325c054863325de2bac6008297183d02a6339894b07222e5a043ce4d1c6a37548978af480af39343d984d9077e00442d7898309a612bc33984d91c6a08d44e1801107b6237c4e48039022a04ea02ac0a9031202f402a8285056901560548057010e062414085690196035c02a828d121642ec33d896f12d61e6464388b312e50a36af0837b114502f60548057010e062414080d7016e015400885af017a0a34840815b03de1f3c154c0d700224d548c1822d04d633641a3428d93fe0aa402992b2817b02a402b808703120a042b480cb01ae015431992ef06f619644ee95e101790a062b48caf04ce12bc20f4189810e15a405480550502015c043828d06f619ec0c4828d06f610e2146c2f10196035c133800d095e0a3499b94330676493c4f7428d8ad20dec3f782b2850301540548057010e0a04249867b2c3a25bc51085730f1e0f0c35989872626262a140c2670ad219ec1bd87ef051a0dc4494905a84cf032c06b935514fe460c710408780ae021c05489390f9e0a02043c0550152015c06b80cb1cfe0a9c0088939046a19ec04389150f1e1d94133897508720dc41e185b903de09ac01d812f19b20b544e3834907d2538a153c311080253c2133c67b21761e3c3b2843912de45341b8408781ae032c73f808706f624e444389f309a1021e11a85af296e0f6a02bc0a900aa16bc02b808722520bc4133837b054e447c2b58995056a460c11685ad29d6280a153c0a9010e099c417805500ae0dec178867b23fe0a9c724818986e20f0c0c4437192f225f4413891d12f614cc41042a7877e062648a8200810f015402b80a90b5e021c88f8e350ad6460c0c4828106f62454154820114060efc1168a1309ae405c33982a6855315ac8c184ad13fe0ac4aae42818ad608d47658e7f20d506262b5837b0022460c2da800f140631fc07b8e23084227fc1a28d9105525572043c67b0312021c417896f0ae60efc1e18e4909f9021e0c480570cf608d493d89751d9624543c78e4d0eca) (ReplayFast.packedGroup 6 0x1e2429e84a720321cfc3d083870c020d2427685e0835351e4256869d06e6579a0d1c6b112c505de0288f10809721fc1c1804b1036122c0ff40c592de25ac4b9895512e218cc062897112d618344aa8055095a05dc4a192b107ea500a0bbc60d0b1a3bc2092c48b0842053c0bb8384823b25cc08e80c592b614f4062411d92e6181c2c680f51de2250a07ac4ad12e6388c29880c587ca4882046c235095a02345c082cf2ad502368b2834901562f22043c2350b4649f433b808700de152c5c094fb0a51021e2d18235015a0d248c983a51c2a18a406289c880ab0154043811d0346253c4b080f5011a24fc4b7408d872a0044000894f12d616341bd933710fe25c404686910cce256c1be9375017610944a1408d929e163433d871f21be06e4a438781077e250c0fc808d1ea604944ad41a380021bac0088955129e0df407280bb13f250620c5c93f129d04de4b58971204a0992092c94f094216340d188b8823b0004043811c81eb25ac008894f026e2582043c001002216bc04380f5062204941ca895306fa4cdc97883750be22262092c0f5010e0044000805512d6258433d89730d1a1a040928e1703aa250c0d4896f0c1a062c0d987a0835312ac4b9868d12d625842d785a911fe06a20eac05512d621cc4b941b3aae2256a07ac08700aa25ac09280f524e644a400889170d264a7c03a905b12861c5ca028019119e345c1df87da81eb000402a896b12e61a049f689610cf603d44b7860d03161e8478994c112b503d6000805512d64fb482d894312e604944b080f50353256c0c5c5350d02163433d87890e3e3f94a4387a105861d8c3ab83bf0c1e18440c58e4f0f3a061424083f90d92173437981d481eb12ac00c8e231c6203d49a2855b036605546f2834500062852092c00100aa07144aa896b12c204940a4c94307864424714412592aa25ac1f295fd01b61f3c0e583f30d862e2207ac0190291021e02a80f5010e00044b889610cf611fc0d48973072a082438f8ebb1cb21d5c300857b0fa63ffc0928ba0841325c44b0847f0d221a3c510895b12de4dd424941a988fe0a344b540f5800225c44b095fd08fe319c24981c501b6072c3618b9281b71f3c8b983d101b6136202ac9610cf6015407a81a918d606bc85d87890eba1ccc00888b926e6253a0d4c0f50002021c93d89730d1a25747e2411d92ba0aca07ac055046a12ac07a83ed023a0c44449894107220e4c0828d35102a577c00f8a2c823b015407a8001002231ac255811d035106be11a83ed24e63c3c30d9129102a15843288093145906a64b788b90b1e1a3c48b881310fd047695c8209144903d602a89610cf625c423f8087062249ec5408973217625bc3028eba810f25c44b080010022091c3e988b90a2611fc33d89170d264d5c75d8e591fbe1d5c22f82bf035e06a408e8a6105cd015600080110cf6021c635896f01ea1a3c93d889312e60e1c02a82b481eb021c02a8c6b122a0044000867b0f121d7439988b9067e1fc49b987de80ab00046da81c5046a03d402a84d104ea46fc00783ab1efd0ad63cc8c87056a0cfc70f88d6867f253c40e8954856b1fc434f87e4810f000411a95fd010e0c4493d8941237e25cc05780a30d1a134c7e24087800257f404382b3929e245c34995ea810f004400089712bfa071411a867b00aa31fc26884d304ea021c0704275862a028c6454087925a4efc8b984932c3a0eac50f8d551d75015600192610cee46fa027c13f2191000602a80110002021ca32927b072a1a9c300837b009e09d4a0b895484eb26b48a390e4809f267c4648889009e263a043c00106f6021a0ffce070ed9021e0ff808700aa004415981f10f6609d2159c94f03c30f144c181e1056907fe000837b010e13e402a894f067e0f140f0c67b073e1a349bc81e11149045628181fe8003045400080550566253c1e28055010e004433d893f07620bbc45d89150c590ec62d783d7142e0f6a159c001056600641d843db8cf63f941cf88e087634fb41ed8954822b021c00083b128f24d9408a43b180aa021c4a793ed09f200441d888cb07b7140caf543b180aa253c1e293ed073f19ec668878906461d74399944e86d31d8439885b9064613220a5c49f0a0620c2000c08700aa004400083692966052c464886b07620f14544414b80aa021ca598011073e052c1d8c693126a505c492439f933e222441a892286d300040438055002213e41b488c91156232c1e28693093e140c46e88a1118650bc4684369810e13e40008055129e245c34983c506d241744454369878a127c28188dd1142256ca1789428003004400088b8867f004445c4001a7da0154008800104eb253c0a5c3c51305000604384f912aa015404384f9129e4fb4089824706620cfc48b814b060a1a0c24f83c50a0609d4a8385910b260004402414b860a015404384f9093e0cfc34193ed0226091c33d85af06620f1428195bd04ea237445085910b26000443c889f110a10840a58e7711da2a2c8d28c888003127c7a187670e6e132406180b900020d6219fd3ed26f257aa19dc49f2a0d013e0fc804e85fb1a3469342e9a38e0da20f0c1f903c104de1e2867b026e0ad47f242df81fe08d48a842d58d26416a15ac68d11d10ace02a894e825f04bcad842a9893e541c1c18838854f0094981429d893e229ca0c428d8d1a)) (q (ReplayFast.packedGroup 6 0x14c4208839101a24ab4494905d0f3e521c3a6866b0a2e0f144c840d1a2521854a7a86a5266e0e741ad874b01a2031c214851f230650ca1c8cd0101a60d6a1b4c001109e0da448b435ba2520d6a130c97306e61a3443f826120b90dce4b9887f0d1a29221b4d28504e61d7c22587130c023b446cd435b8c2a1a94a7a91ff1886358c2774265800221fc8a2827521ce25bc1c28265168e25ca132c96115e61eac873896f0cf61a34534905d0f3e521c13280b7077e1d342c5865f0cd609747248e990c0217dc2088ef712b50d569f6867b1002212c43188552b22215a19fc0c114c10cee41d80c1134108261828208852b267c060883884bb249c66880b704b909d645c8275070609d419d837b14ea00044b0867b04ca1e3c3c481f70eca1ccc14a433b92c209d41bd8823067629d433d878f0f3e1d943a682d503ee3e1c4938cd11cd625bc05b83bf12d64e1471e8e490822255463d895a867719ec9f6897305aa07dc4938cd1122e02dc1df8e3d1c92102c4aa42d58002213a15ac13d28a50ace4008853080e0cec42a4295a6e6214a13ac8b90b5e000410d914503fd099696b8926849b1a3433489d11366269442082098a021ce20ffc2f9006a2eaa0f0c001121d075635a872e83730c244fb924683670f1c1cf41a98d02181c41e87830c8a0954481410b86120e040d1832f267e46fc6978d2d068a01bc08541a3a6c2068c8d9896483470d141a18fe714f5062e18287ba82df2e9c12d8a50829f09345278a4a829751ac1ba4137827e47c2092c88f27da201445288752b22222a07ad0bb0cf61c7c3d58e9d13d246446d040db99a2521c2c68dec81570c4c2da408780da106c2428f6080b30c4c1168ccb1d46146a02ac0ab052a1572025c6050f410006025894f00aa0164000946b122e036c349808681b7253c401896b078a1dd2062caaf11690006000896f0096062a000c0550096253c02c800118d625cc008894f078a1a341ed400192e61a3400080878e5225ba000c011000225c4346867b078a021c4ad88a1073e14443e240879bc2392c208879312850166025894f00aa2554043805928f244a4967881500ea1244756814b12dd016602c896b12aa012c4a78973018a25bc3438f0b1cca206a062c00112e601644b589550096253c062895b0a7a1a1c8a783e5276d031602a80110096253c043805912e61a344b5905b03c2053c4a140878096253c4b8805912d6021c4b786030d1e19ec2b98f1303723aec1df84111a46250a043c00112aa01644b5804b00aa021c45d806d229e0fd486b40878022000402c8971009625cc4b5894f12aa127c8a783c5101e22e41b4876c80b3012c02c808712dd02363418a0e810f00044a78955093e453c4184059810e245c3498058810f168c00082350622528202cc0010096253c8a795ea8097015400080110b5e012c71a808712de05bc4ad808d018a016448b8e1706fa4da202cc00100223b944b9896b0c1a37241df8355289a40441f0894304e61044245805910fd031671a84ab046a09d49188a83142102360258055010e25bc7728973235238d409b8011000225c4302858f095609d40708ef11286342406d4087809646a471a80010022021c635801906aa1f9c1be90211e6a0b02043c055009637241df8ee512e625c4043896b0b1a1a043038f490ebe321c3a98fad1fb62b142e583870a6245b2043c9710096015477289730d1a46a4255867b046a22042d187cf07d617844a18601262d012e02a800100960c440439479072a0dec3538345015602b42f98376810f012c000895500aa19ec4b98683010e25ac04680c512de183407a89730c1a1a0c0088eb90a621a6c08ec7ad0ec6206a062c37b0b5e0df4062848b11fa28ea062c01112e61a3421e408d8096021c4aa80c512e204744b540878022000418885af046a224c4a081c524fa0e4c53d867309ae0dec91b8a108097015400080110b5e245c043804b28f2023489492cf102a01d42488ead03520494788805300a20e12092c94305aa25aa046c08712aa25ac48b86930cf625c4046896f243a44da046c0110002255402a8087009602344ad947912d6245c34988bb00d6068c1c18125191234544c141a380da208c6c0813f07ea0d6a092c383087902364b8896b095a15240d1946305e6250c208847b1dfd012e4aa896b0d0e19ec4b9808d12de183402580f5941e256a025c01112de06cc4b9860d0d0e245c2d783bd009502364b9895512d61a1c48b808d12b614f407a82d51286122c51d848b01fa38b207ac9730cf625c430387a0811b00444b589170d2612b4046905b024a250a046c97312d619ec4b880f501130a3423d8942810f000448b895500aa08d4043888712de163c046895b094e25bc02a947526ca51e403a891703aa32240ff8823027e1a4c33d8799261615cc3a28531077e14742c28411011107fea3c947519124d940bb807483ab256c253896f122e19ec4a181d520f2208a0eac95b082a245c1c1945910fd0236256942d0a9237cc294860105e60e1c09e80ab08220d1c2f483011d6e1dea043c001038a08d4008895500aa19ec2d78973010e25bc0d9808d12b614f42538c9d12864f9c6da8a1105e208840149330836725cc341867b12e2181478987a1082214c429e93a4810f00044aa89730d0608d448b869300aa19ec2d1808712b6) (q (ReplayFast.packedGroup 6 0x13c201ec5af0002013c0098103061254041bc887f1c6629bc5ea93610056008c6129017007a217c42988512bf2110a080c04f06fe000402780cf10fe38d403d830900260de41968d391e1a2c2495d81e706864c748eb8d3114da28a455d81270f8101ee027830900aa033c08085af0002004c1bf807b06f20b5401e933f0216001457e83470686041c8c991d70465042e96e86d3068e0d0c41b818a807b000443f81f5009e0c240098e3326c22bf401e8343003a475c0a74101820238d203dc001009e033c2d7801305aa0c2443f803505f207d45d58a0d29fa0bfc9c9807b0ce608ba067c0cf009e0dfc000887f109e07d43454103806a0be407a40cf809e0dfc000804f0b5e033c085403d800221fc0fa804f002629bc05183492326475c01e814e819f00040278103065a213c69c80cf14be0004027801306f20cb469c887f109e07d411b8a5504b62eac6af8cf723ae358c78d8a7b16e62ebc55e8b5504522caa067c0cf01be1b4c7d28a5e8207013c184832f03de040c345418b8686062c0378d56836721541d1885282070004027837f06120cbc2d781ef06f2004c06881030215062e1a1916323b6161203dc2f9031608747d2807a8207013c184832f000216bc1bf83790026040c0d9800503b6010c74581e1a3ae0d0a0d9d33f15fa46fa081c2f90206062e00281db061a3a2cb16803c82070874016801f09ae3a2c3398fa481a34fb40f04055809e0dfc0278013000216bc068810329fa015471f93230fb2076c10f84cd06f2098202ac10303de013c02a90e703160de4030896e8317013c08181ef03ed040e02780d10702004c00083791c66040c71f9323263a475c6498d31086d040e02780d128ee38cc06480b700260de49f6932f00aa0c24000884f10fe07d40c590e7148e577c4b784cd076a040a068c04f070206cc02780130612034410d826506f24e4c9f6822f09661f4c4b08823129e245c36e895a84cb07bc540868a843707bc02781f780260de49f68ab083c330d442e40d180aa013c000837901a2213c43f81f521ce2b044b740d1809e38cc05b801306f24fb400081e1109e21fc0fa94870cd6163406841e1809e004c1bc93ed03660c240008f0d0b16213c194887e8367013c1c0804f002619ec0f093ed036507861bc804e83671f4c4b0897312aa1b0c284902e80ab013c000805503c20e040d941e186fe38fc99182d901fe0c24009803505f20de48ed8c9322c6078411c911112ae13349f5932e83c312545cb80f48367013c1bf800105f200d40d94055809e0e04027837f00a906a631c85d881eb18cc0f04055809e03d419685af000200d417c80f503520154a7e804f00260c241bc81f70436007c1308347033a0e9403982dd2125098611d83412055086e99f94fd1af239fc1a3819d13920e920fbc04f06120de42d78001006a0be407a9247068637946bc8c93004a2b2c5808be9180e2d7c1af81651021015600085af267e013c18481cb237e087c6bc802906f2324c02a83410fe90156027830906f2004c1a28de525c207dc02a890b183907de375891717ca2d6c1af8c028353000407a81ef05f200d45068ab081eb000417c8035009e004c184867b06f238cc9f680b701ea07dc98e8d0b1a62086c06c80c9265e291c73f9121294a1e643c48ceb001e4fe41dc890b0e8a1ccc2fe8455182a06a44d3896f082a0dc210dce33061225941848e8d047252c43758c1a83ef013c71983790612004c1a18345192608e40518de503ee4cbca5289170aca242c5f38c0506be2d720fbc309068a3a041a182391d1a52c437586c316ed03d60278e3306f2000400981f7263a34c417c80351a1630745bf83bb070e3aac8d982d91586079c5cb88a5113e226c07a41f78002013c00983791c660be401a891703ee324c1dd41f7980e2fa41af8b5f01d63794037807124222e5c31d81e1a5de307a0d9c1cb0d862de20d4c82913f6248a0c5c67b290e1e24335858d0e66267c6ef84c681a3143c9d8899e809f03440d481e10002013c0c594b311960e0c423886b089a07d487288c88317013c1c181b2809f22e441181b30002013c4a780c1078a09940fb839f0d260dec425404f8002078406881a91dca2554a18895b094e1a449fb8531109e07dc0c58943078616e43af804f1971062e7728293141232ec0c5896a836700040f080d10352559410d41a9917209840f080d1089a253c4b9868d035206cc4a141a983c2034413095cd035109864b98261129e1a3413a426184c206a4068882312e61a340f0867b0b5e0deca6484510fae25544ad9591122d06a64b9868d12e206a44a78275878a0e7a0d4c68d03c20b540fb81a912d609d4419894284eb4cb4504426190fe208c4b9868d06e60982132c7690b71086e8a285af043607fa130c33f129d0976b0283d7176108261828b64821f36ac32640d19172000413a80d1021e0974104896e84bb4cdc1ce825d253e098212ed337073a09749da826185d647fa12ed337073a1854352856708ca5092087c0d1070603441bd810e84130984873410f8002208c068896104c2043c104801912a9082648b8209129d043e0008261104625cc4b0868d0cf61e7c668825d124e1d341df8955016e3924087891684c307dc42740d1917209941be827504c244a40f0800104ca21fc8a2867b06d225bc30a86a529ea) (ReplayFast.packedGroup 6 0x31629984a10d0e34341f280c50e79049e093884e82d30654163842a824f03440d9810b02d2143428381b900be32640fb908d01fe049c0e887e703ff16fc2de93f52a8212d418741f7993254aa0f3c0f71f36314a0dcc9a31362049c215416992e225cc4ad867f0f661c7c3d587571932017c29a8eb1128639cc9d49183001e03dc64595c503722a4496a838705861a840b486612be2074ea8388388373159463641b381a225c40d985130fa506ce000896700be208c4b9895b0a6a1ecc33f90510fa506a672f86e7087d060e01485c281a3258406882470c7e11fc0b7c2f9006a053e5068a0b1cb10506996856881a303444b04127858e08d4108923881a303444274125931e2684097899e81a303440858107117225ac33f847f021604940938311072a254c11281830c02180c7ff896f0b3a09ea093c67f08fe050448a81271d75050633f847f10fe050453a8eba82831a5c19886010c1618249018271028215640a741418cfe24a434a8e590e360b9448b895b179a366c0a0838e824b18fc092816f03170c441ca82f682df05bc093c60312dd049623f810b0b3a0494188839512a60d1433c8225030618047ff8e250a3e049a0c1cebb0c86199432e90c0824f3ffc712846b2acd04960b7860118ee04940938531029d05be23f8ebb0c861994349865d0f0624943b18fc0829f16749018f45181e324c8cb954125f21ab492b8ceb095a42aa093c47f14ea1e72092c47f12aa49d44ad410b8002259a068c00112ce0344083c59b058e08d4aa185dc81a30344080c67f117103464b580d112e5036e9f687b321760c442ce91de81a311fc14640cf8f9e346caa3926c818b031467a40cd9d66433a062c73f077e1d1c3ac90d281534f048a085bc810b165414e407ba752167470085b109765502030cdf525f9015ea9180cc80ab076c7d2404f8006002c08284b7142a4b52020c311007b16f42df802d02e500ae11f90f525f5008e1e583d32305005e33e867f118d0006027805500461fe4027837f002e008c02a804f000200ac02085af007a004c85d81ef0cf60cb402b911b09b2581436a901b0b1e42c202bc32d06f2083c24594fd1f96115c00d802513b6355c5134041807a00d417c8013217607bc1bc832d0082015c33d878f04ee334487380a9113d015e00990bb28fd010650490dd0b5e53f47e58be922ee303201ec5af29fa4cfc18485a30cf207bc1bc8897007a060c02092cd0b5e581402b4041a922328c2c0403d8842282425e402b809e008c1c085af0002015400b8309002619ec1bc8e3328ee4cbc9f680b70192291caef8e7f001e52941da83af0772118c64985fd06aa00ac4b69605007a2e7c4808920807b16bc0fa8df88057004c1bc83550cf600d417c812503ea2eaa00bc04f06fe005c027832d002e013c1c08013000200f4081802b0c9e08ac030402b8002005c027801300aa00f40818041005601ac4278db71b4e3a2a030c5af0002013c0098055002e4cfc1bc803d02060104015807300de4fb41c094fd03de19ec3278d5b22d6134c03092b5085a547c1df8ea080c3040c0f780db09163c42020c1db15f900f60278379002e008c0098001007a0104030806f0c32193c6ad8af123b901860098379007a0c2490481b88083000402780130702005c1bc803d0bc616bc99f81ef006a0be40688b011d16325c00f8acb1e763dbc369830d03a62e5c5f482dd00de301c0aa808516bd00f69f681ef03b6105c7d2401780460154027801300024cbc1bf8017020600ac035803d109e010452f403d846e2bf2015c02b0c9e18f42398f188057474445e8cfc802f008c0278055000216bc71980c906fe4cbca3b837907020c240099433002e0d0c1a3931d1d0203ec2c48e150dca094200bc6d3022615c47558fa504a217f400690f5046e4bfc210851f0a4a0f7c0c8858524e2581412e88bd189e2da456c8b871586061c00b4023809e0e04027837f00c200f402a804f061200042d7807b06f2444401181ef00560314012802d029e12cc2a291e91bca4bd427f40c586124b7436c8107068d00ae02783092726004c1bc85a32336041c7be83451aee087c8b187f480470004027830900aa00f4030807b10fe444471980c5019e008c0158101109e405c4b781f50216253a080c3791bb9033e01e804f0612018403d8379018a4aec06740c58002013c02a803d00c201ec7199361061221fc88883790026168cb0a919b24fe582c011884f020e07d44a78345024e475c4a183c702dd01ee184895080c3013c1c0804f06fe013c0098061217600f402a8309000216bc43f807b06f204044b781f5129e031499f94fd237e4bf411d8d79004a053c5e5810b08ae547c65081a8829f253c4b7901702173b8c4a140c58002013c00990bb0202253c43f81f512de0c241bc92bb1c6602dc4b28bd50476033c00180230056042c5e58679093a0314093d51f03fd042e4a7896f234e405c062c0c5128504063e081b31001033e0278e3300020de443f801314de55540519211263a475c6988ac280f7018401e804f06120de495d807b03de1a2a03dc3091c660e3474694b080c3013c1bf8001009e0c2401e85a32942004c33d837900c24fb46498971006a17e43008784807b013c1c08001009e015406783090b5e01ec080837f007a53f415881071efa34bc1a24107820e))))) (q (q (q (ReplayFast.packedGroup 6 0xd64411894307ca1c34023847b0dd22b6c24b857f027628c455a934d00fa06045564059807625c40858955032a071443f867f034a0df448b8305019e069c2ce80591b663d342de41a78d2625ac34386b112de0fec4ad859504e6129c7df41a58076042c4b5895507ca21fc41180cf1286220c023895b034a299ca1d8ade834b052c4b789170c0616547f141958216033c33f808992d625cc044897082ef442c2c141699d8e150209cc0bb229e039409c415d808e2a7464b946d10ca09ba0a0c9ad133e42dc4c34139a5de18cc58c41278e7613a2082c6910a663ba2020cc990b3a0104082409181220b1a08ecc991ce65482082cc991c022a448d5921b1b750246108809081a345042274091846a48c48c18d7f2a8101567aa8195012100ee01d8960807b16545a7403b81a200ec02a803d048e04142ac890f12e23c3c783410581a2015401e8971276a3fbc1fa8c7712aa435c4b5405580aa22e2048cf55058e3cf4016923480af1a0c0484055807a00ec12381b30216017c487897310461a3402a84b301fe05044a7857d1286015c9be83110709015601d81b30216017c123882312e60d4c33f833112aa01ec4a1805512d601867aa82c71e7a008c03040558cfe25cc4aa868318ee1a341f280548123047445940558a721c7c2bc87a105861cf40d681a70592183c68684a909d500f645c80d1007600f4085824712e244a47f7890f10fe256c4b581f300aa49cc94f946501fe01d448b849522ea10ac4a78105200602444b790af1286123c0bb4091a2524a7c939807528ca0242082c90f10464b5c9fa937f034a1c2202ac67f18ee255429984a71a1a1cf43a38d5d1f6e04f42088055122e0c143d48595239a25ba02ac311072a254c99b92f0807b22e40d9810b00be1ecc01d8247007a0154082895b1046253c2509506820b25748fb80ff058e02160e887e70b824fd409140579eaa0b1c1e980232a2a086202ac05f048e242c2b2908d10fe4b5c0f98b1527062eea01ec03b0216091c01e8169121d00f60d9810b00be00ec33f82471216159401e897312aa01ec4a183cf2bae3d5400d8d2912d60fcc1f28057150e167402a825317b1015e12395d71a520f3c00d8109202e035c6b08f632606295a01ec3530cfe1f943fe807b1cc21f7201dc8b9024e00f442781b3007612cc2ac81af2b5e13da01dc1b300ae531484680851932086c0d9912900ae021464c93b5298a083c1c28311072a3f641a2881500ea03dc32a803b16462adc73c848f13a902f699b825f072a33aa042d3b5298a0fd4846867f000226ac4e9899907ca1a1c50c80bd010a275a05ed1290c2a4cdc352839d0a621c5cb118cf480af000405e8559035e4ab46f386a91d723c149f08e5b067a259c0828056817b042c90a80cf00b210c464c91271cbe003c0d5940080b312b42ce888700b253aca1f8a67062a0c448c180bd02b900f633f812701a2000401e886110b6218c02f868d100204e4429850d035212cc2be885103a60c448398b590b49074e422867f1096074c42f82730f32541c8b4876b0cd604f4a4185ee83a716740f541a990c61a3415941398002216c09381a9095a000442d886310aa01ec936885080f7141c23c82fc807b049c085813900f606cc02f820f05be074c02f8c99096607dc1888d651fb200f471582310b3e0824a93852d02a606d4aa0803921460d2c3c382f5039a04ea104cde9280a46c4ae541f783a6017c06d867f009e07dc3cc8789190e33c4104420f92ba083a104c04f1932017c259821d075206d410481ef0602210448389a4843b03fc003821100720d2c94c83652425082664c84b3075206d4708800f03de0c042de83ab064a390414a90a5067507de64c8e7313b9074e64c8e010b3a2a446dd821123be479490d8311058101ee085952900f5065611a8f3c80f7042c068819500be21fc846807b21762554140894e80f702a402f908d0cfe38042ce807b1b7607bc7298787049a1b34138897f03a620ac71d897883a70f9496b8b0e832b19fc4f589b113461a344a4879e8273049c08584ad027206540d99215086232648c1800f23ca2d6436d81051cc63f349088557236206e640a864e832b12b42ce85d71522385ca0384292a8104e609384ad021604e4afe8cff03ed04e6093810b019e19fc068813900be397c1df887f12e6250c8298822827319fc4f589b12c3a0bf2093c8b9024e213a048c7eb132a024491e4127824e042c0d98195027206e44ad4139a25225748469273253e03fc40a80750caa193c01d8d49027106564ad8127021606cc64c91290cfe1a440dc821d03a60654939929f2a9a01d480181ef042200ec09d80b7018e003c70890cd06021c120cacfef0cfe02a44fe8225032a14c435490370d4a0e1c492861504110656682819512f108962998d0521ae06544c341d383a6519446741d38d223fbc8d380a9129e074ca83882a83a71a4486b81d2843b32648948fef041e086c939929f0fce553440a8e830422550432a864f2752395c6a485d2843725ac43f912912aa02a41be83e5122e0a2412f8bf904e625ba107c1cb017603943618afa837332647f79215086231fc00791830cf2162c2ce81b9041e184c51989c0841f19fc4b5895506ea1ea41828916837349cc94f8105102a0fc41a2864f1eea3f320d9c0d112e1065625086910eb5) (ReplayFast.packedGroup 6 0x104a3c837b28624fdc0e281590236154c7b3803705220adc02986fd073601d201bd43128f210d4149859d11761ec4056848d03f64c6c25280372c1229ac3ea8077151a190454a4041947204e451c896b12e225cc303859d03da0dec4118955122e354c4ad403baaa619e2015c01b0416346a00ec01b070600740e584932bfa58745c7401d8216033c107401b807600ac00d9479009a52cc2268955129e00744a180411c1e1a7435c853112b625bc85b8cf91d910106020803b009a00744a1802b003611344a794b312aa070c01a897100a250b4472860108ea42dc323873480a300ec026895b0d2200ac00d844d129e0074a5989551286127c04d401d808200ec015801b009a52cc4aa844d129e127c085837d28620144494909d0a0621f41df85bd0b8637d4708401b8056042c020803b0036036c48781f101fe47dc0e18d01247a256c09a8faf129e007425080b7018e38443cf87371fd6132a00dc02b007601344b989550d1a006c22689431f5e253c3cf8737216d006e020804d021600ac02f806112e225cc4aa868d006a02f47ac8faf129e140c00d84751cb1006e01a82f900360efc450895b01ea10846b3404d8082243a015c04100760134015854f1b821e8c4878ff108e252d407f8ca922bd00ae01d804d008200acab2890e805700ec026810b0082243c01581d7070a0c441ca89530dde088c7f6402b808200ec085804d121e00ac411887f1286011c4b8803505f211ec02a8f79159501565638ef310ca170a015c3851eb20e5478489530d4e0b6c015404d821601044878059009a47dc163404d80b20154085401b8b86006c02640598082042c487805901fe47dc215808480b3010401d810b121e2554411887f00b201f42c484750916250c046894f078242dc8568a2a811b1224248848b08ea32a42c180fb1bf615bc7268e5f016e0e141df83cd1cde023409e91268167357c8e8856e81370f04281887c80fb162423a816f12e10166020803b0216243c4b9868d104621fc02c807d08ea122c4a1809b1f5e57b44a7409b838e06fc24480750afe0e1418894df011a4e9c04892f1069245ac09484d2812332149a684d2811b1674270407d821600ec020890f00b2071c0df8955104621fc03e935b1286011c32a91d123aa35c41a4916b198604a41fa803709a64fba03ec1c7037e3d8404691d123aa35c46b9807d069102360e38f61037e194c82087cb1d2a06441a4845900fb03dc1c285811e4622ba02cc2f9006a25c402c8475029d016643f803505f2071c411805926b6250c0238aca80b30164054845700cb4b1422e402b80562bc40ef834280b3016c0018025100d010608580590122016401d94b30216019464c8059008200ec02f85d111ee02ec15d87e70119019601d810b00b2019446c80ff05761f9c03e808d038648f409a935302b5023692781fe80fb2364927807d20c648f40e193f480fb00e4a9040658076042c02c80db12e225ac4b98065128611ec03e8faf051901f621f8dc880cb25c44b5897310fe136c2b893151f5e253c30386810f1e1e7c14687a115f21acc39b848308ee22e43e9818d0c8a02fc28882e102d10166085803b00ca01f402a805880fb51e4a8740598216019402c803b0152017c03e808d129e026c46588c311d2127c281868d2185026e7d7894f00be38dc04d888b136625e4415868d0782011c060879f209e1b8c39b8411027a14b4412409b929e02cc85d8f731f5e026a059c05f1f5e38040f780b30d1a19a49bc828481673dcc04dc50306410236ae092e5102e38040c88617084203bc4ec407d92aa25ac8a790d680cb042c08388b900fa016401d810b1f5e0234032809b06fa24ec34989e31362268c24f8113066250c405c89be80cb01f402c803b023201944a7837d016626b44c38935093e140c1e095088167039c4aa4065817a01944b54051838650c41be88bb0b3a4d14028848d1f52345c8c18cd70cf202cc9c440f1877e33d205cc3e50a061a1c9d8829d0f12030c05c85990b2e1cfc3578f4109d21b4429f80f080cb070c0af8113048e15c4198895506b20f9438686e900ca2e2a08cc08d00fa016401d809b0215045e349869112f63c2448e40e792860f9494d409b870a0c441ca8f0903160d142ce80f719ae36ea046c07d00b200ec085897112d625547d7808d0111023e23d840c811b15c47d7809b038602f40af8113048e0cc41ac897307ca1c3430386e9011a01944ad8b8d011e18ca04dc94f025a25cc411849f0d1a541a047c59d08424c3451b89450e323e541448e8f013501f645c803b021601644b8808f00f902ee4a1887f1046039405d815c811f25544a7849f12d61a1c8a783e50fa6253439a872f0ee21cec89b84e912de046408b88bb14ce2a140478b8880fb042c02c8faf12e625544b8894f12d6181c046895b0d1a127c8a783e500fa0346861894280fb02f403e80bf0fa502f62348e3901a101f662e8b0f0c6616742108a37164a039c2334059821600ec02c8055242a326405484312a7e25544b583e5017a55dc64c9215086254fc4b583e510fe1f4c285807c817b21fc64c80bd0296378c4b7891704e62fea03ec94300be208c37c804715b9016645c810b00b208d479e81b680b300ec0858331032a51e402c844d2862033c9fb86cb0aa639c408982470ae221fc4b5897112aa)) (q (ReplayFast.packedGroup 6 0x1b3c89482eb00ea25bc0e393f10b2a351430089430b9257d485b405780aa00544aa804d129e140c4b5868707ca00044b3801b12e6015c02c8943078233d4564840c80b30f94343894f0a0623142988f410e821dc440d896f0f6203c4a8f4057802a140c4b5868707ca015c4a183c1081a33d423a85310b01015e0428015038e06fc4b9850312d61a1c0008967091621ec2988f410e821dc440d896f0b3a47bc6d58ba31c49015600e8085009a253c4b5895507ca00044b3801b12e2015482683bf011a023c4a1404d800202144b3801b009a4134ae140558b8616f410a8586802b006c1c1801b0032042c02c895512c231dc02a894f002a3fbc7aa859b12e60efc29c868305d21dfc67a40158216016402a801d18ee2554487811312c2006c149896b07ca015c894837b00d60014004800d0b4208141898041215603a41f992d9136a501462a8bb3161e055487e848106462dac03e801515b901ae02c801d0216255463b805512d6015c894868707ca253c487801b047e01ac24f83bf011a3cfc03b872f01da049a02bc94f093e25844b981210e7a1cc496b84c680ab042c00d8055058e3d542cd8205042a443202ac10b0036413400e80590036015c894810b121e08fc03583cd07aa015202bc10b12d631dc4b0801b12e602ac10292af00ad02ae00e810b12c225544b9853912d61a1c1f28c77121e006cae3894308f23ac43cd87590eaa0e1c39f8c8709d622cc076896f1dfa0d2202bc94312aa14e475880570eb225bc391824925f1016602c801b209a042a03ec313040a014c1568075046e420a03bc7870245016600d8019021601642cd8085003a006c03b896118ee02ac0568943092601f40589159129d02c63ca80070926250c4b0897108fe37341d68123270a318407d896f082a1e444ad40ad8b363ed42de83cb001e03dc0538122815731dc4b080ab12e501de085801b00b2166c7d980770b7902ae4b8847f12aa040417e40778b364432035c5bd0b3e01da02cc01b0032006c00e810b010a01644b0908d015225c423f80ab00d6349463340ab88ba28d4046849280d7128c2e1406580d601cc24c80650809026ea8d85c080ab460c02a408d8796008c1e9805480b30134218800f26aa03dc02c408989a20f349aa4085803a243a028c6730b3e014203ec10b07ee124c00d801d00fa08542e180212c3a2c4c5db8a8d06460964423407d801e0f6407b951b0b8501de2e18215136d0186826800f042a201a02cd51b0615015600780f7236a3b2a028d1832a62003a026c21507aa170a020c5a1040a170201ec6731f6631fa00ec01b0032007201bcd7712b1007600d801d097e042a00ec9710082007401b803d1f5e006c0858a390416013402c805500a226bc4bc868f0c064c5a02acfaf13c205043478e2680a33ebc4b98051122a1e243b18055226e42c202acfaf122a1e243b1868700aa0efc2e0858b27a2469c89b86f7116e0c1449b40559f5e0152028d4791e120b5a026c955003a042c00d820b147200dc01e804100b23ebc02690b100a2073ca18868f0b2a1a1ca3c91a727ee1bdc2a98301159a27b2026c01d0216006c1058a39006e00f4020805900c2006c51c820b0b82162c33a804d05de51e41c18acd00ea32241bd844f12c6154c87c86a480c3007401b801b007a01041df810b0046082c51c805905de0184a3c8acd140e01d2030c9a52176423a02cc9550b860efc096868d00b2423c4cf4059929e3cfc39a8771226e25ba02ac3e500aa127c206847b022e21f202ac97712461f8c349872080a3140c4cf403d803a006c01b810b1472082c028862707aa0f34ae19183045a483c13c827100c200f402c80550cfe232a030d3f706860d1c15285531a96370a01ec9e511d227a4977867f0079016600d810b1472082c00e86272282014434b938b0c66015433f8a1b07ca238202ac01b14721a5c067808880a302ac2ce8fb32b8501367d789a511d23dcc85d829c806f255401b908d0036042c51c805109265874026898b1346273c4f1915907ca450462a404d841658748468493143e28e49f2804d130e267c1e0908e80a3015401b908d1f5e006c0858a390416268c47389cf13c6062424f868707ca01644f3859500c217049e08051176501861f283bf2282045418f8bb280b328e44f189a30b3a36ec7da83cb016203144df4055806e423400d810b1472082c9f2804d13c2267c470868f055101368468faf0d0e01342e0858b27820f9402a8a1913260a7446b40558d0e3ebc1f28125025e28645d9849f116e0146191831f1db5013684683bf22820f940268a19211e264a026c3e5024a11fc206404180364f9408540378036042c51c820b003a575cb0e80371362232c4d6867f27ca01444d7403792e2006c0858a3912d600dc00e801b02164f94026804080a31a3c3fd404d8416575c826926f0862170c9aa867507aa4b6470880f71d9648441ca91c3070655740e68d0719b501064e8812f13d100de34b801b021628e400e820b2bae587424980370c664bbc5118088806f007400d810b015616746dd83831f660f3463f800f04ce079a015c6911a05007600d810b003a28e44b589711286255423d83e5006e36ec01583bf081a253a01bc971128611ec0bc896e8057006c1058630803b006c1c1801d0216006c4b88a390416208c015914f01ca) (q (ReplayFast.packedGroup 6 0xde419c852306fa107420c837b012e0f9c07a854b0342067c2ad948d06ee019418c802f018e0f44965802101f704c402640c78ab60fbc063402f8caa1124223804d0072397c017908d016e141207ad505102a1fca04bd04506f20ce496d841d08320dec1be867906220c6484280f7083233f422388f70a62236c07a90bb1cbe025a07bc55f0c46541204bccfd08ea025a07ad2db0a46107420c8b510ab633f440a848f0892193c95e8e9504d200e46df4097a11a1e7c3ce8737128e26a47de89c4804f0dec0138421012e4b6c7518062812f0de419c4063851641ec7cf402786fa0dac1b3836f0a56360c29684ad0972009c22984550916121c2478d6d077e4d741ee8005004203d43008f91033e157c84681fb02663cac031402786f60df41b7852b1b0614b425c8701192e025c02d8027146903d629686730a563d143538f3700de361204bc36f0a5a12b41b5809681e74f6c9ce40f1800223ca04ec1130099020e3418539093e1404346867d205e506417e879f0f420b0c0c280830e86116c164809d09cd02a6aa38f4a809b02a402640ef8f9a22da076d01700b6407c98340e9872a0c447a840e78cf6326a072c00d000e088203fc5950c1a09cc183807e81c729b49bb8c1f152e095c5e140dd88e61a8c8d840db8a2a10ca06ac5151949034628a8f2c81934a4c64040c7949a583c51a40c59cf63e449ff40bf87ca255205dc15316f902e6342838b292502d6346867b103d02c629a8fd70c6e1e82057c67f26ad02b631982db18fa2e5a055c6890d022432054c01100a5029e40680c111f500ce0199408802f19ec00b409b800a497a047cb311681023628a8564810b2b84b06407f871617aa03ec2d9139101de10a8205001d01ae000915680cb42141bb40638f721edc3de82e90f69016602c86550c9a20642368f150b7a16fc796802d00ca018c550858880cb148c0de858480c70abc2c2852919ee080c04f4061870a21341bb4059a07211846dd8f2d0b3a467c72683ad25be380202bc8550a0e216202ac0010026455a029c00106a1014606e80d30099013e42f885d2bf2219a026c00120f9010e0ee82891d224a8c86e404183ba08840088f6e807719fc3c7403783f207d44548011109100ce26e84de8047050c204401d8e92460200ac67f2331000600e801500024c84085401d802a136c0008011063a0cc4085837f003a008c08983810fc21f6471f932301fe078c1bc81e5002621fc01b91d702fe1e9c54f80f30dae1c441ab4023800200540858033003a004401480228067000400a810b003a0de400985c3009e201c21d91668047081c02891b8803b0c24008832f040e085c0288172802b0004009801500020c24011810b16b200742cd8309040e0de405a401d8002042c00e8023061213343d2832d0b85008e0008309002a00744b2810b0472166c5ac80a72b2a008c1c0818301c5008e1c0960a803b0004009802300020c24085832f042e081c1bc80150b3600748cb8a5908c50076011801502160004184832f0b360de4103821f04c200ec00e4023821600cc00a80010612166ca50823b0cf20cbc10b820718fe0de41c0837f004656e401d916323b6160a019c00102160c2419780150b3619e49a48565042e081c63f86eb2942087c1c0837f004656e405787d50d6e31b200ac00107020054000832d002a00040858041002200cc02180d50751010ea54910f0b8100ce1bf9271002251dc06f94a9008617048a0804d00661f4c285895480671f4c4b5803312a9013642e88550b8a580c31740418002042c00a8041019256e2020c95f061200440d140158002042c184832f002a013410382172b860de4009801100a6570c096804080a70de41bf8013002225a4081404d86120cbc008951b01ee56e2020d5c327da253c57e8e370d7a394c2de83bf19c24ad4405401b9c720fd47498062802b006c000830902160cbc10b820706fe51ec00a890900470004184832f229e219443f894f1286208c1e080471b9a2b5a00ac37f0612004417c832f229e4cf400a8b171526047c3df401b8216006c0008309065e0044a8d80f7042e3844103801d9d8216f200dc0010216006c3758309065e081c1bc801306fe004499e801d15fa1bec0f08a5c803b4cf417c80a90df629740328d2c80370c240a2832e802b306c12d8a928003006c1c18085002a013401180ff0002153c03f92291a310006011804d00360004042801d12ce010407f859b265a01dc2de404181fe166c98a8fb5058e0814a8d87951ad63f4436391db25a9008e0008015010a259c026859b003625540118fef058e3d544b98205042a2d24ae1894319c20f644a7919f1c6e42dc81889130e5e4ad44b787450efa256a011c015010a2554026801b12e201044a78503093e008ca3c947503ae4d944ad80750d22071c0688c8900a6161422984570a6210441df944a8047255402689710082253c24f850312e61a340688001010a259c2cd801b0b7a0efc1638215209a1a0c9d4802300c247cc07b895b068a14f47af838703a901060008015010a259c2cd801b0dce3eccae3895b2b86250c00682050626010411c838d039211ec13e8343077e27c44b78e1528fa1d42026c001010a00744b3804d01fe0aec2e887e727ea048c04d404d80aa0054042804d129e25ac4aa868707ca006c02b9479259e) (ReplayFast.packedGroup 6 0xc4b0859f08624ea42de894f128602541df867d08f23bec411403f840e085c2cd83272c19006e078887f002625cc123800100360de401f83a11546245c021896f060e3bac1398a048037091c4aa80f100023e044b5824700360eda083c24700d502161238084818f07cc0634103860a084a07fc44d009903f67fb801e81ef14cc63d84a70d0e0f94283904681eb0eac79040ef8b8203b6105806a81cb163419440dda2621f444d940c999da498480784d2814f029c6ba40c785c60a8205dce9b181502aeae38171015502ce0e395da81571f3c08483cf01ae397c076402d805a1b62053c00929b235f204fd0b50709005e00b939d02120f3c00f8d1f1e3a4c1a04ac01300bd007e00f9526812306140d8408580020d32032c6912b21018e208877880a729dc1298bd0809f165476640419cda3b2201bc67f0f3d00be01b886e804b163c36a401f802e2672007c4a70f75002e24989f480070094017804f008214b400f8003001a002c003859f08624ad41d485bd06da39e2001c025005e013c02085270a8e152c296801f0006004425f88150caa193c6fd82db2802326402990a7001d000e001802500823784017804f0a4e0004031849100ca076402640659b4e55fa031c0030b1101067fb804080a7170c2de859f2a81007e00f805e809f12b471b401f804a007c01790b506fa000c47285490912517c0a34041805e000c00f90b9207a1612012c0250006160a012c02500821554311804f1bf61952027c0250082154c2aa88148083017c02780250082019464c801f005e12fc03180110006066c0d0819f070a0ddc33a80530b7901960128c99003e12fc031804f0022000c90a84310b1235bc0cd81a100ca0e12029c787026a0132027c0251932004400f85510a9a153c02f84bf00c6013c32a864f092201d430f80530fce055c07a88ce80a7009402786550a9a1244327855100ea187c300854f19320044298896b01560134030805312e501868d495c280a73ebc3d0404f804a15342a88814804b0084012800300a601ac00980b3008219540cf8ca8808344bc6b78cc0804b007c00c80610a9e153467e8491005e00642a7801f00c215340208531004a167c1f88085009e369c96285c2809f19cc02785bb1469013e071804e810b009400c80610b422bf42a88dfb05a20242012c4910032153c02f8551003e01842a680030b7e369c012864f28360242012c5bf23620094196813b00a501867aa859b058e00bc0308e3508624b7a030c02d0b360f6471b90ab1a52466c04240418c021934300956f091212440208d7100c20246017854f003e434403580911a4213d40e885bf064e19e2048c5df12d60fec2e34061891201542b740418042357a017c0031c59009e05388a88007000c2bf8aa08007160400193010b02000c2448e9b0c9d000e0008002804b031c0174003809a06fc0e1801f10f61604020848900060094355864f054632d41578815005e081c10b832d2b86009c0058ce11eaa176a013cc9f02224c9c4b5884f004e03c2017c0611bea055a012c04d0b0206fc94a8003003e2bd443d85810082013404882111932004400f896b037e21ec70695c31f5e009401740918c96369c064832a80834e9c0204003800601342df86750b3e1684266832e809f013c431402792e6089c4b783fb0e1d000e01380031541009e2c080038afe4fdc00f848b009a15fc24481bf038e01d400193a7004d01662cf85c0808340e4a1c402780d60bb41a54003809a070c01381bf091602440ab8003075100be46188e901de2342013c01f009a06fc24582c712d6070c013888d004a230c47488d1116e1f3420a85950c1a3ebc50e83b30c4e0f541e688f12602232c03288ce804f15fc244848b2b06537429440258912122c4b9896f0afe25ac2ca860d12b60fec01285e922e21ddc47993a10f1a1dba012c96f12b625541d98942803f007c9f3801f091616740128fc3004d00960128095003e167424591ef19ee00442de8e730c9a03f41e5810f01fe0e140c9818f0bea0192013cb49003d0096716801fa672007a010c37f00d5007e2ce8e0100b217f472e8ff506d619e463f8e36802f0de41be806b00420de41bd8017084202ec155804101ca23e4081401781ba027c96d802106f60de401394a70db2005c012802d003e00ba07ad4df115d00be20c80f72a3e115c23a8531005e03d42ad8cc91469031e0ee8062813f0dec013802106f2039407f809f11f24c1c1df80c68207027c7e5844e81bb00841bd8379004e039419c8eb901fe027e7e582a708a9009e013903f0239009e1bd80210406018c108809f275200841089085023a054c29683770832068440a8b0d2a09008601082ab0042009c0a98806804f008400083792b0616fc2e18673004e14b483a864c804f0e9c7a74021804e02ec010837900d502ee2109371268217ec05d81510c3236aca02944080430dec010837d01ba188c2e7940501ff30f432a40dd80420dec013837d25ca037417a82ed1ec25014243815101fe14ac6c1931081bb009c010864f0caa037407f921f280903fe0a888692b0903762478cbf05ba14ac0a89404806f00dc48240c792de15cc4b340978f9e53a2017d0bb0f32321c4b593e912de1e7445987e88043009c1bc8419083a0ce42918021000a0c5c57f806501ba06840dc4021804e)))) (q (q (ReplayFast.packedGroup 6 0x98c2df92e701265604ac4855f0a62256c78890671ce2259c4b783010cee013401c8135228602dc45c808f077e1c1c442400d80a6021432a80bb00aa014c32a82f51fde0164002867716c20c6418b837d04d6003407d9589005100360098a5b002e2ada002c05500a6509400282cb010a195417a881501260e64011400580aa3264029865500aa44ac01a8fef05ea024c2b0800512d6259c4b0814912a900160028053284a0df402d8013001a007c22940938d4a1aa41cc8e0c80b3014ca128fef22520e54188903700b2523432a8815012600244a98ce925e24bec29080e881270e5402c8053284a40dca468655102a44a47f7823f12a5014e00080531fde04648958245062e024c1cc8d7b25e1024e7f782430c6a2c8c014405386f6024c3258052812747fc049801312de026405f8967021322e4837887e817f01bc02a8c99023a0a2c0a64099812600d486c4093a256024c0848099017d0426a0280350211024e01a94050126042670691810d4902fe1368054811302246d7896e80a301442694089922e03dc04480bf1fde25ac43f83050026236c2ca821281ef004c45c4089922e02fc7f7896b0b2a178c00980171f5e0224454886b11c60422044c01710fe3fbc4b580131f5e022205fc0191fde25ac05f8fef0142015425f8955122e23cc4b38fef12d6004c46d85950d1e0c1c07b81251192437c8368eee824b1a3c7f7896b0b2a004c46d8035024a19c43c587430eda17344b083370a0e13a2092c68f12ce3fbc4b58595060e03dc1788035093a25844a7850709a20efc39385b282470c1418188ea82333fbc63e91fd0b56091204fc55912b5023e4b383c3082a023c85793c508f2263c465888b013e07e45da408f9162225408c81f91bf900d6a188daf0246250c047803512dd023e0018967078615ca01ac615118210d4a18801306c636e401a808f27e1048e43d8e2d2bca4e640bd94508243230c0fc8884823f1a344b9411b9d92255208cc9a91d9225f2079c00d01e5045e3d58ccc822b12b44ad401d81020072088c8cd12b5043e293895a82173db44ad4109860e0832018c04d03860df40188973000223cc3428967154619ec0bb4031809a11344a781c312ce44e44aa8001290a16247bd84750062140c1e28ce30e6a1c9420741078d1a326c2f287a082072d444ad40f9899e2f3a01ad4310aaa00d207bc3c50a06503a071d43112b5032600695c2818b43ec798409f91a61b6204ac8ef1006221a021c6010c0e010a048c3c72af622d203fd4d90b56002400294850166246c147807f00e9023e17a806a81170dfc02b40898b2a040a03fc28304a101a649981f91155016635484730d4d015e25f806a80a7193c35390eb0d4900fe96d86a48053021403a8e0d0c9e0b3c353402383360dda00ec185057a34cc0484017802e00047f780230052015464c8623003a0bd432a809321ed00a61e680588047005c25580131996008c6fa8029249638f2011cfef0002188c218801d05ea21c432a401da53e49ac2b08075033a2444352401780fe005c6d7843120860074256852d095a004c72f926109a6014c0ba808b01c1007603f8655002e000c8c280930c9e186c3008daf003a16fc339826f01c6015c4b580e3007e1a1c42a401d800601fc32a8017003a461404980690862015490a8c9918fe022433c85bb004502268c190851b1101fe00b8daf0862021421680130112023c03f84ad0a5a0bcc064808b88624d542d085bd25be16fa044c0510112005c045809502f9022e0fe808b1d52170a04acdaf002e0214218842d011e0df416284d2811f004c6d7801708620214216807f095a14b47248053070a0db41ea9073036901fe00b8003010a0ff4326861b1b5e01fc4b54089817602163108cd30e39005e6d78013203a3d6400b838480ff25844aa83fb01ee256a029c5d5013d00a6014801320c900fe42b885f10aa2144b0093c710b100b6665802d14b6135201ecce121560c6a01ac5530189008601e808909a5006e123800100420b4c083803f0c3a0de400d837f006a19dc90b80531e5100d6083837f048e008400080350482006c169803f0c3a0de411e805385b64a344b889731546245c43f8bf312dd00d60838001004200fc1bc81db065e2a8c01081db00a6041c1bf803f0002091c30e8085003600d45314053820e0dfc1c0803f00020084123861d010a0b4c0788c97032e21fc54f833515720214123800100420b4c5f182551739010e946896a807f091c02a4021803603c4021824f04960ccc010807f007e014c65a8c06807f006c021824b01e20ccc010807f048e0004047803f1be9023e02180f1010a006c1258333004201fc74582471b4e02140218e8b012623d412780f1066e2cd40ce801b04960ccc010807f044e00049748c1b12d60ffc9188c131e3e462a042c01b0042091c17c407f848e318c52f8baf059e0bea010c2470041010e123806b002600041bc83a115462f4200dc01b12ce013408382470086036403f93bb002625841bc891700022a8c4b989550d3e179c3d5407f8002574a021c01b12ce041c4a783c5002625cc346837f226a21fa01fc0130c39006e04288b906fe03c443f801312e6006c1638e0106f225ac4b7807f122d006e078887f002601341238001003600fc7c08043193e03e41bc83a1011d010e00989730d1a) (q (ReplayFast.packedGroup 6 0x1804353400f80262584015801900d6002c4b380e30d260d7443f809512d603dc18294b303f2003c4aa4019802600ac46d896712c2038c000800b0d2622e41828167003225ac050902712a900ae4b08013005601ac2ce80e3009a0004005835d296621fc6dd803d00424e8ca428da9232a0a3a01ec0130d32338401e80c880572584005835d052616740718e011b761f2406880d500e6154c3158aa50b09002e01580e312c20244005802b122e004c65c837d00aa1e7c39b872d0dc2250c013887f12aa208c02384410822010c08a808502d602ea021c94f25ae39a2015c02b10460df448b402b800232e448b80270016013c02a80f7012201b443f879f0e9a1cb44a18955008600ac6ae896702c22982036c47d128501560098100809f004c45c88f312c2250c0278cb900aa245c013804d00da52146d49195012e01d2036c00b0cfe1e7c39b878d1972245c0138144809f002c33f878f0ee601b403885530d4a013c4a14097872e025c14782db018a2cb44b74097872e1a9a021c14302621102005c917002622e434880e312c20df44118cb910fe32e44a1837d012e259c023869101c619a40028971008611f408a943d0015025e4a180470d22038c1be8cb90d1e25bc002943b12e211f40054091800a25c2042c0b701f1018605d90b9017d00e633d92270cc222fa016c019004f0df4004802d0002018401c80270006259c0028973005f0c0c18e867f0d1a1e2443f92d719e23b9a013c00312ce001418e8009004e2434017868d124d016e33686d480870c7443f92d7129e07e41e383250ed21c2439b809080730004479802d063a002496b802d060601840028001063a0024026806b10fe25cc346804300b633c419281ef03f2259c80482c70b8616fc166867500723732021c061000a00b418e89730d0a1a344b0887f00d600244a783030cfe010c2508535020e25bc250868d01621bda021c02d06060184000831d0cfe017c021878919e20c940fc8967023a03f404280ba8087024c05d8085023a259c0fc804280c301844b840178cfe1e24678832503de005a030c00110fe01844b9802d104623cc033c67f063a1a343c786b30f32321c01b86e1108633c431f800906060d3c96b832503de07e44b38097058e0b8414d896b02da3f6c033809a812f0b1c4b586070c890186479887f005a0c0c030882280d31a44347809f022225ba030c009129e52cc03086910f1a1fb4a83406192c200244a780c10cfe017c04f8103021e04f42088061128604444b7868f0f321e243b58cf11dea0c944b581ef03f2049a030c0470dbe1102021c67f0f1233c4192830311e500b61bc88b8804b25bc85d80248013006407d8061001212ac016400981f601844b389df009a15cc4b7801900123b9408f8967107e3342004c061014634040218001095658746e480f3014a38d44b09261014e32bc04b80690011028e2558e1d008611d400280fb009a0064051806112ce047c66840a380c2259c00280ad02420f0c2b980a312de53b44b540ad80c237241e483bf014e01844b384ab24c200140569085014652044b540a39172437c0fc812e8087010c051804d1b92111c9ed8dc9077e38d403089670ae625bc65785fd03d23c32051c061008603642498019000a259c08c89430786028a06cc061003237241df8ee512ce00c4051c67b128625cc43f87ff1045010e00c80a301f6018402680a51b92029c1df84ab24c23404079896700860364842811f2902080206cc04d1b920efc05280ada7da01844b3857312de437c560896a8087028c03080fb009a38d46808dc9077e259c2b9896f195e4f6c05280a709564984079867b00d24fb44b88ebb12e63a8c02140698002421448f87f7290202b2004c9670ae625bc33d93ed00121a5438f8cd10e361eac017806909e6210449e813711d1029671a80611b92029c1df84ab24c234044b380190ae625bc9ed8caf28663a8c18b928b001225ac34890de80d300bc4b3886d03f201a41c588e881470184255804d1c6a372463380f518ae100c547812b09f5018671a804d1b920f3406580612a820364035406180c207442df409b92e20404146406f814a2d0c3d780ea80c3037c1be800101be01bc255907300c101be05191cf0dea34ec1bc806f013603841ea92f91ca256b206fc01901be00440268d010709037e0a380df01ae243a0a3c0a3174905164a7812d0de1050e3c78e010e5607bc22081991c7504ce1e08132809f1804a55828f12d6013c4b7400d80220032058c6910f3e1d3405840c9819219e20a0c60712d504ee23694148163162c32f80b08273258463d8954826b25cc3b788f2818b11b406241338a1a2282098c41512dd04be34688a482530f144b34127858e259a092c27100864a3a08ccd01009903ee9dd804c81f3045426940098126294c05d810f00124932074c411122625aa064c5150979031628a842e817f14a44ad40bb8a5a256a04cc52f12b5024e210895a811f109c4ad40898a96256a042c15312b5017e259895a80b719fc3c44007800e031202cc3af01f1001e00380c880a719f41904041803634f201ac693277100a620a853d0081008e95794d90099007e002805e802f4be41df84c2801b006c4274005800a0004044400586f600d4029942506fa3fbc009912b000a19d402a80850caa0bd405d800d192e) (ReplayFast.packedGroup 6 0x5200bc02b06fa00c400b8383000a0054004800112aa21fc4b08aa30049009e59f873f09c900964b38683002a19ec34f94930f560454381401f8f8623ca00dc01500360df40028001154600249f68967006225cc4aa89610d3e45ec3d5401b802a0014006896707c6006448b837b10fe22e400d81f912e61a3433d878919e2007c0428324803f259c33d8005001a25cc346800111721e24336866f0269007633d878919e2134c26880b7077e016c192401b802a0024002895512e614f425383e30032245c1bd887f000203744b3882311e60c0c0fc868d0cf61e3c3c480e70f421f1c08386f704ee33c4208860112de162c19285ff02ca1bfa00cc015001200144aa897300020d7455180191862208a00cc001000a0d741d08aa3002a00244aa80190a62042c6f28032803300540008005154625cc00480dd022e00144b9868d22f6259a009c015001225544b0869f0f561c5445c91f1027a004a00bc00512e5004e00a867b2216042a002c967003a006400d801f002a002c00480bd052625ac0098005009a25541f283831172208c00b80e3290a04fc8308b6c803f007448b401b803a245c07b801912d6259c41a887e8033007c00e80150012006c89f80188037259c009801d009a009445c8293000a005e33d8015001225c463b891712c21a4c057847f00361d5c3c085770c923aec73e853b0a6e020400b40258016005405987cf26ca521400494ab29a601d403e86a6803b01341bd801c803f00540048954803b005400e81150d2219cc00589670cf6002400f807f29b20a1c3cc85fd0e8a104409c401f802a259c4b7801f2b6e136200fc015003a002c1be80d700b212bc08a930701b611b401f401d801600544b384d30f9e134493080cb077e108c84294328033004c4b3810912dd005e15f82e6801f04540074015803e25c4000801d004a00f44a78823063a4b5c00a801712e61a3443f88f3021a019c4aa401790fe19fc00088f30606006401b87890e6e33c419281ef03f2259c97c8017077e258490280e28033002c348801901c6024c4aa8961270a1404734896b0e721cd40f781f90e4a259c97c83bf08fe31ca00ac0150d2632e200ac03d000223cc18e801d25ae253c33f80250d2a1e7c38d8737004e0dec00a84cb077e36ec094402792e60dec48b8125220d0096012896f004e004c00e92d7129e00bc0168954805f25bc347810c804f004c7d7868f003a1e7c39b86950e1622e496b894f122e0c149bf800103de23cc00a84cb1dde0efc4b58f4b0251005600988b9129e127c250801512a900964b7868f003a253c33e89731046181401788b921661eac0128043003a1a3c96b837b004e058a017c96f12e618144a7867d0d1e0044427802f06f6033443f402f8c0a245c94780f0804b030433e879f0e6e489c7d6866112d6132c1df8f550072259a00ec00106fa007c0158917003a2a8c33f897111e625cc34280250282489a00ec01f12e2253c00e838310fd00760158123122e0134017896f0cfe1a4c3c78765052600744b390f1112225aa00ec8f30056048c48b804d005e25bc149889112d61a2408986930cfe057c00e913912aa04b4029401d8d261e64389871f0f0225843f6847f0c86192473e879d0c1200740c382b906c100be33f86930f1e09dc3cc876b00160e0c43f801b1bfe2aac8458273109e04f41c3896b20de259c163811d03de0a7c02293890376070484b40258d0a1a4c3cc92270e261804302910715da25ba00fc0350006259c00688b9005e245c00289730d1a007c7d7871f0f321eac3898001154601ac4798d9b0d0a09c49138601008e1b5476a8024808f000c4b381f926ce21fa01ac0f1001a3ebc4a7800512e600bc48b8961013a011c4aa868d0e3e1eac1c580b9006a4f2c02f813d0a6202fa017c00512e61a3400688b9129e007c1bd802712aa127c017800328c22582017c96706fa00bc078401f801a253c00f887f00ae04a2021c0011545007e00688b9052600144b9868d129e0efc7d7801f25ae1a543858043122e009c4aa812d2831010e021937e803f007c4a740478f86020a00fc3c5003e259a021c1ef03f2170c4b3404183ea0014072904f01d2009201ec00d117100ae1c088b8803301a400540158cfe002c00c8915122e366404f80150205006604f8110802b0ad4354400f80de0182005c0131172003c048894300161a4c33f89310016003c34989430cfe1e643898f8f0e5600540048091000225542838105220a3ba408a85310a7614dc479810f0216104409e8b3923e245a414b83890081005600988b90016004c7d7800f0ae21a5c04880052c3a00544b78943129e1a4c3cc87130f121ccc3c7872b026614341e091051dd240d48e98779088a3cfc43e818700f214c406184110826150c24e874f01321b0409e9291009100564a180131f5e003c048800b06ba1a4c00a859d1c02253c07683c100c61f2200ac00f0ae20014b0e849307ae5814625400f800a25c400a800f12c225bc00c89670026236c005894301c6105434987991e261d1430087a30d4a14c408d401992860e0c0718013001625bc00c896b00aa166c349878f01da1cac2e083bf08f643ba00cc0e3082a004c00586930c063bd43b98f8f0f1e202432d8298802b003c4b0887f01ee25bc071800b04e63e3c00a8773070e00642f689428033))) (q (ReplayFast.packedGroup 4 0x25cc34688b9002a00140af803b04ee1cac063884f000e11ec04d8a2b12d60efc05484d08027001400a80cf00d5004600a804d089a2582002c013002a00141bd8017005e006408a86ba800b259c0028973002a00244aa867b00220df448b801d12c21f0c078401d804a004643f89670026250c00289730d1a19ec411801d0022213c05a89710786010200ec87f1172259c0fc80151046004c4a1800512e61a3433d8e3b04e200744b3800512e61a3433d87990e8a005400489550cee045480c853d005e22b428c401b80f62582009c01b000a259c33d8015001200ac009895512e631dc013401380260de4002897312ce19ec346871f0e7a00ac45c89610d1a0054009837b022a00ac00d8967001221fc4aa8c770a723a9c7a38d68802700f418e802b000a259c00a8009000225cc48b80dd1546004a015c017002a0024015837b005a00c49d28cc9003100c600b802b06f600ba016c01700560dec00a8009005a1c0400cc019122d00be00289670cf600540048955104625cc0328916805b1f3c00a402b801a259c43f8015009a1f3c00b800500125364000897312aa037445c802b010e16ac1f78019122e0a1c2fe84110126129c29e80e6805707e434680150cf600744b780150012255408a853d009625c4245887b01664b6c7b0402581fe) (q (ReplayFast.packedGroup 3 0x3c2694017802a002c0028013000625c4004895512de250c014811500a1004e000837f009a0004002808b00161a5c00680150012124cb0e8013002e03e2009c00d00020dec002801501a6032c00983cd00ee0064700800e80335874249800b0d2e005400480179dba023463b8c648027005406b8005019638440778000801b000400280230029002e0028001002a0034011800b1319003621a800b12e500060068000802302ac02640018002004c4a14001917219fc00a800912aa001421a800b12e60004001801a800321fc00b8823086a002c4b988b90cfe0054004895506fa245c000801f0021005e4b884350016) (ReplayFast.packedGroup 2 0x106fe00041c1800d002a001400080090b3a004c0018007009a008410293a304fe17f409d808f01f24e5402e8089056e496c8ee8e970b1100260028015002225bc000800b000a004c001837b002a00244aa8971128600a408a8017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35097 : (runProg 6 (evenMask 217) (s35097,get4 s35097 0) p35097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h60 h64 h94 h96 h100 h108 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u3 := (R (R (R (R Z4461 u32 32) u60 60) u96 96) u124 124)
  have u67 := (R (R (R (R Z4462 u32 32) u60 60) u96 96) u124 124)
  have u5 := (R (R (R (R Z4463 u32 32) u60 60) u96 96) u124 124)
  have u69 := (R (R (R (R Z4464 u32 32) u60 60) u96 96) u124 124)
  have good : Claims4 f s35097 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4919 u60 60) u124 124),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z892,(R (R Z6395 u52 52) u116 116),Z892,Z892⟩,⟨(R u36 Z1825 36),(R (R Z7687 u52 52) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2825⟩,⟨⟨(R u7 Z342 7),(R (R Z5246 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,(R (R Z6861 u52 52) u116 116),Z1058,Z1058⟩,(R u36 Z2048 36),(R u57 Z3029 57)⟩,⟨⟨Z531,(R (R Z5492 u60 60) u124 124),Z531,Z531⟩,⟨Z1235,(R (R Z7126 u52 52) u116 116),Z1235,Z1235⟩,Z2243,Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z5741 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7457 u108 108),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4987 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R (R Z6683 u52 52) u116 116),Z915,Z915⟩,⟨Z1905,Z7769,Z1905,Z1905⟩,Z2859⟩,⟨⟨(R u1 Z398 1),Z5309,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6905,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u57 Z2089 57),(R Z3235 u64 64)⟩,⟨⟨(R u28 Z562 28),Z5545,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1291 28),Z7193,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2334,Z3653⟩,⟨⟨(R u71 Z751 71),(R (R Z5784 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u96 96),(R Z7508 u108 108),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 Z2542 121),Z3877⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5056 u60 60) u124 124),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z967 u67 67),Z6749,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7796 u52 52) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2888⟩,⟨⟨Z459,Z5369,Z459,Z459⟩,⟨(R u7 Z1141 7),(R Z6978 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2145,Z3373⟩,⟨⟨Z615,(R (R Z5604 u32 32) u96 96),Z615,Z615⟩,⟨Z1384,(R (R Z7263 u52 52) u116 116),Z1384,Z1384⟩,Z2423,Z3721⟩,⟨⟨Z795,(R (R Z5837 u60 60) u124 124),Z795,Z795⟩,⟨(R u36 Z1723 36),(R (R Z7564 u52 52) u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4766 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5190 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z6818,Z1002,Z1002⟩,⟨(R u71 Z2007 71),(R Z7833 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z487,(R (R Z5410 u60 60) u124 124),Z487,Z487⟩,⟨Z1186,(R Z7027 u108 108),Z1186,Z1186⟩,Z2198,Z3456⟩,⟨⟨Z653,(R (R (R (R Z5636 u32 32) u60 60) u96 96) u124 124),Z653,Z653⟩,⟨(R Z1469 u30 30),Z7362,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2444,Z3776⟩,⟨⟨(R u65 Z847 65),(R (R Z5864 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),(R (R (R Z7628 u52 52) u108 108) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2665 u123 123),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4950 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z6513,Z902,Z902⟩,⟨(R u36 Z1833 36),Z7705,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2831⟩,⟨⟨(R u71 Z362 71),(R (R Z5275 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),(R (R Z6867 u52 52) u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2064,(R u57 Z3033 57)⟩,⟨⟨(R Z540 u67 67),(R (R Z5504 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1265 121),(R (R Z7143 u52 52) u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2249,Z3569⟩,⟨⟨(R u7 Z716 7),(R (R Z5748 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,(R Z7470 u108 108),Z1564,Z1564⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5019 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u3 3),Z6717,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1914,(R (R Z7774 u52 52) u116 116),Z1914,Z1914⟩,Z2864⟩,⟨⟨(R u65 Z422 65),(R (R Z5325 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1107 94),Z6912,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u57 Z2099 57),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z573,(R (R Z5564 u60 60) u124 124),Z573,Z573⟩,⟨(R u94 Z1320 94),Z7212,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R Z2344 u110 110) u125 125),Z3674⟩,⟨⟨Z765,(R (R Z5800 u60 60) u124 124),Z765,Z765⟩,⟨Z1605,(R Z7518 u108 108),Z1605,Z1605⟩,(R u121 Z2550 121),Z3881⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5100 u60 60) u124 124),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z971,(R Z6789 u108 108),Z971,Z971⟩,⟨Z1954,(R Z7808 u108 108),Z1954,Z1954⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z469,(R (R Z5380 u60 60) u124 124),Z469,Z469⟩,⟨(R u7 Z1149 7),(R Z6988 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2160,Z3385⟩,⟨⟨Z632,(R (R Z5611 u32 32) u96 96),Z632,Z632⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z7287 u108 108),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2430,Z3737⟩,⟨⟨(R Z805 u96 96),Z5843,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1743,Z7597,Z1743,Z1743⟩,(R Z2634 u52 52),(R (R Z4811 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5204,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1019 u116 116),Z6834,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2016 71),(R (R Z7846 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2944 57)⟩,⟨⟨Z491,(R (R Z5417 u60 60) u124 124),Z491,Z491⟩,⟨Z1209,(R (R Z7034 u52 52) u116 116),Z1209,Z1209⟩,Z2213,Z3471⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5642 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R (R Z7375 u52 52) u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2450,Z3783⟩,⟨⟨(R u65 Z854 65),(R (R Z5871 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R Z7641 u52 52) u116 116),Z1803,Z1803⟩,(R Z2740 u54 54),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4977 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R Z6587 u108 108),Z906,Z906⟩,⟨Z1871,(R Z7714 u108 108),Z1871,Z1871⟩,Z2843⟩,⟨⟨(R u71 Z366 71),Z5292,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),(R Z6878 u108 108),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2076,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z545 u67 67),(R (R Z5515 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1274 121),(R (R Z7156 u52 52) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u36 Z2257 36),Z3586⟩,⟨⟨(R u71 Z736 71),(R (R Z5766 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R Z7483 u108 108),Z1590,Z1590⟩,(R u57 Z2515 57),Z3854⟩⟩,⟨⟨⟨Z141,Z5038,Z141,Z141⟩,⟨Z948,Z6724,Z948,Z948⟩,⟨(R Z1922 u69 69),Z7779,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2869⟩,⟨⟨(R u65 Z430 65),(R (R Z5345 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,(R (R Z6930 u52 52) u116 116),Z1114,Z1114⟩,(R u121 Z2119 121),Z3325⟩,⟨⟨(R Z593 u92 92),Z5574,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1341,(R (R Z7225 u52 52) u116 116),Z1341,Z1341⟩,Z2401,Z3708⟩,⟨⟨(R Z779 u32 32),(R (R Z5814 u60 60) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1695 65),(R (R Z7544 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2570,Z3885⟩⟩,⟨⟨⟨Z288,(R (R Z5146 u60 60) u124 124),Z288,Z288⟩,⟨Z976,Z6798,Z976,Z976⟩,⟨(R Z1973 u118 118),(R (R Z7817 u52 52) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z477,(R (R Z5395 u60 60) u124 124),Z477,Z477⟩,⟨(R u71 Z1165 71),Z7006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3424⟩,⟨⟨Z641,(R (R Z5616 u32 32) u96 96),Z641,Z641⟩,⟨(R u28 Z1402 28),(R Z7303 u108 108),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2434,Z3754⟩,⟨⟨(R Z810 u96 96),(R (R Z5852 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1756,(R (R Z7603 u52 52) u116 116),Z1756,Z1756⟩,Z2651,(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5222 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z6849,Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z7852 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z514 u3 3),(R (R Z5438 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1221,(R Z7049 u108 108),Z1221,Z1221⟩,Z2228,Z3500⟩,⟨⟨Z680,(R (R (R (R Z5650 u32 32) u60 60) u96 96) u124 124),Z680,Z680⟩,⟨Z1484,(R Z7407 u108 108),Z1484,Z1484⟩,Z2454,Z3789⟩,⟨⟨Z866,Z6047,Z866,Z866⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z7658 u52 52) u116 116),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2757,(R (R Z4887 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4982 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z911,(R Z6639 u108 108),Z911,Z911⟩,⟨Z1899,(R (R Z7725 u52 52) u116 116),Z1899,Z1899⟩,Z2855⟩,⟨⟨(R u71 Z370 71),(R (R Z5301 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1082,Z6892,Z1082,Z1082⟩,(R Z2081 u100 100),Z3231⟩,⟨⟨(R u28 Z554 28),Z5536,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1280 121),(R Z7169 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2318 u46 46),Z3595⟩,⟨⟨(R u71 Z745 71),(R (R Z5777 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z7498,Z1595,Z1595⟩,(R u57 Z2522 57),Z3873⟩⟩,⟨⟨⟨Z181,(R (R Z5049 u60 60) u124 124),Z181,Z181⟩,⟨Z958,Z6731,Z958,Z958⟩,⟨Z1928,Z7790,Z1928,Z1928⟩,Z2875⟩,⟨⟨Z450,(R (R (R (R Z5350 u32 32) u60 60) u96 96) u124 124),Z450,Z450⟩,⟨(R u7 Z1132 7),Z6950,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2126 121),Z3353⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5583,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1355,Z7259,Z1355,Z1355⟩,Z2407,Z3715⟩,⟨⟨(R Z784 u32 32),(R (R Z5830 u60 60) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1703 65),Z7558,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2586 u52 52) u54 54),Z4744⟩⟩,⟨⟨⟨Z293,(R (R Z5176 u60 60) u124 124),Z293,Z293⟩,⟨(R u28 Z984 28),Z6811,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),(R Z7827 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z482,Z5404,Z482,Z482⟩,⟨(R u71 Z1172 71),(R (R Z7014 u52 52) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3446⟩,⟨⟨(R Z649 u69 69),(R (R Z5626 u32 32) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z7339 u108 108),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,Z2439,Z3760⟩,⟨⟨(R u1 Z823 1),Z5859,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z7615,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2660 u116 116) u123 123),Z4852⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5239 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1050,Z6856,Z1050,Z1050⟩,(R u36 Z2041 36),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z523,Z5468,Z523,Z523⟩,⟨(R Z1230 u96 96),Z7073,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2238 u108 108) u123 123),Z3522⟩,⟨⟨Z689,(R (R Z5723 u60 60) u124 124),Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z7442 u52 52) u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨Z882,(R Z6155 u108 108),Z882,Z882⟩,⟨(R u36 Z1819 36),(R Z7669 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4899 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4924 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z6405,Z894,Z894⟩,⟨(R u36 Z1827 36),(R Z7701 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2826⟩,⟨⟨(R u7 Z343 7),Z5262,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,Z6864,Z1062,Z1062⟩,(R u36 Z2049 36),(R u57 Z3030 57)⟩,⟨⟨Z532,Z5496,Z532,Z532⟩,⟨(R u57 Z1239 57),Z7137,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u36 Z2244 36),Z3564⟩,⟨⟨(R u7 Z710 7),Z5742,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z7459 u52 52) u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4989 u32 32) u60 60) u96 96) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z916,Z6685,Z916,Z916⟩,⟨Z1908,Z7770,Z1908,Z1908⟩,Z2860⟩,⟨⟨(R u65 Z415 65),(R (R Z5310 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,Z6906,Z1103,Z1103⟩,(R u57 Z2091 57),Z3257⟩,⟨⟨(R u28 Z563 28),(R (R Z5549 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),(R Z7198 u108 108),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2336,Z3654⟩,⟨⟨Z754,(R (R Z5786 u60 60) u124 124),Z754,Z754⟩,⟨(R Z1602 u96 96),(R (R Z7510 u52 52) u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u121 Z2544 121),Z3878⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z5060 u32 32) u96 96),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z968 u67 67),Z6755,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7798,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z460,(R (R Z5371 u60 60) u124 124),Z460,Z460⟩,⟨(R u7 Z1143 7),(R (R Z6980 u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2151,Z3375⟩,⟨⟨(R Z620 u5 5),(R (R (R (R Z5606 u32 32) u60 60) u96 96) u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1389 u92 92) u123 123),Z7266,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2427,Z3722⟩,⟨⟨Z797,Z5839,Z797,Z797⟩,⟨(R u36 Z1724 36),(R (R Z7566 u52 52) u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4782 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5192 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z6830,Z1008,Z1008⟩,⟨(R u71 Z2010 71),(R (R Z7842 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z488,(R (R Z5413 u60 60) u124 124),Z488,Z488⟩,⟨Z1195,(R Z7031 u108 108),Z1195,Z1195⟩,Z2207,Z3458⟩,⟨⟨Z654,(R (R Z5637 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1470 u30 30),(R Z7366 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2446,Z3778⟩,⟨⟨(R u65 Z849 65),(R (R Z5866 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z7634,Z1765,Z1765⟩,Z2719,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4951,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,(R (R Z6525 u52 52) u116 116),Z903,Z903⟩,⟨(R u36 Z1836 36),Z7707,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2832⟩,⟨⟨(R u71 Z363 71),(R (R Z5283 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u69 69),Z6869,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2070,(R u57 Z3034 57)⟩,⟨⟨(R Z541 u67 67),(R (R Z5506 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1268 121),(R Z7148 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u36 Z2251 36),Z3570⟩,⟨⟨(R u7 Z719 7),(R (R Z5750 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R (R Z7472 u52 52) u116 116),Z1566,Z1566⟩,Z2507,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5027 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u3 3),Z6719,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1919 u69 69),Z7775,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2865⟩,⟨⟨(R u65 Z424 65),(R (R Z5338 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1108,Z6923,Z1108,Z1108⟩,(R u121 Z2112 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z574,Z5565,Z574,Z574⟩,⟨Z1322,(R (R Z7213 u52 52) u116 116),Z1322,Z1322⟩,(R (R Z2345 u110 110) u125 125),Z3675⟩,⟨⟨Z771,(R (R Z5805 u60 60) u124 124),Z771,Z771⟩,⟨(R u65 Z1689 65),(R (R Z7520 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2551 121),Z3882⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5113 u60 60) u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u28 Z972 28),Z6793,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R (R Z7810 u52 52) u116 116),Z1957,Z1957⟩,Z2914⟩,⟨⟨Z470,(R (R Z5388 u60 60) u124 124),Z470,Z470⟩,⟨(R u71 Z1158 71),(R (R Z6990 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2161 u46 46),Z3386⟩,⟨⟨Z635,(R (R Z5612 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1393 u123 123),(R (R (R Z7288 u52 52) u108 108) u116 116),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2431,Z3738⟩,⟨⟨(R Z807 u96 96),(R (R Z5845 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1744,Z7598,Z1744,Z1744⟩,(R Z2635 u52 52),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5206 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z6835 u108 108),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R (R Z7848 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z492,(R (R Z5429 u60 60) u124 124),Z492,Z492⟩,⟨Z1212,(R (R Z7036 u52 52) u116 116),Z1212,Z1212⟩,Z2214,Z3491⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5645 u32 32) u60 60) u96 96) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1478 94),(R Z7379 u108 108),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2451,Z3784⟩,⟨⟨(R u65 Z856 65),(R (R Z5872 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z7652,Z1805,Z1805⟩,(R Z2741 u54 54),(R (R Z4881 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4978,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z6589,Z908,Z908⟩,⟨Z1874,(R (R Z7716 u52 52) u116 116),Z1874,Z1874⟩,Z2852⟩,⟨⟨(R u71 Z367 71),Z5294,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R (R (R Z6879 u52 52) u108 108) u116 116),Z1076,Z1076⟩,(R Z2077 u100 100),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z546,(R (R Z5516 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 Z1276 121),(R Z7163 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u36 Z2260 36),Z3589⟩,⟨⟨(R u71 Z739 71),(R (R Z5772 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R (R (R Z7484 u52 52) u108 108) u116 116),Z1591,Z1591⟩,(R u57 Z2516 57),Z3861⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5040 u60 60) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z950,Z6725,Z950,Z950⟩,⟨(R Z1923 u69 69),(R (R Z7780 u52 52) u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2872⟩,⟨⟨(R u65 Z431 65),(R (R Z5346 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1116 94),Z6937,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u121 Z2121 121),Z3335⟩,⟨⟨(R Z594 u108 108),(R (R Z5575 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1346 28),Z7227,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2402,Z3710⟩,⟨⟨Z780,(R (R Z5816 u60 60) u124 124),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z7548 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5155 u60 60) u124 124),Z289,Z289⟩,⟨(R u28 Z978 28),(R Z6802 u108 108),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7821 u52 52) u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z479,Z5397,Z479,Z479⟩,⟨(R u71 Z1167 71),(R (R Z7007 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3425⟩,⟨⟨Z644,(R (R Z5617 u32 32) u96 96),Z644,Z644⟩,⟨(R u28 Z1408 28),Z7317,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2435,Z3756⟩,⟨⟨Z811,(R (R Z5855 u60 60) u124 124),Z811,Z811⟩,⟨Z1757,Z7605,Z1757,Z1757⟩,Z2652,(R (R (R (R Z4836 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5231,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z6851,Z1032,Z1032⟩,(R u71 Z2023 71),(R u121 Z2961 121)⟩,⟨⟨(R Z518 u3 3),(R (R (R (R Z5441 u32 32) u60 60) u96 96) u124 124),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1224,Z7059,Z1224,Z1224⟩,Z2230,Z3501⟩,⟨⟨(R u94 Z681 94),(R (R (R (R Z5652 u32 32) u60 60) u96 96) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1485,(R (R Z7409 u52 52) u116 116),Z1485,Z1485⟩,Z2461,Z3801⟩,⟨⟨Z875,Z6067,Z875,Z875⟩,⟨(R (R Z1815 u67 67) u100 100),Z7659,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2758,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4984 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z912,Z6649,Z912,Z912⟩,⟨Z1900,(R (R (R Z7728 u52 52) u108 108) u116 116),Z1900,Z1900⟩,Z2856⟩,⟨⟨Z386,Z5304,Z386,Z386⟩,⟨Z1088,(R Z6897 u108 108),Z1088,Z1088⟩,(R Z2082 u100 100),(R Z3232 u64 64)⟩,⟨⟨(R u28 Z556 28),Z5538,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1282,(R (R Z7170 u52 52) u116 116),Z1282,Z1282⟩,(R Z2319 u46 46),Z3596⟩,⟨⟨(R u71 Z746 71),Z5778,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,(R (R Z7499 u52 52) u116 116),Z1597,Z1597⟩,(R u121 Z2535 121),Z3874⟩⟩,⟨⟨⟨Z184,(R (R Z5052 u60 60) u124 124),Z184,Z184⟩,⟨Z961,Z6739,Z961,Z961⟩,⟨Z1931,(R Z7791 u108 108),Z1931,Z1931⟩,Z2876⟩,⟨⟨Z452,Z5363,Z452,Z452⟩,⟨(R u7 Z1135 7),(R Z6955 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2128 121),Z3355⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z5584 u60 60) u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1378,Z7260,Z1378,Z1378⟩,Z2408,Z3716⟩,⟨⟨Z785,(R (R Z5833 u60 60) u124 124),Z785,Z785⟩,⟨(R u65 Z1704 65),(R Z7561 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2596,(R (R Z4749 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5181 u60 60) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z987 28),Z6813,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z7828 u52 52) u108 108) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z484,(R (R Z5406 u60 60) u124 124),Z484,Z484⟩,⟨(R u71 Z1174 71),Z7017,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2189,Z3451⟩,⟨⟨(R Z650 u69 69),(R (R (R (R Z5630 u32 32) u60 60) u96 96) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),(R Z7349 u108 108),(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,Z2440,Z3762⟩,⟨⟨(R u65 Z840 65),(R (R Z5860 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),(R (R Z7616 u52 52) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2661 u116 116) u123 123),Z4856⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5241 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1053,Z6857,Z1053,Z1053⟩,(R u36 Z2042 36),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z525,(R (R Z5471 u60 60) u124 124),Z525,Z525⟩,⟨Z1231,(R Z7078 u108 108),Z1231,Z1231⟩,(R (R Z2239 u108 108) u123 123),Z3527⟩,⟨⟨(R u94 Z692 94),(R (R Z5730 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7453,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2478 u46 46) u64 64),Z3809⟩,⟨⟨Z887,Z6265,Z887,Z887⟩,⟨(R u36 Z1820 36),(R (R Z7671 u52 52) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4901 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4935 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z6457,Z897,Z897⟩,⟨(R u36 Z1829 36),Z7702,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2827⟩,⟨⟨(R u7 Z344 7),(R (R Z5266 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1064,(R Z6865 u108 108),Z1064,Z1064⟩,Z2058,(R u57 Z3031 57)⟩,⟨⟨Z535,(R (R Z5497 u60 60) u124 124),Z535,Z535⟩,⟨(R u57 Z1242 57),(R Z7141 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2246,Z3566⟩,⟨⟨(R u7 Z713 7),Z5743,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7464 u108 108),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R Z2504 u110 110) u128 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4990 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R (R Z6695 u52 52) u108 108) u116 116),Z917,Z917⟩,⟨Z1909,Z7771,Z1909,Z1909⟩,Z2862⟩,⟨⟨(R u65 Z418 65),(R (R Z5312 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1104 94),Z6909,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u57 Z2093 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u28 Z565 28),(R (R Z5557 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1313 u30 30),Z7203,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2339,Z3656⟩,⟨⟨Z758,(R (R Z5788 u60 60) u124 124),Z758,Z758⟩,⟨(R Z1603 u96 96),Z7513,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2547 121),Z3879⟩⟩,⟨⟨⟨Z247,(R (R Z5071 u60 60) u124 124),Z247,Z247⟩,⟨(R Z969 u67 67),(R Z6760 u108 108),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7799 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z461,Z5372,Z461,Z461⟩,⟨(R u7 Z1146 7),Z6983,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2157 u46 46),Z3382⟩,⟨⟨Z626,(R (R Z5608 u32 32) u96 96),Z626,Z626⟩,⟨(R (R Z1390 u92 92) u123 123),Z7267,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2428,Z3733⟩,⟨⟨Z799,(R (R Z5841 u60 60) u124 124),Z799,Z799⟩,⟨(R u36 Z1726 36),(R Z7584 u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2613,(R (R Z4797 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5198,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z6831,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2012 71),(R Z7843 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2942 57)⟩,⟨⟨Z489,Z5414,Z489,Z489⟩,⟨Z1198,(R (R (R Z7032 u52 52) u108 108) u116 116),Z1198,Z1198⟩,Z2210,Z3469⟩,⟨⟨Z657,(R (R Z5639 u32 32) u96 96),Z657,Z657⟩,⟨(R Z1472 u30 30),Z7367,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2448,Z3780⟩,⟨⟨(R u65 Z851 65),(R (R Z5868 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1773 36),(R Z7639 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2731,(R (R Z4874 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4964 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,(R (R Z6527 u52 52) u116 116),Z904,Z904⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z7710 u52 52) u116 116),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,Z2836⟩,⟨⟨(R u71 Z364 71),Z5288,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1073 u69 69),(R Z6874 u108 108),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2071,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z543 u67 67),(R (R Z5508 u60 60) u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1270 121),(R (R Z7150 u52 52) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u36 Z2253 36),Z3583⟩,⟨⟨(R u7 Z725 7),(R (R Z5752 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1568,Z7473,Z1568,Z1568⟩,(R u57 Z2509 57),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5032,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z6720,Z945,Z945⟩,⟨(R Z1920 u69 69),Z7777,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2866⟩,⟨⟨(R u65 Z427 65),(R (R Z5341 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1110 94),Z6925,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u121 Z2115 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z577,Z5566,Z577,Z577⟩,⟨(R u94 Z1331 94),Z7221,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R Z2346 u110 110) u125 125),Z3677⟩,⟨⟨Z773,(R (R Z5809 u60 60) u124 124),Z773,Z773⟩,⟨(R u65 Z1692 65),Z7531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2556,Z3883⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5120 u32 32) u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z973,Z6794,Z973,Z973⟩,⟨Z1963,(R (R (R Z7813 u52 52) u108 108) u116 116),Z1963,Z1963⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z473,Z5391,Z473,Z473⟩,⟨(R u71 Z1161 71),Z7001,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2162 u46 46),Z3415⟩,⟨⟨Z637,(R (R Z5613 u32 32) u96 96),Z637,Z637⟩,⟨(R u28 Z1396 28),(R Z7289 u108 108),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2432,Z3739⟩,⟨⟨(R Z808 u96 96),(R (R Z5848 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1746,Z7599,Z1746,Z1746⟩,(R Z2637 u52 52),(R (R Z4824 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5209 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z6837 u52 52) u116 116),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R (R (R Z7849 u52 52) u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z493,(R (R Z5433 u32 32) u96 96),Z493,Z493⟩,⟨Z1215,Z7038,Z1215,Z1215⟩,Z2215,Z3495⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5646 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1479 94),(R (R Z7381 u52 52) u116 116),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2452,Z3786⟩,⟨⟨Z859,Z6041,Z859,Z859⟩,⟨Z1808,Z7655,Z1808,Z1808⟩,(R Z2743 u54 54),Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4980 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z6597,Z909,Z909⟩,⟨Z1879,Z7720,Z1879,Z1879⟩,Z2853⟩,⟨⟨(R u71 Z368 71),(R (R Z5296 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,(R Z6880 u108 108),Z1077,Z1077⟩,(R Z2078 u100 100),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u28 Z549 28),(R (R Z5517 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1277 121),(R Z7167 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3591⟩,⟨⟨(R u71 Z740 71),Z5775,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1592,(R Z7485 u108 108),Z1592,Z1592⟩,(R u57 Z2518 57),Z3866⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z5045 u60 60) u124 124),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z952,Z6726,Z952,Z952⟩,⟨Z1924,(R Z7787 u108 108),Z1924,Z1924⟩,Z2873⟩,⟨⟨Z436,(R (R Z5347 u32 32) u96 96),Z436,Z436⟩,⟨(R u94 Z1119 94),Z6939,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u121 Z2123 121),Z3341⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5579 u60 60) u124 124),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1347 28),(R (R Z7246 u52 52) u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2404,Z3712⟩,⟨⟨(R Z781 u32 32),(R (R Z5821 u60 60) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1700 65),Z7552,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2582 u52 52) u54 54),Z4741⟩⟩,⟨⟨⟨Z291,(R (R Z5163 u60 60) u124 124),Z291,Z291⟩,⟨(R u28 Z981 28),(R (R Z6804 u52 52) u116 116),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7823 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z480,Z5399,Z480,Z480⟩,⟨(R u71 Z1169 71),Z7010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2186 u108 108) u122 122),Z3427⟩,⟨⟨(R Z646 u69 69),(R (R (R (R Z5623 u32 32) u60 60) u96 96) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z7318 u52 52) u116 116),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2437,Z3758⟩,⟨⟨(R u1 Z814 1),Z5857,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z7607,Z1758,Z1758⟩,Z2655,(R (R Z4837 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5233 u60 60) u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1046 u5 5),(R Z6852 u108 108),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2030,(R u121 Z2962 121)⟩,⟨⟨Z520,Z5458,Z520,Z520⟩,⟨Z1227,(R Z7064 u108 108),Z1227,Z1227⟩,Z2233,Z3503⟩,⟨⟨(R u94 Z684 94),Z5713,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1487,(R Z7430 u108 108),Z1487,Z1487⟩,Z2463,Z3803⟩,⟨⟨Z877,Z6083,Z877,Z877⟩,⟨(R (R Z1816 u67 67) u100 100),Z7660,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2761,(R (R Z4892 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4985 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z913,Z6669,Z913,Z913⟩,⟨Z1902,(R (R Z7730 u52 52) u116 116),Z1902,Z1902⟩,Z2857⟩,⟨⟨(R u1 Z389 1),(R (R Z5305 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6899 u52 52) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2083,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z558 28),(R (R Z5540 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,(R (R Z7172 u52 52) u116 116),Z1288,Z1288⟩,(R Z2320 u46 46),Z3610⟩,⟨⟨(R u71 Z748 71),Z5779,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z7503,Z1598,Z1598⟩,(R u121 Z2538 121),Z3875⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5053,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z964 u67 67),(R Z6744 u108 108),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1937,(R (R (R Z7792 u52 52) u108 108) u116 116),Z1937,Z1937⟩,Z2877⟩,⟨⟨Z453,Z5367,Z453,Z453⟩,⟨(R u7 Z1137 7),(R (R Z6957 u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2131,Z3357⟩,⟨⟨Z599,(R (R Z5586 u60 60) u124 124),Z599,Z599⟩,⟨Z1379,(R Z7261 u108 108),Z1379,Z1379⟩,Z2413,Z3718⟩,⟨⟨Z788,Z5834,Z788,Z788⟩,⟨Z1706,(R (R (R Z7562 u52 52) u108 108) u116 116),Z1706,Z1706⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4750⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5185 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,(R Z6814 u108 108),Z997,Z997⟩,⟨(R u7 Z1996 7),(R Z7829 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z485,Z5407,Z485,Z485⟩,⟨(R u71 Z1175 71),(R Z7018 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2194,Z3454⟩,⟨⟨(R Z651 u69 69),(R (R Z5631 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1447,Z7350,Z1447,Z1447⟩,Z2441,Z3763⟩,⟨⟨(R u65 Z843 65),Z5861,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),(R (R Z7621 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2663 u116 116) u123 123),(R (R Z4857 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5243 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,Z6858,Z1054,Z1054⟩,Z2044,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z526,(R (R Z5479 u60 60) u124 124),Z526,Z526⟩,⟨(R Z1232 u96 96),Z7087,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2240 u108 108) u123 123),Z3531⟩,⟨⟨(R Z700 u110 110),(R (R Z5736 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7454,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨Z888,(R Z6333 u108 108),Z888,Z888⟩,⟨(R u36 Z1822 36),(R (R (R Z7683 u52 52) u108 108) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4903 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4939 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z6489,Z899,Z899⟩,⟨(R u36 Z1831 36),(R (R Z7703 u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2830⟩,⟨⟨(R u71 Z361 71),Z5271,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,Z6866,Z1067,Z1067⟩,Z2059,(R u57 Z3032 57)⟩,⟨⟨Z538,(R (R Z5501 u60 60) u124 124),Z538,Z538⟩,⟨(R u57 Z1248 57),Z7142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u36 Z2247 36),Z3568⟩,⟨⟨(R u7 Z714 7),(R (R Z5745 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z7466 u52 52) u116 116),Z1553,Z1553⟩,(R (R Z2505 u108 108) u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5010 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z6697 u108 108),Z926,Z926⟩,⟨Z1911,(R Z7772 u108 108),Z1911,Z1911⟩,Z2863⟩,⟨⟨(R u65 Z421 65),(R (R Z5314 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1105,Z6911,Z1105,Z1105⟩,(R u57 Z2095 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u28 Z566 28),Z5562,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u94 Z1319 94),Z7204,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R Z2342 u110 110) u125 125),Z3658⟩,⟨⟨Z762,(R (R Z5794 u60 60) u124 124),Z762,Z762⟩,⟨(R Z1604 u96 96),Z7514,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u121 Z2548 121),Z3880⟩⟩,⟨⟨⟨Z267,(R (R Z5086 u60 60) u124 124),Z267,Z267⟩,⟨Z970,Z6784,Z970,Z970⟩,⟨Z1951,(R (R Z7801 u52 52) u116 116),Z1951,Z1951⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z467,Z5376,Z467,Z467⟩,⟨(R u7 Z1148 7),Z6987,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2159 u46 46),Z3384⟩,⟨⟨Z629,(R (R Z5610 u32 32) u96 96),Z629,Z629⟩,⟨(R (R Z1391 u92 92) u123 123),Z7278,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2429,Z3735⟩,⟨⟨Z802,Z5842,Z802,Z802⟩,⟨Z1729,(R (R Z7586 u52 52) u116 116),Z1729,Z1729⟩,Z2632,(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5202,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6832,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2013 71),(R (R (R Z7844 u52 52) u108 108) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2943 57)⟩,⟨⟨Z490,(R (R Z5415 u60 60) u124 124),Z490,Z490⟩,⟨(R Z1203 u32 32),(R Z7033 u108 108),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2212,Z3470⟩,⟨⟨Z663,(R (R (R (R Z5641 u32 32) u60 60) u96 96) u124 124),Z663,Z663⟩,⟨(R u94 Z1475 94),(R Z7373 u108 108),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2449,Z3782⟩,⟨⟨(R u65 Z853 65),(R (R Z5869 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,Z7640,Z1802,Z1802⟩,Z2735,Z4875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4975,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z905,(R Z6585 u108 108),Z905,Z905⟩,⟨(R (R u36 Z1844 36) u52 52),Z7713,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2842⟩,⟨⟨(R u71 Z365 71),(R (R Z5290 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),(R (R Z6876 u52 52) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2072,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z544 u67 67),(R (R Z5511 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1271 121),(R Z7154 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2255,Z3585⟩,⟨⟨(R u71 Z733 71),(R (R Z5759 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u32 32),(R Z7479 u108 108),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u57 Z2512 57),Z3840⟩⟩,⟨⟨⟨Z87,(R (R Z5034 u60 60) u124 124),Z87,Z87⟩,⟨Z947,Z6723,Z947,Z947⟩,⟨(R Z1921 u69 69),(R Z7778 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2868⟩,⟨⟨(R u65 Z428 65),(R (R Z5343 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1113 94),(R Z6928 u108 108),(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R u121 Z2117 121),Z3319⟩,⟨⟨Z583,(R (R Z5570 u60 60) u124 124),Z583,Z583⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7223 u108 108),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z2347 u125 125),Z3707⟩,⟨⟨Z776,(R (R Z5812 u60 60) u124 124),Z776,Z776⟩,⟨(R u65 Z1694 65),(R (R Z7537 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,Z3884⟩⟩,⟨⟨⟨Z286,(R (R (R (R Z5125 u32 32) u60 60) u96 96) u124 124),Z286,Z286⟩,⟨(R u28 Z975 28),Z6795,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7815 u52 52) u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z476,Z5393,Z476,Z476⟩,⟨(R u71 Z1163 71),(R Z7005 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2171,Z3422⟩,⟨⟨Z638,(R (R (R (R Z5615 u32 32) u60 60) u96 96) u124 124),Z638,Z638⟩,⟨(R u28 Z1397 28),Z7298,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2433,Z3752⟩,⟨⟨(R Z809 u96 96),(R (R Z5850 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1755,(R Z7601 u108 108),Z1755,Z1755⟩,Z2639,(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5220 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6848,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z503,(R (R Z5437 u32 32) u96 96),Z503,Z503⟩,⟨Z1220,Z7044,Z1220,Z1220⟩,Z2226,Z3498⟩,⟨⟨Z679,(R (R (R (R Z5648 u32 32) u60 60) u96 96) u124 124),Z679,Z679⟩,⟨(R u94 Z1481 94),(R Z7392 u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2453,Z3787⟩,⟨⟨Z864,Z6043,Z864,Z864⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z7656 u108 108),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R Z2744 u54 54),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4981 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R (R Z6623 u52 52) u116 116),Z910,Z910⟩,⟨Z1898,(R Z7723 u108 108),Z1898,Z1898⟩,Z2854⟩,⟨⟨(R u71 Z369 71),Z5300,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,(R (R Z6883 u52 52) u116 116),Z1079,Z1079⟩,(R Z2079 u100 100),Z3211⟩,⟨⟨(R u28 Z552 28),(R (R (R (R Z5519 u32 32) u60 60) u96 96) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1279 121),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2316 u46 46),Z3594⟩,⟨⟨(R u71 Z742 71),Z5776,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,(R Z7497 u108 108),Z1594,Z1594⟩,(R u57 Z2521 57),Z3868⟩⟩,⟨⟨⟨Z179,Z5047,Z179,Z179⟩,⟨Z954,(R Z6727 u108 108),Z954,Z954⟩,⟨Z1925,(R (R Z7789 u52 52) u116 116),Z1925,Z1925⟩,Z2874⟩,⟨⟨Z440,(R (R Z5348 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1125 u118 118),(R Z6942 u108 108),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u121 Z2125 121),Z3351⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z5582 u60 60) u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1349 28),Z7258,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2406,Z3713⟩,⟨⟨(R Z783 u32 32),(R (R Z5826 u60 60) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1701 65),(R Z7557 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2585 u54 54),Z4742⟩⟩,⟨⟨⟨Z292,(R (R Z5170 u60 60) u124 124),Z292,Z292⟩,⟨Z982,Z6810,Z982,Z982⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7825 u52 52) u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2933 57)⟩,⟨⟨Z481,(R (R Z5401 u60 60) u124 124),Z481,Z481⟩,⟨(R u71 Z1171 71),(R Z7012 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2187 u110 110) u122 122),Z3428⟩,⟨⟨(R Z647 u69 69),(R (R Z5624 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),Z7332,(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,Z2438,Z3759⟩,⟨⟨(R u1 Z817 1),(R (R Z5858 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),Z7613,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2658,Z4849⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5234,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u5 5),(R (R Z6854 u52 52) u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u36 Z2036 36),(R u121 Z2963 121)⟩,⟨⟨Z522,Z5464,Z522,Z522⟩,⟨(R Z1229 u96 96),(R (R Z7066 u52 52) u116 116),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2236 u108 108) u123 123),Z3519⟩,⟨⟨(R u94 Z686 94),(R (R Z5715 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1499 u125 125),(R Z7440 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨Z879,(R (R Z6095 u52 52) u116 116),Z879,Z879⟩,⟨(R Z1817 u67 67),(R Z7663 u108 108),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4896 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4986 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z914,(R Z6675 u108 108),Z914,Z914⟩,⟨Z1903,(R (R Z7732 u52 52) u116 116),Z1903,Z1903⟩,Z2858⟩,⟨⟨(R u1 Z392 1),(R (R Z5308 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6903,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2086 57),(R Z3234 u64 64)⟩,⟨⟨(R u28 Z560 28),Z5541,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1290 28),Z7176,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2332,Z3620⟩,⟨⟨(R u71 Z749 71),(R (R Z5781 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u96 96),Z7504,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2541 121),Z3876⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5054 u60 60) u124 124),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z966 u67 67),(R (R Z6746 u52 52) u116 116),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7793 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2878⟩,⟨⟨Z456,Z5368,Z456,Z456⟩,⟨(R u7 Z1139 7),Z6975,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2136,Z3372⟩,⟨⟨Z609,(R (R Z5602 u32 32) u96 96),Z609,Z609⟩,⟨Z1381,Z7262,Z1381,Z1381⟩,Z2414,Z3719⟩,⟨⟨Z791,(R (R Z5835 u60 60) u124 124),Z791,Z791⟩,⟨Z1712,(R Z7563 u108 108),Z1712,Z1712⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5188 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,(R (R Z6816 u52 52) u116 116),Z999,Z999⟩,⟨(R u7 Z1997 7),(R (R Z7832 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z486,Z5408,Z486,Z486⟩,⟨Z1182,(R (R Z7020 u52 52) u116 116),Z1182,Z1182⟩,Z2196,Z3455⟩,⟨⟨Z652,(R (R Z5632 u32 32) u96 96),Z652,Z652⟩,⟨Z1461,(R (R Z7351 u52 52) u116 116),Z1461,Z1461⟩,Z2443,Z3775⟩,⟨⟨(R u65 Z845 65),(R (R Z5862 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R (R Z7625 u52 52) u116 116),Z1763,Z1763⟩,(R (R Z2664 u116 116) u123 123),(R (R Z4866 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R (R Z5245 u32 32) u60 60) u96 96) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z6859 u108 108),Z1056,Z1056⟩,(R u36 Z2047 36),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z529,Z5488,Z529,Z529⟩,⟨(R Z1234 u96 96),Z7088,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2241 u123 123),Z3534⟩,⟨⟨Z705,Z5739,Z705,Z705⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7456,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2489,Z3826⟩,⟨⟨Z891,(R (R Z6341 u52 52) u116 116),Z891,Z891⟩,⟨(R u36 Z1823 36),(R Z7684 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2771 u125 125),(R (R Z4908 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35097 ok35097)
