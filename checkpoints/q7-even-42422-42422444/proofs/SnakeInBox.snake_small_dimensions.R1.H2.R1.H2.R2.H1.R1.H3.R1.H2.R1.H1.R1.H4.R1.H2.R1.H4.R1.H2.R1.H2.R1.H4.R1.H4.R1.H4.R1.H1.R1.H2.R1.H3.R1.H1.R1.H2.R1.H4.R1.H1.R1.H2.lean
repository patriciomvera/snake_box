import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s43605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391773) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 7822230220953321111580) (lf 55528357404707) (lf 55528357404707)) (node (lf 13758931077) (lf 8633995063081749282874) (lf 13758931077) (lf 13758931077)) (node (lf 125909316706469) (lf 1103512765085892696) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 3260747) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9150638988642703196188) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 139653278580836) (lf 1695947) (lf 1695947)) (node (lf 8855504637150434525356) (lf 8191246158425383026700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182836931262867980292) (lf 3506553) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 92484965266054652776169490) (lf 8486322028001467220020) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232775720983) (lf 9372026969911710318676) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 8781505959779352690736) (lf 679987) (lf 679987))) (node (node (lf 88521223397517) (lf 14227767307) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 7822257256844736544822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 8255242248) (lf 6241755165) (lf 6241755165)) (lf 1941693))) (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 9371765730346996776988) (lf 15369281669) (lf 15369281669)) (node (lf 13893165251) (lf 9150593969139103825978) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526599) (lf 104460584468488) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3424599) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 8633895976193365557292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974477) (lf 9150539935839179931724) (lf 1974477) (lf 1974477)) (node (lf 110621361574202983892762670) (lf 747680008495218710) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283269) (lf 3539327) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995749) (lf 123157382692916) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 9150666042126304673878) (lf 135804653068439) (lf 135804653068439)) (lf 958549)) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 8412634131997808754742) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967038159) (lf 76974069186572) (lf 14967038159) (lf 14967038159)) (lf 1153061708850118878))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 8265060165114212745244) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094792527882) (lf 123158993305676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642341) (lf 7453151215494289850380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 3408231) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8265060173910305767468) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8634112166567665778764) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 8781415875692177211418) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805764245) (lf 1035922479140667399) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 9372063005305799114848) (lf 14564384981) (lf 14564384981)) (lf 7986667575)) (node (node (lf 14966579351) (lf 1080981567373705302) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8855401025763917086774) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1103478676735262756) (lf 123710025179297) (lf 123710025179297)) (lf 3260675))) (node (node (node (lf 1188959098322862084) (lf 3277119) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 8634040082585348653084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249052438445024641036) (lf 125358687682646) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 129207851638955) (lf 8781370831999322030092) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 8855446078252865290324) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 972867686445547556) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102814874558611) (lf 1116991672695062580) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115755) (lf 8486529193584326639668) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 9372063010803357253738) (lf 16711950553) (lf 16711950553)) (lf 1153058410315284696)) (node (node (lf 1335331) (lf 1117021358502264843) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 8855491097756464660534) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 1103500669115629636) (lf 15772475619) (lf 15772475619)) (lf 3244303)))) (node (node (node (node (lf 286727) (lf 3522845) (lf 286727) (lf 286727)) (node (lf 10773348923200854310916) (lf 9150395794262824747036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 666609712007053320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 3440973) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 139653412798566) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 972854492306014220) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8634085150467459645526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 8781560010671462629438) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186381) (lf 15033171979) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418639) (lf 1103472078054785036) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544902529118))) (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 9371783744745506291740) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 9150611983537613340730) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 999917870841004040) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 9371783753541599313964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174915729) (lf 9150548943038434689100) (lf 16174915729) (lf 16174915729)) (node (lf 132507192090799) (lf 891795196571336726) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777031044682629126) (lf 10469212171) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098981675319574692) (lf 131953475846196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076770979996205891734) (lf 8855464099248444571744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007253)) (node (node (lf 6375596059) (lf 1026932871938015243) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 9371864823832450269238) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587295) (lf 1103490770289606676) (lf 17114587295) (lf 17114587295)) (lf 1148553160883421374))) (node (node (node (lf 11074183301) (lf 3178809) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8855355975473992138780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 131955086458956) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 3309929) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 9150503889449974857772) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 9150639015030982262860) (lf 1761491) (lf 1761491)) (node (lf 9372026984762365821102) (lf 8191264180520473935898) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10738647188) (lf 1144008871808172039) (lf 10738647188) (lf 10738647188)) (node (lf 135802505322647) (lf 8855392017465150701620) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 9150639028225121796196) (lf 15101272279) (lf 15101272279)) (lf 16712130743)) (node (node (lf 53328528793629) (lf 1026943867054456843) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 1103478677137915946) (lf 15101272225) (lf 15101272225)) (lf 3482023))) (node (node (node (lf 145136608681990) (lf 3178821) (lf 145136608681990) (lf 145136608681990)) (node (lf 102815948431523) (lf 8486511165991677591580) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 136353804124246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1062978719843958954) (lf 7010510422517748121612) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 9150620983040286703660) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726246480931749908) (lf 8634103163766457532500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974965) (lf 8191327237512327004198) (lf 974965) (lf 974965))) (node (node (lf 12550660251) (lf 12214919222) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957909018) (lf 9371972909123995729972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966939803) (lf 16442679400) (lf 14966939803) (lf 14966939803)) (lf 140754200461528)) (node (node (lf 3422904355) (lf 6715389547731715719196) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565911115702338) (lf 9372062982216054931510) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772442787) (lf 1103512763743715396) (lf 15772442787) (lf 15772442787)) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 7527091322972686172188) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 8855392020763685584954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 855766396733407240) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401540) (lf 3375445) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351106279510409228) (lf 8633886968994110799916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 136355548954736) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 8781505944386189901844) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147990677) (lf 3506557) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 8855464093750886432854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 972885278631592004) (lf 2023603) (lf 2023603))) (node (node (lf 720662262378037388) (lf 15435874311) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 1103478675124649996) (lf 15101321423) (lf 15101321423)) (lf 141304358953199))) (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 123155772080156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 9371981919621785370682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846502) (lf 5903624713299868942348) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 16175079569) (lf 8855446073854818779212) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735759) (lf 7453205266386399789082) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642899) (lf 1026906483658555403) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675319459988) (lf 8265060178308352278580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348821) (lf 8855473106447699329120) (lf 53332287348821) (lf 53332287348821)) (lf 8121147495)) (node (node (lf 10805829787) (lf 963886877550231636) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 8486457137089800208438) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1103500666028621846) (lf 1843297) (lf 1843297)) (lf 17249018097))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 11812520100) (lf 8412670146501176623132) (lf 11812520100) (lf 11812520100)) (node (lf 15772278987) (lf 123159530176596) (lf 15772278987) (lf 15772278987)) (node (lf 13355992207350703931434) (lf 6125012663782550487052) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1187981) (lf 3457387) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 8486457131592242069548) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 8412679184486756958292) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 7010528447911373914144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14496825494) (lf 954862086109429812) (lf 14496825494) (lf 14496825494)) (node (lf 1107989974220161174) (lf 8634040095779488186420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 9372063007504822370404) (lf 15101272277) (lf 15101272277)) (lf 16577781975)) (node (node (lf 10805829789) (lf 1080987063388209163) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 8634103147273783115830) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1103500667773452336) (lf 6913040483) (lf 6913040483)) (lf 3227913))) (node (node (node (lf 614411) (lf 3211591) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 8486529180390187106332) (lf 129204361715875) (lf 129204361715875)) (node (lf 1062962225558880396) (lf 128657893703776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 7453250294686092181516) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 3473779) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 8634112170965712289876) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 1035927978913873974) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 9371981916323250487348) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899822746) (lf 134701985955848) (lf 14899822746) (lf 14899822746)) (lf 1007709)) (node (node (lf 15235063971) (lf 7895981168451274506268) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 123157785346106) (lf 13758931139) (lf 13758931139)) (node (lf 57731139264549) (lf 134703462809670) (lf 57731139264549) (lf 57731139264549)) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8412535038512355262492) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 9150548933142830039098) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 765702099425329160) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 3490133) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174932173) (lf 8412670172889455689804) (lf 16174932173) (lf 16174932173)) (node (lf 69826438324303) (lf 6493974572352735019030) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295670933) (lf 3408255) (lf 14295670933) (lf 14295670933)) (node (lf 3557187621) (lf 9371783757939645825076) (lf 3557187621) (lf 3557187621)) (node (lf 122609976631495) (lf 9150621006130030886998) (lf 122609976631495) (lf 122609976631495)) (node (lf 1108019663920054450) (lf 8781650087062056714310) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 846764701413179532) (lf 15704342539) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216705583) (lf 139650191573046) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862871) (lf 1103500665357533196) (lf 140202833862871) (lf 140202833862871)) (lf 140204310388959))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 131951865233436) (lf 12282290339) (lf 12282290339)) (node (lf 1777861) (lf 9150666026733141884986) (lf 1777861) (lf 1777861)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 131952938975276) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 8634103159368411021388) (lf 5704933443) (lf 5704933443)) (node (lf 131407411994799) (lf 7305676349792728727578) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 100615985488019) (lf 1116978478555529244) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309015) (lf 8855355988668131672116) (lf 4228309015) (lf 4228309015)) (node (lf 1549291054346977364) (lf 9150639026026098540640) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 8523800663)) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196232862) (lf 9371900852629469298742) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944728738600517664) (lf 134700510019610) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162371))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 131955623329876) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900137643) (lf 7453178237092054122508) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1204243) (lf 3260783) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8634040091381441675308) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 9150548947436481200212) (lf 46734814781461) (lf 46734814781461)) (node (lf 202317723664432) (lf 7969759141945038684196) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 10404224882845061103626) (lf 1053941277911760948) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120623157) (lf 8486511179185817124916) (lf 8120623157) (lf 8120623157)) (node (lf 1777877) (lf 9372026979807314968678) (lf 1777877) (lf 1777877)) (lf 2039929)) (node (node (lf 15100813469) (lf 1080990363466727526) (lf 15100813469) (lf 15100813469)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 134702925938750) (lf 15504023779) (lf 15504023779)) (lf 3178765))) (node (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981860438178) (lf 9371972895929856196636) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 126459138850916) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 8191147079233580695564) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 7822239241346715402292) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 8855491114249139077204) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 8191210146121038413866) (lf 1007699) (lf 1007699))) (node (node (lf 10478164982626875818004) (lf 1053944574500093963) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844221098) (lf 9150666023434607001652) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321741) (lf 134704670638088) (lf 6510321741) (lf 6510321741)) (lf 2105581)) (node (node (lf 12013887651) (lf 9371720694350722990108) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 131953878499386) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219359170596) (lf 134703731245130) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 8264952078723155656732) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369674949) (lf 9150503897146556252218) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820260036) (lf 134705073422430) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 3342667) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 9371999917527620468764) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 128658296356966) (lf 1695943) (lf 1695943)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 3187075) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 8633895980591412068404) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 9372062998708729348180) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 8781532989073698357310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638235) (lf 14362402902) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 8633913996089433210934) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 134706147213320) (lf 1826911) (lf 1826911)) (lf 140753864851644))) (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 102265050841116) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036163) (lf 9371954898024021098554) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 1071961172301299720) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3490135) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 9150404810258172526636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679505) (lf 9371900864724097204300) (lf 1679505) (lf 1679505)) (node (lf 132507192090855) (lf 7305766419586253045782) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230220957683957892) (lf 774704900767711243) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958517)) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 8486421108292781178934) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587351) (lf 1103473178103300116) (lf 17114587351) (lf 17114587351)) (lf 1153061708850118846))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 8412634117704157593628) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893214411) (lf 125358016593996) (lf 13893214411) (lf 13893214411)) (node (lf 1621361843598311524) (lf 7969660049559096819724) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8412634126500250615852) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 8855473095452583051340) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 7305766421785276301338) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14563860629) (lf 1053936877918584843) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 8412670159695316156468) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 8634112179761805312100) (lf 136903762043093) (lf 136903762043093)) (lf 17114800375)) (node (node (lf 14966841503) (lf 1080981565829988363) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 9150548930943806783542) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 1103490771497566246) (lf 17248821471) (lf 17248821471)) (lf 3293443))) (node (node (node (lf 1188959098322862084) (lf 3309887) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218878664867) (lf 8855401011470265925660) (lf 96218878664867) (lf 96218878664867)) (node (lf 1495245658989821964) (lf 126458199326806) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 1071986469458690250) (lf 6272631652368769122316) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422740499) (lf 3408241) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 8634103141776224976940) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 9150593983432754987092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 855775195645329446) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537361555) (lf 1144013270459334708) (lf 10537361555) (lf 10537361555)) (node (lf 34638576115739) (lf 8634103146174271488052) (lf 34638576115739) (lf 34638576115739)) (node (lf 2040025) (lf 9372063014101892137072) (lf 2040025) (lf 2040025)) (lf 140754200477940)) (node (node (lf 2617548835) (lf 1144042956669141003) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 9150639002936354357302) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1103503967650562116) (lf 15504007363) (lf 15504007363)) (lf 3260687)))) (node (node (node (node (lf 155659) (lf 3244321) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 9371756723147742019612) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 8412670162993851039802) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 720652908340805640) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 98967589650476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 131957099724906) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897103) (lf 8781623033578455236620) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 972881980096708670) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 15301640199) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357932668928030) (lf 738667312957390860) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 14093884496544902529086))) (node (node (node (lf 1597603) (lf 3375405) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 112160655638556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 9371972912422530613306) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 118754235842568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974497) (lf 8412724216084984234060) (lf 1974497) (lf 1974497)) (node (lf 140203907735783) (lf 8191327228716233981974) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279781031942) (lf 918820090991050763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574676) (lf 136351522422836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 9150612004428334268512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007221)) (node (node (lf 4228112407) (lf 1053954470104891403) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 7896161326730020814902) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579599) (lf 1103503964429336596) (lf 140202699579599) (lf 140202699579599)) (lf 17249067257))) (node (node (node (lf 13221666949) (lf 3211577) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 9150503880653881835548) (lf 11879637157) (lf 11879637157)) (node (lf 15772262603) (lf 136353133035596) (lf 15772262603) (lf 15772262603)) (node (lf 13355992209000575549514) (lf 5903633720499123699724) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 9371864818334892130348) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9371999943915899535436) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762097385646) (lf 8191327230915257237530) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118757994446996) (lf 12080021511) (lf 118757994446996) (lf 118757994446996)) (node (lf 135801968320663) (lf 9150539922645040398388) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 9371999957110039068772) (lf 16711885015) (lf 16711885015)) (lf 17114783975)) (node (node (lf 53328528777233) (lf 1053965467167572064) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 8855446061760190873654) (lf 13624713411) (lf 13624713411)) (node (lf 17248821409) (lf 855777395541000234) (lf 17248821409) (lf 17248821409)) (lf 3514795))) (node (node (node (lf 106507) (lf 3195205) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 139652339056726) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071985919098699946) (lf 8191102043237306908684) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 9150638997438796218412) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 8855464092651374805076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 972868785957175334) (lf 958563) (lf 958563))) (node (node (lf 12550627475) (lf 12214255627) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 8634112153373526245428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14161633435) (lf 134700106678280) (lf 14161633435) (lf 14161633435)) (lf 1040507)) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918561476612) (lf 112162668904506) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8634112179769926238370) (lf 1103500669249847366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 65427989127239) (lf 999881586956746760) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 918828892453732493) (lf 3391829) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 139654083887216) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 8781650059574266019860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295474325) (lf 3539325) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 8633913994989921583156) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 9150611998930776129622) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 8191327255104513048646) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228692) (lf 15436144742) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576148527) (lf 128655075131446) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603743) (lf 1103486371706159116) (lf 17114603743) (lf 17114603743)) (lf 141304358887647))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 125354795368476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630405) (lf 8855491099955487916090) (lf 1630405) (lf 1630405)) (node (lf 1071983720075411622) (lf 6051198665889813790732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069697327248) (lf 9150593979034708475980) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140203907735727) (lf 7453223280784909303834) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224791) (lf 1035913685262712860) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 8412634130898297126964) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9150621011627589025888) (lf 66526426882133) (lf 66526426882133)) (lf 8121147479)) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 8634031089679745056822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690051105) (lf 1103503964563554326) (lf 53332690051105) (lf 53332690051105)) (lf 17249018081))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 1360036) (lf 8486457122796149047324) (lf 1360036) (lf 1360036)) (node (lf 15772246211) (lf 125358553464916) (lf 15772246211) (lf 15772246211)) (node (lf 109412288176132714901618730) (lf 6272586616372495335436) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11879587985) (lf 3506539) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8855392013067104190508) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8486466160781729382484) (lf 1744981) (lf 1744981)) (node (lf 202317723713640) (lf 7305766425083811184672) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 14496825492) (lf 963869285364187188) (lf 14496825492) (lf 14496825492)) (node (lf 1107986125593821334) (lf 8855401024664405458996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 9150639029324633423974) (lf 136904298930389) (lf 136904298930389)) (lf 16577781943)) (node (node (lf 123705863954589) (lf 1117015861950873696) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 8855464076158700388406) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 999895882152001584) (lf 7181475939) (lf 7181475939)) (lf 3260681))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 8634103132980131954716) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7969759128750899150860) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 3506547) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 6863008549512073887796) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 8855473099850629562452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 7231979454286396899370) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 1144014369970962486) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8855491096656953032756) (lf 105015911276699) (lf 105015911276699)) (node (lf 14094516378) (lf 134703328296968) (lf 14094516378) (lf 14094516378)) (lf 958557)) (node (node (lf 11476983971) (lf 8486276978811053899804) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 125356808634426) (lf 14295802051) (lf 14295802051)) (node (lf 55531981545509) (lf 1071965570817966150) (lf 55531981545509) (lf 55531981545509)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 8486322014807327686684) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 8412724206189379584058) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798918) (lf 891803990382395400) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647185) (lf 3539285) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 7822239236948668891180) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843407) (lf 8486457149184428113996) (lf 1843407) (lf 1843407)) (node (lf 69826438324271) (lf 7010483406417541988374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187605) (lf 112162266251316) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 9371981935014948159574) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1071975465952804952) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 16107233392) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 7822338321638029361206) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025162911) (lf 972854493581082636) (lf 123710025162911) (lf 123710025162911)) (lf 140204310388927))) (node (node (node (lf 4630618117) (lf 3277107) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 14497136836) (lf 9372062984415078187066) (lf 14497136836) (lf 14497136836)) (node (lf 62129454243941) (lf 7010429357724455305228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 8855464088253328293964) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485263) (lf 7453250302382673575962) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782145171) (lf 11543830572) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 9150503893848021368884) (lf 3691307031) (lf 3691307031)) (node (lf 1549304248956297302) (lf 9371999954911015813216) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8523800631)) (node (node (lf 12819095707) (lf 1117009263874179083) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 8265105215404137693238) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457348640) (lf 1103490771094913056) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3187075))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 9371900838335818137628) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458639373) (lf 136353669906516) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411962059) (lf 693631315408535564) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 9150548925446248644652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133264076869) (lf 8412724220483030745172) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194349) (lf 7969786163542802956324) (lf 16175194349) (lf 16175194349))) (node (node (lf 87421711769747) (lf 1080962874132037639) (lf 87421711769747) (lf 87421711769747)) (node (lf 20938407988) (lf 8855446060660679245876) (lf 20938407988) (lf 20938407988)) (node (lf 16711885013) (lf 9372063008604333998182) (lf 16711885013) (lf 16711885013)) (lf 8121147497)) (node (node (lf 123705863938193) (lf 1117019160485757030) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 8855473083357955145782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 1071961172771455038) (lf 15772459235) (lf 15772459235)) (lf 3195149))) (node (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064430763) (lf 8634112140179386712092) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 128658162139236) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 7231979437793722482700) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190509587) (lf 3424633) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 7896026217641687826484) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721043) (lf 9150639019429028773972) (lf 52232775721043) (lf 52232775721043)) (node (lf 1007667) (lf 8781505956480817807402) (lf 1007667) (lf 1007667))) (node (node (lf 10478164980977407000588) (lf 13691314252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855787295844221082) (lf 9372026952319524274228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321693) (lf 122053643190280) (lf 6510321693) (lf 6510321693)) (lf 2105533)) (node (node (lf 15235113123) (lf 6715425576528734748700) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 136351925076026) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604253569890156580) (lf 1103503968992739416) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 9371864826031473524794) (lf 14295801989) (lf 14295801989)) (node (lf 1099008066820260004) (lf 1071978764957499486) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 3375437) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 9150666010240467468316) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 131956831289446) (lf 1827023) (lf 1827023)) (node (lf 62129856929895) (lf 8781559983183671934988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925139) (lf 3219847) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 8855256909476329340980) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 8412724221582542372950) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 7453376422963449479230) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 14362001419) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1103463281961631756) (lf 69825498701911) (lf 69825498701911)) (lf 2089087))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8412553052910864777244) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777987) (lf 8486529196882861523002) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 999907975236206600) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3277145) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079629) (lf 8486466156383682871372) (lf 16175079629) (lf 16175079629)) (node (lf 140203907735787) (lf 855766399552307222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 819740903148535836) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 9372062999808240975958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2040053)) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 8633995060882726027318) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967038111) (lf 1103486372243030036) (lf 14967038111) (lf 14967038111)) (lf 1153061708849987774))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 8486421093999130017820) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 126457528238156) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098150) (lf 8191020978444014092300) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8486421102795223040044) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9150621000632472748108) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762366017710) (lf 8781505947684724785178) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14563942551) (lf 1080958476085461003) (lf 14563942551) (lf 14563942551)) (node (lf 105015642742935) (lf 8486457135990288580660) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 9150621013826612281444) (lf 14564384981) (lf 14564384981)) (lf 16712130791)) (node (node (lf 8191210140627843104918) (lf 1117010364392734806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 9371909859828724056118) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 1103500667102363686) (lf 15101321377) (lf 15101321377)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 3350935) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 9150548916650155622428) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980293) (lf 128657222615126) (lf 13758980293) (lf 13758980293)) (node (lf 1071986469458690218) (lf 7969732107153134878732) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 9150611975841031946284) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 9371954912317672259668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177905) (lf 8781505954281794551846) (lf 16175177905) (lf 16175177905))) (node (node (lf 12550643867) (lf 1144013269854748683) (lf 12550643867) (lf 12550643867)) (node (lf 34638576050203) (lf 8855464075059188760628) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005387) (lf 134700241739798) (lf 14967005387) (lf 14967005387)) (lf 1153058410315284696)) (node (node (lf 2885984291) (lf 1144046255808168048) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 9371999931821271629878) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 134703328591940) (lf 15504007331) (lf 15504007331)) (lf 3293455)))) (node (node (node (node (lf 286731) (lf 3277089) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 6863008536317934354460) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 8486457139288823463994) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 972854491231649800) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 3490125) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351106279510458380) (lf 7822230229749414133804) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 136355146301546) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 999876090070286348) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 7527109350565335220276) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 8781623061066245931070) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 15301927012) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 123157516910646) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357382309134366) (lf 1103473177566429196) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 14093884496544902398014))) (node (node (node (lf 873787397950718084) (lf 3440941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 8634112156672061128762) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 8486511192379956658252) (lf 1843345) (lf 1843345)) (node (lf 132507192058063) (lf 6272613645666841002010) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 963856091224653852) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 139650057355316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 9371972933313251541088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 6375596055) (lf 1080976068271767563) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 8265096208204882935862) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579551) (lf 1103489670912180246) (lf 140202699579551) (lf 140202699579551)) (lf 17249067249))) (node (node (node (lf 13221798021) (lf 3277113) (lf 13221798021) (lf 13221798021)) (node (lf 11812520100) (lf 9371864809538799108124) (lf 11812520100) (lf 11812520100)) (node (lf 13893198019) (lf 139651667968076) (lf 13893198019) (lf 13893198019)) (node (lf 13355992209000575549482) (lf 6493929530858903093260) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8265096202707324796972) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 9150666036628746534988) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 8781650062872800903194) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118757994446996) (lf 12080701492) (lf 118757994446996) (lf 118757994446996)) (node (lf 855784546461073558) (lf 9371900851529957670964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777879) (lf 9150666049822886068324) (lf 1777879) (lf 1777879)) (lf 17114783959)) (node (node (lf 1297054836638056464) (lf 1053965465221333003) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 1103489672657010736) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178761))) (node (node (node (lf 221195) (lf 3227973) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 8855446047466539712540) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758931085) (lf 125359358771296) (lf 13758931085) (lf 13758931085)) (node (lf 16175177963) (lf 7010528436916257636364) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 9371999926323713490988) (lf 16174686353) (lf 16174686353)) (node (lf 117112149942421) (lf 9150611997831264501844) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 999890383721447462) (lf 958515) (lf 958515))) (node (node (lf 837756402579759250) (lf 954863185621057590) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124557991190806554) (lf 8855473082258443518004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14899888330) (lf 134700240912392) (lf 14899888330) (lf 14899888330)) (lf 1007723)) (node (node (lf 11476967587) (lf 7527046286976412385308) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 116560715481146) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 999907976779907142) (lf 1876069) (lf 1876069)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 7896026204447548293148) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 9371900854828492554298) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 999883785980035080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 3424597) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695949) (lf 139654620758136) (lf 1695949) (lf 1695949)) (node (lf 61030076833871) (lf 5903651740395191353366) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147925125) (lf 3359103) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 8855274923874838855732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 9371972927815693402198) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 972886378143219782) (lf 1859763) (lf 1859763))) (node (node (lf 846764701413228684) (lf 15435874315) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576148511) (lf 131953610063926) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321375) (lf 855760903269236748) (lf 15101321375) (lf 15101321375)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253893) (lf 9150639005135377612858) (lf 14564253893) (lf 14564253893)) (node (lf 1108012517094375590) (lf 6124985642184786214924) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 140203773485287) (lf 6272640667264605274138) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429708439) (lf 1053928081825431563) (lf 14429708439) (lf 14429708439)) (node (lf 4228309043) (lf 8486421107193269551156) (lf 4228309043) (lf 4228309043)) (node (lf 66526963769431) (lf 9371981940512506298464) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447)) (node (node (lf 12819112095) (lf 1080980467862077524) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298414) (lf 8855392018564662329398) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018337) (lf 134700241584150) (lf 53332690018337) (lf 53332690018337)) (lf 17248952545))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 1441958) (lf 8634031075386093895708) (lf 1441958) (lf 1441958)) (node (lf 1053955576194228418) (lf 126458065109076) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407546245323) (lf 6493947545257412608012) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1319057) (lf 3539307) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369477) (lf 8634040113371674230868) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662138928) (lf 8781505950983259668512) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1269787) (lf 1008905281637974068) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 9150548929844295155764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 9371999958209550696550) (lf 15101272277) (lf 15101272277)) (lf 16577650871)) (node (node (lf 15100813471) (lf 1144037459110920203) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1103490773108179006) (lf 7181492323) (lf 7181492323)) (lf 3293449))) (node (node (node (lf 42333143932933) (lf 3260743) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167022243) (lf 8855464061865049227292) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 136354475212896) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 765688909446594572) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 9150621005030519259220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974899) (lf 7305766430581369323562) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 12483354682) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150639001836842729524) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885199514) (lf 134703462531080) (lf 122059885199514) (lf 122059885199514)) (lf 208915397509212)) (node (node (lf 12013854883) (lf 8633850931400998748188) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 126456320278586) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 1103512763877933126) (lf 57731139018789) (lf 57731139018789)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 8633895967397272535068) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504854511622) (lf 8634085135074296856634) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798886) (lf 1071947978161569800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 3359063) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974479) (lf 8634031101774372962380) (lf 1974479) (lf 1974479)) (node (lf 110620845065368920025317422) (lf 7010510428015306260502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 3473791) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 116560312827956) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 9150639020528540401750) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 1071978764487688286) (lf 991349) (lf 991349))) (node (node (lf 2214846491) (lf 16107044875) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 7896125297933001785398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862863) (lf 999876090942701580) (lf 140202833862863) (lf 140202833862863)) (lf 140204310257855))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 139648446742556) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354318982) (lf 3539301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 139649520484396) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 9150611993433217990732) (lf 5839151171) (lf 5839151171)) (node (lf 140203773485231) (lf 7969759136447480545306) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 11543085067) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 9371864822732938641460) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956297300) (lf 9150666047623862812768) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 7986798679)) (node (node (lf 14966579355) (lf 1144030862645379156) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 8412679167994082541622) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1585320401323098144) (lf 999887086058979360) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8412679153700431380508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495245658989871172) (lf 139652204838996) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 131407411962027) (lf 8781343810401557757964) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 9150593961442522431532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51133264076821) (lf 8486511196778003169364) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107185) (lf 7231979450987862016036) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 1080962875676033076) (lf 102815008792731) (lf 102815008792731)) (node (lf 20938948662) (lf 9150593965840568942644) (lf 20938948662) (lf 20938948662)) (node (lf 16711950553) (lf 9150666053121420951658) (lf 16711950553) (lf 16711950553)) (lf 8121032793)) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1103512763341062206) (lf 15369789635) (lf 15369789635)) (lf 3244301))) (node (node (node (lf 95117487743109) (lf 3195211) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204834) (lf 9150620974244193681436) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 131956697071716) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 7305766414088694906892) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959840803) (lf 8264961099116549947444) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 9371999948313946046548) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 972870984980430890) (lf 811091) (lf 811091))) (node (node (lf 10478164982626875768844) (lf 13690830859) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 855787295844155546) (lf 9372062981116543303732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820749) (lf 134705073340424) (lf 6241820749) (lf 6241820749)) (lf 2007277)) (node (node (lf 8338730055520019054755) (lf 98966515908636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295867589) (lf 139650460008506) (lf 14295867589) (lf 14295867589)) (node (lf 13134604255219358924836) (lf 134704670769240) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3293467))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8633886960198017777692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 7896161328929044070458) (lf 15369543813) (lf 15369543813)) (node (lf 1099004218327990436) (lf 134706147213416) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 9372062967922403770396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 136354877866086) (lf 1958095) (lf 1958095)) (node (lf 69826572574827) (lf 8191327223218675843084) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295408787) (lf 3375485) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 8781541996272953114686) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 15033491552) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 112162400469046) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 1103464381473275916) (lf 53332690001951) (lf 53332690001951)) (lf 69826438225983))) (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 8633913981795782049820) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430101703) (lf 8634103149472806371386) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 1071965570347876360) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 8633913990591875072044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101173905) (lf 8855401037858544992332) (lf 15101173905) (lf 15101173905)) (node (lf 132507192090831) (lf 8781505945485701529622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10256632915856606773254) (lf 10470088732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 8634103170363527299168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007269)) (node (node (lf 4228112411) (lf 17046683659) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587343) (lf 1103489670777962516) (lf 17114587343) (lf 17114587343)) (lf 1153061708313116862))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 8633995046589074866204) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 128656551526476) (lf 13758980291) (lf 13758980291)) (node (lf 1925227) (lf 666609717644263436) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 3228009) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8633995055385167888428) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9371981929517390020684) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 8191246166121964421146) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14563942549) (lf 1116987273641295879) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 8634031088580233429044) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 9371981942711529554020) (lf 15101272279) (lf 15101272279)) (lf 16712130775)) (node (node (lf 1318945) (lf 1144031961552699403) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 8412724203990356328502) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490593) (lf 1103512761730449446) (lf 141302345490593) (lf 141302345490593)) (lf 3326211))) (node (node (node (lf 145136138895364) (lf 3547567) (lf 145136138895364) (lf 145136138895364)) (node (lf 129204361732267) (lf 8412724189696705167388) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980237) (lf 131955757547606) (lf 13758980237) (lf 13758980237)) (node (lf 1071986469458493610) (lf 738667311682322444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 9371972904725949218860) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 8486529211176512684116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011731837104) (lf 8191246172719034187814) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671579283) (lf 12214255623) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909034) (lf 9150611980239078457396) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967005339) (lf 134702926094398) (lf 14967005339) (lf 14967005339)) (lf 136905708437720)) (node (node (lf 2886000675) (lf 1144046255204073483) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 9150666024534118629430) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 1071964471306338372) (lf 15772442819) (lf 15772442819)) (lf 3326223)))) (node (node (node (node (lf 548875) (lf 3178789) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 100066027552796) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 8634031091878768312378) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 76972793364488) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918820095555379332) (lf 3539277) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351104630041640972) (lf 8264952087519248678956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 139653681234026) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 8781650055176219508748) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537312389) (lf 3473789) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 7822257255745224917044) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8486529212276024311894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 1071961172301643838) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 15301640203) (lf 103914386137229) (lf 103914386137229)) (node (lf 851282596235411612) (lf 125356540198966) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101321431) (lf 1103475376589717516) (lf 15101321431) (lf 15101321431)) (lf 14093884496544365527102))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 117658213859356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 9150620990736868098106) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846534) (lf 5682263784414951669772) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 117659287601196) (lf 3288719403) (lf 3288719403)) (node (lf 1974417) (lf 8634085144969901506636) (lf 1974417) (lf 1974417)) (node (lf 132507192058031) (lf 7010483408616565243930) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159251) (lf 1008892087498440732) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 7822338320538517733428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8634112177562782056544) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 8412670160794827784246) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918370892693662) (lf 1103490770423824406) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17249067233))) (node (node (node (lf 882795696851353733) (lf 3309881) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11812520100) (lf 8265096193911231774748) (lf 11812520100) (lf 11812520100)) (node (lf 129206509461699) (lf 117661971955796) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355992209000575352874) (lf 8781325796003048243212) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11879456909) (lf 3441003) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8412670155297269645356) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 9372062994310682837068) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 7010510433512864399392) (lf 1974385) (lf 1974385))) (node (node (lf 14496743572) (lf 12080021515) (lf 14496743572) (lf 14496743572)) (node (lf 1107989974220161190) (lf 8265105214304626065460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885015) (lf 9372026978707803340900) (lf 16711885015) (lf 16711885015)) (lf 17114783927)) (node (node (lf 1297089471455674384) (lf 1080987064931844192) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1103490772168654896) (lf 1859683) (lf 1859683)) (lf 3211529))) (node (node (node (lf 352267) (lf 3162439) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 9150593952646429409308) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480269) (lf 126458870415456) (lf 15906480269) (lf 15906480269)) (node (lf 15906726117) (lf 7231889365801174908940) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 9150666019036560490540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098997070630109380) (lf 9371972926716181774420) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1007735) (lf 8781650069469870669862) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1026920779659116598) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 9150620987438333214772) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899888282) (lf 134700912082952) (lf 14899888282) (lf 14899888282)) (lf 1007675)) (node (node (lf 12013838499) (lf 7822194192156302082076) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565911115702276) (lf 117660227125306) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731139264581) (lf 1103503967784779846) (lf 57731139264581) (lf 57731139264581)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8264961085922410414108) (lf 12148121765) (lf 12148121765)) (node (lf 12027664488512300269574) (lf 8265105217603160948794) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 56631493189671) (lf 855771894291628040) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 3473749) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190349) (lf 8265096220299510841420) (lf 15101190349) (lf 15101190349)) (node (lf 61030076833839) (lf 7010456384819777716246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 9150422829054728552500) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 8634112172065223917654) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 999907975907491910) (lf 1728691) (lf 1728691))) (node (node (lf 846763051944411276) (lf 15704580202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216705591) (lf 136351656640566) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 1103492968776024076) (lf 123710025162959) (lf 123710025162959)) (lf 141304358756543))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 128653330300956) (lf 11745419427) (lf 11745419427)) (node (lf 1777863) (lf 9371999934020294885434) (lf 1777863) (lf 1777863)) (node (lf 1108016365720617126) (lf 6272559594774731063308) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 128654404042796) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8486529206778466173004) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 8191102050933888303130) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14429905047) (lf 1080949681536499740) (lf 14429905047) (lf 14429905047)) (node (lf 4228309031) (lf 8633995059783214399540) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 8855491120846208843872) (lf 66526963769429) (lf 66526963769429)) (lf 8523800679)) (node (node (lf 14966595743) (lf 1117009263874179079) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196298398) (lf 9150539923744552026166) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457348696) (lf 765696606900404250) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157564758855909600))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 1441956) (lf 8855392004271011168284) (lf 1441956) (lf 1441956)) (node (lf 1679437) (lf 128657088397396) (lf 1679437) (lf 1679437)) (node (lf 131407546245291) (lf 7305604284502109274124) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1450129) (lf 3162479) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 9371900847131911159852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 8855401042256591503444) (lf 48933972369429) (lf 48933972369429)) (node (lf 202317723713584) (lf 972865487422292000) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10404098780955983101962) (lf 1026919680147488820) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 9371909858729212428340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (lf 9372063017957162926262)) (node (node (lf 10805813393) (lf 1144039658134208523) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 1103503967247908926) (lf 7181459491) (lf 7181459491)) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654370) (lf 9150611967044938924060) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 139653010145376) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 7969786150348663422988) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 7527091336166825705524) (lf 3557187619) (lf 3557187619)) (node (lf 1098997070629994644) (lf 9371981933915436531796) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007715) (lf 7969849217236121141290) (lf 1007715) (lf 1007715))) (node (node (lf 18143888187405) (lf 12482723851) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 9371999930721760002100) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 134703730999304) (lf 6510321749) (lf 6510321749)) (lf 2105589)) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 128655343566906) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604255219359170628) (lf 999910175803162698) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 8855256896282189807644) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 8855446063959214129210) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 891817184522125320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647179) (lf 3408215) (lf 647179) (lf 647179)) (node (lf 130304007577741) (lf 8486322023603420708908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843405) (lf 8855392030659290234956) (lf 1843405) (lf 1843405)) (node (lf 110621361578709332567638062) (lf 8191102048734865047574) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716796102272647188) (lf 117659824472116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976533143) (lf 9371999949413457674326) (lf 122609976533143) (lf 122609976533143)) (lf 958565)) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832541742) (lf 8265060179407863906358) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 140202833862815) (lf 134699570495500) (lf 140202833862815) (lf 140202833862815)) (lf 140203773386943))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 7822338307344378200092) (lf 15503581351) (lf 15503581351)) (node (lf 12175202411205714526218) (lf 117661435084876) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642343) (lf 7305577262904345001996) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 9371972922318135263308) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452495) (lf 8191120065332397817882) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7896026205551422750854) (lf 918828887084204043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 9372026976508780085344) (lf 123709622509781) (lf 123709622509781)) (lf 7986798647)) (node (node (lf 12819095703) (lf 1008923973335646294) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8486466144289054965814) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 1103475378200330276) (lf 15101321433) (lf 15101321433)) (lf 3252619))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8486466129995403804700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495245658989871116) (lf 123159664394326) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 131407411765419) (lf 7010483400919983849484) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (node (lf 1369155862660497424) (lf 9371954890327439704108) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48933972254741) (lf 8634085149367948017748) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952559) (lf 8781505953182282924068) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671595675) (lf 1080962874132037643) (lf 10671595675) (lf 10671595675)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 9372026982006338224234) (lf 1843417) (lf 1843417)) (lf 13872496543863466164312)) (node (node (lf 1008894837821505680) (lf 1080992560946429963) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734412128323) (lf 9371981917422762115126) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 1103490773510832196) (lf 15369789603) (lf 15369789603)) (lf 3162383))) (node (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 9371981903129110954012) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 136354743648356) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 8781505939988143390732) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 8412535051706494795828) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 9150666041026793046100) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059))) (node (node (lf 88521223397525) (lf 14228185172) (lf 88521223397525) (lf 88521223397525)) (node (lf 846779546229620890) (lf 102266795671606) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820701) (lf 16442523656) (lf 6241820701) (lf 6241820701)) (lf 2007229)) (node (node (lf 1351717) (lf 7527082315773431414812) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 8265060181606887161914) (lf 15369609413) (lf 15369609413)) (node (lf 130307497681093) (lf 118755511042136) (lf 130307497681093) (lf 130307497681093)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p43605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13be39484ee89eb1ca427a432b8e560caa198c72b06610ca639583288ec71c943b147678e4a1d9a83dc7451f413d8e3958f629e43017479050798f5e1e0a7ffc2d5200501867ff8060a0ef179c016482f91d220ba3b0c54b0e8e1d8241ac0cb05b5208e41a8822a03f069c02b833d203d01a606480688863017c21850758b5e41ce2648572a0e31a94837c7ad0f4d218e4548862903b032440e506d86762072441c86511051fde48187f6a0d7036c093506980521042833c1bd20ad41960d980bca0c704bc07b5061826a14a282fc42b0a511f8e24786388fbf015c3ef40a78fc6029a82ec0d720b7120c05e5059896e3cf282bc0d70fb3121405e407b8fb201ea82ac4910179414e0298fdaa0a321bc3e6504f81a2024a826c0d10119412e1e2902aa093014c0308005045d3f767ee80a69f7b0adc7de504781ae410a822c87110fb241443e5043858602f23efc3370469019602980a70fbe240c3e68065000a3f02820c2eb01793f8e023808e8b1b1e1c2c6487381ae40f23f0c0a71fc604a2031c0a70fbe1f8448188f50f9a21cc0318007082d40fe1a283bca07b017416280bca077011404a5039867a207281bc33d1ff940d625180bca06700c403d5031859e09fa817c053000e018a3f3c7e7014d40b60298128a057192422047bf80a61efa814c7df014d409e02980689f833f0411848ed921623b438150258fa220da811c0c7056220727f4c05300c53f3e029803700c520760298fe9115220741178011000a3f3a7f4c0530faa1fcc7f44fdd9fba08ca430c8db10c120a64548828a04306fc1a7486d91ea21b243cc86510f11f663ec80a69fff3ffc0e6407980a6030403c80630fbb1f443ee501f81c2049a80ec1bb1fa10976037825ca0370aac15482c304fd406648c88539216214a80bc0ff18ad40560f982cb04fd404e414801711521f0a808c77511f2242c484500f8a8e17323e5c7cb113123ee47e88fa8fcb1f9405348a3914622c448f48939216224a806c23d069d402e31e8c268f1b1ce42c2878ca0130bec1cb83689f6b03347da500788da024248ac917122a3e92802c1bf0771400e24380bc9043240c410500183ce186411a481991ea20627ffc80b0fa323d43e84ffd80aa029c7f1812a90a3245c4284fb981720ef216ecfb905b93cf638187751e7a23aa7fdcff10f193fe638e8fa51fe31dd479e89149fc33c944594fc98e063f244594fdd9fc2206240ac0571fe11f663ef89030fb11f1602380908f77205440e87bb0f8a1f3443b8fdc9fef1f8405347bf814e1f7c3f087bb0f7e1f344398fdd9fba01927fac0a708321f847f9c8f510e53fc60f382309fdf0f14283841e9fdb0b3413f4feb81c23f7a7f4c0610006049a3edc07905b61f6c41ac90510693f9e0da83b89fcb120405e4fdf9fbe029a3f7c8f50fdd3f8e3f78fe191ea1f827efc7e31eca049a41cc7c510713f7600384189f6b062c7da47eb92061faa7edc0611f6f029c7db87cc8ff7236c3fd4fd983760ee27ebc2cd07713f2e7e588149fab06940934fd3920620523fcc9050ff13ec60558fb090df240c4374fd1858e0ee23f8c7f111b6206a7e7c12700c23f363f58fcb92061f323f4c9050fd13f2648b88ea9f8f1f1440e4fc585a20d4a7e1c919119b242c4664fc1903a029c3e287e49f7f0b3413d4fbd83ce08ba7ddc2db1f73029c4198fb792061f7a7dac04301193ece05580ad0779239e36a87c98f92239a7d8c0ad07713c9e397878b076f3c9c3af43b5876e02dc1da4faf890e1b327d6c7ad0d561e8a7d5c72907fa13ba7d4c1f503ee1c623e5c7cb12013e9e09b83529f4b1cbc7ad483f921620fa7d1c38b02223e663958303065516ee3ba85bb1f3224227d0c7250f621d827cfcf5900593e7639d878c9f37224c7ccc90b11553e5e39484c10a8a044c2784f5b8ed61e32420c7751eb621027cac729060a046419548ef91de1c0a44ac8fd11293e4e3a187a29f231c943a287629f1f1c943b0489d922e22727c6c37b06fa0c4413c4f8b91fa21027c4c027005217aa7c3c08103b606527c2c1fb059e09e27c1c2cd04ed3e06165827890d30fac00b886912061ee27bfc76b0f121b4c48a891711c13df62db8f7b91f623f44564f798e4e13ba7bbc7ab0ec53dd60f781ed06fd3dce1bd837f03da3dc616682789edf07b414b82769edb147c28c80f6997732ec661ccc30c7619046624cc3999a18f46614cbb997a32ec31f8cb68ed31ecc3b44f6b85ba205448188329ed30e141bf485d920621727b3c8751ecb236c3f84f6387060c141944f61816a00b27afc71f0bfa3d763ba88b71eb723f44864f5983de07c438c4f57892602f27aac70d0e26149a7a9c7450ecd3d4605480b103bd3d3e55d838517f53d3639287688ecb1c943a187649e9702dc0ef4f4981a60bba7a3c105042200b2295c2c90d951496295870f0a49172e2e587828b87170c3c14f458e56087c3054f43845208540164f418cfe1c2479fc38d0f053cf648b89069e77195c79cc2cf04f53cde0f982769e6b23e445ac90b11693cce1458f318eea20bc474890e9e5f1c2433f87829e5b18ac7904f2b81d603d40c94f29893612b405e4f2791ee3c9648b89149a171c3c38487b30ac21d9266bccd719c214cc6854cd78a6a14dc66b4f23898a131c0164f2183e60b2c1244f1f8af211723afc71d0ebd) (q (ReplayFast.packedGroup 6 0x45f63aa852ca2f70c0c8b351798eaa0d428bbc40309ed45d63da8782a2e723c44688650a2e31304278516f86060cb28b6c8cb105545ae2a884eea2d3102430451678eaa04dc1a85165844a3d8a8b1c26d1ed14586343864ea2bf176c331515d889615b28adc8cb11094566223856ca2af1d5409b91558a9a149a8a9c3dd09dd45463aa81370a8a149a8a7c1650add45362018f78a297177c0165149912a13928a3c5df0bba00b28a2c8cb11e5450e29b84e501f206640e385bca283130c2b6513f80e201bc327504185c6410289ec3850f0544ee35980bca273076c0e980bca26f047c1975135822613c2899c6550f4144c64178856a25f0b54363512d81fe05ea895c831051d44a621984ee8fff21443ff512784da1992892c5db0c09448e47982f510a20daa808d0110ebd44861368378a23f0bd41b5511d83da09e288dc07100d6117a88cc07100de445288bc79d06f544562e9865086db0bec1cb836ca2271234363480591162012888c74d0f51443e02b88771fe63f1c7fb800d04610e8e1b283a2a177035485d510d878a4402885c1b701aa1f62485c0550a0e242c7b3812aa21300dc883c0c91fd144162f08662a20700dc880c41921ff41447f450fd85921b8c24386c6a1f7168487cc4c90ad943de0dc80ed02d943d633f8470a1e70ce409350f18ed2077a877c1a100c143b60d5833d024d43ae264858f0ad9145609f851502a543a607381b102fe05b2873c75d0c89426e337909aa1cb05b407a856ca0ef17a483b46278c42189c38c507d867a41f2871c2c705dd43861ea83d30e31437e1c58328a1bb3f2c118501f867a407c3f8822ea1b700d403350d9871a0aa286bc6b10f4143561818328a1a7123c21850d190820c7a867c05b037e02f2866cfd32181432e3a687af0b321e92864c6710cd1431e33690c58bb6180a861c66d0d4a199a85ac3b907760e1c85a50c1866e3ef2832c05b20c942fe2e885faa17b03040188fe8a17717140ef50b98cee1e0a85bc1c3076542d6185837ea1670b1c0e190569eaf070c7ab481383ca097c4098208a1631b2c36485e10cd142be2a084c11f5542b61e08416a1571a9c05e50a990ca207a853c0e5027d42963e4883a9fff06fc02d8ffea147222c22e50a18afa1dd284fc0150831425e249909686830d241a08718a13b0ac430886d10d393d5e16a8f56a137176c33450998cda19a284bc79f2119425619d8fd4a1270bd41b3509190a223ca7b5c2b10c221b447b58230a11f141c095508d85aa1b2a845c109041a00b2840d081076542261e48430a10f3d6411550859f8e1f548135083876a0ecc3a6908185aa1e8283fc48308610a9633982a285430a943c082a0a0d70634046505d8ce21e0a825c79f05aa0eea819cf5d0bf540b601380ef065608aa815c7d1204d401e0689006a05319cc1535023879e0f3438c50099fd23f347ea500185aa1e541dd47658f561d927fdc7af0e9a16643d04ff98f623d327f7c2071027204c4124fdd92123f0645785b68fb7031401c82890fb50d564468908869b0d34388835480d3014c03447db80d61f6a03dc06b00f53e7602b8fc09e8f015c7ee4f278ed63fea48bc0c720911eee02c87ba922704547a3491180e240aa487c0712095163623f858c921b0164800490b88ee3fba483c76b1ff101e60358078920b067c835490380be417247ec19f205923d60cf902291df01ac81948e98ede402246fc76b1e4d23763b58f9c80cf014c03346538eda194a327c76d0c9d19463b686508c9b1db4326464b8eda192a2fdc71f0bf508be02b822e84bf01bc12f415780da055a0acc06d02b1106e02c841a8833016420c441780b2105a20fc059083d107602c841c846b015c11a423180ae08c2119c057046504ae02a812a82530154094412780aa049a21fc071087d0c7e391831e89cf1c8427344eb8e4213aa274c72109d1139639084e484c301bc130444180e211023c4c76b0f110d9e3b7836686db1dbc1b6436b8ede0daa1b4c76f06d1138e39084e28f171dac3c5478f8ed61e3a2fec71f0bf917de38f85f68bf31c7c2fc47618e4a1d8246dc8fd11dd230e47e88c2914323f445048b791fa22da46bc90b120d221e48588869003242c40048c791ea231a409c8f5102522c648190288f73240c3dc487b9206235a433c90310f5216e433885a908f219c423483190ce20c2404c867101122be45888ae913322c444c488d91622232403c8b1100d234647488d0918b23a4462488b91d2222a45cc8e911711f1e48b87c69197245c46548bf922e22fa432c86511bd22a645488dc919322a4464484f9152213a180c8db0601229e46d88a6914b236c452484d91b62132406c8db10191ef648287bc90d724144354811920a20423bac9130ee924264888774920f24243ba48f3920e1dd2478c90f0ee923ae48687748e0723cc381483b91e21c0a3e3c8eb0e050c0641d8300802f1f1c00b47c38f86005a3e0c7c1002d1ef63de80168f731ee400b4061818e014c030507d86ca069c15c839c9f7b015c7de4fd581c201547ea478d8ed61e327cac3831f293dde3928f768ed31c943b44f538e4a3d4a302c7270c090cb6395832c865f1cac1974f2d80ba3cb2124c05d049113c639484f0827f016c09f46038e4e180a305c7270c15181e39386068c131c9c30444f78e5213da279c72909e5) (ReplayFast.packedGroup 6 0x4c562bb8537247d3e060f98f80a6270af419b8f46a62319c42f384490cc54c3e02d834b06863ea438c83d900594c369868c510a6631d2986c5310a6a316a362c1eb04911b0e36180bb0d894c2e13682a2a39317448e68689239126fe4df89b30a6a26c24dfc5370a6626fa984c7090e0a14b2983c181011d4b2e0f192caa3f347e42de53058d4618ca7b7c36f1edd4c0e0d693018a0e04a20c6c18d0f054bfe30192fd8e2613d297dc05f00ba1d4431a52f9867a23d297bc6890c354bd62e58150a5e7079c7ce4815856e2052978c16506160dea969c74f25a54bbe3e388f6a5db176430252eb8e261c3429452d58e564b52974c87d102d4b9e2e885f68c6f0af481c46338c6e1c3431952e580623f6a971c72f0f114b862258662a5af1d2c96b443f878a10fa910c1a524414b7e10285fca3e347c47f452db9eee4b6a7cdcf9b09d5440600a800522014b7607c81c702914b661c392d8a32f19d43015103806e3fa41f6886b0f9d3c7633e87829e3312dc2714f178782440a777c0b50162017c02d8f170b5d38a602f805b098214a2712c05f00b638a470985031c493b9e2b187670ac63bbc3a187451e9a1ec477389929ddf02d4058805f00b63bbc3d585af0e8e3c5e26485289ddf02d40588f8f232e1d0c2d74eed846a1fc40954ee7816a02cc02f805d0c1a1b2c78b8eed1dce183c7774f179e3a3c5c3088f189e3b185430c8f1ca5b702cc058805d00b60d343a4835306160ee296cc16503254b5e02f805d0d5618da96ac38b0f054b4e02e805b07520c2c1ab4f778e863dda968c05d00b60c0c1a952cf80be0174966c5d90c694b2e1588f9c8f771eec11852c98e261c5c0fe52c784fe09e4962c30b25870e141bd52c1803e00940158f2309e5435e3d690d6a57f1adc2f0862ea07f0b4481f52bd8e9e1e8a95dc2b5018a3fda95cc3870f054ade1ec8718a56b0adc11a451b81e2146c09f50fb888643ea807d0cb1ff60b542cc87af201e06d42a391ff1e514ace246865b07b21152894c5990a7e13048948522a56323c4468864aa55f23e445a85f6a55b174c2ea8cb6a5571aac954c74b0f414a9e398875ea54b1304951c7550e3141fe83f843aa543155c7d5529f8ba617da94ec1b523ed4a6e397875e89b31bf426c85faa38715dc8e152998f0206540c9804301214a5e2258470a52b17643015293911a22ea948c5db04ce1992947c077251b23c44458462a5171d5429151a38d0e174c8d1864aa5130c24086832e86ab15e41aa8f1ea50f1a142ea864aa50b0e3433f808b054d4a0e1fa8407005941a600d9068a50315548ca527f808e025293ec4b51e7949ee45b88e4a4f3156c7c750dda1ba3fa293bc89d0a1549d639f85d51e793eb63a58faca4e70e443d152718aee1c8417d8397246d213e2e8871f1e790f0e1e187c3909e1f0a937d1f90b7149b68cc91ca8abb15747c7526b840a0c7a934c3e50e071c0c933c89909c549960e3814ca4c7156427852618a9a497e215843a908722e4421525d8ea2417a92dc53f22e149663ba880902f5495e2e985f8a4ab211c44d525391e249463e486d2a49f096c1b5864d249b234442b48e791ce23c2925c8f1117217da924c25b0baa4912923c8d10c99443623a910ca48b451432652439fe21e2a91bc76f246d23be2cc85cc8fbb00c47f487dd11dd1f2e3e584e4a29345244755241a332138a91fc71d0ebe23e491ec8b511ae1bdc2fc523b8ed61a4c91cc8d71232485a91bc25b246b23cc4288366a46707e40fd8718a4631c640fd837ea45f466c1c6808ea45b16bc05584b2a45711d41e2841f2453411422052278b8216ba912c0d70965488e23c83c50c32107a910c0e10fc1487e15e81af1fed382e06280cb1c1548760f18206a4370454198521983760dd40b652178e6e1e2a90ac0d3242706d405e521181a6483e0db80bca41b0b0c14991fb83da09da78ac1b523f5245648a88f69dd73c6c77586191e29482e265851d07aa1c62904c423005947fe02d91fea40f13248a752058ba617ea901c7c911fd480644a88cea1ff43fc20b51ff80be14928fec62b049147ee16383b2a3f322bc48451f7859a02f28fac6710cc947ce06d80e11c5d47c63de87ce8fc301543f051ef809a00b28f6c1e5050e09728f5c7af0f4147a62cc83b4a3cf178c3a98718a3cb020c1534823855e0b6c411825ca3c70abc0f2828304bd478623e860f0831477e0dc80ed027d4776181838b0655476e0dd8375059a0eca8ecc3751f052016402817aa3af19348eac39104b20de28e9c3b906e642d214fc29f23a3033c04851cf858e0ef22b0c5610ed147362e885f8a39712dc29884e4a393187445f88b2a38712dc8e151c78b724716457891ea14b429436a51c38a621e34272889512354706088832aa37f1d248dec7b10ec546ee264856ea373039c0b651b78d0e1e2a400c801115546d62018602a36713bc3898602a363130c7d551af91a245828d6c2cd077546ae26184ee8a87150c8ca51a98aba46528d3c66d0f05469606884b2a34717dc8d0c8b7119d467e3d88782a33b23c43e486d8a33703440485199913224228cbc7471f1d465626184f0a327112c875519182ca0c141bf518f912622d42fb86fd09c5463626184f4a31708941975189860a0caa8c3c08b230b05940cb51838d061e228c0c8f31196193a8bfc21f0659))) (q (ReplayFast.packedGroup 6 0x44045938b0316231ea4582c70d0c052c0e3908b0311e223448b0928716e12c0e5bd8b1516da1a4c2ea865311aa216c474834d160927969d284431b563a4c21e815504b212844f2901521ee055412c8b0316221db4390815504b24e0c9ce80ff271a448c47588f1185222544688537273e13929c6c2590f564e8a588c72116212c4e3b588d711f24a6a588c15527192c0e390937516061dd4478885b11a22c42581d3750e422c4c3ba885b06d60bec1a68b02a753016c0a453a784d205ac9c4802d01ae089c15553a582d2110c25193890032369402d81df02914e8e9c1876d1902451463e49e593b21c8c4f293832246302a9d0c8f90ebd4e7e37e86509f833f046d28dab21ee4d440a4539da24628929cdd38316454e66297814ca72f2d0c5a393958e3e4e0a9c9c723270536364c69383132d234e4698dab1f8236329c8cc7f271f0d645c7538da2462fda9c5c4370c653f0600e801b04fe02dc0b64dab815a02ac13f802702d936a667d83591765369e3a187a49b4b039c0914a1f86b2287a6d1c39723853636469935121ee363407381489b1b43dc091814892db29641ac8a1291a7119c2b5844304b20a041c2816b06ee0dd43c187050f4a234c4abc4a32711234e39387050e4a10f422b801900b6017402f812306ae14b423288d312da017c02e80510e4a255c03d80ff12720d64492407b9b5636946d38da31b5235ac0d7803b057a11ec060807a92af017402d8d931b0a361c6c680ff067a2492469c95112ae258c9a9895912a6174c32885851f82234a4b6c9b906b225b29c4c26502d202f24e5c9cb12aa24bc4d9876d24b12be65878b47168a2d3457c87370d264e1e1cb88e920321e2a9c2cc5727031db49c08c52a4331db439188f32246232c60a916118213a4e16692190376008405e49e58e46448c60749d996862d1c9ba871f270127064bf802c926f24dc4ec89e5138203fc34985851d254e0e3b693818ba645ca891c76f2245496639080ff24b14dfe646937d86b22e4a9bdc6890b0a0eda9bcc2cf0d914dde596914516512c4632886ff0ba60dac58853758ede1db458953538a6e14c45aa53518362077a8c0c76d23014c2e3b5876d16ed4bde3b59145a28a458295dc76d05f612dc93a52ab8b024a3a28ac1c10a29422e10e908aa05b039481651c98c764722952c73725ed4a462649156a45f01ac95d521f80ae487a916c4852459242e0d6890a87470ae41d1501f857a407a40ec2b110391436399850ca44f19cc985521d8352056290ac729254947f601a921ca3970b1c90a51c1836e489a477c7af11dd43ce0d590f2a30f0e1c8c3491188f22442487c475121d16360d7858c921b0aec486515f8ce64a42894c74d225140fe0df903e9c17032470551258716470287fc63b239942ee16991fca097070c8254f938aee472a7c2c0d1245d3dbe0db90ba9e6f19d4892490580aa241273ac30521fd39be337915e93930b347b749ab8f5a4aaa4d4c65d1f0924fe3d58f92926b0b2c79b49318cb211ac14d9356924719b433b936126ea19e43368677129e20ac33a893f0b02248c498857900d601bc015801f079608ac7378e631cea17d425589c892631e049b5935726a2122c22a856900560f641e89352924701ac0378935124626ac498493f8cea19dc367893f13514dd633c866d0cee4dce2408455003e466a9abd35726d602429b8c04504554dbe22a84c3079613d29a8c06d00d63e049b680bb091a122413c827b03f605942b78e511cba395c3879350a6db115401583d7229e09f29b5c01d003e4da613c80bb08a94d9e3bc87a10f4e1c3c1ba856ea6cb18643dd536382ca15c29b0c48108a94d7e3c0935d82ca4d6e2b7871706fd4d66036806f223d4d5e05680af04f200ac22a535589260b3c05e535380da01ac7c0827d04f202b416682cf01220dec72e8e571ca21c449a8c6190c7226529a7c4c3022613d24a2c76b11e120ae4a7882b00e201ac22f89450cde19cc447883100d601bc9a7893c928b25144cc534f851e08144c753498e220de2895c205051d278626189df8ab213ba4a2c945105526be469888d08bd26b60b2931c928b1db4391807100d6250e478888b08bd20ae415867b12f920ae4c7806b00de20ac4a1893f0cee19c44ef894513574464102912b11a924fe4a1806b00de26b449f866d040a26ac147916d2231250e33c867f135920ae41589430cfe25f2415c72300d601bc102828f10624d24037806b040a0a3c41588cb223220b445b87790bf218ec32089951f22278433889ae92871c8c49f867112861db48a29118a69b0c2c1a7534b8ac63d32950c4c325414d2637b8774a68f150427753458aa246aa9a1c54d0a4943fe1c1837880c7018c000800f21fd41ae066906aa6831c5431a533f8bb619bc302533d867625c299dc71706a54ce6182838306f54cde8538152a2031234167865f0d8d1eee88087ba83c7078c11752b583ce4ad299ac74d0992168c29153338b4646ea998c7af0f494cbe0248122984b190431f8c24a65b0f94902532b8e4215fc61a8aeb199235243b783e5251d143629984b70a194ca639e87330e72356a993d1cd0bf2174c6605325819e0a74177532381fe470a990ccf507ca331203cc03100f14c7e2fe927b0da94c76261856ea63706f48dc53198e32408c98bc5e500590ede39783b70f11) (q (ReplayFast.packedGroup 6 0x1cdc344878899d733ac67c4dab8492094a698c3a706a10a4e12a829304a534563a2862e9a17322c3448c8299d71a246784cd58d0e1a4c6984c258d0e1a4c6794b778d0e1a4c5b64b71805a0c4c581c4cd0e312be63a190d691a7435c3d688d294eb28ec51e8a350d26237a512d18f11f1277639180ff27062ddc64049d9875a26d24dec725233d26d63d687a511a71c143c1405191a601424aec42b2669255e6128bf8926f14dc27548d3888e110c04588d312ae0e340cb81950ade134449b82ab03da01244ee4937926e034c0e8904292af234c221844702c6057c045838d12ba255c155495d926e0b9c821495783da08644ee4951a66e054249bc023016609fa469c4a101160e342218447087a05941349187240e06542b780f901d6050438787130e2e3d0496181b511a6017402f81d906a6400431c897f132e261c4c1893724023e4a49bc99b250e264a469c02d23960124155429781160e341328165230e06542b781410e1e1c5c7a084a925861eb494e81b500ba2562028c051052e234a497c68519ed234e2b7871309a224dc2238259087a234c62b89b51d25234e2238259087a26d44ec429780a224dc2b784d10e261c24223843d11a6255c14b84a1136a24ba329c5d50d26194a497c25916050a5e3b68259087a24bc22382970f6a096421e8951183e2dc40f68af8852f096421e8783052e2be44a84957926e15bc26887130e1e12d42238259087a255c4ae87af0f5626d439093830eda01ec8c087750d06216c3d48391212630a46d58a2492bb10f42b7870f04b21e8434187212301255e21e84470ade1c4c49b84d104b226d44a8c7212735234e02889370ade134438b87130e1e12d48dd8b2712a2234c80a895d0e42111c53a87b318ca323c4de8957160b07b430249cf9132240494d49b5983e26d44ee495d8f6a273a469c951164e1c5c389870f0e1212d43c1829714ea234c2508d0b12b929d680a89ce93bb09fc059802c939f2fdc6388a3718ca323c7e085310b0a03fc39c8391072e13945c9889106ae270644e81250a15254659387130e1e2544998839104b227724a8ca750f5a1eac4a889cf0f520b344e049cf939e25463908bf71916319463d8c8d261a1dbc399895094eb09643d2839113bb1c845fb876f05ea48d24e7c2cf138309fc4dac1ed11a5254646b8641274124de2b784d10e2e1c4c3878709096a46ec2238259087a0e1413492c30f06254439189370f6a1ebc3d989c1136a315a4e0c447087a26f44e0802d183e2c0a4e0c723160a26924dec997005a307c4aec723191e31944abcc8b18f632342998641162524de1348265088609644ae89c126f225744e087230722111c21e893712ae26d64e78c1f005a26d497b89bc939f4e0c67592f719dd255e67e8cdf19aa161439c8f26926f25744e08723088e10f48a28957183e048c016805d00be18e44ee8937139d277697b8da30baa27724abc7232706255c68a91af01fe29e497b8a74a35f1db49364d15a706344497b8d14a28b31c41c88fc1946e31949918c8e9a530d6450749c1888e10f46948c571d26307c4e04e938e464e02694c3a90f56111c21e937f1d26307c01689a1137e34a44934e938e464e0c63f807b146636ae29b8d298eda308e3918b6581fe45224aec7ad0886111c25490cf0e460e4421e895d005a307c5b2938318a632046368a3301fe2dde8e18c6096d329dc9918d1296cb315c5aacc8f18e228dc07f91c318c9258e54093231a39257602e80b112b30d4c1dd49518ade1c241c287830e2e4b0c1c8826909a21c4c8dd844704b210f46948c2312a21ecc5938b2d1652458434388d1123a1e2c397873916a925462238c23072210f44ac939712a2307c01649598e424c2c21e8959005a307c59088f31e4a232c4ae93830c9e2da43438b6492bb2ddc3c68b5092b325644b192f712b934b6468891d0f15308e3d58955087a2c9c9c1894d184600b2694c56f0e120e143c1826909a21c4c12c87b50f622c9c4aa8447087a4e0c5b88c239646307e20682270c112dc6091802d16233d449d44051893e0142582d2f713352c0e39193a295f3119430449e5950a03fc67f49cb91b6233a4aac71d0e422d2a497cb1d0e424dda376c689242d01460aa8443087a119c376805112aa43dc6d590151d262c844978c7506b20d345c6492f8f561ec449749558ef6110c2238955130e4e9a4abc76d270623c469491af1a59255612c843d164201ec638405180a23f02497c72304b231c4891876d1846451460f48d387fe182203dd39318d901463768259087a0e143c1871b0e4e014466d938319bd01461ba86ed0886115c140846512ae055400c805100ba017c4aa892f1396369407f807a8ddb15ac0aa844304b210f44698465274a43dc6d590151d26279458186ed09424a54582910115f22c4490c8b70a2e718541db4b7199f233ec67e8cf119aa18fc29a937a95f305543d5921918ad1bb65a38b0f15f22d2494a8b450baa4a1c6d188d50dda216c1b54af98f5a180c38a870d0bb20d5c57c4b0393ca4e942218dab1d264054232856b04b210f458184a1252a44045b88b110f6d2c16582915496e31c8487b87ab0c06173c38a870d22aa0d5c5b88da38eda45ca5b8cc65146e03fc5fb8c8f1b462e4a581c9e5274a110c6d58e93202a43dc232815504b210f49ba84a1252a) (ReplayFast.packedGroup 6 0x242447592b1111a22dc15d8461265a01dc03a81e51fde47b203dc051087a09644e5829700f6256464b936903f2116c52a41f993964dac9ab8f8103f1116e4f78a3f14a2081488a88cf11aa22dc418920508b60a3a64bc4ab192d4fae2b793898e121e0a4acc05100f64d5c9b589cb1f02503c0fcd36d070e05940ca80bb017211347b0856f032e3e340fc870f0282256203dc05113960a5c03d8c5704b210f49ca8c52a6d30144500848126d9434645b932c974b2b1c6658ba5040a1dac17990d097532b2c5d4820523cb0bcc18f5181891a02f2527c753269901ee03d805113960a5c7c0825913ba10f48c08a3702ca293a8c0c7212706368c8c08a330b9e1754341816518f218e4684c70f0add01ee02889cb052e096421e87211a1201ec55b8c8f188e31ec102876b00ee3cbe798828e80f71c8421e876d27062acc621807700f6293e2b789d987ae4d824dac7211369272e013802926d126d65488b63166e0f944b1c077121222342304297a6d64e7c22a8b051ec101461c2805127d60a5c3d689b513b244f438487050ade1e841ba816523ca25fc2bf8926852f4fac0288385052e4d6c0b284a512c626ce4d98c5092c715dc2bf84a514610a5e9f5844300a20a5c5278963136715ec5164963949e4fac4b18385137a12946714963949e4fac02883850952110c3b8877312c61ed4797856f12fe4e224b1c26904ca096422184471b1a10f467289b31682337c39780bd005a4e244b1856f074e12d43898bad183e0bcc66d85d313964452527c0510afe15dc9f583850952110c14b8a310f6a3cbc2b78927271129065208c97147e15e45274c978af6160464b4a418afa15dc2bf8a40a82f011404753eba7d60144a0ad40f2821504e52c85811941504661e85811459503e2be857f1455503662d940ba7822c72a04c843063d501e45d88bd108e22649fcd3f9063d501617482a2a80734a44fe540196562c845918b1b164a14dc1f2863d144a4a9a9ffc63d254d4ff6174821b05454fe638084e880f7055492c405180f601449f5838527f14fee068808ea7f30ba415182a7043212bc04753f7913213aa9fac73318d54fce1ac8b98a7df1a4c95853ed87b217aa9cbc359170d4e4e174825680f701ec5b0c2e916c14e1610d8604a30f4a0c3014d8d89a205ac2b74b618436095a530c52f0a66298426493a880f709641c2843d00f61eb469389bd13562d846c69395230e323290cc845108e22643ba86f909d1461e9ca937c9b1b26ac5b08d8d18f52d869cb872127da2d82693c3a90e9e1e925b0cb631e822d8203dc259087a4fbc391807b27092da617482aa80f701ec26493ef0e46096402889dd27d610f45b493951a4e14bc29187050e8e44f43da8c8f0ed6461c1f291999212223422e5187999214dc6574d27a72a311c1f293930e4613ac44c89090ed6323a5b4c07b09924fbc12c805113ba4fac21e8b690a5e148c38287470ea244f43da8d8d1a9214dc6934d8d8e463d0463c4b6998f61c8c3b68da312121bf444c84e501fe486203dd3ef0e46096421e9385070a26f49f7872304b201449f5843d00f64e546c68b691ac22a046648d1d0ed603fc1f284b7230d2da62558b689b1b4e543918c65146e323c25b80ff0ed645225b2d19909d501ee9f7825900a24fac21e93f30f6a01ec5b2852f0b9a03542408d8d27112d9663d876d0e46318451984b716c94fce63d872304b21db490c80ff18c249b4636407b80f6258a9f7c43d04b24fbc9cb53f18a9a148a9f7c7211a132c8c9c18b2696ab1d443174a758616479a4eec3d1091211524b1c56f0e2e4b0a03dc385137a096402893eb087a0e441ba856f23761c24387871307ae44f422a87b5091212349f787230c5e4e144b18b5500f614dc4ee8a75146618f451a496392c633b49ca8c5696d314dc2998d09270634124b1cb691ac2258c69c4b698e464e0c64a8b691a5529d6391938516aa01ec4ee8a74a7df096459193eda72a2c9a9f5c38502ca15bc9ad84d107ae09a422a8f6116230214087819680a30e14028935d1621479624682d523c94d269a487a4a7671cbc39b8d44962301441c2935b094a4ecc00c8da516214ece0288443070a4d6c0b4816b088e41049d9820b05454fa63b685d327cf3d742fc53b3a08200b404482a6a5631db42e992b0a3cb41048f280bc92cb25949d989e2a7cb1e1c4d353e3828214929f0c74d0e314f7e0ff831ea7bb173c30153db916e48129ecd1c50b6d4f5e0839062a7ab02e41dd53d38b723dee7bd875ea7a31c7438f8b66a79f43a42e653cd8f56369a9e5c4c3278d4f264d0835912d136366c689618e3a1c8c4b053c78ab23eaa9e2c68518a94f0e1668fd8a7830d645c453bf896e236a9dec73517254eee39287b30f054ee6389862ea76f132c01653b589d6138c18e84d8a7671c8c9c18c80a76304dc9a153af83a202f29d6c2410c65450e47c8901112622bc8a153ab8f5e4aa29d4c7510a454e9e3a38522a74b13a49d1c89911754e7e1ec83cb0c052c160fd8b04a73b1d4c1a7539b899a00b29c9c0ff146d4e3631f92a6a7031c4c3868522a6ff0ffc94a537b87ba180a9bbc6890c7e237a99bc70109c94bde1ac8b94a46b190436a52198e464e0c5195201913213a28d7c5d10c76492a8cfc21b0c15461e8cc84e8a28b23347e0c8e30da53d062ea8da29d27)))) (q (q (ReplayFast.packedGroup 6 0x22e444c8f8b063e1bfc38085f909ca14bc3ae8f4d1991231e07f857f15d9223e07f857f15422b1a412c57f261626d212ec57f0e4232e46a58ae300ee4ada004c0510cea19e433b943b104a09742be8009087a4e9a412c25d00121a6e03b857d0eda1c8421e894284bb014433c86772876097433b8a2a84bb281400480510cee19d43c08779087a0974621820501fe15fc3b68721270624244758259100e22647c5935b26d60c7c0aa870105e21bd40bc84e506f2071c29783911e9a173479385b51965097633b86750cf21de465f80ff0afe1db43908ba9121223ac44c8f8b26d5002602886790cee50ec004825c89734fdc45d425d80a219e44f5400993da27c41f2857d00a219e433b943b140a250430689230d9e0d7c21e80ff111e01d44a483e50afa174c3b68721256223c49c1890909721a6c45c8899001209742fb84eb104a231c873494993e210f4028857d13da0f94502888f00ea03fc33c892306be252425cc3e50afa1db439092b111e24e0c48482bb1172226425c49f180a219e433b8aaa93db014433c8675156525063b68721124619e43bc843d1586174c4f683e5128227cc4fc873713de233c45b85f70c7a27dca10876113d227c417993be92830f942be867906be10f407f888f00ea2b141f2857d0eda1c8495888f12706242434d8693117222644a084b9a65a13a410191ed097212ec8094ac58cf22af24f6c7210cee19e45628acb13da1a4c2bf92b095871db439086770cea19e45618ae715c215f47f74a058eda014433c8677287619d421e9441140a50dc33b8b1a940b2ccc50280770afa1c844a1544180a250fe33c8a8aa87b16143c4543b83f24d7aa1cc57d11e150de2be8cb6a86b19dc4ee93aca86705a41d6856f0e1e1e92a18cabb285f0d6454b542d8aee285a39fc2f30e7e1f1a9f7c53716b1452e3058605081a452a568cacf27de2b42a15c3870886059464b856f0e261c5c7b9837b0c120b342348279032a5064011929ca853180c305838702ca509e38a8f72a84b0c2ca11c75306a5507e448889d0672142a936c72124da2e2a7d0c7471f415076264928aa4831c84920541b8aee28c29f5c38702ca4faaa0cc08103ae0652a08c8eb1f16225499bd337063d503e2648ba58eaa04dc2934051894201425b1d1d50f152cde17682e501792a463a889cb8856148a469cf8126990a5e264852280f71d0c3d0405180f64da402882970f5a349c5c483591eee316a14bd369163a0146028807b11a60a5c51b843d11a628cc515857d1395234e1c38c9711a64db214bc07b00a20a5c5488b3696a3118494985fa966f03fc2bf843d188e2adc63d8aed80ee2e9254cc3e500ee223a548c05100f60a5c3d68d27087a2a442bf87210f5a2a644e592b10d061e843a18c4a95333ddc63f4a918eda03fc2bf87210eea2424423889906b22a649b5938e852f26ac3d6843d052e29ee2bf8b3715222d8c5b583e500ee17442308889116e22542fb863d16ea1d943b0852f1e322d4214bc35f087a15fc58d8297164501ee53d807b15da325ca084aed992e503a53dc07b192e29ec5168a7b18ae4da453d8051087a4d74a0c872315da1c8c21e876d11e223444f7941b1212223462992b10d0628fc4ee8c9b283a3282a0dc9dd087a2b3c56a8ad125621d14341941b0c5d50663b68a8d165e2d0c03b871f12854d76556907b8eda1c74484888d147e30f254dc35915352bb63b68909111a328c51f8ad694f701ec64b8aed26ba28da530c3e514c22a04390890911d6226445b85fb0dfa17442718a7b0a5e41ea530c76b0e4224244758f5f113222dc31e85fb14f61bf453084e2a6bb4da4028807b15da10f464b935d274f1db45158cb714654d7664b89ea996f0f94390890911d64e0c44688b708c20a1c9964c97870e4d72576d36900a232dc64b89dd087a506407f872113ba10f45638aed00ee2e946a592b78ed6250a5d2c721040a0f9490c8461063e222c37d88f095db32e46648ba50e4a0c2c3a4848108aa2b661eb92b6958f1c845638ae315da2bac1f2876b1212226427584e90a5e12d425b93a715b150663908aa1188e01dc647876b1212223423083e518f52a8607f8721158e2b8c57683e50ed624241ac8899154213ac274852f0a6612d49458ad8992f1c849858c97152132de65b9369a73e4d827f7c8f111a227ba65bcfef00f6014465b488f81fe1184444888f112a2024274912d096a05542b74cb7a6d25064390876d1212223407f843d283e28fc390876d11e2234448488990eea211c4ee843d175227bc65b820525620c7c341870105e61394240852f08aa3d341ec8cc5174e1d4c3174cb7997a3e4465b4ba98eda1dd44238ccf197e2ea4a10c7490ec5507e3bd87b126b6055492c807718955066a0c87210eda23c4468843d283e272c5738ae513de3e4457049cb8e42272aa0fc76d11e223444ee843d15862b2c56492b113de1a0c562941d9a2a506e1ec9360a8331ec455d4a998e422a629b4c43d26d203fc390876d0eea211c484889926d6223421e8a3f1885341629985371a094dae390820527d20c7c380875d09c92a6654e89cb15314da63908aab1566272e1f289ca9fdf01443b687211516325e484888d087a2c6c51fc07708bd27be2ea86930c95272e3b6919892b30f9403b846088b71ec47c842978e424e0c1f2876d0e42) (q (ReplayFast.packedGroup 6 0x2d1c2bb853724dd52861c39437032a4a6405680af1f1a42d49ab9074968f4c2c5978b47169a2d242bc94a0a95f1e3c59054ab8d0e1cec3c4526d91ae24643c44be186b22f823c7c72328e650a40b2926d29561e3c9998c5b0aee3234634876d0a62235c4558165070e47e42db81c70b0606549ad93570ae11e3ea14947329364ee42c18c5b0aee52c446b8919192a323464886870f1e0e44a5754b387763e32a58c76b0eda3582a55d26d18e9526e0b28387295550fe2458454a4db0594a398387287e4ccc9fb949b278214dc2bb872306b24df43b691f9038e064c07c926ca9370e1ca1f8165293550fe391942928e64ee42c1943f295e0e44a5885770a6e241c647876d1fb952c6a53890718b952be1c3816529563e34a52c0ad017612caa1fd4a5188215f463b8165070e241c1c8837b061650faa56c0f9292152aea408675232e523420383f50e2e0c441898f6108aa15ca9dcc165277215c2a54c76d11ad529e2bc8c3ca94b51cc6285203a886480c9c654a38bb25262a50c68711e63c94971549fa91a509c18883132505524e3a89492a93b1764303549ba7ee50faa4cc42b16a9525e3a99492a92b19d49765493885618d2a48c193032e0334048548f8de64902a46d4811ee61812a45c2210c1552262d19206a90f0fe430454858e6a1cc45d854838e761e2aa14c3ff2851520638a85df1ee133de3988cf6a85319eca14547f891616baa3ec4b7248124de2bb8936a8f7518c1bc5479804607f413780bca8ef477c0a854758e5e1cd43988bdea8e7100c9a754718baa1a14326546f8e6a1ccc57d546d8c6a18bc11f86c8a8d71de43015469884a18caa33d1df029151961bd946386220c4c016546186160ea43a788d2a8bf1cd43998b8aa8bb0b0c13c545b8442181aa2cc7330e6a2eeaa2bc7790f4551562bc8fdca8a70f2c22a54518d0e4b8aa27c7270622177c38c534789824d1a7f5c0551fd5475e2ea869323ae485aa26c5850a6a4f64971544b8ea609042ec8630a8931a247bf54478ef21d8aa22c7490ab61d9aa13c603284e182aa21c6890c7e1b4aa20cc75287f0d645c6543b880632daa1bc0b703863e329bfc67b26fd50d6393867b2571332e12c8ccaa863161429a83b6a8571a1c32586f10f154fde18583a906f54f5618583a906f14f1e2b18f52a77f1d1c3b353b9992e07e433d942a9b1701dc6c55319805a0c4498c53a79eee32329c1c2051ebd4dae2e890ff116622e479288bf11fe3a4c95284ff271901ee3d5807aa6cf03e42ad9194a6bf200c4048f8b0eea4d7637d831ea56f19e489e52ad88062782934c6750c1532fe1028cbea4cf3e2c8f6c6ff063d234e4698378a2a71d4c2f28718a0f7010c067808c9efb1c4c3878f7c9ee30dfc7b8837aa02702ec9ea4fef9e6a1d7a7bec2450c7136a638e901099970e441be4cc78e2a0de265fc8eb15c73e2c45b831f15c617ea570cae118e932e62ef820f0c0932de33a929497531cbc3988cc695db1d4438c40098012130c9e38aec966708ec2f281fc95f315648a94aed8012130c2ac84ef15cf0f2c9b04ae387ba03e427a4ae18af628ea568c30b074a0de2563cac7149615e45374ac78b0215ec6594aa1954215e42bd8a42958b2b0c620858114612b0e2bc857b14552a86655858114cd2a6e2618a99809a012427a4a7b8cea4e7a539c69313de3f0c90b4a618e4a0c2c3a48718949f081456a4a479efa4a6a503d3b90a4528164f78fc3129127e6179926893ef4a7c4fad267117527ce1f28c4a93e30f9455545ef8bde3cf24f6c3e5248126d607c831e92db242479e8899063613924a4c6930e6e1e224a1c3e5231d248e1208a4e911f0c6c79e469b91d622dc18d84d91e79097610293e880a31c14383862e801310f402887790efa19e433b800904ba349c34d89411246223c4b68a00924736a45a3488f98b630f42c0935c84bb002462b80510cf219dca1d800904ba28b2412c5071c89097644788250eda1c8c0288009087a248c12e86771879248e39186770cea19e43bc843d15ae2afc56a85811f222b42447c825001201443b687230cee10f4447825d1879231e45b91cc911f19e433a8677111e1c8c21e8ad7157e16049588ad10d0650d454d488f887a3264567858120f5209602886790cee50ec0048675087a4c2c5008b430e3e2a34597825d80ee16044a1400980a219dc33a86790efa1de421e80091356349c34d894104ba223c51b937d199235244128aea911f29ec503425d80a219e433b800912821de43be869b04ba223c46386770cea10f44918a771292292a491c677087a248c51589498eda50da4a0d35f26da12349b349238ef2349c33a938e918f19e455d87791a4e19e4a17488f8cee19d433c843d15161db4591943716351a6e3a18da715f21e8422a92b307ae15bc1b9871884bb15fc3b680510ef2002469389ab0e4219dc33a86790f0210f412e80ff11e6242447588cb11323e2c447869b255a368c32582590d064d6c3d081550e864964621828726d60c7c1798ba6911f15fc693872115664ac434187a10e8650c212ec57f0eda19dc33a943f164632dc58d400980a219dc4ee86750cf210f4a1d800904ba2a0c5398a0713ea291c3b582050afa298212ec6770cea19e43bc825c904b15fc54c425d8afe1c8412e882501fe223c10288c719961dac478890911d6) (ReplayFast.packedGroup 6 0x3ac38c552581de1c62a7ec72f29f9548e187834eaa4306dc2d753af83ae4ebaa8fc195028e065aa8ece2b00f23a22a8dcb87072e2faaa8cc05b01620ee41a6551789a215baa8ac7311a354d6e1c685db0ce609b4332816526b60df416a879f038642d2a89c4cf08a9009600c802500be104421d53f5a5364fd43af55118e5e1ccc691550fa3be064aa86c1650ae5542e39b8d18aa1302b405583ba97c32ba41028b6e96e72f845b955058856151c21d5503858e0eeaa74d37d164d533e3b5876d19f952cea008328a8f351e4a5981f90e160e1c3da878329d21c5ca819504a96751e43858387299e1a043c181f90f5e0c2c38b838702ca453c2b985950b22171c22a81952966007c0568090a99f1c5ca8194ceaa0f53f464a54cf86161c5c0fc838702ca453c2b98595296602cca675503aa0607e2a82c30b0e2e07e41c38165229e1654a5980ad03b24a62a81c593229d481e2c79206aa032bbc1028b789f8322d47e05437870e0574a1b54ff8e72531c3c454fd8e721cec5e1455d8e8a15723e0c7490ab90c0618087c08abb1ecc2ae54fb9f9243faa7cc3ab0d661e8a4fcd0ff190d129e31d868513f1125e2538497017953de29a8cd0a9e74e3c59154d98226498a0fcd47929b23e5c0fc4cbf8e3e32faa6cd4790e2e0e1c0b281f929b2453c2b985a7022653caa7ac091032953ce27a819708d24dbaa78c7510e324c5e2f19316a9df179411d8634a9db05941bd54eb87ee13d2a63c8a30a1552d629a8b1ea95704941a65479870e05947b9837f1f02094a93bd27711ed50662a09170a803083410e802ca7e71d4c12085e3084a18d29f4d3f316594ef61dd923185aa0b4431941f982ca07e41c387170e220c2ca6c914f0ae616842d294b3016602b4a67845513ba007ca488091032a051c91853978eaa3e9a3c7c3e509724cb212ec68729563f0c32641f983f21e3c12e94bb070e2c8c1ac9461171d07e612e878f03f231fa98acfc923990976a44825ca61b1eb435589ab21661b9a4fcc71f11ae23cc9f488e311961b5414194cc84bb52d412e81f918a231d45588c7118be2c84102930d0e663cd431e864118de31cc7d683a9171a27e4179883ca5ef081456d49f9a85e128498a425d870e05949fb947929d614dc2bb94b50e3e07e43c7825d298e4bdc98a8aaf156e2a5c5558733096e1db42e989f8a62b08149cb937d21a31c7c3b690d0a5ef2534a008fad13560eb41d585a725df12bc05e425d870e05949fb85370aee1c7ca0c825d155e2adc54b8ab90e6612dc3b685d305e61904977875e84bb15dc38f820525ee190498a825d277950661c3816527ee1c7c5938b2928de2c7c3b685d30c8212dc3af89f711f22c6c47682f1283153aea3c8577296a1c7c0fc8c69191a2cac98684b70eda174c92088eb07ca538c6258b9706165062a63c7ad29d21c2ca0c547983f252d4a75541982ca531c1c38f7306fe0dec7b88f81075a07eca0c9478a9d7316c6278b1d155a315c9868733040a3cd431e864118aa31647d683a927813cd63af8f3524ad53a633b92b8a9cf1eb485c48d38616234a41ec5d30eda1c7c25b87c7116620f490284e1063d53960438198a99f05941c38447299e518a69ac8b721fd335666a8d351a7d51f6298947ca9c70bcc3a088daa38f471c7ad54e183fe0ca25a3c747168d537e2b18766a9bb044c2ad84f09a5b34b4a6654db8cee26f2a66c5d30c9948c60a08528928348c47b841f982ca3ddc1c394cd03f21d1c90384c90a9616842b989dd08aa14a400f94910282466c0ca41f982ca0e1ca6c87171ee20dfc1bd801d00460b344a0816503f215c2a6cc165070e453c2b9943728fd535e2bb8c52a9ab1db47ae929ea9a7081496f828f106222f2a66c563299a53463a48766a99b0e1c0b28f77299e158ca668747240e13242d28eef0ae646b42239462a99f043c0438196a99b3ddc1c38165299a1c5c8d681d1286e06542338570a99b05941c38573229e110ca1b85aea99749ec36c524791e2174c92354c987fa4d3aa63c5a7088615c2a62c5ab084e149281ac4952069415602f9054a1a34344475548da1c210c2a13c71f27d127de1f289f6a7730f748cb478f8f1e5234a3994b5163925068cd910b03291e3e3c794b5291a2c82456c0af0b5d1e3e0b29427296a1e3ca4693b9115a14bc3b248ad870e059439393f726661eac3c189410b0615dc57a8b1f0e8212dc2db88ab115a224c45084e30a120f742098563087552d61c38165296925060b289410ae152d618294b4a9871d2c3d154c1817212caa5fc21f1ec552f626593e0a9770c1489254b9843e181aa5bc4cb0e3152be44a94af09c952d67b98f62a95f03e4195548d862e52327cdcf9b0b6d52862c28e92a91b1e3c7bb93b8a853011c0cb53b98f1e0e1c0b293b90b0650dc773948d235a1c44a14548d82ca0e1c3c7830b0e92511ca46549f9192190a8d6c37f235a0deaa40c4070c0d50a6a23949e996315f46584d358d0a34d2a13c67b070e0ffca13536d85860de25a3c54b0ecd1e3e3c78b2b28e60e1c0b294290f1e5204a578b472666526c58e853726da160c2db8b1f115612dc44984e509c603e41ee9491032e0114303536d870e05949ad857126da250405a949ea93715e42bb8b2e968f52bca3981652852526c3c787272772160c4aa83870f6e1e0ca5081c72616))) (q (ReplayFast.packedGroup 6 0x197c9bc49718ce6176c9c2496f8bb6199249cc6a50dcd226e33785db236900c60188933134100c64a689830062258402e805b06b225a41a98717113520063528664806324cc4a6803112c2261c4dc805d00b626844bf835912d20d4c1788939038e052407c88011f2524e696989750ede15dc39191f892673ddc01849258ab61d9244dc55900b6054489a8f5083171f4c7f44031806225844a680b300ba016c1ac896903165462400c05d1136211c18f81ff04a514162f09102806300c44d0418b86160d4a018c56300b6053c01889a4816b1c5c1bd4031816a02c42d78987004200642828123130616147128ee71372016c755805d1dd2054419d817f03163b2c74380c100624022282c0b5016216bc9bb89831dce130c4c3850512de44d449c45058e72130c2b7815501f2017c02e805b0a6a3c4c7748eab0a0a25c4492857b02a2071c0bc88010b71249602e8ee900be3c4c74f84c30ade02c402d8021226a05b4499942512494dde9e4898692df05bc02d8f5102a125864b087592c2d25869bb898712c2585c29a8537129a260c4bf87550ea21d344b751178e221c3c0b2914f070e445a9bbd3772c2f261c4d08ee70e861d1c4d293c98b0a260a9bbc94d26ee261c3ac9617130616144d2874f2791585e3aa93c8a6ef261c38e805d00b625341ac89690ea61d3c1a68993134a0e443b58fa526ee24644cd84a112f615e446b561581b612fc2855613870e0deab08c20521fd583e2bc85b6ac1b4adc0fc560b85ea0da2b04c5592329581e16c824ca2e712dc2844e9f8c3245ca4b8c9711f4a0ceca6349738806465a4b8c05d00b60ce419b8e9e92df261c1ac897112e61dac2a28f97124a15ec8d583dd080625bc2e8863d249558162bf84eaac07017402d87150e1a0d4ab00c76f05ea1f1a3e5c7cb0ebd57fe3d692bcabfb53340ff8259054557ee3528e6eabf3224c78c5121870a4482893d10304da331a881c673224d274e1e09102937313e44df89b90a62274a963c2cf24664b1aafbc3891f31472639b91c88747069c1d1481d86762072a9ec66d2a7953e63d694f8a1eb022c87a5533871654ca60fc67f183d57d633e919ea2d319ec8b45227870a489a94bc671252d446e2bc911a9b4f1eac6d355ad8cfa56b28c4c383231130de3b58c36a7a31c8c9e852758eda49d27efc0551fbd48860369220abe756540fc55f18e3e235a8e2c5b7238a3d6aaf7c2e9042e095a91ec71f2479369e3a187a105aa369aaf6c389042e0ca2af5c74b0d821e8aaf4c54911dd579e3018cb9250557961c48782abc704fc184832aabc3035480155df83fe17f2aeec55509e144ee358913aabb7085c7b155d98c7e36a2aebc4430ad957561649210a8b704dc2a6814ea7bb23ac44a84e524820c6c1ee93dd1e794b3e187830d0ea64b3c2ec93f32506516caa34915922a4a6aae9c0b701721b22ae8c13b25d5573eaa39554ab9b04bc1a94ba5826e2e9438b9178885f10bc3568b54ab970b9412a95c985a61b9aae3c70f0e2203daae2c675081a522a1fdc5dd07f6180aae1d5750ae55106a208b20ab8304cc0a85467a8ce0642adfc34d04961814adec7150e1a0d42addc23903f956e611e83b8ab6f1524975550b8e5e542aadac6290e3156ce0e183b8ab631d4c31a5563a8c6558aad7c13502a14a262079288aac73c8cab1802cab5b177c1098604ab5712dca7f55a9836a0642ad3c5df1db15696016816128c9568e26583daab430c2c9cb54b78eaa52daa8ad3292a29567e15482ab05c609faacec11303b215542e681910ace13c2aabc2292aad566e0da91aca247096c891559984b60a2aacbc58f237556561c39174ab27044c9404c378ede1db461b559187f6131427a553d8d461992581c75116053bc63bd81989db73b6c671857919413b6e2bb857d19653b6633a8604996b54f4672857d196939de0e1837a9ce71dec3734e659cca3bc473b82871db539967328283051239ca732ce65050a3b62ac7d5472545563655685771561562e83985712b1312142d755878aee16f2a53c577294d56160b18196ab07058ca8b5581858609ea951c4c9254555fe16182c90cc955f61618276aaf7096c1b35579809a180aabbc1ed04f955d61e5802caae7036c0944b7596ea2a4aab8c717065525563918954aa174ca4a8555578716555a8ffceef23fd55be38a9124a8ff51fc2b9556d85aa1b32aacd55915e155ae2839220aad30c0c951556789a2058cab3943f0ae5559e2b6856f08aa058c7b0556582be15baab1d53702160e1c0b080f7028a064aaabcf432a9a555aab0c7532a8e1c62aafc2f5246d55761a9955b81e21c625bacb1704b62dd2aaccd6104b630eaaabc109065555563aa8b02aaa7181438a8328aaa319a43548276aa9f0424016554d860e0c24016528987160fec9445547861a551a803c047200d552e0e08150aa9304bc0a55547861e00b23c4c7890e6e321a944c11f251155165fd8397172d40161a99005069d550e0b18572a00b0b348025289a5120cbc183802caa832e4c3498b90aa7f30d43498c2eaa7b15dc2bc8ca2aa77057c0e8819282b7056c08181d1032154e63aa84cd061e1c62a9bcf23005a042c27841c583a20712a9ac137069954ce0888330aa631c5c1a7552f8e46448a031c05900c554b63ab8718aa572fb41cb8b88aa5304f48be552781d2) (q (ReplayFast.packedGroup 6 0x5b5615480cf011d5a0e1c482170545593638e863f11cd572e2a68152a5df0f9494f524b85aa1992846c48d211937666ec8b4a9f9307fc12b4e03a1fe18740ff8df9845a09326f2c359171537661f28b3a9b73109c2944db5a07a18c2463c31d118e23aa4dfcfc90bed018e29780f900c6054a38dd05100cd14e621d84df81a211b47f144dd88663792031c0f90e4a1ca4395853928b650349778063006635fa031d2ef1afe14bc97789bf00c614e426e84df00ce1f34437871a92a70924126471b9bca4bec6f880d509663aac2328df889bb137407c85390a5e5b9226ec0f90a72516c297806325de1c1439287290e561c24291842b281a1c9439584df09ba1c6c29b94408e3735a4392871b190e254c496c5d1249514e63948c4f00c61c9462f853718d1018e03181d90b1e5b52031c92d055a076429784ad25de1c14384849f0a7210cc7f18d7f1be2367c701852308f6030403181a9035a06bc6dc8db51bb243dc1d291de8a734bbc29c84df1bc914e62d892ef0a7222943e98de51afe00fc033492d8a5e07640ea8f292dc624b24dfc4ab137d55ce07f8a64938b16ac86b49bfa5de12bc24e8d7f0066019c3e687eb2c9a572cab9852f0e4a1ca405e9683137e2712ab9c19b036655cc6da55cb8eee1df4ae5564d8a5e5932b6ec7050e1206dc0d98526ad075b8c24e80bca5df5a0c383870525de5b74215823f0c695b7639296dd0eba321ab6ec75d2db95b7e1698254adbb4bbc4a9863b0eee1c943be96dd05a60b143738c90adbb1c9412a82e51921591635986e6a5df14bcb4192fb0eba4bba97dc7050e12109c2428522a5df14bcb4196e301f21c9c39287290e564bbc6768b6701fe29dc9d7814b026a5b72977c52f2d065b8c07c87050e124becb2292ef0856149c0a581b70e4a02f49d784af2dbd4bbe2979645084e10acb7181350a3e4bbab22d6e301f21c1c38287250e1214a42918135090a5b745aa96452dbd4bee29796832dc64becb7056e38e0a1c2402d805f0a515b8629787050e125b8424896e70a4e04d4977d6e925de5b8ab74c7050a5e1c24293813501f21dfc39296e90c7602f406a80d1095e066454256e98e0a14bc3848527026a03e43bf872514fa02f49d780d103315b9eb7080f92dcb147c0a756dfadbe5b8e39287290e565b8c31d8cff01fe2de2b71c7250e521cac67a80ff16dd5b8638287090a46121438487050a4659142d186caadbf29f431d8a84adbb4ebcb6e52fbad0614bc3848705085614a409a870725f603e4af08152adbb1dfc0cc80d101795a0e3929682adb70b9411e8254adb30b4c05e56d78d5e57824d8c6af0dcd254e392872718fd24b6394872b136224b407f8952adab1ca43958c4f163e03fc51756d384b60daab68c73b0ed60e5c92156cf8ce65b362f08664ad971a1436956c98bc21ad433256c780fe0aaa9bbc2d926ed5b163948f3ead870ea449156c18ae65afe98d856ca4e71a0c93956bda31e4e82b5dc2691ed15ae635a862ead6f4b3c1a756b584365ace33e8604ad63102427755cfab9e00b2aeac4932ba95abea6585fcad5b112c9b156ab8e9a16b43d256a98926122c8824e77837a39dab53c74b0d6a18c2b52cab51906096c5fa56a38f020652812d0252cf94f5e261830b02d64f5ab50c4c12d3f1d5409b8528ad3b1ca43c154c78e72531c7ad569b896e1ce43c685850a62531ab4cc045233545462609150ad2f496c29f804b09dd5a561cb82fb06cd5a4e343864caa7b1784a9e56918cf6182ab47c0e701d615bab46c63b0d121cdc7bf568b8d464412b44c2cf2bc15a1e3958718ad0b111c1ed55318e1e54c2b41c75d18d158ce3a894ef2c6600b2a15cc8917ea0e5c5c8536588fa4d92375c6c30d8e124c3d2464b8eda5a0c468864b28561bac7f85683923a23c4374878aad0303542e6567f8e4215fc46b567d806a3fa2b3dc2d50d9159e62ed866f2afe415ab3bd23304ed59d60dd837521c959ce9198f82a04b409416d4e9783423a5ab38c3c508ea1062b37c0f1027d59b621e856cacd70bec1b45669837a05b2b33c06f00da394ab32c2af05bd598e33e8602acc312241e88430acbf443c20c965d801e00547ce565bac5215cc2b786072cb30f2ca1f496f8cde25bab2bc47f0d4159562258572aca7164c2b756518b2212042b6564f970e0d6458d564d81f2054ab25c13702a1592608c8330ac8f0b4c36256458a4614a40e092eeac87013411556418af649bab1fc7790c0958f6aa6802d020a0caab1dc383065d58e610f85d92c6f0ca4b1ac7810c0958ce2f1842d0c69273e25b8533139e1392b18c6412c5f1c7c91f86f10dde4f9ab16c11909e90f3e33a821f19723d14302832d079e012c082802cac57047c8ee56298e2615bc2b983d9287d589e12c8666ac4b1d342d187a0ac471c5c3888526ac4324743e486d6ac3f1784318536b8c7e4daab0ec2592125586e1c8822d069d5866462891cabfb087c86a551988a615b2a12c2d3049d4f2626685289fc31bb47f090fea70b3c8412753778ba622e446895fd0bf145168a2864aa5a70134aba51a588ce4692923c8ab0b6d46d62d190f8a11f1c7c9234f5180b65194076802c9e2709cc13281f89dd306c406a8fe49dcf06c40b6401790f2005a765c2cb01793aae23a83c5082d3a7e13d827703f6198a743c1a5025138960d6908e9373) (ReplayFast.packedGroup 6 0x140471f9221886e390a829c06d2442414c28080371c8610d621a8e3caf1b017c05e82d1058e38d4bbad7751c715e2e307871b083920960f98e3703d638cc011978b0c5608244128e3eaf1713e401597871c7e141c2818e451c86070cbc057898c565e1e2488430af0b06fc09f5783814a026415680d7207a240c24384811c7e3924720860f078a217c704577f849638cabbdc0d320c95bee0a28e30adb312443635689867238b2b3ec0691c71436e12590db1c654e2e1b281589ddb06ac02a833d00163fdc7fe8819002208d2005c00b001a3bb28f1c19f034238b41a28e3a841338240f281ff0c5638fc723860d017e02bc01a8fe9221a1f343e78e411042035c4088e390506478c10486472dfe0f2c2328454a113183c7235085817a02fcbb650518cbe15ca48bc64704fd004e009801502521fc4118441790ea21dc7b28fc70252004411840619c8a105c27f8e43028a38c40d18fd307420ccc02980bf00c238ec1a28e35122e22c4006822e922f02bc05580a9208d01860d1885d074204bc1998053017e02ac030891701ae38e2030c06d013a0004717839d00c20d7c0b7816c882f0e8443780d502a6105c1e084391c79245e0d082b31161217e20c9051204d16fe03782b91fed0e86099805b066611cc70483a12efa16fc71f847d2ef63924b6c8e348b7f016c09b83a12efa382404d847302660ccc2df96612112390471e84791f9e02f472487cd05a60b3c7e98e351f7a38da2dfc05b0742054c704809b02660ccc2df8e4908f211fc7208e4510be442c1238e348b7f1834b44862b1c6e38d484292b48743382423981370266016c6c284371c7e5dfc23d847508fa39147208e490b7e0e842d78e350e9e1e4c2b2834305a61c6405e92b30cb6188c25486ea90bf08b419981372f0639141d08e3f2cc210ccbc28753271638f4318967d2df50e8605180a508e604dc09983332efe38ecbc38e3102a616fc2d787850742217c3e88819122d5e1e02d80d52ef55e1619981372f063914239813300b6598421b977d02a602f42e286c10b5d5e0e04d80a508fe11ec7248e3f2cc2183431584331c1238d471e8fcf1f9608ca823c2b1056e38e48238e36af03121c3cf85bf0b5d5dfe09b813300b611cc23d847d1c8a39243cf8f570b5e16fcbbec0d502a55dee04d80a508e611f472480bd059e38dc0f39085045d59f619983451c6a054c02d809b08e6382401b8fe90f9a3f4c7de8e3701aa4a728f7d02323dd00be02e8d852cfa3fa4719802f03d600dc01690231c795de630a8e46aeef051472148259eae2092b95c2b31c754bce3d692b6a5970f14487887f1fe647828ecc13306a13e7603792f29ed70afc9b24ae788ca2b9a432c5691c811a767f48e0885bb1b4430882b105ba01bc036800d1c6e38bc7b5823106ea0b34140881f04f62194323869c85bb0ac402b8f9d0fca4b2c16e81e103ce22a471982811c6e1a744e491d91f06191c1b88f70a1bb184486e972aaeeb0b641168254a1bb000400690dcaee71f348135771903a38b2bb7c0972edb409c7045039a07238b2bb5c7850b5d42a68548230a05f21dc3ea902f23c15da61c6807f03315d9e278913523715d9605e90d7890a435abb1c2ed04ad5d7e3a787ad07520e0c3d186a511a504f631582d3092204f4baf84312cc200ac1ea824921320ec4366508f84b6423abb0c2fb246d5a0e33c82e92d055d7e09e81bf036a5d762a68150aeb731b429b8c52aeb32e3c1cb8bf2aeaf2a5c552839715795d5628c851d1f5104f6315813d2cc2153409a8151036e06c48dd5753aa8a3252ba8d5452a5614dcba7cb8d072e2fc2ba6cc5d18ee14dc64a574b836206e40a85723870a5c8aba4c6c504ad5d1e29b80ff14615d1662d8a3b01fe2caaba1caad156214dc55d5741aa8e45e2b9fc135029d5cf63aa8526ae771eb4b55413d8c560b4c248813d08620f5484c86cd0f5a04f431582d3092210c401582490d9a1d3cb9cc5a90f4904f631582d3092204f43bc866d2d561b3209ec62b05a61244b9c87ad02795ce631582d309225aac09ec6cd0cd21c540fb8249027a45e2b9bc3c123c15cd69908d44ae6714c462d40db81b63f7ab98c59d21ad1f7606087dcae5f010c091572d8096048ab95c2bf00c95ca67b28df58fa6019a6e3c12f029d36ce28184ff1b65370e6e186110c2a37d26e1cdc70c1e370ab93c16926715c96351961eae473da40dd8378ae4307542e6571f81e605b2b8ec66d2afe1aa4373571b8afe160464d570b8bb21aac3a5970b0c5d5c26b848254ae330ffcb7b571787fe5a42b8ac0ff09d15c4e2bc91f8ae2301dc07f817ca7bb12dc9ee570f896e14cc272570d88064d1ab85c433196d5c2610b82eea5631c7c9584f3f8cfe3cfab83c7110e2a18bab82c24104a95c0e03b8462ae03158ca684e278c2a389a9a0c71126815bfe71985f51c795bf612086352df71c541a756b98e961784b5c514b8cf6452ab1bc70d0e2258dab7cc02b00520c52b7bc67b0c055bd610b9532ade719e44de56f1820e04c42a2814ea5fb102497e9168addf1db42c088d6addb00a426796eb8ae659a6b34856c9fdf28e451e86ed146929be7f7929e852b0e1414a82c706fe06ec05e4a5994b215dc53756e98af615dc52856e7870a5b94134947aadcb00b40b59464adc709b4189816b1ed15b861368385244e))))) (q (q (q (ReplayFast.packedGroup 6 0x192472086990c56029a34cc02900420384239903508a918b606c88270c571fec0ac462584fe4b0c13c43a3834e0e4402b806d04b20d9495a83811706206c40c88611fee1a641d14209825e08221f7c481090a15d2104c0f101de009c6c28249041238fc15dc6250c5a1c62104cd8501e203bc01382490c46392430680ed1c5e082423e80d9004e12042428e411c8a391c1e28419259621c471b87f910fa4874220835f122d0ae641c97988413382401080e1017a02fc6c280f101de009c12486231c9211f430680ed1c5e01b405287bf0042038405e819d01aa38c2052c0271b0a0ab441282bb1c920fbc12480a51c5a03bc0788622814b0ab410482bb1c92009c41283ef04921adc35a82b91c7e028406c80a5086b038498181291c8a13e428185af1c861704bc940a5855a009c41283ef0492183415c8e3f014a02643fa8f6510f21f4c20c80070d390fbe19988250142026406c83ef1c720acc71d83451c5a10d470443ef81c20fba15dc2b91c7e029404c82bb1c820f147048e470c1e217a15dc2c11c760ae41048825055a009c07082bb04925ae41dd42bb84120aec71b8661056a38e41608e3b104a02646c28333061e0d141a387191c5a03d4717824b1c66382401a900885731b3415c8df51c750ae61878209104a00a46c282c10572392471b862b0cba5554bc34df58d9a20941a28e2d0666028415680d9004203840938f650fa6120c84246cd904a0ab401380e12176392415a89031c71082641280e10412392415a8e3907df5e0c72342af89a203da104c825055a036401382090922124c2468e3f1c8a3904157824906660fbc71685071c4a3d9c75543ef804e209415682af0492361407680f106960d1471d92c707dd0abe10484911c7e123472083c50926391441280a501b200a400d80211b0a183420c88710ff20abc1af9463243a188c07a8e2e855f082435f860d091a39042498e45092238fc41282ad01b2009c070827f1c6e0ae471d83bd207e0ccc4858e2c841320941568021004e038405e86cd04fe38dc1578e391bea0824bbf4df585da1b1a366c2ad0042038405e88250052006c0138d8528c6134431182490d8e1b3417683a92e5638e2311c6232b6923f69618f81070120960108e35057e39240708487208d1fde3d0870d0cc5190e1868f7d22a518de4818e3e886b5e8c09343ef857238da15ec2c920050ade0638fe883c3207c7e988790f9a1064003806683373f3c71e40e19c12391c4128e3501c2031c71881b3036206d47168e2f1c760cf47ea901f1eca00146fa40e183c2209471a819b01c238fc30a965f057a38ecbd1930081c3038472080710c6e39140f082b71c860fbc7e7843487df01c44128e350f9a1f443f5921f1c7606fc0dd8e2d212a38ba15bc8251c6a18dc72290270f9a1f443f5921f1c7606fc0dd8e2d1c5e14048f98e8681c3209471a863703c2066c2198e3d204e00dc3e687cf0faa1fdc43588c907de392432182b7056238dc71c865f01c243f2321c8251c6a015c0cd8fdb00da38bc0dc81bb11f90fbe15f90dc81c310ac30684331c7a10dc72189dd08ae127c9bf80e103da5bfc3218d0507dd03860cd80b704fe09e41af81691c5e15bc0ac871701c24b0c0df8e2c93a748cc13f41e193a6392404d86371c8a11ec71f81e12ee518de4128e35033607040e18e2d0c6e38ea4e9c09b014a209471a819b08fe39140e081c311fb40e471d41e19fa61fdc3f580a5104a38d44e9860d102a08c41198e3703c20044bcf8e2d067a38ec0da81c31c62391447e850124415e7e0cd80b7037207047178e4508ee390432f978f84fe436e1af815893a71fac04d88251c6a066c86d8e3b13a639140e086371c59436e0da81bf0376070c7188e2d23e6391447e847709f2598472049d3813602944128e350336160c23b8e412cc240e40dc91ba904b066cbd387eb2f4238e41258e471c122094bcf805321b638ec72287d30fa22034bd28e31018e073cbca85b10b6a38b472181b91c5e01b44e986e31c925e3c23f8ff693a702e405584b3086e10e422b8e3f1c7a5bfc4e957a583665a247ea57a1af4a414e0648e08904b5e9c3f597a1033606fc0dd93011c5a47cc71f90530252392441290baaf4b5eac41b87d12f495eae16c97a12f5638fc12b81eb2176391cbcc8e48af57382486d87d100a65e9c3f597a1033602dc9808e3b05665ea4362860d2f3e391423d8ff7001e217abd4c2d904ad4c060cd81bf0376070c71691f326023912bd3c7cd2f4b436c7045799856a5e6286dc06921b638e2bd0ce092f4a092c71c80c92f425dcabd2ce091c6600d403387cd2f430ccc3f58fd51c625e54bd04fd5836606c47ea8e2ca04b03241599025073a0a041418e3706be24d2bd1cf650fa6409abd0c1331c595e7e0e081b72f3b38b4bcdd7951c615e464538874aad711f421b8e3ea1e7141c20e5053a1e606d48298e30a1e7382471d82c12f2a38c40d881b71c5e391423f90f3006a38cc1259791019238e2879c1b123e65ca487950538386391423f81bb1c5e01b40cd8e09018e5e3cab590531c7d3f567ea8e2eaf331b4416f5797886638f2bcac1c72f2704940a4579181c201b40cd83391fbd5e3e05c80ab0162382404c82bb05820ad471b8e3b1c724a740df81bb038638c471691f31c8a092c71980351fd21f343f588fd2606) (q (ReplayFast.packedGroup 6 0x79c71680a7834a01b402a80a501b2029c7b28157024d062eae397070c5e1c4c07b4001831600040ab8e3a80033614000822f1c6a08fc0c583330052006c01080e10766518c26882ba8747015c19d8e2c87030b1c1668e391c6e414c7ce422f80ae38b419d818a8337015c716802101c20e02000c0571c5a0364014822f086213e470480010146026c0948fcd03350006014822f1c1210cc71e803700ae10c427c8e2d01b2000472281ad2e5204a2000c22f0316015c716802101c2000471c8381a166035c71d903d067a38d2000c22f1c12015c71680e120a600040cf81ab1c620e8c71d4349af4604a2000c029045e10c427c80571c5a029406c812900021f82117c18b0666015c71680270176092419d8e348317120c1a48f650fa638240c58e35045e59f20cdc433033508be07082c51205062e70483491eca1f4c3f98fc7014a08bc1c08e390136062a1c0c0a5209108be8838005045d0d2602b8e2d01c20d2471d8381033e38c41d1c0d52f190e0602b8e2d01b2049a1a4c0571c5a03640d581268317015c71680d903160b2416282c70586392471a8e3b1c6e391c30892b51f8e1fcc87642dd8fe24ad20c5c0571c5a029406c802101c202f405f80d31c1238c40cf81271fbe00067b280010315055e02b968880cb1ff4431907c80af015c0328e4905a638d416a8e3b059e38dc860805700ca39240768e2f05aa38ec1678e3706ca055c06c81a98352205a032c05700ca38e416382c3058a38ec71b8e3505ba205c1a4860d066e4ad21a4c2dd102e015c0328e39058a38d41638e3b058638dc1a48e3f066e24321a4c05700ca38e41628e3501da38bc1638e3b058638dc1b280ef07021a0c05d802908623db48888e451c8e1e1c3088c3085bb03b4717805700ca38e41638e3b058638dc1b2815701b206a63fc815880cb06a471f80651c6a015c05d8029047e04c421841a99c12014c0768e2f20a6055c03680a508fa1f9441c90532f32391a032c15700ae03b4717806d014a0194722847f0d3a414c7ce8e37059a4c4c71d406580ca55ac23e862b1c8638fc30684331c7a382472386d122121f5446490e680cb414c0ab81a91c76019470442098da2391a032c15701da38bc03680a500ae02ec01480651c7e186498940658a3e10c430680648353414c16e8e4682af015c05d80ad01da38bc0528021012e06a40d38e451c763d5c1688e491c1238d40ab93651c7d055e070978c80af082471a83ef00ae38c4bbd977480af110471f83a31c820d24724802101c20fbc05e820900ae11fc31586991c8a178428f8f292d4e40d4257922c80af03b4717819d0c4a0d24724802101c20fbc05e80bf041238d402b806d014a036401380a70fca1fec45481571f3a1a8471b86472f1d18961a48e4904121a7471a415781da38bc0ce82091c6a0d2472487850d3a082471a805701da38bc03680a5004203841f780bd017e029c3fd81571c7603647a3833321b60ef2220c3491c92008407083ef017a082471a80a5017e4d9470443a3887a03b407885728693008407083ef017a055c71d82091c6a03b407880ef0052361431286cd0f7e3904313834907461c6432e83bb1c6e0ccc09d8fbd102e21f4220434981c2055c1a48e3a8c4f361407080ef01e2055c71d86cd0f7e390430686270c5a38fa3dfc65b06921c62366c625004203841f780bd02ae38ec07880ef00523614ab686c90c1a189c71f862d1c8212a422a462d804203841f780bd017e082471a80a508ea1eec704462582ae38ec07680f10f3e15ba220c6470bc21104bc383c51c7d0d263cd8349077516363e6976c87df03b407883ee8b173fdc3e8976c82af162c3fd815701da38bc1c880f101de009c312858d1c6d18960d380d927151636828862487470e8c722847b1c7e46ecbc343a381c236142c68e3f074611d472043a3874612a4258943f25661a9438c85210b5d163628f97868b17055c3e980ed1c5e069c03680a5041238d402b81e7014e0084070847321090e8e36386cb0cb61e6438c41e78042038405f900282af03b471781a70722082471a80ef014a0364010802701c239240f380bf017a120c24284811c7e391472086190f0e0e8c27f8e4302ae23644409657121e191c3128e3682af1214722809b0ff6229c0ab858b03965bea1d1d2232f2216320f3ce4901da38bc0d382091c6a015c03680a503ce18ac3f280a71fee3f1c4538ff3074613e43168e3f0c32107c00a87de8c5b13e428f858d1c890e8e0768e2f00da02940d382091c6a015c31587e511523f1c3168e4507461a763088e4687471e1c1c882091c6a03bc07680a5004e595c32386251c6e4ad419983a28c5b082471a805701da38bc03680a5034e18ac7fb8ff30fca3f1c01490d31c7e186419b8235a13e08d2315c0ef01da11fc23e84791c8a38fc7208f6d2cc1079e72482091c6a015c076802101c218340f3870d0ea21d2c3a983a30c5611cc23f8e451e5216ba315c6470c1a392471781a7072201b405280290036008401387e5014e22a440686a10f0e3914315848b2d5219ac3c0867328ca09da315c1a70042038405e85af0b6207740e78e30874703b47178391041238d407780a5004e189471b83370745079e72480ed1c5e069c1c882091c6a015c03680f101de029406c80271b0a1c642f086251c6e079c1b2862d04c2) (ReplayFast.packedGroup 6 0x414c32386491c822b9c71e80371fd21f5441c82092cc9008671e91090faa20e4b3240058042001471f402180ba038482d400580ba391c00190531c12038405e84871c920ae481740039c72391c0708003000a38d402e809b090638fc307800b1c91001600180e10c2218547248e3f05924152001c00300b601747168e35000a4cf4001800500b6038496d89db0eba390c0a4945b0abe077c7d18030800b000c02f805d2682016c0708149029e157c0ef854d224a00c2001c0e1000a38d404d82c5049638cc00186371c1200d488684811c8100160ab8e4901c2001482180bd1c6e008440a8fd30b19001615f8e0901c202ec23980030f7618da001ce09000a000a0abc0e1001504ae1678632814b414c0e7409b81c221ca04cc63f1c8d025e0fa834304910196829902a80af38b40d590388027176c304400faee23822002c05b018e38c48298e390136026405f80e100420af44819057001e392471f8e4510ee183c7e380132f16001401a82311c66092c71a401389fe5dda001d0531c72038401089031c7e026c04c8e2d0006141c722905700ba38d430a833b03c208ca001ce2d20a638e40708021120638fc04d80970132000c722905700ba38d430a8013082e1062001ce2d20a638e40708021120638fc04d8003001e43cc02e86151c69000e43a88791eca1f5c981800300cd008670490531c72026c16482c50586392471a8e370c22205401081e11c7d008670490531c720b1471a82c91c9218441618e37102a3f4c3e68067006e5e5a007c0e1017e414c71c82bd1c92240c05e8e3f090247841e28e408017035c15e4001800238fc0328e2f001611ec23a88651c89002e010800f035238d40058e4500ca38bc02b8e2d014a03642b48e4100e204ac0ab8e4905aa38ec0d5903682af04ac0328e2f001639142b48e41001e06a471a80011c7e015c71680a50c323bb49158e3b0c920b3471b412b8176003c0058e4500ae38b406c809720a638e40cd82c9058604ac7248e370fda21f40c5400f835238d40058e45000238fc0ab9053001e38e405d819b05920b0c7248e370c324ad4974818a82af000471f80571c5a140c72184f9035238d40058e45014a055c0cf81ab1c6238ec0ac8e0926ca39220abc0571c5a06a471a833b001639140328e2f02ae015c1f78e2c8353002c7228021059638dc1698e4900de02941628e3920a6015c716805505a238ec0d587e71106062e0328e2f000238fc2b4890f1c810566249879f2381055e03888648043002c722800f00ca38bc02b8e2d00aa0294010910b1c62067c2b48e4100e2162a007c02101c202fc3ec400b80ca38bc07a80f3000238fc02b8e2d004e3614283800b1c6a055c168800f066609243118e4902b2414c71c824b1c66391c70480352f1505660328e2f02ae003c19991db1c6e01bc02b8e2d035a000471f8507014a03643f0400f801638d40ab82d100ae38b40d680011c7e141c0328e2f01ea03cc05280d9004e361471287f510f205647fe806f00e2003c71b8e41083e0dd43069015049219841a3871882b3000471f81e70315055e0058e35000238fc01080e11c76055c0ac80bf20a638e415e82c503173924844818a82b338ec0008e3f01b2015c71681571c4a1fd443c87ef001638d40d6850700ca38bc0798055014a009c7fe85bf001e38dc20f82cb0c1a06a41248e4906a245e43a78787138d002e1d181591c72000471f82351c92186416e80571c5a06b428380a501b2062c0058ffc85bb000471f80571c5a036416182c71c6e38ec19e82dd1c4908d60ac8e3900ae38b40d680011c7e141c05280d90592079c3f081a980ca38bc013806f00e238dc0d48e4082b30564704422f8cbe40c20acd05302b106a632f816b04fd056602b8e2d014a06b483640a7a21e597420f406580ca06a472480a71c6a015c71681a5014a0b240f3906d1c11019602b8e2d014e38d419d8e3900ca029c71a80571c5a0084070815908e602f406a8e0911ea38c20acce3902b238ec82981a91c92015c71681a500da000471f80a501b203847fe84f90a0e140c72297811c8505660329053014e38d422080571c5a00840708473017a035470492f91c6101960d48e49014e38d402b8e2d034a036416a82cf1c7638dc1b2806502b106a60538e3500ae38b40d280011c7e029430c847d046a06a471c9053045e0cf41c08e3a835308d40008e3f014e38d402b8e2d034a036416182c71c6e38ec1b2833d0352243211ac0011c7e029c71a861900ae38b411a833b031508d602b8e2d014e38d419d822f800238fc23e80571c5a0694052806d00aa1f9c43c87e51f8e029c71a86190469062e0008e3f00ae38b406c802101c202fc05e8485090239144858e40814f000471f80571c5a0364010802701c2062c05380bf20a638e4162903d057a415c12484811c9239141998e411c8e183c48540a782aa062c21a80571c5a08bc16880a71c7508be02b81550316009c1174435800238fc02b802708fa3924169822f84920c3c157418b82aa015c000818b02aa08bc168862500ae38b40d2806d000238fc02a80a501b2121cbb687cd0fd622c423d84350f3e3912312c00100ae079c0c5444180ae38b403681a507df03640528fde845f38ec0aa800100ae38b401080e103160b4c1178473017a0354bcd422f80ae00040aa818b05a6))) (q (ReplayFast.packedGroup 6 0x17da743c20f0d313926a36848716a9391e48b8f2106f1391607f96049c871c5c185830d02da570a720c0ff0afe05e2421c5f91086276a71fcb291c7b2e541ac8c9096d738ec71e86870d124df45b54e3d96e62ddc3498bdb86b22f6a71dce3b1aae1a4c6ae4e3b8d0e1a246a94e39a7d2325271bcd5b1ac61a146b04e3584a652741244e3380d6014c06092e49c6358f408a8f989c5f317407f8a3c9c5b16a42b8856d03761c3c3d44e258b4a5592704c0770b023cc41484e03870e0594a484df58bc2179413f40ef81de0c526c2c2ab05420e148184d318ba23a4cb0c92a496d31a1c7e0929e96cb19a433182cf0d950af634482bc94b309d40fe49db85ea0c7a4e3c38702ca3dc248bc2d10491243e0dd83ba921b174423f490b8ce24ae2481c11102a523d62d1940e802719bc00948d989aa3cf2458c76f05f623b2454c5831d25229e2d192909103168c43ec4c922b921ee2e887310da6238c47288b51186380a438c205116a20fc8f685f890df055c389965490cf028c318486584b6447a431c531035d218683b90988dc315f479346dd8dc21b743c148378e2a0c3c1869283232d20ce261844b2d8213d2413c74b0b3a1afc3d04825ae7a4a2c09d920890431c845b2481f85a242da40dc76f11ad206634394cc902f1d2c3d24815a1021e92405c1bf05a20eca3fec1950086064a3fdc049008a065a3fcc25b28e11fce47586f70bed1fc607593b68fdf193492683668fd75afc8394233a28e089411947e189a2133c7a147df8f6a469a3ecc72b2a9a1c623ebc75104823e9ca9a81372b421c5c38587150a4e14a47d8848f038610b405e9561058e0fbc12647cd8a9a417a3dfc74d0f5a1e8a3ddcb8d1e3e2e1a366c67125c11a86015827704fa0b3c988469f8a6e36a234ec1c31f591a668a386068cbb19cc1368385055118de2a6843a8c5b19dc8ba462b8cf208645b446278d4a1e8a312c0ed06a118563d682e52c8916feaf38cb9228e4a0ca45458d82660c2c698458b8d46141228bc2670179144e35490aa8a070e24aa6832e88ff0f942fb447b881613d223bc5d9290111ce18181150659110621593ac886b1bcc377857f2291107e1c68192883709041d044178bc610b431743ef8092053a1d1c6050f0243521d0c303272d0e7e21592cc87030c0caf643658a8e04dca6243438a8e149219ec05d05a6460216fc48b241d0b76387871706a10b6e3919122857b18ec2e886d324f617da003c05d000d0ae6289848f03350ace26096b085630e24184810923150ab603b85811e5d098639595e4846b0ff427b42338cfa1822118c8512c3908261c5913683cf096cb4a41e18a6606ba0e7c3dd2bbd06be25b83e50afa138a0d4d50f0291068e38891248337070c2d7418b8ce609b433441598bd209d40abc44b219103861118121065d02fe52c857f0af6338a053c6710cfe07e2052c779209a11c2051c7150e1a0d3a04dc67d04364bb204cc03112c247fa032c2d5242501860dd95a880af0b2437182ee805f119c9b940218d861b2c2468668802b19c4882400388d21f12000c00301aa0004bce400f860a58ea003c1eb23dd000600180d71c1238e4032880b000e000471f851f1c8a145c7218e390006035471881a30b6a0292000ce39000238d4158800709f2003c3e6886f1fa65de411880150835003eb3e8e088003001c00180011c7e145cbbe4001800602fc7049773000e04dc27c80011c8a000c056800f0c1a5d22007c47b10de1072000c0030002035428a4007800602fc0548e09000203846c2813f06660e840038e3f001e38e40108e35068a0d2c1a18e3b056600bc3e687d30faa2174030884d10720d7416d82df00ae38cc0f591ef1c7a026478b405785020acc1998003015e02b470480e10506409471b91e303e609dc718835f03ba5dac1cf4021800e38fcbbc800f1c720ac470480071c7e0004070813f0742000c05f87ba801f035c0014007886e5df400140058a6a14dc6274003801e001c71f805f0006001471a82b11c12414c02980e10906015c05e82cf1c6e01bc0108ff70fa2026a010c057000e38fc02f848301c202f416a8e3b059e38dc0028e3500423ef47e5976e80af39240018e0920a6019472388372f31003e0038e3f00be000c0028e350562382482980e108e6003c02b8e3b23ee38dc0518e49086638f401b8fe90f9a391c7e986111029028e0518e450006001471a82b120a6382400780571c76001c71f805f1ead028e00180051c6a0ac48298e09001e015c71d80071c7e017c070847f08ee392472082d51fc9026e8849796801f001c71f805f1c12000c0028e3520a6000407083a1027e147c722847f08ee39247208fe5204e3ffc16787cd1c76433471b40078002038404d80a3001e001c27c83a1027d026e0028e352ef2000c1588e0920a61eea003c00f00b6026c23a80071c81026e00180051c6a0ac48299779014d001e0708fe50006001471a82b11c12414c9b28e491c8e0b3c30a8e37102a207c7e988790f9a106c0039106801f000c002800f1c69008600283371c690016002800305a6392410482ad05a639241658e3705a238ec04d90530042055c419966482af01bc8298e0900a62084433887b11621a7c0d781a70736391471782610ad200544888e4080430b4c72482cb1c6e3824829847d1c7e10cc010409b9c12) (q (ReplayFast.packedGroup 6 0x1dac264856f0b4a16842c19073087a483c1c2838d255e0e244aa80bf11ae23c448c88d10b6e14bc7778961072255148b381370e2a1f3464389ef191a1e2434186890a2e32424b0c76b11ae246479388dd0e6e2e5c64381370f9916de4aa876b017e235c45585b718e91eee3b584c9162e15bc2c1838d0e3a38a43dd89b311ae22ac2db84c9162e15bc2c1871d241e0e141c692af0ed61eec4d988d712324b8c34189071c5216942d083890a5e14dcba88eef026e1f3462a868924f631623ddce2909922c5c2b7858320e60e141c683890efe1dec3dd8a23161625d42bd890706b20e445bf8e430a5e4654277911f0796012c28f954712c23ea41ab4e438e3a1dac1c683852426288a3ddce2909922c5c2b79073070a0e3495783890efe1dec721852f1dde465427783cb009649943dd90af15851eee8ca84c909de012c83983cb07ba0e241c2838d255e15bc77784d30e3a1dac2c1843d120e23c41ac839111164ad496387baa56b447c28f9740a4cb13242b785a10b0641cc4fe857b12c242bc4838455072e17a4ac78af49c8738a438e876b09922c5c2b78583071a0e24721921313f9390e71484c9162e15bc2d28385071a4abc1ac9265124e283c2a29419026e13bc08381171c86488a932c71d0ed6160c909c57b1fb938a62648b170ade16949078385071a4abc1c48781130e2fc45908e2924261514a0c84ef020e045ca208e43026e488a909ca310e3a1dac4d98c5111d62c4c07f8f8b112a13ac4ed83dd0bea07fc3058c6c9c530e24590838517e20e344c3871d0ed6132458b856f0b4a168490792131366314447597471f16276c7148fc8a42714bc26484ef28824246219911e981b304431f8c0c962f2c5c1c2838d21224ad42c1931b2596241c1c885a52e3e43dc1c4921316160e5c1a88af4a427424458b92b50b061c741c2838d0ed64c6c96588d7120e1694b8f90f725ae484c2979246a4270e141c690f7256a4c6c2d2971f162e42440aa85830ad24b2c48392d70e3a1dac46b891925c613243c08529232a484c932926ea4271a0c29b842b17da484cb13952ea5af0e445f8839706a22e32965c38d283226ca848c385071a4abc8488a3d0af631da848c38d070a4abc5fe8b170e3a0e141c692b50b4a5c7c87b8155255e0e243b788f310a22cb4b05839106b20d445cc4b17871a0e1490792af192a0e141c692b50b4a5c7c87b8155241e0e241408f4f0ed631d451d8b2b0af61c8c479885111d2582c5cb839106a10aee3bf82ba94132c1c5048b7d16ba2c5c474857b21214b1e9078389215e503295ac4c9070a0e3487b9154a4f71dec3c0927aa55f1dec2d193330e9a1e94310925482ef05dc946528b8e421c8c58e49b3936615fca0d51878e2a0c3c8c3527ba0821b9a909cc550d26315a310c75509921dfc3bd85a32c4a4ccc3d29213075e15b424690f72566196c8be862109421b1a93bc4c926a2077c2d2856ea4b313242d193330e9a43dc29342bb85760d4a92ac1bb102948aeb278c4aa4470d4cadc83509c530b8417380bc92c31514a0c91ff203e258471452219fc60a8290fcf2104920b4c4b7521da56615b290cd255063d484e26485a326661d343d293e103765c7a907c77b0ec14826bac8c808a2f1e0433284af0a2d3bbe4b08eeea3ff565c2c793cea3e71a94b1251e38bd2407a8f0c7110e161c5c4e951c586b22c9a8e0c7150e221c5c9199015206218c28d2c3970f19462e1cb88dc978b1cd43978bc4a03f041c08b802c9e2f035478b490b9216407a698c63b1a611f363a887cca3031ce4a1e5179888e5bb2855c027215545d62f69478a13342647d6512d8afe44b221fc475087d454e2ac84f2a26f19fc130480b868a202a313c7ad0c4d105e3a8841681c30e24070405781ae015a891c5e12d4d447e2a296a0a2230b1c7f3510f890246924dcc48d1371200633688009d970174765510d8f0a542a844c7592111209e3d78826a18b19bc86249c58e9a2712884c66d2d15441e0359666a1fb1304b4b50f38e6257623c4d2e30f111c0e3908702a1e30e1cad250ed861e5572873c66d2aa1437633c959e947f15ec51f50db8e424862589c71d162543363a28630a18315fc92c50ab8036559a253c76d094d1e3e2be878ea13f1c8ca715099a5ae4c32816c01b205942563959568a1131cbca8a50858af2117a840c5a9286541f633e93fca0db0c348a9505f898215b2066c0cd260d3e7e0248f9e8fcb0b14908434b8696438202ac05503561f9282dc70f2675415687889509ddb174431e85331dd9414e4d5881f1f5941462bc83e50a6e5af2824c1192831411e2bb948f0d3d40fe25a87132772138a81cc5a3266a27748a045bd8af216f281bc2d90db140be2e888630c764e8c23f502b8b0a4712812c6792d89407e0fc867f2571402647988512cd5272e3a884c90a9a272a801c585072e3c9a7fec7310c7a36a27fbc1ed20613bb67768f189fe736a43af86f7255d3fa63d8934a9fb705542b94fd5871a5bca7e7c4c329b113ce08b840509e53f362ec92cd0c5e0b4c7b64fcb8e424522235c46b287d3f1eb3790a709e13f061f984ee9f7b157c0a94fa7a4ee1d7a7cec55522693df61d5837c9edb124c3644a078856281a7a3c21b2e2d250e2be89429e6310ac3a884c10a453cbe8d58ae722813c763938f1c9e2f121c0324eeda746) (ReplayFast.packedGroup 6 0x13ba15fc0190236553a060c2bf01810fae1e083ea92771bbc37c87ca926712dc7e54927844a19f4aa9482d844a0aaa104c11f04121c5c27a4763a34e07e22f7c6730cc91576197833b8e2e13c2148c1ff267d02ce1c392f08163087c99f40a983263e140c8409987ba46aa02ec38d00b9017e3ba86f70bf50176045867f0555016e3d794c2806315fcaaa40258bde4902011c11f071655c427a4019804a006405980a900ba5c240114025804a26842b187650ac20262012c019133600944c9863f016602a402e802304aa07fc16c82ef04362634a6590fe804b006405980a900be017402d9341004609541778217129a00944d08359284625a2012c55d168e24ca00cc0191326017402f8ee30c65008e02e82528033559c3b1805f00ba00944b49603003218f46e1825304aa26340ff82d905d2128410f8973232e25ec4a6897f07ba15f419d8023105a3e2c44a93f91e3203e4a2d8982804724ec250897b0cea0a4200cd567004a25a4b01876300ba0064011825304aa0ba4058822b12e625fc19d89270abe1534018492780be0174775433b8a6e12ac4c340b180ba094c0ff805b069a0e44b01905b00be4b4484a821f0e9e260c4c689a5239a22cc45c8f2511fe3e9494d850109fe3aa2012c763016602c402e833304a6249c750833b076612844bd8359129a087c8c48f95131a03e44bf80250ba214bc25c4927aad21d8a148c291051601dc12c892712de57cc4cb959912e955a631e95689d43017402d8339066e3a82ab4c98d043e0d644a6556780ba3b8e37182548677017402d833b1dc51d8e4d087b10ac2585c3b1555d8d9a1c4c8ae55558a663c62aa8c5d10c7617daaa2c3830c59545613a837ea853012ca14550f8ce609b48b1837d0e161c5418581c30f064004881550b8e3e46ba1bbc71906ee59daa71c6630cd20b3cb3b52ff8cf6102497f544f83fe5c5a7c7c0f52921155e20185571f1e1de48d952798e9249e28a6c70f0aae45325b8c727289e2dc2276c7292a4e13b47cf54d58d661efa547c3b12e752a365478537151952de80a82a2a91720c4acc54818cf64bb2a3cce4501fe486272cc06b00e239627f5c06d1fd550f6399872f18d5192e343864a883b11f420e5433870a0de23f6c7550a524bac38b8e4a87db1fb443583eca8371c7c3908cec978b1ccc5e254138aa213da946cf2309e93a662be83e5251939361e08ff49c9752dcae740c59c9a3a640628e4a9c9b032c0618e4c9feb016423e8ff4a81f317c2998c50a7fb1ebcaf553cf8e324ee626893b8a7371f34265939a883f076420f53b9899e00b29dbc1b503bd4e2e075932e9e2f2c5c5b24eaf8f5e4cc478b85cc9d3715f429990f29d2f062c24691029d2b1dac3b78c3a8357335c69e8d210a6233fa0d3c2390499067e33985e904d619920cec19d034a067c0d58eae833b3a540ce81a71d353a5674b8e94a6e73c843325365870a09b4814535f8712085c19853518e264e044ee856c9a6f335469b534b82d60aba99ec1bb06e65c7a060c0c126c9478e2f391e29d4b00248a0433b86763a9299dc10303214c6e2648526a627504c2bf857d14954c365ab853316994c1e2f384530cd542b66ad8d630c763542822c7a32baa1e925b5cb6b1c7138de71d8e368e3742b401b871a9d5710fc8228eaa92731eb449c53038e464d7c0be4af38cfa2bccad69282a60309b44b744b98afa0f9425c847ea5f3159c98d84f0a5d31c4438a86309e5f15647974d858ef61e046c252e584d617a4add52e18e9e164c99852db84d607f200ac44b00294b5e38787a0a59708e412952c78bb625ca11ac55904693616174821b267e361437352b58e3e206a93dc71f29a936161c687810436467cad68d84a4cb0ffc8625223898250642a2911f203e0f242775215826e5d72909c6b52209483e0da96aaa3d3551c01685e9242946662c19156a1070ffc0094fc5946214dc5164d8589be3612477c74d0b321e944778f4f836a2052579caf30c053bbe12c96ce9c871a1c9294e298052007c0914a0d8eaa283258bc6b922092bce8a382270c15283629482dd05a2416a3c4d5470f1128265798a0d01fe2e022dbc5b7144525868f490828f77082c10c802c8b6f16dc51e47898eaa3f14ba045b7872e283a28bc4c109dd0aee15d85470ef60e1415d838d2b2e43dc8ff814e8577145c2698385071a4abc15d8755241e13241c48e3928821dac2a2941909de1fac21e92c70b6e5c349e845b7871248ac2bc83dd2331145e15d87550ea21cb4386920f070a0e3495783890502255471c876b0a2e50342bb88f310a216dc7938583237605543c487bb161623a457a47bb86b2582c5bf47898aee23cc4288a092c163d3a2dbc38912aa0e1471c876b0aee235c47c95452ea250ac9ff96b52411145e1c4920f05761d54a2042bba41e0e141c692af07120aec28b8c9512aa4abc3c08b2d17fa1dbc51e89b318ba5d3471788eb104210d47c583dd1b52276c0ff85f50c16320228bc38507120e349078b1720e613242b782bb255e151477785b71c710aee2648b170ade41cc9078385071a0e243dd82bb0a2d16de88f851f232a1324277804b0796551c2d292af24450aee63a854516561c8c3b58a3b0af6235c48c89a10b0613248ca84ef0796012c2db8f2711ba1cdc5cb8c87223e551c28f82ba8b6f0e4495a95448a2f)))) (q (q (ReplayFast.packedGroup 6 0xae2baed317279d45662679158ae8f18fc63c875b0af61c743a9824112460e441d497470bc218c43418c812eb31dac92157478af65d1c46b8d4b8ed61db46a5574792325d0663d91b719015cf62a687d6857328cc53c973b0571309e3b68c26a75b10a435f93acae774fcc3a9824106060d4c52ed71f14b90ae653c93f304820ae4b82825305b22fccb9d857b18d95cee591876f03fe1c7463d88eb11e23e2c41789db2b3203e407f8ab318a61eec2ac8dc694f331f4538c63f18f12976b94850f825e00b215ccc7d0c7e31b43ad875d2e765cf45388a790ea6178412094970c6256c452e8683082616148c0891b123e228445785090a1e583c25a84b7024a290c8ae8a51069a0ae48d8573d98da31f4b9d863f2e7a178463c573d8c7e31e4a4b857b0eba1c745f98c812e7a3182a4bc241292d5cf62c2881b248d5cee31f959f18f1486625b80ff24321392b95c13301795ca611c820d04a55c7e10e8472ae131cac3a985e104824fcc87695f7a802094a533d6e90afe299a489c389060657dc4898328a24f0e1489354f1847e0b5a576c7f115d9132e26594f08a2f14fc28b531b8b1e4c6ab7fc4530cc55bee33c838d28095bb61c696e781160652b72c67725a95b5e0b888e8ad8b046494052bf8bc247d235cc6b70d7202f2882c6b7257e122488249a1a46609f2328c6a50cda189c83887110e1a26841bd44598ba6215442b88b7105e23442fd912b08b219427edc43d1fb51d8e81287290ec55afe2cf9720ad7b47bc1964763870e1d8ab58c25b29991bae37587a2ad530b6491348d39b86234ab53c11922dd5a862e793cead2f096c88a568b88f600b2b44c2e105ce02f2b3ec3892c920cac11182110e2e53acb1d4f4b815a3d2ab3cc74b0d6a1ea2b3ac01d04ed4ff61d793fca917522c90255b5889656d2778c153029e074409f42a9871a0aa2030cef1102a01843d2559d837e14b27cec239005902a6ace8f9d022615540ec84f70b9a011c23685670151599e25b94fa89db033c0494019803213b2946c01925194d5600c93548fdb00643f653cf80324f3a9dcc0192771392e00c8e4aa73700649cd51e38032478a5b8c01916e1488e00c9222a3d300648f44f9f80323e7a822c01920891f9600c87e48f7700643dd501f8032407a579c01915e51e2600c8788a30f00648c34e31803238c259bc019166d218600c88608d33006434c4837803220da281c0190a051f8600c87e08467006411942df80320b7a3f8c0190fe14c5e00c9316a9e30064a784825803220923ebc0190fad1f6600c87d88a2700642894fe580323f928f7c01923dd4b4e00c92d280170064005406580320192b32c0192e81597e00c9764852b006414a565d80325b9aab0c0192ac1595e00c96e4a28f00648a35645803259e2b19c0192c6558f600c96d6a8f70064a3d55e180325782774c0191dd10f3e00c83ceac770064b1e513b803244ea2dfc0190b7d43c600c90f0a75f00649d755638032558aabac0192ae9563e00c958eaaaf0064aab5537803254daaa6c0192a994a2600c9288892f006424b55478032551a81ac0192069500600c9400a8c70064a3154658032519298cc0192631452e00c914aa5070064941529d80324a72821c0192085484600c9210a3ef00648fb51cb8032472a820c019208144e600c9138a2170064885508b8032422a859c0192165419e00c9066a0af006482b49138032244a7a1c0191e8502f600c80bc9e530064794402d803200b2791c0191e45430e35287ad220609b438a870d21863da42b487a0ac4f0ea405955458e565512b0ec66d2131586638687a0a97b179ca5e56178b064c6ab02c30b0752459ab01c59322b9544e2c996532a2615c2af9c531248127664ec8570abcf1a943d690710f421c3c386874f0ade476c40055e58d4a164c750918520e21c3c3a7880123b6594aaefc1ff24ad53ee2e8873d29f5210e1028842a1cb43942b855d98e6612dc17d80250e6636a2aeac57d07ca414437886f313ea17da9d0c9432741573e0ff95c381f245baadcc7110e2a0c1c3138f83100156d63389212ab53522c92b506b808e41aa154c67f01160aa29bbc7c926ee1b52ad2c1ff0659567e1209122ab2f022c0cb548ba91622f2ab8c2fb0e6a236a3fbc0190cda1a943d689390fee198c859870d0c4d55b600c874f257a42cc3d053aba7561a0c369556b8bc21ad433555698e961ad4a2b9212aa1f0e14a8755678e2a0c2c82586649eaf0064b2a915d089619b41ba866709523d5aaaad0db063d331e1368cc70315554e330837ea4ff025493f804309e9553e04a927f008a004aa8cd57f019e0bbaa65d4b306ea5952a61c49320e952ce338844b02ae199c2f09096a7d74574b56871325514bc649d92d183fe03e400752a98896055cb3a8570a3e31d3475751eb80324ee4a8c802ca30b164c389870d0ada196c7505095a6c64fac32c8c96a0ef0e1c8c24eeb803241da757c0190b263abc7504ee3820a3a1a754c6b50a093a862c991ea9d0f0064a594dc380320834a0085e7279d26960ef8950934315a4331499b87561af43d149398cda24e24cbc6b52551264e2c987af0b99263607c893a930f19cc3c1498380323a1a4bfc037018e47c24bdc019192e453c13493b892eb1d2c40b87a107221a0c1b386ff0c9925a62f086b50cca1de4954494d87ee) (q (ReplayFast.packedGroup 6 0x1db46118b2307022acc4c5898f06661c74baf8bf324823cf47e5825b05fe0d6c17e80fd0786368aae0c2b90b1a025a9a7d34f0f87009431e8c6f0f8656c604b87290e9e130c53c82391eb2094a4e0cf892a7126463a7977b0c4d224629a853719a51f0e15c80970b1a009431e89950f5a0ccc38e899118aa28d44d9853718c61ccc25b8891164a0e04baf8bf50ede49041a5835b07c60f9c17f82fd0f85224625b874f2b6203fc5fa8f9306160ea4693889106a2160c4e0458dadb62a3c7b34097812e16346364a798ab2465453c91aa8b1b025c2c68c80a98f0ba4913458d8b1a025c15c97770942310c2bc8c610a6a4e8e38e92f8a38f0f2c80f458d812e163463651c3896e16142bb94c72386471c07c97948b1b16349d18731012e0ccc640800518a6049c630458dab82163415c55c185725b6cbc653a3812e4d3e0128c78a5834e8c2fd40978c7a009404b8c8895874ee42ba40978eba2b0c04b458dadb61d542c68f6695871cbc185863d004a0ccc63792c118c62b0cbc78fcf18a92b0e31e802506161cbc9608c6318de1c7456192f98b0a1dac7ee52c198de1d5409b97770a9a459c0a88c550722071c2bb9617238d025e31e802519121d7404b4a5d823229741f992c0812f1cbc3b582b92db65e3431e80250e3a31bc6318097269e31542ac9791115a4be48ca97812f160b7cae085aea69f1cbc1998126812f2fd47d18b252ee23154394855902264d3ca6c814f02a610143878717098e025c7f3834eaf23465498e968f21ee3b9c0a8578f8e5e049abc6c54d2c963f9c8858ba49933160464c4c278ede309abc5d31d09165e02bc3c57d19b538962648e24af073a7c333578189865b02bbfc7130ad922b605588acaef70ec41d78f66ae6f1ca42618718aa5312ac24e84af2a515cae3948f232ac157e62af81dd2b9949be209850c9ecf1274afb450babf22462093c76b0aee161438e88f312123c9c9378f25113a22640d091812e1e12dc78c96150a12142c0938f672e6d53dea7b8cdaadfb04cc1a655298336070c77fc3af017939ce13482a2856b0b0415a8efe94e31e0473943a5874a0e9c05e4121824229c2205c4c51e46407c20584f69147179438985e3203e13c22d2c1d502a111067cf84f4804b0ae401282412dfa11042d288a28883110435794970e260904b7e842b2a5257da012c2b9229212ac01256fd8d5a10a431950cfa19e0542afbc4af017900969f982410ea656acafb8024a22305947b4402585725bf41c880250ea60904b92871d27e65b6cb82825305b20ba417681ff22225cac3b581ff0ea61c74bbd8a3118a22ac42ac8e0923623102bbdcac3120e16146278a9b89862a6a561c9b327962b0ab95cc5d191e28f455e876d1c124f2c62656fd84821d4c1a796fd069a4ba424881331145009615c80252efd45269d68fad0762228e59b9704804b134c9f982410ea656acb6d970504a60ba417681ff28025decb959111265e009429793b702a500961208025163e2c844518b2c804b134c38e89b30eb645243b59781096e009418d8fcaaf0328bca08c0ff282145262698c6b147a38bc25b92190df64522888c753222216340fc80bd0cda4412888d111077204cc1a98149021e551ab95c2410ea65bf41a684292e555dfe15c82412db65c14176977b18da31844518c80aef74eb44d58fad2ef3070c05e576b8a8e04dcbb590cb1ff65314032964aaeef1504260911f1f2e4544b7891532c96109c211802d1e96484411c8254aeeb18f4642577387e600b2bb7c13709921f321a5c57f2edd0ae615c863d0c825dcc6424097847a08e404b802d07e60d2c21d55b18ede56c2bb9c75304824fccad5970504a6219c3dd969b81ae0bbaad8c2f50049228e25b85850a6a1d4c451871501460d4c1c881252d35228e39787532b6218c420986830a12228c971577185ea15dcbb7c4b700495db61208252aed7151c09b964b03aa3ca411e834d2b423f4412a406583ba0192bb2c54703b2592aa0ec58f2839091e09b87cd08561c4c9d895b10b36091c794573da0465d9252ed7292e3e2974b9e802caecb438421d57478bce198ab9ec105029d29c6086802c857331f415c8a70ab9b17342ca8f28a03b1c4c3184a7987e6407a433c75310cd0ae653c82b927e609043a9855f2e0a094c80e95ab28021eec99781531e92219e16382c910cd56ae18795cca03b1ca42619281020e3e7a53cca79057240749fe90b58f5e157cb5f8f28a03b0ae40ec82410ea64fcc2af815302a2094c08781030266551c98b802d069e18c40f682d5203a059485a42b9857231b2a91c163055d0ae615c8c7ca1171b04491c6bf01790ae615c8923071618fc8ee90d521164fcc63c5325821600b254dc7291536421a898c5850e3a3f7284ac5790aee326280ec24127e65c1480e82529247248c31f82b917e631e43a9824127e6094cb8281ff212a567c9d691312a460d3c3dd805725d144c616c839107620ebc05e82e716462acc63d825b2b3244c48495095ae0a090412993f30ea61d74640973d203a0d3c1a6953125d20494a6c868318c2314c2c295aaa03b3ec41639111203a0bbc992933b0f75248e185863f05721d6463c87530482248c9f996c30b1a56841a983a50f6e5c14129812f0f760bbc0fc80af0b5e425215ccc6d057231f2469c74f0752234a15cca332e8e) (ReplayFast.packedGroup 6 0xd5a53fc727026e516c2a68151298a29fc20383f52cca1e248e593af04ae5cb4300953894ff153409b94c502a2516cbb586370846035425997172cf6547c1d881de86cb432c7fd83af06ca1b1a522c58d01bd257e01285d9292d0d5e3a78357047a1baa4add76301791fb68da92b32c490d0e09b83428d330ebc35995fe8747100c1d143df8af644c206fc02507be431420180de87bf5e5c06f80250fda0c021d1c55122d654a426284c72cd90d862bc8ff123010c06201855920fe13147bc41e98c0e1c4c2ee85df203e13d2075d5b30add037e06f979d01d618fc01280df267e087c5228b2481d7009406f933f043e03ac5228b2881bf291407580252f2e037c0f4863f14c62d120f4ca631691037e0128a63148a5e5c656802501d629140f4869901be2dea0f4c0eb2eee009452287ed07ba101c1ff81e916a62ce429984b71a7d07a610f83a281bf00940758a450fda1a645a98533148a2c9c07587ed16a612dcbcb8b77004a29fcbbb908906661c7406f849f024e2d6a06fcb270baa256c4af8b390afa3f2c79e9245248248ec01f836103d2037c1ef83008d33087cb8f916f020a1a6253fcb6d14c7087cb8f83a3a2de0e8c0829146948b298c31f80eb004a291462a8d2319092916531863f0fda0094b5b866f267e431465c81ff07ba5e748448a450ed61dbc37d8d1b186216fc8c3812f0a664d2ca3c810314fd291601290c507ba19bc65c863f0b7e461c1ff875d194a25b42be857f28962912652cca5025e15f441080f901fe548c52f56b794c618fcbcb8c8914c618fcbcb978d0fda5e7cb5b8533096e18fc2af849f2f4a15f462257a598463f2c51a80f92f4707640a9579f94c65e5c31f87ed2f3e2244bd0c5331a0d5e7e3f68a632f2e422431f96b70666049c63756b78c7e318ab3dc67b2dee16fc09795bcaa23551c016944b825e4b360819522990b512c3a98241259a1244b3d96b694c703ac62c875d2f3e32143f680eb1926009486283dd0cde32e407595110ed6461c2df83ff14c65e842be857f1492157c0ec92feaf431dac337896c94c7329c2be8a62af3f03ac6498025190a431407587ed19ae0f743378cb92a221dac8c385bf07fe32c44b68a63825e208407c80ff2a46298abcec0251a47431499f82210cde32e42ed87270ea6090496683c92a8e4f3a642c0eb2f2e1fb46918c5901d632149bdc53318cd357e3c085be990b03ac24f8c850afa3122642cc8501d65ddca888c67191612dcbcf4c8581d6321269fc57d248125b625b853312da49042e7937a9a4703ac62c80eb0fda335cbcb979d2eee54446918d3f1ab2357c25b85772f3f17544b6c71d12d95e7607587ed19ae54441998c67024e31cabcdd3b90ad95e6638a830f2506181abcbc0eb004a1d4c120944b259a1244b3d80250ea60904b5b5795aee2151ca0e87550cf616fc09d931aa83b43ac4ee941caf272ca4656c63f16490bf617e8cad0afa3372bc6c76b0eda3552658ccb119c215e464f4cb18aee32c2bbbc76b0eda357abb8c7550e4e176c337933f218a49f4b5a8cb922ab59b496991ef079a0c2ca7147ed826e1d5401287272ee20884107945b0a9a05443f887ed22aa108c3c4910aaee304dc07580250e4e1d64bb5854d04ae094c0a887b7047a3d24bc6867d227959b6110820f0059103e791840eab83160cb364fcda93a10e49768779293a4cfc2e684331f9920b633e882caa53181c38984eeaa3f1c9c02481032a8e451c9514c9b8bba177c0904441a30e4f3a075c4ab01d5103e80f95dc87f7006c2078c9b07f61c9c30187130e1a1102684c10b09e903ae01286750b7e00a425080eb1a1225c4855527d8e4e176ca9c4d0981d6009433a85bf0036128441b812f02065b6c0a4814f03ae0244684838702c2547a684cfe705ba49f2075c0250cea16fc39380eb0bb64314097849d281e10e4073952702a23dbc68440eb804a19d42df95c1094204bc01493612a52053c0a880e701d63dbc2ba5529804a19d42df802909424d84b6d8f67025e10e430187132b7a54a40dd8574ab8304bc3aa9215099a3dbc8aa55b1a506451c3015549805242aa8d9c4030ab246ca6dcc54d1b7154de09983a70699503e257843902a6053c7a59064a69f43dc2ba4c07980e14d460452ff82065522432cc65163e2fbc4328aae800b0014a07527d82c603da6d1d43f001132fea0b82a69937182c302840f228d12a61fd840925fe180c2ef901e8567151415944998952126405e4763815e02e40ef43c38e9e0ec42cf87a4857319dc3da92d4804b0ae4255802485ff12dc4f640fd8afa291204bc3e51041009604b8c6d004a025c31e8c6e812f03f415c809713221eb401282ff2c561d8c1e184a1193631ec3b6871d18f22c8c5f98c430e62175417a85791e7a12d4a6c4c9b8c7a320c3d690250e3a2c9455a8bf518c60bd439987c30af2128462247c38ba61db493e8cbe87871eb4812962b0e521d3c54789c5098215049a38b3709e60fcc84381a72a6d0bfe17f80fd0572025c4c8802518f2314c63d87310a6e15dc3b685d52b82589c6308bf3096e1c744798fcb2c0203e48ee8b2285ff0ae404b8991004a18f4ae0889118aa320c63185770eda12dc25089ed18890bf62bb8579193503f6ad887c318da1f0c51982b9012e4d3c4c887310f865ba46298c7b0a6e1754ae08c61096e))) (q (q (ReplayFast.packedGroup 6 0x2aacb3591f902e63a62704ce0d1c1217d49554e0d97d6079c62349cb8b0600945c489cb1c19447638e88f1105e23cc42882e505b21d74012839115ee4824bab8b7117fa31745cc8c8f05f6566412d85f5051a0dac0ba882095ef0c141c18af71ec52dc6012871d2a5648245b897569c1b00945c6978f17152dc625097972a352bde88e837895130464b044a118e5655dc79c91c114e20ca24b3c6fd0bf50bde17b943b26fe259c4f4c4ab1481259e01282f728764dfcb858cb707ba259c593930b13d212ac38e8909113232dc1fa840707ba5c2ca1d85d9004a1d643ae940d1c723c6481f8c0d16e22c7a4f4c71d2d222bdc4fd928f1511259e17b937f28760094bcc80251a520bdca4a970b28760d640ff802517ca00943ac871d0eba5044a0642f7804a128417b89672c9e25fe2c089fc92cf0bdc4f480250eb215644bf8b1f12ce38e47d689ab095612bc0e189a492cf1d7438e92f912cd25fe3a884c108565bc48a9863729de5dca4b3c4ab16411f0e5088579142d0bde1ac82f7004a283a17bc4a105ee1604012964e85ef0d644f484a12f2642644d584ab1056160c2578093004a4e3c01282f705f31db45c942f7804a2a5c102871d11e222e401287590eba1d6c9be964f2882259c3e192050ab201dcb2082f905ee0f844bf8e0caf2700949c7802513d21c745f288f111724df4bc9855901324812bcec3ef04555ade324845e93d3128401289e92d225adcbce8b2f0b022802bcec0252f330d64b4849e993d22bfe012940a93d327a44fe89e9164e12840128aff154e5e6401284a113d22c9c868964eaf3312844f48b270eda2c8c2fa80250e3a593c9558a8a95ff1db438e8af715fe2a24bcbc3e5255527a6bcb84a1004a0d645088a19143a27a410290d0af2f0d6425080252f261d7407f8b93171e1e3c5c35793952e08145c74be58ed61db45f257318afe283ab74cf5d24095b66b4896b72db20d6450056d98b020d6459756b78afe15f41ac89fead235a445cd858114255a462bf857d14210e7e3a8839e99b7310c2c08a3294cf5ba45338cda924f0e24493567bad06085c1749384985b1dbc3b68c2ca33f1ccc39a8bbe9b0b19e41748d85233e086c26f82aa997f32fc15145ff8e1a17fab2dc6150491589610a8f22abff131c7a1556d82aa05eaa9cd7812329548e33f969ca8f3164ca3c551f9892160451c54978eb238faa3cd33d266150b63ac80251c7d4ef610f9532a6eb0344a0b45458a8a13044a692b3a03e506290ec1bd0b5d46ce5598c7b03ce2fca8aacab318f6096c5f94a9d953a2f4450c8ba10eda4aaa898c72f0f1543660af8593102941f63c081d9200e0662619c76f0eda30ca5b8c75116e13fc62bf8c22949315fc2be8a489ef31be42714d3f870639d47b981bb2779348e1ac89fc9863490441084b701fe2bea606c75928822a2c9388b0a96db15fca164b39a772059c2b94865956631ec5f9886514652bb639582172bb65a0c8e08328954f0d645914a638e560c147b19189041a0874082931715d921962bf9760819b4c5c3184025819a4ab401241e98cea46ca06fc40303d1033606f8025019a0c3e2ed866f267e4314b5a8cb90442176c393874f10ca0c3c9e748658cde176c3939154819b0334531802490831dbc3b68aa68bff1c4c2c9921d1d4112c609c8350868b02bc177433f9b0a41f2066cb6d01be03343d783c3067e30c41d78f28867f1ebc1e1874f0d325cc425880bc81eb1ebc1e18253047a3ca2066c0df0e9e009439380cd0442083c19f830f01ea18049e740f581be0cfc187874f025e0d441d483b1072256ac11e8029004a2db40668221041e17fc10d81ff068a41fc29780f50e26173c81a8b39181a03dc0aa97930e3a21042d5875b06361dd479e8d2310b612dc4324c0d804a037c066822104361d3c19f830f2b5608f40978351076203d481a80e72c51210642085ab0e020bd47e58c0c81eb1c9c30195270e325bdc3c0814901ea5244652c0d503bd0cfe01280df16da0334110820f0bfe086c3a785bf0ef230c41d7833f190b5a6c12a48418e3a0c7c2d58840867f451c393833f279d30c63a786eb0f4608f45bbc2c904a917fe3a78675106e56c40978357aef60d42066c0252e2e037c3a7835718621c4c5b6825704a608f411c8c852f3204bcade83b10e4e0ea44e98ca50bfe2ce45bb86b1019a039cb2d40cd8036052407b80cd21b2077a5bbc3dd07222ddc7a4852f029203e469f937510422d1431f8b489a7f16ac4108c0d05ea348e38e8c0d155a48dc62b4ca5abea5a6a642c5bf0cfa5a6a618c25304725e6439386070e32101c9dc4b7b87f25bda5bbc2571e920542358c2e704ad0d5e33a83570d621a643a78ed92ec61c5405e83b123b12db6bb680df004a1d3c53fc2410bb21c9c522d0ed27e659b24afd3af03310d5e3d6956d0dcd0d160128a4512be0d5c1a2821f2f250d16522895f004a5dc406f8365068a101c1fa954714fe57f47b190df0c4129fe1ab8a4512be5e4a2d5c76f0eda2fda1abc0252e1a29fa1a2c3570b560d141294b39996218fc17e4a7f804a037c522831714fd16ae1ab83af2ee2181cb48860b0e261de459c85ab16a7489412b4b398e9e1e84b6c917c86af5dc43a78357027616fc3bc867b294a1baa1abd7710e9e0d5c1078351230e1de42d187a486af181c30587150ef2) (ReplayFast.packedGroup 6 0x5034b27878f29d118ae24e82f7257618ac17480bd0d5e08fc1328c1b25d2093c2128f6902c21eea315c2f7257618ac1c6815d290a06fc0e181b50012493ca6a972305320652a6ac7170e2a518c21283db296f10e40a85485a576057417b84ab0c560e34b0994650e161c4438a84250c5e1b7cb06462b871a021431554758e2e15b295dc2f71b0a4aea561c16915854fbe0b493430ae21c5c73b534382d215ca95dc4a105ee12ac52080252bde493c0ff875929e65034b2790d129d1493e9c982f6a41f52dc128500b98d614cc62e4c99801215c257bc42b0a9a272c38b8a11826a39dc9a142f785ee3f3c17b84ab03d20bdc5088c9893d35d2412a48918baa493a17bc9e905ee19d424e84a10b7e185401484552bee13442d481670ae91efe3d696ab22761efa17bc4ab05ee224457b920f03f251d4012900b0e3a242444c92bb0c7a31bc6318c4510c63152907c2f7112227a43d693ee9747535c6364af785ee22440fc89e9004a5352528ce250b462052448c4ab1121290e5218a50912327a417b802519322e8c57b94d51a0a18f444897a119b92e8e64c82f713d200945d18af787060c147b1820d1c8e09541728af7075a3d9a5d1c2f713d2009425094d5241d27b637987350e6252144f68ba2a0171dbc3b6900b1859483e52094f70c7a3114907951b87ca3152a7bca41004a1c7495dcc61171e314c63c8c7b25762fcaa6ac7ad0e9a27148cf8b37102a095440f94d52e91483e38e8c2d18c623ac44a8f1918a9467e2a6920f2b5d341668294f693db27b45e74d098e62467a1fdc67512e6100c1fd87131a12451a5b8c2152b6200a4aab49e996e227a433a84a12a9216fa5b8c9e91f9e2dc28e0c11f28312dc617b8b712381526e0f08c62a7df5b946d14b718eba27a40128c992a66087417b84af0942024484a81c7095607e40ff912505e24fbc088838b0ed61c74a48815516e251d617e863d19552dc647988f123f2214445c836916e142560888cb728cd32ae84a9787195551a64ee943b95ce10ea9f7c02524124e3e31e942a93d312ac4f44c9985ee368a528cc9914a140feb8d8a5293d327a40f482f7095e27a45cc8da3804a4e3a4f4c75d0eb227a401282f71b464fbc71c4da3894229043b5875913d20bdc012871d27de50349a588d711d618f448c889529e619d42df903f0052368ca7489490b0615b29f7c3050706243c7b182e5041a391c12a538fa9e618f49a5cb9106b22c92947d3ef16892f265e4853717614926189934aa23b0c148eb49e98eb20bdc01289e91c72322431e8c81079f19d41e785be93d312845208c37004a0bdc38e911d0cea16fc947924906b21dd442d8ab1079e27a2924c2f7004a1c7492443cf86120f3a924d54117262a5c9248b7ea51f2904947511d8942290461b802505ee51d438e88d712324474947cc370e3a1dd442d88d7123251d4a15878b2a825a94b4a8bf4a383320431e8c88a23b18f4904878b0d2631ea855c4c9237615b487b89dd0a49418699e81bb23720caa52dc11f0716008c195840507e6553217bca5b05ee0094829cf971de3044c2ac94d9098e3bc280ec3591d33526c5a0857d1661296e2558a5b05ee0e2c55e8425224a04449a0953b1811307609f8148957b307410e820d1579296e0128a5b0eb238224eccf6702be2764ab24b9b971a15e42bb8b9a9c1b31dc2bb8c5c9c1350342bb9440973f18cc4ee8b9e8f9b04d43e64a5b89560bdc01281f9156e296a65bc1112b95296e3ae82f70942296c33a8cb70b7e0fd48554c1d8716437c198811b2a990afe15f832e94b7307425082f7004a296c892953302221c4438a8309043a5004212862f0d5a1abc9d7946702920244055813e957b0e2c55e4a5b85ee3074215875129de296c35782f71c4a3d9a52dc38b082e5c1c52d4c1d89420bdc3ac81f9186e009438e940d29e65104b2783e523f2208474c81c701f201ccae59466983718cc604c23f1ecd2ffe0e181bf0a492e7e2b6870f20392dc65ff8c0918364cb460e4abdaa9a296e15f832a93d330345934127804a049c5c549cb8ea210ac83042f785ee27a4b6289cb09422b123e1c7c30af616045cf49e993962af44f44a4d96e2296c2be8a4c96e315fc2c08ca2957b129455e4b6d941e15fc5c44abd9366272a509cb6d175a15ec5094a438afe15f452149cb85ee272c10f9494939700944e589ab1f5a070c257874b156e53e4b2f4ab793563eb40e19053154b0ecc16382549397272c17b80250e3a28dc4f58a0f147a1db4479885103ce2a945114ab1a3822ab24e5c4ab05ee00944e58aa5860a0e0c7b19189121e3dcc07386af047e51a4a0049cb85ee272c508c4af1731272e61b871d12122234479885111ae246401283b505ee272c508875b0eba38245b88abd0f1646cc250904f1c1a2a945588ab7155659acb4a91f902e65ada706ce0d00ee5e5c73696b718ad2dc638e8025186e23c445c920904ae2dc40ff8c5d191e4cb42508c4c9c132e245c78a9709425e5c5c349cb85ee0bb44e58b99823215640a9814f0366077a4e5c02505ca243c61b82d90e3a38244e58abd97fa2e6455e9761191d382601282e5121e30dc88e490f860a0e0c7b18af7121e3dca4e5c71d11e6214401289cb23662e3a4e5c75b0e3a3c9c3ae8e09139547065f681e718ad38264798851094238245528ab1155a)) (q (ReplayFast.packedGroup 6 0xa7614e91d09417139c2be84b7194d280ebba8c7c8baf15448d591b109865944a9c83f308a914562a08f30866b005c0b8802500620bdc28a83350c82175c4ffcc530afe28ca2ebc55f0c82175c01282f70a2a1c7447588951142314c320875d024a318228ac55f2a0a1d442158a6d20d2126c9c2946d262e56dc9c0804b0b8a145219ac2f70062157c4ff8335126f31642bf8a3890cb0e0c7719188866b1c74475889511420cd223bc951037e054219ac75d05ee319c62c8125ae1e3c6407c83dd029e10ec092926e8063005c0b8803082ef08a423b41718bb22574a5c963907ea5532018c34b0c8228cc00b834b0c8200c40b8842b14da298c31b8c2707ba1d7438e88eb112a314c6368c43126e05dc8fc417186960bdca428641006231ec6298641002e00943b6871d11d622543ba885b171e31846368f9323f203e40b8935f231245544328bf3066a0daa1a5c2f714720bdc62c8017069610ac5368a630c6e0f7417b8c330062005c501853718e5280e38e882118fa03e4624935f2f2e2ae21a5c2f70062335c00b82f7004a2e541a5876d19150d2e0128bc10e3a23ac63e8c67069612dcaec82f1295e0e0c5fc4a01804a513431f934a8baf175c6a549ff8bae5dda4eccab118b9257611084768baf1d2c75745898a9a2a42254c4a913b22eb2254c5370a6a2eaa20cc67b0951005e00b92ad29ad005e01280170062127cb6c403185ee29042c48a5726fe19045334017802e175c65682f71651005e00b849f0bae0094018863f0c8210643b6835917b110661ac8419289e2f3a018c2f7004a2dcc5ed803106b218f40ff971717a5175e00b937f29ad0be658f85331639005e2eb801705f2513431f860b16491fb607c8fbc8c171d2c2af8eae8baf1d740128d2905ee005c17c83c1289a18fc01294d70bae1db49be45d786b2285217cd44d0c7e36ac00b82f9164e175c9478a8d0c16280429b8a028c171db438e860b16622d04955939b1529182e29785370a6a257459f45d785f227f417c944d0c7e2c9417c8dab004a1d64a6b8a8b28822c9c3b6871d121222340128fdd0b06593c2ec8b270eda1c749558a3f07ba10f4303856d041e08849dc42f985f200949e042f98eba0094694944d0c7e005c012871d01fe0d642eb82f9282220845dc81ff07ba182c30387790fd9175ea2686410c7e36ac0128a9d17a10f0624d9385225d005e17b94d7002e19ec24f937f078212a42c4ca570c7e143628685770afe29a2286ccdd0af6294a1e0d4d7002e19ec25494d7002e5c5c0ff82f7093e4dfc01283c10c7e5e34592841986b2286c38e8bb1179250421e0c1ff2eee2ca4018ca1f06b21c745e58bb50a6e504200bd4d705ee00c400b83c1083103f681f971b01f9106620c8a010afa27fa20cc57f0b022cba1e0c0252f32005a02cca49193d005e17b94d7002e00c620184c31e5e45acb86922c802f513431f82f729ae282c00b8afb1649005ea268a0b004a2bd459689fd163a2c9c0128bc5261618fc38e88f31e4a46dc4658687227e514419a8339163e1c74484889911e6227425b80312e1e16242868f3d007e03ec02c83c10832175c00b4a0b86b20bdca6b8a1715f6282ca26863f1b5600945f28a1b17b228845ef4afba9460e7c54fc2d30d91288638e88f10f9218fc01286870dae1d7438e88f31e4a51442c188cb0a8e1d64a069411184612d437e8a912d260a0c54f4a1786b20094a2694d7141e00945f28a16943b03fcb874a178c7e00943ae8a15977e2e22505ca1505ee5294364944d0c7e36aca6b802506b22c9c9858a0b29464d2a505d22d14422a5450e8a1714152a5629b8533169d28865a68b4119c22cfa50ec71d121222644468a17152a2d7c59e8b5723f228fcb8781c7087a03e40a491df0ae1285e5908ce1163d285617b94a50d92513431f94d7004a28545938afd16122c0467094a315f5285617b94a50d92513431f94d7004a2854a518bb11792286c0128be50e3a242444c94111c8a07fc1ee86070bbe38d250acbe517662ee450b8a21142a338450e4bb98e3a242444c80ff177e5c3c29b8bba97672eb45dc8bb319c22eaa5dfc71d1212226461880ff28220f74b8781ff293a2efaa26c02505ee525a50ccbc70af6286254ec71d153a2f3c9cdc3dd24c129b63a88a6c97a30d645d78bd114322ef43b684b718453386343944c94db10ac31b94ef07e2100401681312735295e5368a570af63382536c5770afe29b2897d0cb225e3feaaa0cbaf0a662ef29c2c4ad0856432c2cc8ffb0a8e3ffc2924b738eda2dca5e0c7330e6a2f02974c4032be936ae974802529ae56b410d95f509be4e141708daaa70b4e14150553b82a603940a854f78e1e1c4ca3652e985ee026c9744c9f993e160452b54d785ee4ba2a6ad06923dd1b2624386c8a90b335c3208d04a5d300943ac8e3f0c8253ca95dc40324d140060dd90008c57101402484f685ef0bdc174862b04ae493e10c820b1f833c8c60dc55909e215647e0901e8c57128417b8c1b0c56483e17482172d06368e80a824e983718aca5d92ba8c570bdc95d838d004a306c257862a98370ba433c809b0436306a315c62b1b45306e1278f21054518ae3ae862a93b314cc5dd462b85ee0ba4315849d13b202f411f825493b3009417b87590cf20ba495d838d241e07fc05b89d902be06dc0c980f929e6) (ReplayFast.packedGroup 6 0x6a425586ac93b31c74479885113b11ab60d48ab70b56005c51c8b99082e26cc89283092a66500410e81110716128421294912e0e477c35686af17574ebc0a44b99947206a455b83b50ea210ac31b94ef094241a413e849d085618dc2a68b9902a65cfca0793af2c7a2cdca784b998ea210aca77854d022a1fc4b1989cb18112d6638b84c7098a50041964a3994b62a7a50fca3d0b0231320e7d52b18b906a6b9d81a9002e287c5ac8bc1039e2e0c3af88f9116a005c63e8c590afe28e4a9981ff24ae322a5c1d37b18b1073eb628bc1002e2e0c63e875f11f222d45cc8a392a66073c0114b998af631ca5c1c11917052d6650f81a916b24e148248a272ade016624f805896b341245a74a1f825606a45ac898d2d8a2f0400b871d186623cc6d488510c164dec50f498d9782005c5cc8cd71b521db46198cf9131a46225cccbc1002e3e5408c8c33172b36a45c1c52f23292dce639853718b12d660d48a6318661c7447888b9002e10ac31b8c7d19160f7494f4a1f943e2ed25a7cc730aee3162597c3030ea609041a78353037e2cbc59acf6316633f441264b2f841a0c0c3a982412b565c7c395975c94ab337c2bd8a549613577ca994b0187160cc257fcd3b0aee33f257ecabd07ee008a090c12128020cc254ecba10af22f1a546c307024211ecaa641a9ae7606a21a5d729005906a61a581a9224a1c4438a8abd140f10945039706944f10ac51341a986960e2c3a58111224a1c545468abd084a18bc35f86c1275e06a2546d1250e2a1c5c2a6842b196e2d5454886c1221523be3d788ee944f1d447244a07890e51b21a5c12b06952806627967f145d0e7e1d683ab017904ae18288651ec600ac00f85e3084a04ac182872b14d10d2e544834b073e25d624f941492db15fc517475b9e9e4cc21cfc34b093e005c1a5855f0e3a1d6c61b88d711c60e7c21d84ad0936109436c82d904ae0954106821d047e00b405e81d52a750e7e3ad80170e562a241a5871d186e235c471839f178a0f7438e8c3711ae246447180170db20b6412b81ff1ebe21069049740873f1d44a829069073d1d6e305834a88535534546439f88661b6436994ef05b21a0c12b970723dd0d2e54480170e3a26cc1a58c3711ae238c20b854d08561d441cf8637092a1194a3694f725d6272c87b958a882f2f141e0c0051b510e7e2a6842b0876529436486d9082e0b64208821d04ad0d2e54480170e3a16ac46b88e306960e7c1e0852f28be36a21e0c457002e128c36c82d904ae0874abb808d000a38ac7448efd050a1f721cfc74b0a9a1b6436982d90d060954503823f0b5a40d21a5c5ab1512005c1a5852f0a9a36a4399873528b22eac5ce95d517790d2e54480170e3a413c17b88d711c60d2c1cf83dd087610a425980ab01aa25421cfc71d11d622dc46b88f9000a1d7c37886f30e6617dc9208cd08697497c36c86d305b21a0c12b8417043a1042095c90f1a7e08fc0954335880a0fcc0908f232bb90bde3b7876d108236845138077180100c61068030824f529436440618e32549c7c740318476094a00bc025069618fc0308017142a4d2a00bc2f7002e018454e83c10669005e1a5863f004a005c57e934a802f2bf400b80610062009404d81f91402009454e803105ee018457e8017073e12a404d81f926fe2e6c57f94e92c9e026c0128af50eb61c7447988cb10a200943ac944117162dfc0938a9728aa25b412d8e390b061de44ba4afd942a018254ec06128e62a7400b4a018ede1db45c14061804a0d2c3208b8f006301841a58641004a53cc5448030842b1a1c8c0403180c20d2c32080310eda31ea018c03100c2535a018ca01042a01841a5864100622e8c1a5806102221904012871d11e623c4428882f224a54cc8c481ff2dea2af455991b322aa3204212828f2e0e01cc36086bf15f74ebc84a4ad38bc610941f884cf2d09280610a855f14020cd255cc55f140307644814215869601840bbc63f0c8231e2030c06102ee51cc00b417780c22804201949d02ee0854791962c80c301843b68ab9238929a63a593ce80c328049bf8a69157240743ae82f714d2280455c8017004a1d641cf806128190e7e9bf854d073e10aca5194a5090e08ec31b93af2a764a0a030ca691402026c55c801703f20d6438e8b27121222bc44c895d26fe0094569964f181a2c7c2de960f165a3e4c0e385830e9603e48cd806095a700943ac9440957305c45004ab196b215dc5a24a9d8ab204648bb4a6985ee285400b8a0107830f0404d937f004a157c0ec8a21020616fc25694772531280650a8a00942f2cd42be8b4486970bdca168a690696285c17b8111224a5bd452d8abd231230cc50184252e0e1a0c6398c7d18b22fe455c8c8b0aee423a534c2f7004a1d6450a8e3e8697285c00b8a69153a0d2c54fc55902325df45cc4a9d94d20bdc5014a8dac76009c7434a69942a005a524c55f28d243aa50bd44d142e2924529c11924b5292652481d9196e285a524c2f7066a28545014a178eb2009417b8a171c7d28860ec8fbc943f33e46808ad303ce304250bc025142e286e2af811103b20e2c0c991df029d285e50a82f72d8a0cd45014a15843e28541968329020a357a104cd4f0c7a356208fc11f041213d4114962494170fc455e43c1873e528c1e08a9e89d7282c2754a158e2a0c1c18492832971)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42aa608cc5918fa4bbc6244b698cfa0764ae581030b7d2c2646d81250a2e0f747cb8a53002e100c4ecc3592c9e2a9c4fe858124f5236e00b8b0916d22b1460888db188231443b6871d1a9623ac45b92ef142a5d6a46dcb090eb2304446d8b69158a005c092876d0e3a14dc6a588d71a76238cbad812b284e31540ff96cb1ec631644ec87ad138a467c129887304ad30465b48ac5024a2c2400b8359209230441ee840324f62c8a608c52f23552da658481251f2e005c5b48c511882353c2be876d0e3a23ac45b953325de087cbad4b698eb21db438e85371a9630f4088857911d622dc69d8ce091b72da46ac812505762c243b68735002e1c745628cdd124e5d6ca5485d324f6509c47188eb03fe0ca417888db09aa04acaf78c1118a9337608c935e96d32c246a58d59161214bc092801706b25bc45b48af3154d2da6a0c90392356337459683dd16d22ca26acd6f51a9f04947cb8b091a971d64a20853728192f963d687a49613352c58493bd17c92d066d48b41187a15e46284d4b958a1db439a80171b512f960928f970eda1cd400b875f11f2502c5a0c71d11ae1a7c2be8c40967f4104b6380bc96131db439a801716822c246368c430af236a2584c735002e2cfc39a80170ebe23e445a8b089683005c5a087350eb25104553940d20a2593a5a0c1250e6a005c7cb8b3f958a2b063b68da8952b0f744f04a698bb229a24c6c71506120c1c30483f9081a00b246cc57d15810cd654a8b3f0a6a2d02092c8d9142a353c19a8017131a0492500cb2f0e31049639a875906b250344fe8b1f0afe14cc3af88f911ee224c44e855f024926366a783a311b30cd43b68735002e352c46c8c611466314c299857f1b5125d639583890cf24d7caed821705d257b4316811505560bac04748d99a9626346a783350e6a005c38e8d5f11b225d450088f90ebe14cc5178aaf18ce04ac2bf84a718c528062e9876d1402356425b8383116259fc511497598b22ab40958c5512ea129a46cc5d30eda005c38e838917ca356447c875f0a6628bcaf6857f05e2236493d4d598eda356425b8a0097cb174c00b8c5902564d7caed82172bda315408287170d0a36ac46088e30c3a2f9436a4dab919a4a1c21e96ea9abf12ac6a74d598ba61db445a88ed24ae0bc4a704d4b931a5b146a742118422140a4c6cd4f002e1d646ac8359154e503458f84b70a6626346a54d599ab22a9a278c55509e2054c0a784c703aa04fa6acc359066a27f400b89e107ba0ff493d85812c9d2f662048bd9176a57fc27a4d4f866a353c39a876d002e1c745448005136640426a7c3350eda1cd400b875906b251044fe8d4f0af636a26a7d4b5164133760838a7900562ec401582e90f7619e41c28e72866b33740ec8d4f02220e2c0c991df0669353e1ac8cdd0e6a005c58f814d8eb2053482980f9281a14cc25b87cb0afa352e24f922a8abb2dec7a18bc4866b157c0a540a98ef602a20c8d413066a08442ae414d83b2157c0a691df032606443bd849f0b9a07047c2801b027d34a60ff8ca699bb1cd47e78cdd0eda005c3ac871d18a2317ca2084b702220e2c195833102564ef417881ff18de31b42ea931499bb3f3c002876d0e6a005c3ac875f11f222d44498cdd1a521a7c69dca15281934a63b687350eb21a7c670d40d18a60e2caef833099bf0f74afa4cdd81f204441ac8b1d1f262c7a66bcc3f1286313a08fcf43023d334604c927a998f55341944cb78b264eaa085c11d0216451a656c70f26610bae33c80ad05d647841514ca7a06e017264fcb8d17122e445c785771ff93276095967a993732742bc8cde98672ab462c8c550ff22fb2618cc79190244748d94c238f5a5b92608d6cb18b1303610f971698130b141244c018cea3d125f2c2d91bf10ac61588af297bf3c8c13492c897b71eb48124bd9a2d2326c97e4a8d8e2e2a32432c30510c92f4639196ee90cf0b144334bcf8f5e5afa5e5c7232c012f2629b95d4978f1c4c2b74bc596f6452a08fd289023d2cbe3888b2e97830e146634bbf8f5a47ca1e1c7af07852dee2ee8b7a977701b472c4bb98e3a506a5dac4c529d52ece3429620918f1c8c4634bad8aee450a5cec76d2489258e29b90468fe71c7c3f946e98b02258a21ac6e908691a7e2bb869e8fd713243f54aed89865d9a513c5812e2127de33996e08e7f1c8c39f49cba696321a4c6c57d13ed25862be90d0885b2e742bc8bba882f1ed495b41a998e2315c7c98c64825704ac1c4935f022a06a42148417085a18de1f88636882f005c09596f507020e2410b964903522bb433f872b082e41e4aed89b30e3a263220bc12b15da57b438a8a270256576c61b8389042e5924b7a8381002e25844d9841692c304ac9af8115071206a4214855f084a0fc421d41a9825657b438b82170352095c215854d13962eb482b93a88b3315243d790cb0b3225840df9622835304ac57695db0712085cb2496f50702005c38e9415035226364c682570b560b648ce41a982560e0410b8aed17661ebc413855f175a06a2576c38915d92ece095935f022a57b41c48217175a1b24b838425085109fe170827e97635e0422a80b923725e2a5d6c23f17330b841274b2f8e2e51e4b294a39a06218ca356d023009610420d4d6bf02e302f40ee8950825705c40958753048206a4b8f95ab165e1aac066412b8256) (q (ReplayFast.packedGroup 6 0x46da237c46f20f11576252838b023e005c458855c894b53cc108811f024a005c3ac85d312ea15244f6940d0afa593c87584a5087a38fc8f88e390d0e45124f6cf97141e1604857964e92eb084408f8125002e1d645c5873312ea50342bf814d141d25d68298a0f0b024f2cb27492785a61e8a47dcb870b02283a108c125171e047c24f8210856736a45c485331715084609282110eda005c38e88f111720aca2aec1d9022254cc0c981ff23be4e6479a442d8e6614cc6d442b3970e4bbc5c44211823e084408c8a5309e1084608f801729e61554668411f824a1d6408f8211056610645098e09224a0c242ae42b3823e0494159842d046a23ea216c211024a10b449389638aee2e32216c2b30422047c0928017209204644588bb515fa286479a8a8d2b490ace108811f024a1d6470494410af653245074211823e0494159842d042223ec15981250eda005c6d4873112e908ce1c48232885b0acc3b6842d024a23ec0958c9e924f04945c4442d856608d408f42b3823e1db400b8759056610b4a208d4b281a36a44b1873107ba4d2c3e1c5d92ded10b615981250eda005c3ac94f32882503493d869f07ba1cc4399934b24c22e2a159c11f024a1db400b8759085a0acca208b8b0b331ccc29a8da8885b047c09287592882166429a842c8b3353cc092876d002e49ec6d483dd0e664d1c5c5442da15e2e2a08fc125085a16645cd87c302265524ac8811f0eb251042bc964e8b3304942cc88fb002e1664493876d1b521cc4092897582562e42493c76d0eb25104a06869f12c61cc41ee934b24c2517a47dcb8d0a6e2e22458c12b1a111666956842d824a005c2cc8b9b0f863e5c089842d0e6646548c6852f07ba29bc54e484193da36a22ccc125002e2e345c38b8f17922e2454a927a824b166450a81248fe729542bb857f14d5084608c8bd88323326c2be8577195d04960928c7b0422166439a80170fe608d462b8191146e15fc42085ab17ee59fc6d489190a5e14cc632812b094a47c46418c8b191e0e5c37648418e6a08d462b857f002e1c741828383108231942a491f1191e1dac47588b7065207fc09591cd1905210625b85330f964b4491f4191824a1cd40c88599042208d462b80170e3a45d40ec811107162fdc0cc8193057205546458aa718ca12dc299875f11f223fc42988b10f9223a42e88c8f196e320a3f9c12518f6166439a801718e21fcc62b85770a6e1d7c47c92b5124e2fda3f9c12518f608442cc8235823208d2108c125188e166439a80170e3a0844b628c570afa0f949d0852f0a6631940958c830fe64b9c2d58f5c8fe73d8c0ff88651ebe108c3b59335191d102e47c88fb116a1fca108c735002e31c42bc905118ae04647ca85ab1729064609281910cfe16641c4872b16d641e4420871d146e323c5848bf70422315c2bf812b12ea342cb68421182321554aee8211003a102a108c1190aaa57745da821108152dae092859903221cd400b8c71161216ac5b5869f18ad2dae08c967c9613576c2cc49278a6e1a7c978923c832306444938598832321040928a37188e160463d8b09032216645298c5707ca04acaed8975190616aca858c8a96d322d44498b298bee1bf42744191961204946238c7b108228dc2c08c650b32064462b83e51dda04ac64141918712155408c8190961304946238c7b0e6a005c638905118ae33742cc4a518a6e561a420d6f50b330494a7445038a664e8226ac4b7175904964208599181a166424f812487f3111c432412589aa0fe40928599108241243b68735002e1d644d98503094236a4ba18b73094e04ac4eccc6f0a6e3152281cc530d3e31b226ac8410b3204948928715157a0fc421184472b450fe6092859910820aec26a8233844a140c08a810504660fe46634503844a19fc19785030e2a521a281c225065e140c38a8c1e89ab166424f8017024a2104b7a90490eda1cd44d984d52eb636a226ac017024a166442089d9209219fcb7a89b30eb229443b685d30a9a135458487b7226d135638e853718e604acaed8c6f17e2542c47584d52ae12c2639a8f3503fe3d8c92c4a5185761db400b871d18a63164478812b278a4dda4eccc9d1081236e8bc8428908316640928017093e210243dc74d14a12106857876d0e6a1d64a20869f2819166609284c911b6163c2a490eb13ba4ea443d8599158227643bd8ce103fe47c442080170e3a087c3b6877511e223cca13885b11a23c946184ac183b204441c58199154f00bc87549d98b1e42ac875858f13ba17349f1918890f72a9c43d812511b61db400b87590e3a2764a0a900f27d2390c71f49d9954e049446d80170a2e100c4ec4aa791b6049455381d90a9243ac2c793510b9a2b9ca354aa78eb204947cb8017154e50342be964e93b3145c1ee89d890f712ac46d484194a650522ccc87b124e21ec58488db024a1db439a80170e3a5bd4a0a8ac111ae23ac4718919116e04acaed89752bda304417885991082174c93d8f3d09aa5b2c62a487b9612236c00b887b16d250543b687350e3a026c255835911ae2ca459288c10baa1a1430e821b045a094a5b4c8db024a2da443dcb09002e2a9c43d9414954f1db438e835911d62c7458d8b23116e4bba43dc017024a236c25581d92bd215243ac8e250b1e13245488f29154e38fc9a58b6b05c221ea670c58f1ec6) (ReplayFast.packedGroup 6 0x243c37186e52e8d1abe04a820710ca00a401595db060a372c13f8633047e3d9c4878e7723d509fe35186af121d081e04a886500560c141038e472bb65294642423388462842103c09510ca298c014802b2bb6372ca52922d23d6243a090c4cf260e09cc9a180bc811f372c10b82330cfa0794af683070e221c5c13f808e812b0254af6871129be025410b9393012a085c14083b5062e081c08f9753024257b46e58a07085117c61e8842116c9081e04a95ed1b960c1c77141e5adaa0a8a090ce370d863b7c7118035806a019c3e78811040e47f40f28ee51e423bea04ac0950956048225dc11f2ea62ed217fc8eb27b60bfa01cc11f2ab201acba98c37076a0c5c1948edd05e217c401c828703ca2a344a38aa3040e1cec4078f3d09761ee204ac0950b97372c46d433b8b6e15fc0e74095942a04842b085cb076a372c04a8eed241228a4090833b14862ee44798f25190231f43768c789ddb048419d85cb282a3bb42b08369986e047c38f8e372ea623ac47988b71e4a0da490b8d611a0608249778cce9ddb372c7768f229e5f50ac6d585d11a961dac3b78bfc9e47172c724c32916e70c1c55445cb9c92372c090872b1e461a0425694690b963564a9d8b730852304438796ea8677155419d4f238242372c2568eed1ab12dce38b832502a607547b78a9116e5356612b8d5904a50cee08c833a9c93157c090cc090241372e10e921a96131c846e58b0919d130269e38563168e3fe470e895101aa4152554c2571812094a090ce49041a08745548e49043a083479181212c76133c01494692dd53276a7e8c9c86d3047c64341219c92087c0908bb914823c8c08f9753176a52c44758895116e08740ff852f0a9a1c0471a82ff240a1a4c990836908510bfe67d8cc905fe3472380cd411a4a333c4318d0286d3083410e93b9043e2ee44798f250eea216c71a94fd0d063d6c65b8583065603e42b7815506d21c047e58ce3176e304c8d28cd8976b30a45ea8d4905f62ed2791ce49043a3bb61068ee3ac763656014845327725baa554d1792c7528a63b5876f1b2a28a460280771551396633890c91742198a724ce4906520c1c129825705ca092419881150dc632dcb1d4e4986623bb409083b51cb2392405f97531dc62f92776d07b04ad3b8e74a8a151772235c48c8329060e09f419881151dc6281cb1d4ee39c6e1b0c76f8efb1cfe556414386ed15d139261948717066204540828e489cb30ca438b8331022a041472c4e73a4e2352272cc11f1c935bac2298428976b30a491b8ae4951b2a3456a436986d22fea090c1192c920cac1068717061204845da8d3b2dd611349b74e1b8ed648fc70d4e458afe316a71ad4fd2485082610490ac9c4f3d2412b4e2587ca316a70ec0b71a3627a270dc93b19dd2d56215805716a9382649d82b29bf302dc05589529b5748249c797529abf356c69985851a31356616282ee951b33ec91b8c1286770cec19543f787ee2a326a7d20d04a9352e38f93e69a8f19b487386629a7700a464f4d1b816e02ac177495385de254a3c7cd251a82340c298878e993b235c48c8c9c99c351747c08254993b46dc64e8cdd9a72161468e4097948206ac67f8d4d012e3332605cc0b1b5133463448d2e998f509c7af9327239a0f946784a078e2a1c445034cb7884a5c1a104c2090c7e19046a34caf84ee2eb264fc4532dd53276a7e8f268e832b6c56e8aa315e21d04815478f9ac2333c681878f1aa1326e983909723d5322e22490c8988f15041f98423087530c62f3866a983f51fc2b74c11884a408c21d4c0d87ca33fa605ca671e6a1fca5fbc42507aa54b25f2caef1aba30e469e8be719fe49c46b14bd9890e48924e9c2a1055619cc4e94bd7a1c214a2581c52d0286148a265c5e11606132c0164bd385ae02f2491d5eb12461e8a5dec44908512ebe38783da971f2e3c70d860f1c392eb6010866497430b3c13b4b959dd619925c7c6111c4d2dce7cc8b72970f34246d4408f8cfa023a5b9d5e3029d20b63958305279d023e19881151ec61cac119882d0546023c05689d2951b2a347434b6d8d0e1a1468d4b6b8e2a0f6a584cc0b04b62b3a146c07705192b0612d8ad4954f02ec7dc43bd8386066c05d83bc953b035425946c785921b1a25cc63b0ba212e2535c547283929563a78eae8c371754349894909fe186a524ca4918a5294e8d8941c949314cc6304a27a2721ff250dc3c30e9e28642c98ea121ca123422a9513005205b250cc3a925c127b63a78ea092eb28f42bf8c5c92db25b4627449787864ff424b48b1a3ce4c5cab0487b80ba0aa416189d28c5b1cc43998c628abb46d499984a5888e058c016442d8e9e2f92159c4351b510496a2d81370eaa0c2cad08f6904723b2c3f88db8823f049408f8b928423522443d414d838e289a08fc11f093e047c5248211023e04940a6842d093e5a420a6c14d04221db4092801711620aca175c2eb011e4372216c14d1436047a0a6c211024a1d64216814d2e6250320a6c11f024a005c0a6446f81f21f2a216c2110eda049400b8759171610b4a06414d97161ccc0a64211823e0e8c08f84a5042211bc09296c516da5bd4560446f824a047c10884a52d8a2db4092811f04221294b62872b002e0764088838b033215745de8baf2a821ccc2be92d90ebe2e8431688f708de2f4c7928bd72412))) (q (ReplayFast.packedGroup 6 0x235c5608919242e2bea2facb77004617d41c58153029e1d8c7a5864896ef008c3c08ac30bea0e0c1c4838b0a9a290c106821d0642254e4a9814916d73d2c7a489e892a71d5c3958b550e26254c7754b55995e1c6405b966e9613482419d8f2e9487008c1c483830f02290a57fc1cf2ea62bfc29b975118ed17d6011832715861e041c18389020a04541fc85e9015e2d9422585f487f33bac1fc4aff8b6e073c19d8dab1c125d4a561c0230f023d141c4838b07062b0c311811f186e5d4c5058be5177202fc57d926119392bee08f8c948c93035483246238bc2008c3c0838307121cac324820d043a0c8457d8255126a19949dc862295f717843c081f28c93008c561838907160cb418485e10c92095c68d8b5518392b0e0118389064e095c129823f2d352ae6abf82ee9487290c1964a8daa96254232dc1f30499108632d8421046f26e4010823703f9290e38a830707f332bc056957f07f24dcc1274a0b96b213d24a9c12d21ee307a3e2cc2904b62b9225dcc372dd212ea35bd04d252d19267a58e2683e755fcb4d40af817602bc5d682ef03e60932309d0e11ec25232307ccfb1a0648ec67a4095966e095a011c023157202520ccc199053b0a74521809088431ee41fcc6af284a254a1ecc23315790f269588d60804702540118305157a57b40fc823382ca00e626784530ae5008e04a8abd07f2008c561920f004608cc7f4803884670fd46004039812a0ed41fc8023158600ac13e8afb141630dc08f8a5b095e08cc35b803907ba0f2c1e483f10f8a3b6c30983d908422a342e888f1117217dc2fd860f1e0a3bd473e8649050e2baa309cc37076a3c3c77d8f072ab20da45608613248500e604a83f900462b0c08f8a5b15f600ac13e8a0b095e0efc00f84a1076a08cc35b8c371db6024457f83d908422a342e888f11172312c1f285f71de617ec73d81ff00712bfe61b8f031df64c8491c955895f70fe40118ac3023e3fa4ba94ac38cda179cb7f4ac1985e2a365748d531ab634cc9388bdc884333ec67a86931a050f66a9f8c3a80470fe4011809515820f645469311023e0ed42118b4708412b0604a83f900464c4408f9753168e2a3622384cf125f15cc2b6815f2b111b7e0d185771a6e33546688afe88434c4471b8f0708ae13e42238eab1e110da667d8ac11825068e4978c2519d5008e04a96f50046068c21180950c5210841e98e1d0b5e15b20d1c4250047025436f802307b20da454681a30ecd2a3601186df012a0f642b18369805200ac9418a5b023e5bd476d83690d6d0f6604a83f91415008e04a802307b24492531c5e3175e18ba521c0ad13d10f6638b8b6a80470fe41ec80231a2a17d2503c63b26ed17d62409225294a27a2011c0950796008c1ec843d0dbe047c1fc83b50e565d4ca5c8a0b1c6e281c7818f0f042e5cd41048edf14e617d46a44a0b996e4492503c7b70d021e0a36fc3f90bce114c3318673186200aca52827687f3025455e83f907a602543148423140d18a61e88abc87f302541fc86290cee1b7c96a46b7985235445ea8ae519da39cc69544d991e2208492088b909b118a604a83f90c521adc50586c30e8a1b0c55e84870bc651b2505ca0b21ea284655e85e70d431a8464546b78c520fe439587b720ba1b0c35b809514160fe235bc095157a00ac00f85e327720f6a314c09507f2111c55e43f987f21adc31491bd0e1e1d1c503c56d0ae6124c90e46c98d9218d4361890396ca02ec65746c9926a0b4c33486c88f7302b405786ca8d6f0254b7a86b71206074402b96df2bc11ade04a91250e2a5bd41fc83070c52351c08f8c37277a1c5ca9981ff0a5e15642a68bb91db612ec3dc83dd05fd18a604a96f50c52025489287172dea0fe42a68345268208fc35b8f6d0ad91ade04a912502225bd46e586b723be524235bc34502924d0411f86b7275d251e5ec8256921f179c6a347b987b62af2357c2c905dd18a604a872b08760d14803848700ae12cc3dc825701aa18a455e9023064a06621a2c34505a62dda1a2c6cb068a27a21fcc095224a5bd455e801f091a0fe4357919b00ae12bc84a825503a20cf2357c48d294a1b2a1fcd6f5268208fc8cd8afa84671c7c584420798d62e2c1cb8bee812b081c24f8095060a1cac43283f921c20f4c11982072bb6251c988890f016e1abc28e856c928f0fe404a8865060a1cac24889471cee482c2d74947812a21941fc83d3046615b21fcc207093e0fe2497cd01125e33f2408c1dd02a1203e3b5926c87f308cc103809510ca00acaed83051b960fe43578e7715851abe267856d0b5e02ec2499311121d18de680963119dd0fe610380950c6e2192119c20707f20252103c09510ca0c1439582070ac208cc103855f012a3d8ca5f95db060a372c39586af0956203c7b9868123be4bd2407cdcb012a3d8c10385610d5e203c3ab886500520c143958dc2901f0254103855f10ca576c182872b182210ec1e584ad09361ee411f86290242243a3dcc6330dcb015c12a46af8abe2194014802b21d655d421d427f9c3636a2103c0952bb6302404a8865060a1cac103823388460f4c5fb4207840e0254432802b2bb60c1439586af087612741e5902304fe391c3ab825504662cda13fcf63060a09fc88486331f0234fa357c207012a219401595db060a1cac2a686af1c8e1d5c12a8ad905ca) (q (ReplayFast.packedGroup 6 0x2fc45f58bf317922fb2521cc3318ad28e65f6857f144528a68bd83a1099208f4ad9915694074b841e1859313da0ebc88990e492af112c1068e592e3e0c0c3958dc3277204bcade915d2ce652ca4a9d71f06061cac31094bd08511f3e3a783030e560f0c2c989ed230a43949e79101041a56ea35bc3dd0d6d043601187cf1ec6083408f810d043a17d23e7c023021a047c3e788418b26560c55e802b003e47aa0ccc38b022254cc0ec8dcb03311f3e08686518abe008c3d785931d5e4964b90870f2ca6477c8dc814e87a32cbc4c98eaf065a05de38790e92ca5043608f8023021a2a243288a1107a205dc55e800508a646d20bbc1770f9e21045cd82fd0e6a4a9c3a0cb4111f10f46011874b0d6a17843a08abd0c7200ac1e88c311f0655a2328c11f021a008c32889038e961ad42f087410c6121be52088d68e83178435a874b126a25a4332881f28ad194608f810d1512008c3a0886f0ca200140118881023d19460bb89b30ca121be08f876f0dde1dc44ab888110de22965f981758ebe112c91f840b03fe0f7494b904d003a010c0ba8e5890df301c2998537182d1d0608f810d1512008c3a087e98a9a49623e7c76f0dde255c5f68beb27422fca3a0cd0914821c743a0876f11ae23e4002875f02ef05dc501474197ea2fe45f68bef17d62fcc8178bf08ca336a43988735172109463a586b504a118ce2c991852c064aa4656462397e215dc5f645f58b2636348f5410d8706008c2fa810c8c1f008c1c185f58ca20eb41fbc3ab1ecd04361ec918901f23d8c0ff830500461cac08688651f2a52f4a2f80050bea58c491f83f7140517d6a2f8c7d18c2314c25b87cb0c7e31e41fbc4252d7104367b1821d23120e0c39589b3158a4174225810d07ee02922f8d74f18ed151e351853d8bc2526225dc25902aa21ba253ceeb2e6d09e605b8279009d10bea388cfa8843248490b43f9a1f6112c5b243cd991a129c55d43bb8b061a0caae434587ca4e9423f4323990e312c1f291ae8643405451c425d8ba60972128c5e123ea24d431840dd86f20eec027c37903760dfa01ac0d721c64db41774033ad120942011c0230f0200cc01a821f292a0c8a01ac033095600cc2508421004614ec1c5838918122ee41c18a41006a013c08f860f16ee2b0457d869326562a02027c03300461e043bd803501ba0e241c1804f064e0874190920d00ae08de1768665172a12741fc8713025a08da049c54d2b965cfc0ef404f8262094c08281151e42015c5ca403580460e2c1c183b5071200cc0498421145214ec5208c0917721cac01a8afb009e083419083450ea2535493043459c6a53f43418f2714e2160c1258b9e809f008c1c18389006600d41c58c090a7629041da8093084228a45dc8afb2ec6094c11d804f20d20f3419687170e2a0d1471a86832dd632dc9b04345885e0d121e6d06907160e0c08a84112aea0f34b60404f8066094c11d802307120e0c01a838b181214ec52083b5012628a457d811f1896242444692611c6a1a0c25d832d009e32dcaa644bb823e041408a802d084a298c21d843d0a5e117c51d80770e811086011838b0712302429d803307065d4c08f803515fe2c2407c81ff026100d61c48383006200d21fcc2e520861b8c7f28666868b095c59b813524ee0522191ccb9155108de0b380f682eb1c54196413196e60cb2080c72b2d79037637396df13d1024e81d9763012500d6351953d2afa29c2019c02307060ed41c4838b062e04c425d83450ac2157c01a8153029e43dc11b811f0d8638dcba98e231d223b1401980dd00ce1f3c3f4810102ea41ac73f423780460e0c1c583450abe00d40a790f70a7612ec50a813107121e04521820d043a108483480f12ca900d60118345095a158429d84bb142a04c41c183b507120e2c3c0831706460c9c0258105011a08dc08f86c31c6e5d4c7118edf1cfe00d414382891df65604780423787f23bac01580af16ca2ae42088237049a3c848fa4345804612ec1c4838b068a0c9c29e8b6b02a514f6011838307160e2450a8c09097614ec1a28321043a08341938bb90a7a1e042a68952868b008c1c1838b071212ec29d8c09142a2ee429e81310f02290c0258105068914f608f8e3716ed0d1677583448a770464a0c855902a6053c0d98fc6897704c401183890976157c2568d59064e054c0ea8f29047e095435784330c6512ee011877b1f22285409883dd07120e2c1c18a9f177214ec0ff8623023e02fc25d8c8c8a77008c1c4851b9ab2035c12b4421a5a63bac481413180460e241c58c0902610d161a28665126a353c12941318a3604c4361802307060ed408f97531c6e3c0c71180371bb630dc2fa85b10abe019c78687d3114a14ec29e84f909b638d457d413180460e0c1c487810a3610841938321041a17d4395855f029e04c43ab8b550bce41fa098c55f0f02087409894011dd617c421d44218a36290c01183230a3617d43c0838907061dec39585470eae157c082811507f217a40578b650e3210842b286652e4209c47944547804617d41c1877b0a8e47fa28dc02307062ed42fa838b0abe054c0a7843b03663dbc87b851b0add2ed601183890bea0c9c1298257047e346c7944ac382ce15ba2fac02307060ed41c4838b158617d408f86c31c6e5d4c6ed8b77175f04645054b77823e5d4c61b80bf0c1e) (ReplayFast.packedGroup 6 0x21220d7c75f11f2224c45a8f35239a345c66081af19e1212649b802503fa256c0ff82f7186e2124255800690c31e0411e8faf12e92126844871d148221844788d051172509c8e68d170b3234ba1eac3d516050bde49b82f70b1a001a17bc9371f4607f449b802512b640ec17b874f03fe0c0c003872b09562934297973d109129365208c0b0de21ccc3988d4b1a1d256e0fe89370e5645bc4ad8a4d0eaa270421a8239047a14b2526c1fd12b630dc49b830321be009400384ab211200144304a03891a4392296c75506061cacb8f917b026e56cc72587f1005a0f5429649c5a77203aa4adc937000e1a6450189c5151e256a501c253126e001c11c872b060645bc082874f2e3e184c3568257093a10ec8b7874f0606050c1a883b1166d21865208da88dcb128400344cd8a26199211bc30322f60e8409b8a03047a00a408284cd01ee21947ec41fd83fa24dc10e8007046e041443086e510ca54dc52686a7166e0952526ceeb2a6e19b45ca866304e6113cafb46e590c21b9449b8237020a07f410e80070cda2e54b6d91fa90c324dc003823d10c23d9c521c3a72e4d21860fe8237020a08741068007126a218211bc1fd126e001c8c4820d046e1aa413b821d06064ee44308f6702ce418a11bc007126e0c0c0fe821d23123e643bd866d0dce483411b497584961b9a21ac30306a6408421a41fd926e45bc18190df1ec625d4003872b2e3e04140fe4a399dd61a840164a03ae3e0c0c39583a104721fca452c05704ad07f6775865b0e1e5b042298451005a08e40fe827101d60d3409988a481d73f640754861805a114c43049ff9dd65bfc0164975800e264449b496da2de1a9434c975f0cda5c7c0828b95126a231474f4937800e008c08f95e70b52169c59b8938921f1fdc01148d388a6243a3fbc6a50cda1eb425789390fee18547f2920d0b52586440048c5abce11442d488a5966e0932086d57d127101661ba8c9a800f0434003805910d714bc52e4007821a001cb84812a886b0c0c59a834e873b3f84b0d91c8800f0164297810d06061cacb8f84351ec6219410693b9000e1d54870969e800f001c08684351ec63e8c0ff839d00b20094002849f149222943b5871d282a21aa452ca4d284e347c2998cfc90d73d746634849841a5c7c214802d064e371a21ac007109208340868fa32e3e016429793b9086a50048bc96eb25a6277421d44358a5e10d2424c10d073a28a4003971f1f460164181916f21aa0414424885d8472093468d95811fa2028c0fe4849986e4ee401696eb22f21134002877b0a5e009438e9415095a23cc31b88cb047a290c126853305b246746334637817a0754ae6439d821a0164297971f086a05d41ce46218e9e0ebc806439d821a3e8c00380590a5e280c47a800483434c442438b64800f188443285e70e560434181805907063d8c8c4820d043a001c9dc8453034219c48ae80fd262106860868fa3282a18847b1821d23120414106805903fe1cac0868303004a0e0c0038fa310ca179c72591eb0b064ee4229857302aa03e41af83330e3a0c5c524923d12320d6c424885d20161dac9718fa50eea352c160839d101217440d081791469001e3a783a927ee4d341a880e7000e3d4487086368fe73bac7254621821a01642978621041a1fcc193971f1f46365471847f3ae3e3e8c6e387cf841a4ee464f94008c4304343108a291f465c7c02c83030e5645bc0828eeb0cb61c3cb758453005a08e40fe8271000a12b4177824c8cb74f3c11c900503f9188602c8621021918de297843a8c435c7c3a7852f06061cac2098dc3086b04146e34413ae3e0c0c395916f21aa04143c08eeb279e08e432d43eb96263202080cb59251a5a1c7c4810087334fb4b60427f8e661cc46874059951204347d18058814b174430e4059821a0c0c395971f00b23d8c8c4820d020a02940f1c7532eb903f62498b64814b0434b8f80591ec608349dc9189020a05d407c81ff10ca0e0c01283030e5602943aa917b2ed604dc8708dc3072245f42c1891501fa143453387f30e623cd207ec27f0c6e1bbc3798fca814b1cac844827f126e42244ff875f11ee227447c88b50bf243fc79a85fd0b9e03f41ee8447014a15b41ed905d0b06104c67891731a2d05d67b1838306061cac4694059821a0c0c31080590ea609049ce942302563ec40df85e10d7218c202cc621021a009419983171452422421a817500b227fc844875f11fe231447c88b503c615fc2c0897506b625b462a884b26d61744973886b00820fac95241e3a1121d7c47b8f2511fe231451c897506b625b451a8fef10924dac2e8868907323f4c0f1861c82eb00943af88f90e3a2c4c46b88a50ede30ac60a81752742301221ac02521121d7c47c89b3086a2292310c10d0c420904891812a8c430434b8f86210d6f1f3c5014621821a009435b862114ce295c28687f327fe254e47f87c92d95188608680250e3a229447c92a70ebe30b437886f30e6623ac45b88950c4207fc2fc8c788c4345bc86a80f90c42139466948a5804a1c7445a88d70dee1dbc3b68c270bf2303c0ff95c312751ade086971f004a254c21a8a4114ce14349ff88f9116a1adc9734435804a1c7445292a70ebe1bc4377873311d6343c52f8cd3116e17e4ae78434914b009438e88f911ae1dbc37788a50e3a23e446b876f004a)))) (q (q (ReplayFast.packedGroup 6 0x5184723872b000e087c1a98255093a2cda1a9c68120f22a7a1a6c08f060a57b41a6975f0c1d0d360478f63043a08342fa82af8272001c0478f63043e2a7a09ccf95011d025e5dc9313027223c448480972e6a22e444c90ff15fd04e65dc853b197a29dc1568ae4811f023c0b68651027105b6b808022827304e4047802306061cac0b6834d055e083410f821d07310abe395816d011e008c1818139069a435421a878104720abc1a987132e3e196a1a9d6c127da1c62157cf450c0a0fd438982ae869b001c0478023070205b409c80f91d2a1c3c38696c1087a0abc1e58353297207fc5449313069a12ac1e7435382721c3cb60816d087a023c0118381000e2a24989963717720d342558e370d5a4ac4646434d97724c4c74a890911e61ab4446889911961c0458489ef19f62a04664895915d50c8e3bd855f095a18da157d6c108aa50fc05c91b90add05b609c80f9011e001c74a802307020c0c39580b102324c4c157816d03fe083410e8327079e1f7c9dc87cf2d8240b4b47845103360d420b6c139011e008c1818381055e435421a878106460d441a6871302d90d36072872b2d8211cc9874323847a08e423989c4855f023c01181390e1e5b0422982af041a0c9c71842af811e008c1c0870d21aa1e04129816d926a22943324139811e008c18180070e563e648b7877b03fe083410f821d15124c4c09c82af10c205b41a987bf279d05b604780231f321dec8b78139000e07fc10f8a8926260abc43084ab0e1e05b41a690f70ade070460f42af97723a54209416d8e1e04e4047802322de087c5448bb9000e4c4c1c0821d041a3a541c889c5016e02ec0b6802908aa15b40cd84ab064505b6396870f2dd605b421e856f183e160c2558e370d5a3c9c1e44139811e008c8b7821d041a0abc3fb823d27721f1487b802322de08742b787cf03823ca409c47f7811e0abc3e290f7004645bc10f8a891772001c989821d041a0c0c9dc834f0ade0e442c18c95221a3c9a3e2c02322de0874106830306a60d4411e89c4855f023c011916f070208741068f9906061c343e787c5025e1e041578167069a08f47b382ea8f8b1e044e289c9249504e687b8139183d0e669dc8399279d1efe87b96288d5b35246a287c51e81194651480228b3f100ca94447792923232209c8f11172295c63f43cf977223c445c8c7f0a765cd487f8a6286af1c7c81942eb847208f4657413185a21efa080cf9d272d023e3f48f77020204c408c8115000e0d5c1c08217071257b4047830705d62a7c38887af124e2e6485a43578262046408281150e56104c23b83030e9e5ca430983cf0d5a10ec0a1835688ef104c09881190202001c23b8c7f0b3e07fc6468c4b12c2316a2cfc7ad020204c412b825315520bb4015849d08aa40f4b6085a9114a4b5a23bc21f2b4e2aa2209c0070262046423b8651060604ae31090b4820304c408a84130702085c1c495ed0ce61c440f2826702023ddc09541018f5a1a940808626825704c408c8007025611de50a8a9e8257104c33995ed0e2a0c1c0988105022a00b40958381042e0e240f28f210e22157c126968903aa167c23b933088273ddc09888c508261fdc4b644138e9e0c0c08281150e56370c20948c58262041408a8afb0d4a19b44878b951dd63c84462866295f704c40038119142a2bea584cd1919ea33144318d3295ff344c6768f931a55298e6068ccc8a7724244788899117217ec37e85d109d233d2098c00726be14ec09883030c4245bc8bf8a891eee286c52081ff05fe1ade5dc89c111e623c446588b90d6e295e52b973521fe3574666932d19fd1ade6a48d4d1a8a1f14a3842ff8e9e5dec8ec8f6682633ddc29d8a631512001c4e0931317722bfc25581310d6e07fc2978c7f05fe2c0e7128c4a8f8b1f146a44aff8a76298c544800715f7194454f4ac1a6be0cb41988711060e0c243bd89271bf2093409f88150292169c7a5921094c7087c8bf83310e2e1c4438a83090f021dec30496eb07961154b2c89a5891a1e8235bc4af02a6053c0d989a48a7714ec8b787f71eee14ecb8f86b701622a240038a9e8d6f579435b453b9eee001c29d80b10ca2298c54fcc9118fe321c6258c6918ea40bc62d4a8f9a3233d42988d3294c74d7cadc890f0659297e33486630d7a47ea52ec21f065a0cc438a963486472ee41918c90926f1c5c388893694af17ec90285d11aa5249e1248917124d29362cf83b293831dbc3b68c34879b324463f83cd190d25d679c8fbf0f451e4638687910cc5256e3d691a6926f1ebc86c9652864731fc1918c5a8c5306f43d24007800e0e2410b83290e2e0e0408f8673004624dc909874b1d52448cb5c91050c52095c173903d0b5259e4830856e926f001c1c08389042e3922435c02d0fe20394293444f8b525592095c44f0d76198a021c9f700861972080d0b70f41001e50a8007020204ac3369099004621263a982412e491b962a6969e83fb56242b64101926e001c08081fd06060e0c7b1820d04f25b6c7b342f7878644ea080c6e505ee412449b82f710d604022ebc4ef07e62ec2080c10103fa24dc17b962b0bae4224012962b186e2b146d44101926e1d3c17b81fd06065c7c08c916f041a0402296d2a327da43aa17bc937109207f417b895b041a1cac8bd83a1026e08f47f38149138214b2424c9371f46) (q (ReplayFast.packedGroup 6 0x24c05f80590e9629745dc8c7f18b623ac45b889502ea312c8bc81a1061250040cc41a1951204240038093017e270452e8bb900b21d2c63f8c5b11d622dc44a8175189645e4195832d0ef6083410e9401277232340f185a90342477c2b9843d25621a0c3d1880b1549078e561881483433dbc0a44175800e01641f28175061206640ff89611a3a218c69c419984a6356412b823f01563d2460e41758e560cb40ff820d043a5a842fd416da84e1b44acc410992060162049c0590e56024c181875304823e8cb8f95ab021210d410681e2821327b424b86b51435024e24f80590046042404981398f5e1ad4b67899700b6099c526410980b2008c48180938f5e209c3a58092815f1d2c4d58fad0d56207c31840938b26544c92a881680b301640b68f7700b3024c1c180af21aa0874106872b060a01647258f990fe21d54afe8139012602bc084823700b302bc049838102ea5d7c02c95450706435410e820d1f320c140cc8f7304f24ee40738e87088e07f20ccc0af01260e040ba975f00b255141c190d5043a083443293110d4e290c9dc85af22b905d60498305224a001c0498383015e57f41c08175069a06620bac093015e04241c190d5043a01643388865177a179c0d041098706435410e8381060a1d3c1d493f70c4a05d2057c05901260e0c395802329ce024c18295ed0126087c0578007021245d463f421f81260c14af68109015e001c0cc802301260164432859322b1042602c86710046024c18283830e5621946e58bbd065200a482e87911b8502bea5f809380b2128419380930716087c01190d503fe02bcafe81090eaa0c0c1c0800718b60ae41e685771a7a34ac6a0839d1a650ae619380930716087c01190d52bfa083418181090e5614b210fc0590126042415c821f0236437c183855c857301640498109041a08742ae421f9602024a084c05901260e2c003821f00460e048ee95fd21aa046c08481ff041a28e41a982b9157a4ee4223892e86a7324455d8c7f192a321c5fd8c8d21fe096c8d08818843f024cb7a80931f46024c088821e869715dc63a421f800e01640498c23064e2704057838b043e2ee4195833105e207fc49b8c5b18fe32441a5857707990d2e69996671a19087e10f867b131a0cba193c09300b25bd450840af80b22bf4049c059094201641a58093043a0c9c46d40938696024c057802306060e0402c9179020a045442e802c869702bc04980230702001c8b7821f06960d4c1e640af80b219c4049802307020e6408281151dd60bac350940114720934057852b0d990e660498023070201648b7820d089639643868956869701641fe8a0a834f069c01642358b52059ca8b40938126128402c4093812601641c485ca81271cac11a874d01260c0c1d0971f026e08e4a2d81050fe200b42a68bd6812708d402c8093022a0e62049c059046a0d2c049821d073345e4957842881271d341968331060e1dec49380932b96034c126434b8a9223ba11ac2350732041402c91792e3e0d2a1ccc23500b245e43a7916f041a0c0c8bf971f00b21cac9e7940112ae3e2211ac007046a2a241a9ce45147508d611a81ff000e285454483cf177223c445c8352846b0e6402c8235000e0e9c05f4399873203e402c8235142a001c1d383c9079f1dbc5fd43c9977223ac44a8c6918ea3e4c62d43a78abe0f421ccc34d15810d4e64889f918fd0d3624f8058855f34d4475429d98321fe468e4211881a18220cccae10799023e87187a680b3023c18295ed1ec6016410689c700b20f64047c08f00463e8c02c409785aa03aa047c0592dea3ddc02c8fa30332001c10f8097055e3b6c0ff808f0d6e0a7402c87ad04210abe14e91c100b10a760cc821d043e08340ff8097000e023c02c912502221c5c38894d91db61adc3d68927053a0954a338f1520890666a998058812f01647d1819900b1023e02c838b0e56023c04b80230606477486a811b021208343f940b18e42314a04bc059011e46d42298abc811f01641c580070e56023c04b80b100460e0418195fd23ba435408d8109041a3bac55e88d303fe03e4157874928422b6430987790d92198a157ce951db60f3a058c05907161cac4ad80b1012e023c0038f77153d025e02c80971f46008a04bc84100b1023e52d80598e56023c1828f63041a087c10e93b9069a008c02c87551c96025c09cc5eb21c21b9204bc34d004608dc02cc34d0046023c8c480f91ec6087c0ff83050706001c02c8139055e290404b91bf177252c43c78c8d11ae242447989191132232c8eb8b0915fd025e09c82af011e0e0c7b183052bda01648c4834d004603e410f81ff000e5c045dc94b10f1e38dc4378097221a24645b142af8956001c02c808f1ec604e42b0821f26260c14af683cc80b3023c1a6802314863d8c10e820d23120e0c39580590cda1f7c08289ff0d4e16bc8f54059869a008c0478f63043a08349dc830507061cac02c82af0e9229846e185e702d6595c1d38c1e855f01641574121999e340c6ad8d63205e350202cc34d011e3d8c10e820d2772462443281050bce114c8f585730b2201645b28e750ef2195c13995f902410d360478f63043a08349dc821f23120c14395834d27c21d342d1835307aa17aa1a9c5a30e9a0874182872b1b1a370a1a6cf77011e04e47b1820d060a0e0caf6834d04f2) (ReplayFast.packedGroup 6 0x14cc0d0853d9bca2c7a0d0c6410e0214bc003875903421dac8f88e3883431904003811f0e3a04549a582570a7a0b6434181a083fb047c02181fc8fd34d1458e47db91c6510a3e7c76b11d51f162c1880e89530d6425447bfa1224d1a3c8c2051b151e3e46188e50da51d06102962e8b7b1c74b8985bd0dde3dea1a2c5d1022a03fc1a2447f8a6e0f9423f8a310dfa5c52380c3e508c10b16b178b13040a0b12372ce9309fe4a92364c20525be352c1ee86ff136a504a205cb1308162d341f28b3c8d6b1ad47fd46c1840a01dc73343458df20d12196c74b06591afe2f48a588d77130c69d453f8a7e294a35bc01b16711ab63b8893a8d5700744c145e78bce322a350c4c51299155e8a685568d031ce48e1405f917a017a32dc71f137d194639c90028c6f18f44634625800e421a309c71f29f5116610284588abb15fc90c452d86e2559a275cf5729964faa0d2c1a51fd50a561869186819f033c14a439da53e4b9c6aa405b8d6a016a021c047008646321ccd6a90db10d3673b85ae858b2b7c5658bc915ad042eb7c8ad881ef114400440df81be5db41cc40df81ee037c162810b0c0d0b1620180f781ee57d407b926907320ad61298257047a5a6a07bc0df01ee4cfc203867d2a92451c30240f787ba037c1cc933f07ea101c1a680f703f216ac1ce852f058a0ad21cec0df07320e742f587310c5a0bf42a681370c2653143c493af056903de20383f501ee14bc06f839903b20ad697f8f9d04a503de07b80df267e05bc1cc839d0abe0ad43a787af12ea157215ac55f01be03dc99f834d080e0f740b78399073a1b0c535862d0ebe23e447f88930f9255248a3860520fa157478d8ee101f2466c7df958103460ad427586d90fb63a2207bd33f0732037c1c39461080e0f741ce81d90abe03dc8a3852d0b065964bb2862d0ebe23e4449950d1c0602cc25a80f90722139c48a8c5c869b101c99f80df1db2569c38a870d0699184e58985eb08c233da307d5752f3517ae3a0875e869b1c9caa4834c8b970ebc11e95348abb401c7708efd1d120a1ca8e452d83b258fc2e640f7870e0c2c0b08103025e3cac07b43d98b2211448a040df81be0f6225fcda916261db464744738752597220dc23925b5103611c8a5887b30e64003839d08364cfc1ec840d08e65acc38a8621216a0012239c62d282a286c0d4440da67e12fc1ec862d282a106c1ce871d08e65acc2e7852d070a30dc46b88c104ae094c16c822d081a14cc0d181a10c3a33ca296c41b07b20e74a0a933f0c5a12fc23996b30b9e57d4203867d0e3a079412b825905b214b429981a3299e2e740d08cf88a5b103428dc76b0eda347a206d00b18ce103463244739b5211cca6744bf9b0a106a1ecc399114e106c15d933f073212fc33e95f5080e0f640f244bf873a0e6420d84bf0a5e19f42df96b304ae04ecae882e72b7e109c1d244bfa82a2c4c62e847399be118638e83c911f21d7c377948e8793224c1e44435896e2f2a214ce2f16590bde17b8ffa88374cfc003839d0852106c520862d000a06a66d4875f0eda23e45938893146e405c0d444298852229c1cc44298a36106c520933f07320e7476c92692b4e17741ee84070852422421a852f005a095c097953b2b7a1d8c8e544358ebe23e44498da90df2138ca6744298e1a1c4c2a681371eaa48546dc87892422095a20dc0070abe12ac20d82c502a654ec714972d20fd106e1cc933f14d50b1612b8253058a3d22085c713021613d2091c12302a5104ea9c919523560f2c5d8440d8d0e06821ecd0152d6656b47f680a287ab101c1fa90f0874f23fc3e488f9110e0e9a1e8c6a512dd011e4fb80470cb90f3e2c08460879b054c0a781b3027d0f267bc88d6874f3c7c369843d074d0f1e35c89fe874f1a0c73743a182663f5a1ced33f002d0e6699f811e870702aca6043818e663e9a1a9cfb52c950d368a393ce865b178438c89690aca55aa195c6b512dd003e021800e865309cc05e43279842304c2988c1886131af435d80bc86070becb6942b98af215dc55f4279878e3fd211bc25b043f48dc9398b9c843b19e459f421797d62fb45f8905117e5083612c843d213507f609c811e83c72b5456d853115b9068638e88e6833312fc4344023804632ca066c0cd176d05de22596550ae21c4c3c986cc82eb1c4c33140cd819a2f0a08ac3e51259042668e8d390a6233ea082c99302ee3aba066c5311799024e1ee90c480b31dbc42740238a6232a2003c059000e0e0c18280230482508c7cc80e527e63a1a011c093004502be67183e51965024e02c874b000e0e0c4328dcb0056178c41640078126001c20d80588127008c02c80070b46132404991252b0615b4a99830725a64982049c0230fd2001a018cf830f45001e02c80071f223d4c3bd87ab00460c0c120942302863e62003c059000e008c18187530482508c1a781bf07720b54b8f95ab0199001e003830300b209043a595ab2e3e1cac018820d2eb900c6bb68058800f001cb7a800707162af401484cf089e04fc02c85e3003e1cac3a5802b279e044465b8ad302921b0435f94910302257a003c0590126001c10b83892bda1c541838309015e372c0169179196e1afc5a9400780b22adc04980590e96001c0828115262e00c4192954d22f2251c65b403180b21cac01893ce800f001c54481091382))) (q (q (ReplayFast.packedGroup 6 0x943998b1317a2230448c861b2eda31e220dc10101be03d466d841b0a7e320220dc0250ed62c4c2978a492eda46ac63c84ab080a0fcc63e840f0d12593411c9606873310f412c8668829b037c07a94f28203001c0a684c10732047c88f945b22a6108c08395470201103611c93968733037c07a814d29e6447c260945b22a6108c08391e8829b001c06f80f51646336c519814d002e31ec08f81370eda1d5462980ff0731053606f80f519b61034a7995a1061609048b38c79075232043b5814d156611f4a63975b21e631f20a6cb231466314c38e87751012053490a440d81be03d4a7980250eaa04dc06f80f517e61dbc5198c53164603fc66d8399856614bc98d975a82fb1ccc2814115987e31344e78c3c81eb001c08a817d004a03d456294150aaa130c52a91ab07ba5db460d84ab0472093416c8a1f188a547c9738689116a238c91a40f5873205f408a976d01ea00945158c41163630fc6228535254e23e445a8893143a30f42ac840d18922a54aa8440d84ae0ba4770820515550e660be854d11ea05f43df811502fa5db45d49215038e153409b875501ea009461e8c410a6e585c9e940f5822a05f4012976d095603d4146c71d189a311462481a78ed61a2492941a18632352a08ac115158a001c0be8025022a0a340d381a10e3a0e64278853518d61d3cbb68c6308361dbc2068bee89e331dc3a7976d18de106c3b78bf1081b29e41d4823926990e660be8025022a069c0d083990dde2a547f94399804a36a4bb6862c8343001423f87012c5e314462782050e6616643af81a90ede23fc0d087c90731069e0be8115242a516c7a58763081a447c8a896f1022e108c90881a6881b05f408a828d0a9a1d6420688f52e9911fe5908bc9163910360be8115242a071c01287010b7a3142146c11502fa00943b5828d081a05f4bb6871d0ed623ac45b88d702fa009423f859918c647343ed820518ce4e4c557447f822a05f40128b13000a1c743b58c6f08372a54496440d9642166458f428d82fa0a348a88583120e0e448b3830d24450a3608a817d004a2c4c7e2871d0ed623ac44a88b711ae238c29787850fae17fc278847f2726187a08ac17d022a0a342c094150aaa295451e428d82fa045420d828d081916761d7823d257a0b24126453f8f5e42d405684ec881b009438e8a3d2eda5a9c59684ab1912324c2068c8f17a2238cb65440d991215548d583dd080a0fcc4969547081e1dbc2f4840d17f90a363a7828c8837045420d817c89db0f0c3a783090f424af42ce8efe88375dacbb68323800e00941918c5d068f157c52a43238e3a1c042998b1f145e0d146314115800e0452121c3e509d1045608a82430646155420984c323565774083872902fa045c18588b107ba14fc0128a79095608e412682d90b021cbc51a8a37145e547c3498bb314de1e3c30d432382fa0454121976d013300943b5871d162614bc04c927b125a320a121c17d08360c2c27684c307b257749eb8117094e29e413a86bf04860d1c191837889db05f420d847d09d9106e08a872902fa009431b858109861aec51189fd2bba407c07c91e320da0c3451a841b0ba2210c4f546c18e52130c8368a788c6f05f4bb6811502fa0094589852f0c6e130c35d919514f213ccaa391e3083518de3b5871d11d622dc7c58b130a5e1cbc31b8b250d922ad231bc76b11d622dc47984d30ba224b48e683dd09de12d43e383190fd104560be976d282a0094bb5876b0e3a235c47184ab022a187e62a944318b104563b5871d11d6225408a949a89db05f4012941509da5db4278c76b0e3a13c45568115156913c63b5871d11d63e2c2ff820509e247b46a545ff963a045459244f18ed603fc31b8c5489db1dac38e88eb116e009451689fd13d60f9496f447d861619748909227019e3a5c2c884512efd0a3639484c30bfe280209ccea9027105f608f87590e3a001c0be8ac5245611f4320863d1c7e4d2c336953d2132096471c876b0eea20c41468359141e095c11d82e9152d0a3608f953d04b2001c4fe825705b20ba41468a8a88fb1d64003922b02fa5104562811f0e3a2f24a06847d06b213b471f84f10086187c5bf44f18eb2001c915835909da38fc5078a970e36413c3c844ed941e095c17484ed0d822a5a23ec0070eb205f4a20922b17925034562811f0e3a11f471f84f11516010c585861f8ede187a278c759000e510471f89fd17921c6c37b84f107ba17dc94997028e371c7430fd7a9233911f63ac800702fa51049158bc9281a2b142ac8af50e6a27f408f871d04ae0ba42768253151608b403b8e891b42383c29a88d70a7a23042a389cb0ba224b430f861d08fa1c6a1cccc5917da0e6455644f193c22c7211dc077225507f60038b2d21322c920d0cbed298e2ab20bec007023e1d64255922b034215540be835911f6283c0fe8e3922522f3c7e38811061213c44a880f9022e071c7e0819f152e081403b930283fb1d64003823a82fb1d64003922b12fe1d6400381a10aaa38fc91587f71c7244a45e78fc7102213c44a880f9022e071c0be934b03fa35620bec555179e134c08f89fd06123f040cf8a8b00ee05f440188b72aa20f743f447f78eb2001c0d0823b9c7e1fdc9a582530476306c26084c5203e13c23fbc71d0ed61fce46b87da8343001c3ac8e3f0c8248aca0694150e02) (ReplayFast.packedGroup 6 0x143407a81ff136658ba286c1370eaa14bc90a945b0f1238a4216d10b10d506be85780f50416488a0d4c1a9094206a41748815000a18b4012850d04ae07fc0d743b19ece0ec42d4842c8a1b00940d482e91272205400293f511f222d4316825703fe085e8e68c45274231520d4c1a9071a2054002862d004a1d7c47c88ff116a1f2410b808b0fae1cd438d918f07ba329c0ff90ff0a1a3cd4641450d81164a5a10bc62d004a1e3c10b41a98352205401284a10d6906a640a89b3000a18b4012875f11f222d435a850d0d7e05c40d446bf83fe00944d997a90d7d20567e793cb249e03d226ac4d50ebd1e3e3b8878e89e71c5c279480b8e52130c8bc906d203e5a2a16ec3b12df90496a2d9215021e05fc0e881d70a9a04dc3c48755024a02f4a628db907720b723c4c789084628323fbc57d18a11f5e6398c5909aa319a39ac62d000a1d7c47c88ff116a1f243eb8ab10e6a47342bb81ff194e2d6a3ebc8f9116a23dc3b8871f0e3615dc6378c5f0ba2473425b83190f8d1c6e47f87c911f222d462a871b18b11efe5a49203169917d62fa87bf0afa3114624920318991efe62a8c5d240631622fac7710c5a2e0c80584fb09fb15f42998c3e89f71c7c62a85f5189e174418c86e511da13ec27e8d308dcb230448c86e48f1f00142f5473596922d1438dcd2923991c063b79627161917d662a936b189d0a366d4962f063a1ab210bc62d004a00143af871f11f2206c2f68cd7042e589c2fa817d051917d662a8c5d0bea316235dc6bb2b422cc4a9a424da42a1aeca9a91cb04991b261d4934c8d7f00143af88ff0f9223e44498da90ede1afc36c8b148d7f0c745f78bf11f262fb2286d1cd0a1a58ba191d41501ea07fc012828d0d7e1dac19146bf851a352c7af85d12a351aee3aa800728b656ac99746b5a82a03d40ff80052c5d12c605e83b1096111f600d816302065242222c5e12a7a1a8c884847d1e2611149d7447d870e11f231bc16106fd18ce38984e19dd6058cb2a40fd81fa198a0bbc17706770e1c2308713067505de338838702ee4e24230447d88fa140c270417782ca05da30fd58323d5186e47592671a9517fe2f086b9293117d694d88ff0f92510a281c1610206064a278c5a72bad0fe633883f885bf0b7c4d2400baba6002a270d31123ea09d4016447d821e5392230c44b2a190cee22586cd2d5a05949f794c2810719c422586cd01061ae45b240838896057c2b8405b88fa43c200bc0070106005c31e864100b61d6471f84f11395020e02d8759000e17d4a2080830a6e14d4270940c8107016c9e587590676154400385f52882140c39a875f11fe1f2447c8359281a15dc08f805b256a118458583dd0942020c71f45038eb20cec2a88007281a047c02d85030bfe3aa402789cb03fe4a9c47c88b521fe430c71f45ff8eb20cec2a880070bea51042bb811f00b62a5c230962f07ba08142508e3f0bfe51bc3af88ff0f92020a2ffc33b0aa2047c440805a8a070cec2a880070bea047c281805a8beb016c08f833b0c6615463ac80071c7114fe22595388a07284c33888810896484c6848b870ede1be450487cb17011386857853c87770e447f041a18342213a19dc78500b6047c0a6872f0ed61d64003940d06761a7ca20433b800e1d64a06811f06761cbc3b5805b232614f40b88533253636a447c857f1a46138454b433b80b6047c225833b106654e48a083dd0a5e160c94d83b711f21a0c45a86cd0b9e17da19dc007023e1cbc3c2876b00b61d64a06869f2882464c29e853307760cec58944e1916a15fc4fd92df09c221c21ddc8df07762452278c5e10d461b320a6d1b10aa20532194c71f040a3cca041c44b0ce24a5c06886d30d06557471686670b4e0ca2027c671070a09b432e80890106179ca31947b009e0e7c18484450ccd10a663b8c5d08523e4c63544eb8ba21cfa23fc26d01b911f613a947a88371784338817103fa112c8bc8b1702ae09ac01686b7206907f60448401252d05c6225818b17821c4c275414d8896130c85791412caa04e60de958880b7001c02d41018b0a583a02dd64f0eb2500c2c0805b002e190431e875d1c7e4d2c33690990956151c71c9441274614f202dd4030b0203d40ff8759020238e402d9441179258bca0685350e52106a02dc17106b2500c3ac81011c72047c2c080f503fe1c743d7805b0ce604e49a585d1068a352ca06876f0e5244f45bf405ba80605c42c080f503fe0d64080962f0a5e1d6471c87af023e40ec54b805b00ee16040a641718eb2040471c94030b0203d40ff8171288207f471f847f0e521d64a208e3903fe58c429a841b8a7a1d342608f5914f107f657a8735023e19b40fe91cd117223fc3af8bbf296905c63ac81011c72047ca01858101ea07fc0b88219041604e49a585d11a961dbc2fa8b0a82e3500c2c08759020212ac71f80f503fe58c42978e390f5e047c81d8a8b00ee053402dc74b104e016c35a890313360eb40b8414d83fe4d2c2e88da11a950406a0180f50b021dac0ff87591ebe0f741f289e1281903d606f80f51886001c08080f501be106c550814d004a28cc6308b2318da1ccc29a859916261d7c3b7876d190223e44808bf318f6221c44988af06160ea450e912118a62accb0784c32b8228fa20dc10101ea037c66d8a3318c2053420d8c7b08fa286c640447d9646)) (q (ReplayFast.packedGroup 6 0x242426c88af1a06338c650810119b10ae615c88d915990e863a786c885bb1ee435740a385ba12ac051413382661692051c0a305ba0e843d790b5056a08642ce43a185ba028c1a3811708f63f021a3c5552bba13dc26384c5080a1eec1a3840e81470b7424f82dd2502045c05182b582560c347e040a385ba4a0408b8fc10472095468d82dd01460b1c79440a380320b744f083dd05b24a0436087c101f2564c05194b11c6e0e8424b82b503fe129c98f40a385ba4a0408b8fc10472028c18686c107b214ac26d827506f21e0433244db80320b74360928113c20f7416c87c12b2603e474a83a1056a07fc24b96af094f330c31d858114f9125e54285811999030670b8e5f1d9e3b4c0608ed488e7156453c8413005611ca23dc20b2595103691981e488170c2c1d49120868f08e45ef834687c7082c97242dd85ba15641fe90af0d421b0483f43a5a2ba1b340ab9655115a06f49aa435b8ab63d4a16ecfcf00320e9416e8925158e0d6c07c8117020e24943a78a7907420c3411c84a7069e0ea44e042dd84824eb4b8282dd166e48921d2d44500323f3c563835b01f21b041b283a18e3e23ac7c588f11172001c53c89e104720f7412981ff0bf61bfc2e8831f16dd0d963b58c9486b715643c4433b8e3e0cec4968ae8868f08e496495310742416a1a1ccdd1ac10cee38f9383125a2dba100c76b04010c8e120942285f3112c94b8e59003a4132100c20504010b16024822a84031c7c30d41798ea60904b0f412589da0d9200cc0070bda049400c803d040205e4807828d826e1524408921503aa1aec11e80bd0b2e109c1a14179824a080400c85ed007a00944d9921528b615343b180f9049a090435f88a70eb205e44ec974d0ba21dac7e48d4a82f305e458986ad056628f2100c019035f026407d4179963a1d0455640fb826e1d54a2d854d0206043c01687f1084614a204cc30d081900f68578f9720921d5454d80f48033001c04c8019024a00941998179093e18b4002875f11f223dc45a8893113a06bc5928b21129e2c7c545894b06b62c742e885771f264ad4425828d0bf200f458583e304021ef407d961513fa160cb569174835f18b4002875f11f222d40d791cd0bf2315463786f70d3d06be0d782052b1904e6338844b092a2d94389965502724572146c8b525ce2ac48c7417981320064092802504825db40ff970505b205e4b619123092e0014b17958d0c4656a410bcc570aee31c20bcc2412e0a0b64bb681ff0132006424f8005004a4fd447b8f2511fe1f2447c88b5287a3cd43a985f90b9e1bf431886830daa085c3518c8f18e205e46324217804a4fd447b8f25192631cc0bc8c6683e30cec8ba4179804a1e342c2839129560e0204cd3cb0031015e39484c31016015c53a906d203d015e39484c3101611ec18588b08033001c09280190132015c2af84ab022a2954191411589565c14256886705dd015e0128019013204940ec81790abe054c97f810f00ae295431681d90abe054c07c84ab03e22e0c17c900b022a1dac27d853307ca0af463141f18c5a4fd447c88b5042e06bc58e8943163505e600c809903b20094092855f02a64bfc087817900af1d4c12093172e0a015c318417983b2157c4c984ab0bea285c0bc8b83261a0af41ee84db0fd105e650b87bf0afa2c6a04cc007004a02640bc86b4813307c40ff8005004a58bc012970505b207c40ff81250f1e026439996c32b3e563431195a918c907c607a976d02f318b40928005004a1e3c3af88f9116a085c0d780250f1e00143af88f9024a4ad40bc85eb1fe61c041f29627161d06be102828d1559026600280991d3258ba0bcc00527ea02643c7840a813300141628e0d0e5e1e3a00cc0192d8a00642558019024a0d1cac980f50aaa18ac7e0830d03d606bc0f681f103fe1ca4012850d250203e426189e10fae0f741bf83790bfa05541c88341117620440a88807074a071c1ec8591228210f43f2942702f2026454147e581ea07fc01285fd11663c9450f91312a3e468c68547d7804a0064ac980f50aaa18ac7e0830d03d606bc94080f903da00ac0ff84c317622784b60979108a20f742c185950bfa22f442387d71ebe1dac3b786fb063e2c623ebc0f503fe00941ee85fd116a238c4598f25143e4b8c7d2868307221f5c16c86d92a3d1f5e2568bd2868f0064255812501520e3c2568781004a0c2c07a85550c563f040f581af2a6e07c40ff84c313c259441ee80bd0bfa22d4471825505b255fc36c9777068d006654480188f13054c0a781331949006636080188a1b5c14433969a803300640ff850c803314342ac9195004a04942f6855901f20124089822b158a00ac0f8962f20fe0f7400c8f5f0e9e1dac64485d1239a352c45e86fb108e0c7c5af853516ad049600381248a1f09ac30f42458ea6551c1a78351048a143a39ac427090a4ec2286cfcf01e9049609281a98ea60904ad593f30f765db2092c1252ed604942558125035207642af8151026610b679482e1847a0b8412a4347aa3e3d7a0d7c74f216a0ebc1a741a9824a127c07a8219041604947e08323068e04960d481250a1a06a40d7871b035206bc2868219026e153487d921528b609343c4842c8e37153487d9215049a095c35fc7e50d7d10b611c8e290eaa086421646bfa3962e92286c1a9035e009407a820b0432) (ReplayFast.packedGroup 6 0x28c01181090abe1f040038019035612ac62d8115093e3a5438f8c4b11d60f9444a8101033206820d5d7650519066674a8c69096e090c07c97a3033104562be811483432de431d8b6e833312dc18e80ff06362a143098a7c822b127c625410983520452080c71f125a2dbc38f8f5f11d60c7445b8895165102be102855c808312dc7f840238146001c01181370132516c90a854d01f61d8c12686bf04ae0fbc9c58f6f1049008e02096db076201048df80a30032008c17481a904ae07fc0d08c5b0212350405781011a6504260f882e90342095c0ff81088243142c8c041098e3e125c2988a8f1a4a04062e8876b06ad008e02091bf0146001c00c871f06ca06ac0808b5d1a1a2b746a084b7040a1dac39c88eb112a04244248d330ba2066427182430942008a084c71f11e222e408480af894202ba080c0190146010400391bf06ca06ac18c812102022caa090d1bf07ca128400c8c4a8203001c08085d10e3e04843b58d2515e214c4102849682431c7c47888eb1172225409085fa863300640518041237e0d940d5871f2eda21240ff94b111e222e408481f187ca128462541098e3e48140848496835746fc0d0c4a11db5066638f869a820315dc26c4041ae020102033c2051a95010608080a3000e17b40208137013248542a680fb0ec6093435f80672f3a1c6a033c09901f6001ca2d8e290a9a48543aa825700bf08647b7886a8083028c080805f09b60f74003801909ce019c020819916ba34cc68685d10c7612dc39e81ab03421dbc3b684f11842102c69c41a18ba206820d5c0bf011643d494b843d1a721a148a2419989ce006426381990ede1db42788bfb081632320ccc00700322cac2bb871f121222642e8863b1a96006418e81aa80830f7422b800700321c7c5a58ce3136e26ec66c8cf50ba218ec0f8822d1a0611ec31d85d10e7a352c02082030632213c25e8198845b1cf4344822c83e3338c05f808b03e24a5c47096cb19f5019e00c8c7500be006405184db000e139c62d83e7066615dc1ae8abb1656321c42682050ba218ec3e98d4b00ce3602090c205063a0482278c1392961139e00c8c9089c712dc447893289b704040d497051a36219c81a440f96560ee43b586fb0aba2a1a1dcd74512650d9600c8c5a80bf5c0402f4327896e1cf438141ab9f2631a202fc01918ea001c05181010356006402f8c5b07721c7c1b283270132516c07d80f90e3607fc29d86f70df24e942fd43278032103c31d95512a1649ec45d876b0ede1be444c84e30a620c9c084840b1a49103e38f8a8f081e125c3b5876f0eda07fc6ad8c2f009e354a1b2c0070146006462d83b906ca516c07c84f716de18ec14543658032136431d95512a160a2c45d876f0df2226427183650a620c9c1d480b32ae6129a26cc71f17c22a3c24b43b980321dc405f857716ba34cc2e8863b2aa222cc45d88b51e4a226426d8d0d096e1cf432d8bcb0636308427396270dca35020f8c8cb10a23c940038b4b0e7a5284681962718260bd45e584b509e2113cb44928504b20daca3881552caa33ea02fc007048206a4b82976d05b2346c4338f4905de07fcbb78c5b00be02fc2bb81f116ba2b7461083b92b3e522c69c43b98aee308417a8d0d1a820ee445687392a62457441e8d3880bf001c38f805f108e125c29784a702a603e49fc831f11321bec484449789b21bdc37c89f50bf507c6b6181f083570404051800700322de469e8cff0aee125c6ab81ab09ef516c07c809901f61c7c86d871b03fe4d7429d428b8ba21c7c2fb892d11761be490041ab8ba2006467f8d3d0aee06ac6908f19112e22e400c8b79098a17ec1459500892f028c00c8cff1a7a15dc0038b79092e5dbc0d584c489b734cc453929111523502262c71f10420c7426c44978ed61dbc6b196c31871040605180192e022c0c080447b8ede1db42628c12868b1dac344836082035c0405181010352001c24b847b0032316c76d871f098e18ecaa8950b24f622ec3b5876f0df2226427184a7004604241938345081609b41859111150d131e00c8c86898b102c67d449780325c0476d80070516103c0d5847ba42a1cd454e428b8ed61dbc3b68d631872102c6ae422d8b0a203a080c0a30202229c00c9701045a298c76d80af05164c846348c5b205e312a145d7010e3e5b0cb82976d05b207fcacf89c111e220bc14589f115a90a2e145836907ca3324acc8c02845b229cb808019000e3b6c23d8497151e06ac2e8863b2aa2542c45988bd0ede1bbc37d88bf108e0c9c1d483a1045a187434192bd0ef64f5455d8259094e081418f94d301f201cc83b9744894f2d749a98b4a892f3b6c20786f70df2125c25385fb117622642718c5a894f2f84aa888bb1132138c5278b4a892f34f46908ccd19fe54049608862881f1c7c47888eb1172225424b9551081d125e5bc93b519fd11ee9d692252e09040600c970101462c0c080436586ca1dac23d8d2486cb18ec2e8871f11d6352c44a8b2b040a0c7456a81219f262b6a080c0a30a1a006400397011db61c7c09081010132516c90a80fb01f21d8c1b2824d0d7e3f2429d41019db6040454781ab2a161dac6928d4108f714c468141218a5e1534080c1010ed6048469241019db61c7c19d88f111d6040445c88952a0218ec207ccf5276a2dba1eccccf07ca340a080cedb0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x38a41ee907e856700f43e08b2a853b09fc1d1803c84ff00f411cc0190ac231fa095c55f025613cc15a413b893e4c4a05fcb3b180633145648cc905ea224201ec019007a04ec05f835d18d902fe09d803d003231b441b96db05fe02fc01e801918da11ec628800518be1ccc09d8025047226cc1f7878e847300949fa88f911261ccc78c83dd218a12fa09dc13b053a02fc09d8115007a00941f1847b047226cc3c7867b0b7e0a54a254239817e04ec01e847b000a04541f1802504fe00141f184bf07c61d7c47c871d218a0f7458983c919c904ee01e80b3803231b204ac13b154100f601e82390b1a00f411c86990e9e0d0c01e82390e9e02fc01280191322452463c8c610a6a4a9c47c80b30af615dc519809518a502ce01285990eda02cc5934239807a08e415980990b964854a2d8f4904ae08843f8910b22ad0ace11c803d017e006455983bb013204dc2e592150a9a516cb02853704ee3d24bce83531cc908e605f8239022a02fc01e82390c5a0acc2bb8301000a00945a78c55061e0edc62b42b3847202fc012803d0c5a0c04002827f861e0e742d58da8847300f405f850d003209fc5918019004a318429a875f11f20ee4059c89300321c7440d8bf307520e8411c8a790166314c50e8a3282774f2c533403d807a0acc33a8cb9027600f41598675017e00941918c6b106e16fc23d812f0a6a4fd447c8893259a10a2191c0bf007a0acc33a88370b7e0f041808323289626ca1e0c7270ea609042ec90ec86470094180800516250ace191803d017e0094b8083e707825dc404c945b01f6323cb8680f9147a1db462e974d05650f9eb8681af13650f0605f872f0ed60c8c01e8025022a1a7cb868c5907d63152191c0bf007a04548448025064631ac649853508f61d7c70683e7097d0c8e05f803d022a0f042bb847b169e0c8c62743c18ed602fc01e81152112009423d83c087d71c743f943e791f2224c86283dd07fe100c78c83a719450ede4a9875e822b1c9c3a993f326fe4b3c12085d9022a037a191c535004a16141db86830d1211ec1f382fc807b02fc19183eb013204dc01e854d01f65e7438d80f487d700640128c610a6a0fac2bc84a118850c8e05f8025003232043b5872f0d3e14341dd8c8106460ee62bd8579174628cca648c4286471dac38e88d70b3234443ed8d0e817f02fcb808c74817f0c8c05f83af06bb19d465c813b8b7e12bc00d80290276599490a80fb276d0c8eb808b2b017e0c8c3a78699075e0d0e33a8837095e16fc24e84b0864702fc3919701075e19d441b85bf08f604bc19183432962008c1ae8d251a064ca429893dc86bb52c446b8919190e31a42c28476868704bc19186750e464cfc86281ff07fe3b6c1a18d251a064ca4298840f1d2a4f721a1c12f0ed643141ff8edb07ba4cfc0ff802900361c8c46b877512122464423889906860d7466c93f901fe03e47018a6486bb19d465c91810f1a1a0c1c895bf14e2595a1a1c7230ed63b6c3ba884717f6276c9669744817f02fcb8083a5053b485404c945b01f63d2c7a4825704421fc47b79156817f5c0459583af017e1d3c1a183af2e0211ec0119701190e02fc1d7830f2e020e7423d874f06ba0a74648439d8e9e0e7214ec723138223c446883b9053a2704391873d0a62138c1fcc5d519190ee61b4842e86bb1c8c56a8adb0a621cf41dc8aeb0eda0d721dcc727218a4cfc2ed866f080e083c22040bfae0202fc595411586460d3cb3680f1068102fe1d783f92e0231a41d7872308f65c0424d94b1022a07e405f83b9151e14c424b8d0289370ebc23d9701218a4cfc2ed866f07ea0ffc0ff820f2cda3b6c175840f092e321a207cd030a62103c1c3847c892f08b464842eb995e0bacabf825487f31d4c1a1ca7f2ed9045671b83430aee045467f8ad519b233d46098cfb23023f0c3fc43439c6e52c446b88f107f22464468910d101e46046af83431a422b6c3fc8c1888f71564180859f27e625742ec820f2e550fe66b0955907f2356a216c7ad0e4e1d3c352862707a21e8473783a908171594b39440188965baa1fcc5d517390fbe33a8cb92b8a2deca8843b98772316a1f3c3650dbd0f8e39987311a0d0eee00c803d18a50ebeb8083a5803231fa1cec30b07525184310877b0dd50d962ed86cc86bb1754271434b8e421c8c5a1433b8ce6114c07e861e863b2a0407f8cfa8637130ca6e431998aa15dc637430d8e3e125a146c55b11461c9426191ab232a44d48368a61238e5b02145cb4b13b6304a126d2850116017487a81ed032e08642524209a81243fa0f8c2090739068618683e2823b0474a1484f4822b35042bb8d028213042427083a4810f10040439296821313841fc41018d0e203a051c71f0459025686b84c3000e2f6c2278a9b0129008e1a58c5a8033008c08a8a19022a008c05180070abe04240d58133095610b43e0855f003217b41268c5b020208240d0876b221a07c41f2849f198507c638f88eb112a3e2c26281f101f2135c18d80ff02a6213c0ec8a7c8203157c24f8c5b020227cc19d828b0ed603e45be815301fe076454341019ab61dac080424d8f82316c2be849f262633345648cc5199e2cec0598205077507c627493f9096e4bda08ac0230212066408a4101a64204020ccc4ab0f5e157c0998f29093612b41d7823d09da4af43638254822b) (q (ReplayFast.packedGroup 6 0x431499f804d0bb603ba078c7e10fb103be077946301d903be393871901e20f32076c1ef01dd031633a9369218a10e40608049095e176c4b980c481b3483437340c5a18a4cfc0a7804d0796176c33a87272a4e3d0c0168f9f2e5a07b42b581c509990306257867526d2176c862933f0902012415a870f0182083c21993050e1e10e4969856f02ce03b47b385252e3a1ec43ab40c183d6487c969953d15863b2a024c2e12c8a43142b4933f009a07fc1e583dd0bb615942c182b50cea1c9c219843912e612ac2578f672b12144c26682cb04e2457c1398fa12b1e09649698049209e077c06085212a49030652080d909f24f240ce95c701f20304bab81cf0be216dc7cd81cf0e4217c4ba88537199e3a5415640c181823c047118ea71c160d22060c0c1018a04a43fa8f6510f21f4c1758e1f1c422e3c20e42eb818e409a062ce111d463a740628f6a85c343140db81c1296d0ad633a87ad056a41c435286e70b52591215ac675273e1154a1f848d20dd09ee0fc827a8567000400b429d8942012614e81af0092011483b920d126a095214ec7270cea0a743da959504710a760f6823d218a4a0c14e8f1307aa3d9c0e19582853b07b411e90c5250608e43bd847c851700048d6427f8002047a123c001139509063fd81ae847b07e4abb423983da09dc90695770d5219b437341af83da001c11541ab84b656648b694cc8353458c38a818a834f1c8437041a1870e19c423096ad0e12170a0ccc72311e104863428a06807f12dc39b85770b0a14c48c0812129fe246448d891f112622844578f930a1216e401f8905082a0fb209dc721287104de10290be8267147428c8f58825f02b405583b282571e040c941258b823b9c2b74117ab364b0a08ac7b3226d03ee24386ca817f124c3f140b3804e006c11540998e46557a04ac389044a4352000c0070001017e232958a804b5ccc6344019ab5a00b41138bc4800b4f2c53c84c3003a3d642064001800206bc00240018002006417480050eaa02642a6945b242a095c0928e2900bd006600280bf000204540598115004a001400c8099012a516c90a8c6d188604940e38c530a6e16f204ac005013204540128001003215140d4945b242a03ec04a8c7918da314c07c81c70e6214dc3e593d3096a466208ac001000a045c09b867d043616fc2a686b104ae0454adf4125a23e108c80f4117803231fc5a3800481eb1eec1504005800a12ac07a8001022e02ce10d80b2822f006408b8c6d0aee15ec6298fcf1465045e07a8025000a00646308c6d022e320434c83b0822f14d42c28a4681eb03d40028b61000103d600291bf074902ceb8b80de800b0004002855f05c204cc79440058002001433e809b04365c0423d8f472bea25c42df80df07ba5ad412b86b1025e0b64ade81150a5e324463483911db602cc07a4115aa76053c0da810303bd03d676d8955192a0ea44e088d711d6238c44a8f1919ea33ec34286d6816725543b5910d1c76490a002c001003202cc0028c8103520662002c019000202cc07a8c5318c231f4002876b035231e411c8e9b188503d600c80b301ea04ac64040f5816600643e08001000a1e147e78347022e3f0410580f518fd02ce00c8c7d2e0204540028001003206a40598c6100320004140812518f21cf462983a5004a1d7c62188f911fe240444387c9115e446c36986d92c1e2944346868b0196161c4c58fba824b34142988cec822b3f3cb808005000200640d48c7d18c231b463c81151902278453c8405034211ca08ad3d10d1204541a28cba822b50c408a8d2a800b127c00081a9003204941c6808b2992318463c8c6d0e7a0ebc012800509aa314a092c00103525c0400c80952796318463c873d18fe0094519800518a612dc3e580ff164500f6392803c822b4ecc6898d450b0a512201ec7ab1e7d00060008137007a152404c88112446045417b81aa822b00f400080bf8132488c09b85491022091c0d587af0249000601e84ab017e00f42af81330002009438e813b0e4e04541d180df0332088410781a702de076497f81510b7e59b48a392830ef21e04337843b0b9a3ca4670969907a6160c11e8ad1068209542d582d904822e0c36c919d11c23c9427e8c5d03464b8a120ce891c563b5c7888f0b007643ba0d3c001007a04ec08a8199017e037c107862d0746157c012871d282a09045c181a70a6609fc632851b16da494a13fc1990abe176c33785bf05d654ec2e28d8c834f505438e8c5d034e3152120cdff1b5104ee05f803d0abe0004012801918c2310c399813b2b26076462981530a6612dc2be846e82770064621803d0abe295400c80011466160463e871d19021dac47887c90a1a510c63c40bf893e00f2000c001007a5e5413f4001800212ac01e400184fe1c9c000875304825db42ec8a4480030acc01e8199053a00f413f87c112aa157c24f80bf1a4233fc6b18ccd265215f43b588eb112a00040ec953b0b7e1de433785cd1c6e1f12000cccd19fe15f469084b715de2a144f2904f00ee000205fc03d04fe1f0414e80bf027631a205fc7c1093e157c099895503b254ec0a985bf01f219bc79494b11c6e12b411e929904aa094c0aa816505b207fc05f86d711c620fc46b857d051504ee24f855f0276413c4aa8abb18b65d1464a8a3b189612dc3b588eb00ee2254000c00109d2) (ReplayFast.packedGroup 6 0x1a242bd80a3294224644298893123e22bc01f8c3d0aae310a01fc57b0b0a14c425b803f09ca5b5c2dc40678ba2019a0c3c5530e4a1ecc82e91a90986061c29f43af871a261a1d4c4c31f56104a1d2c39729050e861c38502848715f4121439d800214f207bc48b01ed0e662c09702870300049a54367800238e218ac0012c9d03a60009390810703a404141a18e620c520bbc1a102ed0d86000855086a7009c35b434b804e1aaa1a4c2a516f101863c08060868714d41ef43358e420f22199c72714d10c963b5836085c752547e6421d871a087216fc43d06a9097610d801901bd036606c933e842f175419341dd870a11fa0edc39703e906c63ac817e83170ab41cc86e882ff0004a204147870a0b8c1a140138316004a092c38106722452032c60b00ca04162af899280cb164c3d781b100ca076c0bf96530ae21c3c10b82df04b901962c981b12d1e1ebc03281470eb604143878124828f164c3d7908103ba1c3c3a6856d2ca659840a396811dd20eac3d383092875051e0a381b083bb06c40a38eae80cb4b844f685930f5e349c1e181d9140601920d8c0010b261ebc19293310f4e432c387856d2ca659840d881dd06121724a1d4325864a0b5485a43259ff63a84387965323be17240a7408f8d5e023a0c3c1872ca90c86abc860486331c8440743158e6e1cf469242fd800248aa06cc66d01b225ba145ce7705150ae60008b96856f1ae428242a98a621c8497c42278b464f32109d08301bd062e2ed818b0426089cb71845300590a963ac8267800238fa131c7130c0213d200fc02b003e08aa12ed139042f164c75082d52661079e05682c91b69031e0298fb7056d00de02980c71f6e00da05fc65f1e71023600d831322c6023201bc037056d021619a84a681070c94997405f8e3e23ca02ec3dd21e9008e05f89b300ba0a0404181f9010a0ccc08f8623042e008c7bb91bd1c1a1d1402f81e70632216c3498420817f26cc02e8281010607e40428333023e188c5a780231eee021417d89b300ba0a0404181f91c1a085c02f81f48107020c003808506a60d647bb80228107020c02e8281136602fc04280830c463834126c44b0ce20e5c1ce86832aba199c2c1825911ba4064b4a4085800202120fac25b0d0e0d9c3f7885b0de224848db40ef81164a5c077844b0cfe1b340cf86670e261c54383870d04ce59541a591ef13a506de0b2826d069101760db857700ba07460008007281906de02e81918002001ca2040fda772550c016405d80ba5632077c16309a2595205fc17703f1017615c805c810b258c5c44083a94e1fdc620405d80ba32c4041805d0322021417e85d500022e6c0038e9905e63ddc65a89b32a921b7c5798cab074218ec2c192510e7626cc3b88773123a20ec8db84b5229e017e1cb862280bb3ddc042808313660e3402e815f03a25b9a02ec495206a5a24942805d04c602fc02f83f102c61eea05fc05d04324ee400c838d0e4a43d4126844727da1eec0b195270e8e307a042cf7701361d14041800113661c9404280bf202a042438985e50bc637d419080bb01de02dc07e40efab0615b43dd887b01dd0426318863509224de205fc9b3071a059405f897b229e1ff438b8116817f09644d98583017e06446558cb11736097465a40bf84ca05941c6910b2dcd02163a28083000226cc1c6808502ca325c1be81b72026066c0e1946d2d1241cc94289dc810b020c0008007136602fcac180850e2e5be418a856d0f7607d415480ee810b26cc0008083017e560c3a28725074a021410c975c810b0e944d98001010602fc04d8745000e1c943b88773055206446558cb117363a6465a85d30e760bcc34381090e324f3c25a808511da0a8447182d90dad0426ac18745071a0a9498b40bf817e04241d2c20b166504263a2838d0e4a04242f181b702c600b43dd82a5810a511c80d41b78e260e34b1496e70ae64a140db81fd88865a22084c38d0e324f3c2b38b10817f1d14003838d0e4a1c5405f831502c6549cacb9548817f1c543a281f529de18c405f95d301fb10ac2d74083800226cc1c6872512e2261c3d593c7136603f404181090432082c30f41098ce60e3415582a5010a143a041c00713660b641738109096a1c4c0fe955d090e020a0fec7710ee632ac6588b9b1d3232d417e873b05e61a242e8863b214904262b6956508a25a2207ec6731366160c1d0844b01fa1c4c0fe8108874332ac6588cb52d1a0bf2005c00b00ba3fdc94242b98e4a1ec41d082b91faa26ca15cd0b905710e864d9838d2b190e7639d83970f1624644299695097623a21aecb7b2cda2f121a9cb1d0aee2c821a5d0670ad900665bd808b071a006408195848693543c64b434784d209d48ba434384ca0a9a1a0c7b90a5632fa19bc1c72e250c8e14e953c861f1c8c40d43018d860b4c7908bac85ff0004a0642f7800253ca175c58527b24602170c0010a7a31a214bc4852ef109ce390952b1bb5077e38f834a839f42ec0159788838b0a7476c419d81fa15b20b3c7ff22590296344873b1e4a22fc37683370149011e0e191f68027176c9ad826d0026055c023412980020ed2078c7b10dcd03be22a848d173d0316113821300590306a1f856e8093000433a9369218a10e4219804901820a5c33a93690bb64cfc86283cb009a030407880c5087203bc072966c81df))) (q (ReplayFast.packedGroup 6 0x4ceabb827d060e0cba093ce511cba184472d412580e201bc59089d5139a4d649269160820f15ec2bc892a81d301c4035806f210a456c8b040e3934e01944c440c784da19cc5e081a92002199a058c0070691021e3ac8001002e047c0588007018e05fc04382e11f2e0bfc5e488810629021e05880070eb205fc00080c7023e005c27c87330a6a1d7c47c88931de2008c17f8f1917920f7418a8671010e05dc22592970c6643d452f825709425462058c0b10eb2001c17f817f0a6e008c1b0876b01c64a6caf888f881c7001c058875905fe038c1f283150c82128413340e3800e1d6400080b105fe05fc29b802306c2047c071863d0c82091c133854705c2161478c8893248d038e003875901620bfc0bf853700460d84512929a81b7518c1bf40a5814a02c60008fcf002d02960038759014a0d9c00080e3002e047c06d875901d20214590872f01620bfc1708585096e2bd4092863d048e111418a8681283e0782074c0db0046000407440e381b6008c00080e301d30d645c68b8905522e2a071c0230eb21dac1408001023e005c06d80851ffa038c123864104ce54f4191893504a5036e00080db0161038e3ac80a500462c4c1b340b18162190405283610ed61cbc003875902fe1a7c17f40db823e151c00380a506c21dac011875902fe0bfc1c085371ff902c600382a4814b02c405280070eb20004063801701b60bfc7cb82e101c614d418a85790e81038e00080170eb2001c05280b1018e036ca6482fe81b715dc29b8740816302940038001023e031c05883812b6a000400b875901b502c63ac8007018e000400b80a50162036e18a8bc91f9e0bfa058c001002e001c3ac94c900460bfc39880c70002005c08f80a50a6e1d7c47c92b50161031e000811f000e1d6431e86410702587413340b1800e05dc58540a5800e06c203ac2f701d22d9a034cf2511961e2ca668d6080bf15049df4005800a2782019c01705ed0016019867307e613048a98f970a8242bc00082bb0e52017c4ad92b304d6067c0f286a90dba00140f7902903ba14e428e979080bf506439482bb0066261c1f984c122a63e5c2a091e32566067c02f87952cba496202fc0330ce63e5c85782bb0e5209ac0cf866908a200143a88340806700cc1f984c122a659747cb8541075100ce8578541207200ca02bc02d28c65aea019cf970a8242bc000803317fe015c0348aa700bd01a60198057283215045ff83f31f2e42bc000901f04d25424a81922080af50641f981070f7500ce01990af13ba0fcc39492b30266417a019c0570982454c7e08427215e2774394905f2eaa00ca02fcfb3239e3f8c8fb82a080af42bc4ee81c322810156102820880a71dac052805e807f13bc0114037a396411200ac641190d00462bd85850e721e143b585b10d9e005422b80570d121a3c34880531e4e206c47989090ca216ec1cd889f111a072c88d8069002205541b18173034a015484284b5087a15d2008c5850af600542d8873908ae015c34786910ed6014c79386510b760e6c484888d0396446c3c286cf0d12201c034881b113e05bc1af8011210a118c0bd843d006e393406d85111c2612d49a740118b0a15ec00a85b109f21ce422b803f00ae1a3c348876b00a63c9c32885bb073623cc4288909111a072c88d87850d9e01a40b7835f00ea01dc06380111c2643dc70a40558a2209e43e3401180aa3f7c414801101c6097c1b5406988ae13e49164053802a115c2d884f90d9e1e14916801508ae015c348868f0d1216c427c87390b0a15ec01f86cf00a636f454e8483090237b46fb83c5245259c2029c5b1039607240298483090237b46fb83c500e23fd2029c4b3244a03446e98d7b1b3a014c85e87d1245d015e1a186cf0af6161439c878509f216c48c0880f1efe247438f87c90dae48b470294a5090e1b2c3068d7b00d2527c3ea403f8d9e1e143238687101e48b40938e04802b00fc00a83b1068615ec0b7835f0b0a1ce48bc80b10e3e3c9c407865107221a1c09c8057051a2e4a02bcbe300ae006c12241398af60054058871f0b0a1ce440786870552315a058c01506d204e463d857b0b0a1ce434380b1101d04e69e583b0807f04e401f8343190e4a841d84139807e00541b4857b0b0a1ce409c8ce70632350a09cc6cf0af6161439c87850e3e203c15481a2802b0ec400a86cf0f0a13e42d88138802b00543a283b10bc205bc1af841b02ae24d417c84330c6900561d8803f0686321c1b4857b0b0a1ce43c28015029a1a0c5dc880e807f0da41d8857b0d1252840518919123e214c44988af007e077c3c2814d18a5077ea5089191126214c2bd80a30d12247c457803f119a0da430683b106861b3c0b7835f0b0a1e1427c85b10d860edc3fc8a05045a38148bc90d31be6105421f887f10da0fa46f383fd03be2b3c48983bd04e50ede67492a11a910da61d883692e321c34a6f43198d0e0c621b4c3b126fe0ffc2f683430d9e1e1464386892942246448f8853112622bc01f8369218a1b0a1b4d37f0686321ca50891910a60ffc1af8001076e5a5412c896f083257d41b443b7a55a2eda1d8c3b1188a4f1c1a183b9076e15ec15443b9868615ec65e871f014619446438ba705521b0465043438ed60d0a1d8c57b0ed61a24a5080a31232247c4298893115e0d0c01f83b1197a0ede9568ca08763) (q (ReplayFast.packedGroup 6 0x664037c007129d003e0058929007a01bc01786730ed6268c392806d00d61ec4b4e905d130225f400789770116263c79b8225129e059c9ac408b80e201ac1f2813b11160f3a007c9a30e4a00bc01e806f0f6241744be86732d3a260400589290af61dac036807100d6004c2c5898f132a0f942e890c116a2253c0ff800e80f71c7c3ba406f8ef60e241c282bb1346002c036806b1252253c4bb898526b2216442d8807124244b48d2898124f225aa01ec02f0ce6268c392800b00da01ac49489890f6644f41308977129e4d6442c8807225a26048d4818701f225f42c0817a805f2664017803d134601bc03d899d12ee5a548df896a80f701c4037885711a2446432989950136263a01ec02f007a02042bd806d00e201bc4bb89990c964e54a97839712d6263c04a894e807b00bc4cc803d00f50206005892880f701c4037916111aa216c4d1897712fa26249ac8115129d00be0178385134626644be803d2de6267201ec00b12521604038806b00de26bc8b0402f870a268c038806f29b619fc9dd8989133226748b088d1123a08544c28b47134500360b5828a8017268c2b0800b001a07e4392898902ee25f42bc8007129e20ac39192b90f56269c88d888b12890036000800d007a01b44bb89a7131225ac1cb88e910b6248446e91a50b0643e44c2400d80da00342c18081000225dc4b588e92032462a006c03d134e25dc01e800d005e000403783b512d60e5c77c400d8102022c006809d00f600bc0c0803d00de00041da8ed1076a01bc2a78ef70b6a262204ec02f010200f4035806f011604a4736408b811600044b5408b872e25da040c03d134d00be006803d00161c940358935017e4f0c017827b016e058c2b589a10e8e1d243a2813f2cc22654040813901164f9473486191cf9022e73f8e831c9e141c1034081801609ec13e81fb015a08f4038806f126206240c28003026646343048023131e4e540d8402f805e198432c800b017e0034040809d00d63a3c005899d03e639e43688e8c805f002c006803d0116027c33080bf126a433433080bf0d9a26542b589890cc21c94a5283770e8e00bc34489a6813f196400580bf013b1ec4373848101ae057c821408b80160204006807b00d6002c4c486610cb202fc0458e6103063ba44de86cd2949022e05f806b0b6a152c745407b807a26244d38585130900be4f3858513850036005807b017e002c03d8935007a01b4035800d04f608f413e80ad03f615bc8dd84c3219a008c4ca96610116027c04e8619005e394204fc27d03f601b40358e5d131224c400189850c121614003819e813b09f40fd8fbf00da01c4035806f1cae3b0c49880030f0e18240b9408b9d9a3adc30c8ec68103198488780810f625c74b3a400d80f61964005893500da01ac006957d0586035c00e82ef08b62654093808188ce466a006c647001a03c4887400d801a027c04e806d00d6394472e8e5b1caa427430890a880f7441c03d8081221e19b45e386648103441c005802e80f701b40378ebf220e01ec3d8910e80f7441c005872500da01bc03d8655031a3ab44c485b50ac63af203dc02f220d00f600587430f5600f4045808100f603bc883802f220e1a9488740ef8cbe25d2040c08b007a002c3d587430e4a03bc092893f025e042c00080808217441c313910e8103001c085868300da01bc6db91070aca16a4235943f0f060204234818f21160cf427a89952cc23ad40118eb90c2e2e744cc412f844e0496045800b007a03bc883802f007a002c04580ef0f3e1594037806d1d82441c3d58743000e1c942d1965508a6049433287190f0220ac011811d0122551c097412580da01bc2f085e9132a598475c86191d6a000449340ef8f561d0c39289750cbe102c49f408b807a15a49e68da7037600041d9403d8f56001c0058725007a022c0c4878310560c6c011408b8116002c3d58743000e1c94036807100de3aec4ba9673059a03bcbc1882b0986008a077c07100da01bc75d800b01161eac01e80070e4a1e7c79d8ec9031a3ac4036806f12ee26244a785b32a5d022e005800700da01c4037893f01163aec5d08f3b03da3acc49e894f040a2c144c7408ba79a002c01e87ab000e1c940c485670f0620aca6e8022807b1eac3a1872500e201ac0378e71177625d401e93cd127e159c79d89a929c500f6035807100de39c45dd800123b5002e045838d00da01ac037800b02ca41dc0db8bbb032a394c1348265007a55249d7810f089a3d8201ec38d02ca065422193ae80170c6c00380231faa053401e8019011606940af80ef0016067a077c38d00e201ac037844b01de39c416790348017053401e808b1faa01c4035800b036204940d18e84824b3f540a68019007a06c43928f3f024a022c0d285690ad6111c0d441b180da01bc4bc952f164d06a601e8fd5001600640d281630e4a01ac4ce86871d1e16144c287470f7621ea0d2c06d00d601bc5dd8e53089626e472e819f1332068e343899c833f01c4037896482e7275c9ca89e2829b0e34392831b0046053400387ab10561e0a0a6c14d131103a633981631dd6057c01583c70675022e7bb838d2de626244ce808b01d20536036806f12fa25dc4d38579223654bc442894f10a23e8c1b6896a81d306dc4be899901d2269a092c7b10f5627440928bf0827339ac74786191d01) (ReplayFast.packedGroup 6 0x584392872b000203ec64380ed0e0e1df41b382670d12381c164802106020a4c16e41618e4a1cac07d8c8701da18ec13340fb8e4a1cac12380fb02671c9c392872b00e903ee3838729006203b413f877d2afe18f409980fb1c0d04ce076872900621c9439582a50d120d9a083c34f023d02162a680851ecd03be043807481db153404292fb166d024e97d8873010b5b74ad74071896e427a019d3a7006309fc01880330eb201940388007010a008c0bf82ff04ce091c29b863f271a024c47c88930a6e01c4003875904ce0e9c78c82fd11020e7206fc22101dd0216042827f065619bc00092ed252a07b420392830436041a019c007000200ca018c001023e00c40328087000e499417b40af86225452018c0590002047c01880df015e0e1c7ba80850e4e176c110823328c64f3a06fc065010e001c06f82f6815f000408f803102c2021433785be8063001c032808705ee000408f85db0cde0974018844b14be420a018c0590002097408f866f0bb61c9c06f8a5f08a61144b36820f0442058ca9380ed29221dec0578ba1006102be08f896f0d7a2eaa042c065010e04ca02cc065005f1d0c0e88007005e021c17b80070e861d2c042802f015e016447c874f023e008c0498334829b001c18a40af805e021c3a7811f0e86001c0578133800e0bda057c07104cd01669c68246805f008c003874312aa1c340a6802f02ce0164057813302e21d0c3a6870d02e65c6468941738e861d2c64382f3096e49d20b8d7191a9104ce0578059005e059c0a68743004632343b687430e96321c3a6872d000e05c425b82e0815f1d0c62d402f805e01663a1874f172d00be3a18c75030a01640c087430e96321c38680af232e00bc1ee83f902e502be0c080af02661d0c3a58c870ba212dc0a682f30046001c4aa817307ca49d46644173896e0534179808500461d0c39687030eda3232099c0590f5a1d2c3a7870d0d4a200433686631e421144257893905d2410c2d49071073e08e412940af8e8631fa02cc181029a0bcc3a1874b190e0214011800712aa1cb40c18185015e016488b813302e606246a681871979062601190590eda0c7466484b91ab9016625b82f300b102be25b874305e61d2c643872d015e016602c81871a9a30e42e883e50ede0c9a02cccbd00b2300a057c2f30e861d2c6438007222e06240c38cbd159202bc52541899a9a2a14a80855c830f40bc63f41858e860742099c70d0e2204ca0c1c0a30302060c0c28085004612dc920814d010a1d0c3b7933f03fe061c88b8bfa830f0bcc2ae8a3a830b0214011818103063c6444b888b096e053417987430e96321c00389550e1a5ad40c2911724ea33245758399150106164e0947c8307060425b814d05e61d0c3a58c870046001c4aa83dd030649d48628cc883070f740c0814d010a008c003874312aa43143a184b705e61d2c643874f0e9a1c3438792750c0e07fc2ae8a81089e445caa489c1027e24cc96e971283031d343a18177800e0b820b9c5d10baa3522017d6b5005d05c6179884e82cf1c3438786cd0f3245720a6c0070e862caa09cc2e9127104ce890879b220501c6352802f260201c2042c74302661d343a18007010a1d3c25441338e9a00943a18c7481db001c076955a824754ec091412f836a540a094c73d0869049e19f82e90436368a08ac127070a045433e8e772bea0cfc174821b04ca0aac242821d09bd049e1898af2822b0454b5a41259b1a183a08ac713001215b2085c7ad0dce1e8c85987a080b70e1c02d410792060c4c19940a3820e316400382ff021631749e38b470ac2158c62a8c4f0046314408a80a318a504562b08c51168e313c003928b020e316404a83451879042e0038f7705fd041e7f481d081ef16b4ace96aa81e32b6c10b8aea81b3435c3d680bd22761b9c16387a2805f03648638409085a0f44afd82b523b60b3498e802f216d03662ed91970d4a001cafd8a7b07a21eb4078810700964cfc14e966d2716369406c893901ca595407b8b3702a206d40244107abf629ec35295fb0bb61eb499f919701b224e4b3684650902492459b81bf009103c62ed8439232d03be10880de81c71d44930842b29de590a005c00b0fcd036eb668c86817f5b243be832c813f404c0cd409d8956021a04ac3ff2dee1c343b3408b8d3a26aa040c2f5046d01c63d686a501b101be037828705123722037cdbf050a3702036c60d0c8901ae166929d219d00f639d9386805f1c9c4ad83d12bf60dbc15a40118cea12ac1c3816503f208cc2ed8321038a036a007c7212141002e037800b00020d644b5400b9346001c008800b001e24944d3400f800e004400589a30ed6156c4a787230102003c49e807123560f7437493cb12f90046003894f0e4602044d188070ac23ddc4c489a70af61dac484400b801601b40358929129e44b44c0400f80de00444d1800b00da01ac18b8081007a1eac0078977070a00bc4c0912d01fe200c44a8f930ec22612007c00f01c500f600789a6805f5a74a9181071055004600789a3001601b403580e3125215ec003894f26b22164403912d02f64d9c4c0400f93461c94005802f007a24a42bd800f133a022c0b8844b12ee00444c284c90fd641cc8ae84010a8603cc2c18027003626042658721132a1a2439b880e811700f400589290af61dac4be911b1116)))) (q (q (ReplayFast.packedGroup 6 0x1dec2ed866f064232e4b5a9657195e55fcb6f406da09649f40cd40638bb619bc190933f16f6112c1b28157059e07b49dc802d22ba0d4c249879309322d92028cd4f0cc901369ad8114806f1a0c34480da806703fc18f81ff293a0d2c554402987ca259c12140218ed6235c48c97592302081a00fc01f0042095200fc729003e12ac01184a100421c9c38387050efe1ddc392877d0e5600040148031006642644938f21190e00740f588010546466c0288aa315aa2b245728a9315d6078c17983e50eda03c2019c029003e12bc01987050eee1c2407b81311ecd00a6000801f095e00a4242803300421c143bb877d0e1200dc2a685290382572405e4037803e12ac01484852b12066c0b0403380420954014848f003e00843bb877d095e1b9c01b80330e0a1c2c1698f67027a0d44796403785aa5de2019c0290a3e070400f87050efa12bc25580d92b1100a60148001003e00843bb877d095e12ac12b86e704aa591c7ff82d313563d9c042816080531c143848029006e149a014c01f005200cc6fd84a108720132019c029003e00cc6f7843300c6378a019c72b0e4a01ba014c01f0e4a1cac014803300da36bc037cdb305c101b62198dad00c7128407640338052007c6d884a1087203b46d640298052007c01087770efa06b403185010a0e00040198dd11bd620746e281cf0dcd00ce2508437087203b46ef40298e0a1c246be80291ada00cc6bc85270a02018e392872b05c100ce00f84a1087200ca01bc437261100a66be87770e4a1cac0368d79005213e40318d6b028235bc2e685b502fd00a603680011afa1c143bb80291ad6039485397852e421e9401b4029803e01b46bc849d000200843bb877d01f2018c0a983cd09fe03540d980291aea02f44d8843080db0004393877f0e4a1ca43958143028a35ac03a854d23be064c00b974480d70a94a8040158c760052028c02100de36446c482831b1d007e00f802104ad01360768de2806703b46b9401f8066007c0ff804d0e561c9c3928729087614bc2af802300ea0c3417f404d8066007c6b980211b9a032481387d51192000421b84dd04aa37840f590bb0eba37a4368806d01dd007e00080210e4e1c14385877f0eee1c94395804d086601e46ba806b005600a400f82810872014412a8df11bd6245c4938e470eba5d4c6ea4051886635d40108dcf019210e4813825500a21f4c3ea823f090e203441c810702de4ebc0508dba80f3013407d84330e56008439387050e5201e46b88d77011e183421c967104aa0144a778d7910ea21dc11f84872c86203441c8281012641a4083816f275e35bc06580a1906a02840e640938e4a1cac39482ff093e29b40bf853105c1023e0008021087209546bf8d7903d6591c3ae80ef1b0501e602680fb0002008439387070e0a1ddc392877d0e5601ac015825500f227a449380bb1e2e099c03a824704fe18ec049407980421c9c047825508721cac035801f05020efc014804d01f610cc3be860d047e0144243810702de01e406680d1053212cc85a90b0820f1ca4395972d024619240a740cd804236446cb80c908ea217a047c3f100d70134395800100421c9c3bf87250e521df4208843908ae11b4251849f092a09540f5964305020a9c3dd87dd011e3c840358ecb025a36645368d931b0e1d7419c80cc81f71c9c39483cb08ca1042019c3dd0e4e1c94395803301da01d424f817f010e1c94395872905fe1c9c03a8267004209540f580fb1c0e18ec643926100a20b8421b85311c0103ee392872b0e520bfc1338001004203bc930805105c210dc2988dd10da237f2077c7070e0a1ddc392877d1e42249c3328e36816709fc71b403380420954059848707ba1c9c383877d0e561c240f582d3006603449b880bd053203bc85883db046a1eea077c46701d900ce16981eb01661a0c077843d07ba1c9c39287290e56000412480750876157c930852f004605fc17092b105d60d9cb5c803281db1c9c39287290e5603b2077c3dd0e4e1c94394877d0e5611c4076c07505fe0f9417e40b3804209540f580012175023e6bf87dd1b3d0086010848100421214384856c806b3f942b640218e0e1c14385877d004212b42558035011e346c8718ab9207a041a047c0210abe1ddc04740358042157c25584ad0eee00d4047d68903aa552cb9040358e0e1c14385877f0eee1c943be8d1b05de438c3578ab9207a410c0f380ec80431ddc07d8b372d1200d42c1802101ae023a010c021006f1c943958132806b1c94393872b01de03ec59b9689006a00dc06b90e2806f000407d96890e0a1ddc01b87050eee1e8c341872b0e4a1ca401180210e4e1c2c3bf870905c201d417f817f0a62058c8ef813f06f615cc01380b3087a08bc55492b1017e00ca0b1c7250e561ca417f814901f224cc6b38d6506722e5a01ac72500421c2c3bf85af0002540c6eb80352ea503ee00080210e0a1ddc07d973902c31c9c385877f0e4a1ca4395816105c201d417f83670a62021c340975302d20dea0b0c7250e5605fa099c17f0e4a1cac170858506cd03ee0e18709037615ba010c02101f6008438387092932524c3e6849310e503ee384858881db0d3c1bc87a32ea638dc6ee40938e4a1b0c71b8e0680431c9407d8c870e4e1ca43958021201e008c03a85d102c235a42a6809304a607fc6a540218266) (q (ReplayFast.packedGroup 6 0x1c00e802b02460bf412d82f5022a008422c957b0722095c04580650f5a001cb2381eb0f460b14b21918d005d00ae33c8104803b19b40a080b10cee19e400381150042022c790814f00ca0b64172824b0492007414f802a804f001c08a802101163c840a780650c2a0924362801d03ee200405881410942009cb7d812d05b20bb404881110057041417e810701ea2fc42bc802a81eb0bcc102825b035611647318e190d2e1a54abd83951c6500ae194825b0245009e250808b0c2a09240158027003a3c840a382e927f603d20a3c0070f5a0e3c031412d81161854ba44115811619d465c965a813701943d68023204a04b2045c1151f5a022c04d8f66822b26ac04585a7166d027e33f80ca811b045404683850cf21eb4b4e408d8002023408a84ab028e027c0038ea4828f001408a408d822a001400084ab022a430c9e59509013e02340db80e7a82e010a046c115218605841c28679028e03741b9931c811305640448469005a4a34073808c822b05841c28679280a001c25081ff02c6430c08a4163800e12840b084ab02c6004c0b781718ed60d9a0b7d53d029e00842e881ff0046014405183e506ad058e250800703fe0456058811502c5059e189863682c7008417e896105fd0586003826d06ea0b34257829719310136158804c81370b4412a403d8136053a00bc017007900de00b8036804b005c0124157802e541a034c01700d1054600b82b8829f005c643414d802e2dd20a2c01707b1050e00b8dd88283005c4e0413f802e2b8209ec0171c7504d600b97528267005cba24131802e52c2096c017158d049600b899e8247005c5fd411f802e3242088c0171655042e00b8b06820f005c5cb4105802e2aea07ec01715e103ee00b8c9481ef005c6b140f3802e2fa2078c017170903be00b8b7c81db005c5f340e9802e28ea06fc017152502ee8ba9435004100ce39192ab07ba00ca058c017191902960ff949c813b0dd49e1409580de094a043c241057d00c6352810a802f000400b87590e3a008408f866f0bb6084c0ff8095000e499444d90c5029a00c41ee83610ed6021c0c59402810f001c04380ba812b000408f80170eb20084109866f012a08a45b840958eb2000400b802128e600c41b0876b023e176c337871d24ca43142df80df197205341ee83f5020628840bf82df01f9021e000811f002e1d644b88020802f02740008087023e005c00f87af071a02948928111012a0cc2052c001023e027400b8087003e1ebc1b08759095607642af82a51f7a1904ac9815101f2074424f814d07ca15f40be8b6905c2238c09a84ad288617fc123409d81d20294159809d0eb2001c152849f03b2564c320814d006207447de8361016215f407c820081d3001c05dca8b000250ba058c7590e3a0d843b581d92b2612ac0e880b10c82127c0a6813b07ca15f445c85f711d61bf444a87ed048502560ec9769083e088c1c580bb01d2553203ac2fb043d00f618b803d2b260bfa01ec55f00ea00f40ec809502ca5bb204ac021062e0bf41f2800100ea00f404a8367019a099c1c681d9057a091c076815d0ffa2bdc546897a81db00f400081d9240e254204ac1d9201e025201ec3172b260bfc0328001172e0004ba9831706ce3a5403a81d900421c7c39d8bfb0956099c0768c8d0d0e5d6401e857d02aa5bb417e40ed8e760c5c33980a92eb223cc1188036815315f40774075862e076403a877b070e02a417f80ed09560c5c1b38001172e1cec5fd82f515765d4c133855f03b617346468583034e03be12682fc81db07640824095979e254203ac0750abe0004903809480eb0c5c03a87af1d2a564c07680010abe0252076c2ff004243ac21e849f05fa04ec2be83e5214502560ec8fbd021e054425691df093e53d203ac075000207642af85cd0b362a3203ac55f03b217340ec858f00022542029c15505b500860038074801b05dc2b0817718be0034011857b063628ba006c17701e600045c58177001a3ddc635873b01de319c62f8007163e1c8c31d868918c2537c2b1870d1e9a1de43018cb90642203c01085830249003662f817701e618340bb805318c2001c58f87230ac602547a68c3f001a03b4632405381de319c0008b8b02ee03c405189250ab6130c1ad8c6b226a318c517857b00a503c60778c6700022e2c0bb857701e231ac02980f3a78e318a078cf7702ed03be7f4817681db05dc7f48c670eda15e47218f7718d5007e00f83ae81d7007c4c340db803e2b62068c01f25e5018600f8060819b007c20b40cb803e41e2064c01f121502ee00f87de8143007c3214097803e59da049c01f2b29023e00f8940810b007c98c4079803e44f2037c01f1f5101b600f90e080c7007c3c14051800e0bf2024c01f15321892006c66f0b7e007c8628403001a01641fa85db0cde0c8499f802709a24f3c14a946301e6487c2b7879300a1003686283f50ef6176c3378321267e012433281ed001a595c906806305960952031c66f0bb6199499f897123f5003699f866f0bb6012433281ed06424ee416680eb218a0fd499f866f0bb6012433281ed25060c84a3181ed024a1dec00640498bb619bc19090c5009232e42df93b900c612ac353806d024a025a031d08d0339012686283f500c61dec2ed866f06424cfc03780490d52426c0f6965712e209da037d0c507ea) (ReplayFast.packedGroup 6 0x46c8c44039809a024c0fc801b070e00e40b280570ffa032402c80470b4e4eba023c77922664d8a01cc0390126006c043806300421c7c1c381650ffa071c1b3817f0ed60b842c285ba8073013404981f90cda021c0318021070e05940239333007213242b980610caa526200dc387014e013404981f900da016c00d800300fe021c0b2837f0cae05e404e406d814e01fc00d804d0006021c1c393f3084a01b4a76809da026542404e929d253101b61bc923101b9006e053804d012607e4001807f0bc2021c05f874b04ea006c016806d2d71029e026809303f208cca31407f809a0e1c03f81af232201fc049804d03f20e1c1158165015d01fe049804d03f201fc336800280ff3d8c133804d029e024c0438063004201fc00a8111070e081403386fb02ca52b4104406182e201840a740878126021a031c023009a018c0fc4087814e000a01cc305070e059401c80af010e0dfa050c0ab03a6057494c4093a97602ca048c689029d023e261931d0ae613bc2c8945280d31de402686710175018e1c38165098604741c38165007202bc9929490800705941c380630196028400180af007201a438b84d106f60dfc01682cd144d01a61c38039015e15bc2e380bc808f1c4c38a95530ae5000e026838700061c4c38a870d011d000e06580a1070e013400193630ae61c5c1bd837f1ee6011c7c3804d1f0209641c884c30e1e163c04980b50c0a04240344003819602841c38063016a0134001856f286e171c0ca87fd01720dfc0629463015a111c04840b9870e4d5c7c3844723ee5192001c0cb014201341c38717099e0dfc7b98f7108aa09bc1a38f87227200840ca80030c1102861c380b5009a02e42c8856f26c61c5c21e8451091212341bd91ad01623dc41c880a1029e29cc07d40cb809a07e406d80cb08a24d8c2b9849302e9036e1c38f1306fe0df438a924a819701340fc8039070e02bc9d780bd8ffa0e8401640b5809a0e1c06581f902ca02bc0318039016a114406480bd275e1ff2064c3871e263df205ac165070e4d8c2b9879701690186082811f0222081403040bd80b600b43cb958280ff01340824057870e05942618573015e04742299562809b013405e8057075a0eac1c381650b4e01fa02bc38702ca15bcac184cf1622015a05ec0c904ca01341c3816506f61c5c2b785a70b5201fe05e807f275e0652064c38702ca0df2026c165019207641c381950192013406d83050165036e02680c91ed20a6486f80b3802e0442034c0b10042053c05981a100d234b4459814503e10326064804d004203d4058816501f60e1c06d808d06fa4b141bd82590e2e1c4438a85730ade10f44ee8583140a44540a788d1020e18bc48e873b2305036e0b283870f6e01e406d837d06f6099414d8717032a15cc2b7848b275d036e07a816501f60e1c1c8811704d20a6c1b88195032e037c0da80db26c615cc83a84cf09a2043a06dc0b1087a29cc0a7875301b650fc22a9583021f043c7b04117872202c40b2838706fe1c5c3888715061615cc2b7843d13ba03148258a7305a218e40a740f582ca0e1c136801f06fa02343db40c9819212843db40c5870e0dfc1be81c323a5013608b804d070e05940628f1d0f6e16542c885c70ffa065403f80bd04ca03d41bf91470e2e0c442b995752cc5045e9ad8019070e059478e80c50f2e0dec38b87150ae65964b3140c582ca0e1c9b195830ade1c4c1eb80c4822b191ca6680210c9a17540a7864f087a173c1c38165022a15cc26784d1022e031633e8057018a50a43044117870e059438b837f06f60b3438781f91ee601942c8913905c504569b1843d0c9d00de12c80372da102160b58084821b0054133410b8e4623aa07ac38702cd03c62bb82a881bf0e1408b40618e3e0aba00dc01b00c103663b7900881a32d84010409b81fe0c5c17f4097ad2647548db408b8cf202341c28723004e1dd4423880900020ba4037815525860bc403acfc9063d01be0bd810700e60bcc9ef82aa806307fc102933f0041009e01880e90b020bf409f96c5004d00c69e58027814615fc074401d804e000400e4027800201bc04587ad1e42009c03a94f9124e00c4188809701360eb431488fc8137022c362976301b1025e3d687810db60dfc2b387a080eb0344037802701163c843d68711012e1e0403a83f706f1025e037802701161c443d686150d8a3d9c1d688fd037a1e9c371825680df01bc3d6908080eb0eb405b8f8d037a4d22017c70f09de00ba037cf6705ca53e4032802f0d660eac16b826f14f100c60378926803b3ddc00e80b10cda01d404b870d0061025e400810d100209c404b90710b523d9a04bc80104e219b435286632bce1e742b2809680eb007409c80b0803b041c091808100ea0074045814f00ca1eb408282f5000e4f442ea825b0136008c02c821e813700842ea820505ea130c5718855119e0c0c7ed96968103001c088407582460074045814f0baa191c00380650f5a07a4011805912aa020408580df029a01d2040c1e9020a022c0a7800712aa016403280230baa1eb4040401d8246001c323812727a21db401087ad0116053c2ea867905d2128404d801d049e07fc03182bb05c2086410588f306ae3f040a1812905fd00ae17a82f301e1009e0458f210f5a200438685e9124d00760038111004e19b405886770cf2))) (q (q (ReplayFast.packedGroup 6 0x5540af960b0722011400691df0a620cdc0a440458a9a13242d195cb0a4615b43d481d70846109c18484548077000408380a30102001c01480430b621dbc4aa802311e6214447588951f1623c4468888b008a3e4c4ed82e10a9a13242d193330ada2a440aa843d029e582ca97908506aa4a1c1c9803b050e0f94409405b814600a43b7800712aa0d7c02185b1004623ac44a805902663e4c17080498a9a13242d1852721ee15ba021c065032100a6003806502fe00a40328123000e010c02080270092242444c888d100e0144019810505c203a403b8a3f087a016c261805f2ada15ca02dc2ff02663e4a024c0070e460442017d0c5004100a6091800702220194003817f00ca01040748043020a010c02880650082016c010820500ca1bec37b802909862b8c93f88890f220e6402483dd0ab200ba02dc05100ee0194020804300661db4058954f001a431444d8439014614c46cd40438086048c058805b0002001c088804d0e46009c3b6800500a20194261817f00c610f42b6858328aa16ec29781c71519018e3b6806195f20d5202fc0f92c11016e02680070222009c058876d00ca01640c8805b13ba017c0518723121222647c9800d0992168c9f8405f809a001c099405b8eda01340328191000e044439180271212226402d809b01d1016e0518f93236a0032022c007003a099a021c97102460084339801d000e000c754810d00423aa40a78007004e007413382fd008a0b6436c88e3116a48f448681ff00860bfa022d36526ea489a020c047009a07e2009c0c10ae50026003805b008a04c402681110012132400980e900820032009c015019a05fa004c013008a04c400a80cd00b603ec0bf804d01d2013401081110082002438f802711d622543ba8847014604cc99b81ff27250026058871f009a009c3ba8847101223cc7928111070a14bc051800d026600244a4814f08562bdc548969f0b42041c82082f300e900262c185b5001239040aa85748083010429882fe80830104051405b802a0114098804d0986016c08880e9011603e4931405b823200540468e7504d24ce40b5830501c2130c00280cd070a13d4aba856d090a0d32022c015011a0e14136837d02d2449c35385132082017c9b240158002018c0309509009a00541368673070a016c9138cbf008a05642f39463005a05ac8b1405b80c60184809804d002a016c00380cf025e540c18981bf2e5e0522031c061009a005402d826d0cba4d9409795032e4606fc041814880c3013400a805b04da0e145e0912728660df424680610cba4d94041852b00c6034c0a480eb23be1edc2a4815280c309b41c2837d00be05a41369127178212341c28673056e14ac2258cbe80bf09b4a19806b1781016e1368673070a017c38a866900c20df4033805b00d701f4229946280cf09b438a85ef1d2e4d9429582e700c705a415b406180be19cc99e852d2639016e02d80e680bf09b4339838503ba4484b9180ad2a060b5465f93650cce016e2248088802b03ec00080b1023e1a1c00a8005002600842e981310e3e0134013838502ae001c088819911e64ac440788d11e4a10f42c19475012d0056000811f0026008405885d302621c7c0268027070a0a041af88f111e623ac3ba88d10f923c947c58895101203ec343969304b2001c08880e90146005407f831f040600f41c8837d02aa390486080c310461b5a01ec71f242e5d640a786f302ae4e6c2744013802645940884013862e004c38a96b48027004c09880b1009a04443918027070a235c479891911960d9c8eb803c806700cc023920703f1015e17983170e46009c3b588eb020a04cc7c5926a80971bfc1ab4029862e009c0828133014608141f2831f280e211444c8028806700040838081062e0014099808105e600cc00e8001062e009c08283670ed6042c7c5831f03fe081401095a7292a2aa2019c11f000204140028081009603a408382f30e460c5c01382ff06ce03fc3b580330f9d012e083810501020bcc02580e880ab1db42d1887d0161012e807804a80673e2c18f81ff040a0084019971705f9012e18b817f000a074407f8723004e13242d193330ada055421e804b05fa21f4058876d11e623ac4658f8b250e0c7c0a781ff040a5204010404b80ee201451f403f8042431499f83dd03fe555200ac6ff05e21bd4179809701e50016b86854122e2001428a84c10a8249740e080150a8e10ac3a88f97003a03948a984ab188e10ec24e8ae720ea0214b34400580be005400e814f000e3e5c1b3805f000e009c088876b00be0014010871f11d622dc9a383dd026e041200ac00500be506407c80150a2e44a4b8683dd004200fc0a7800700aa015cac98026807f005487e842b0ea253bc7e040158a820054215803f080610ea01fd419002a046428a80052796038c2428b52802b5c342a084c1000e005402584ee802b017c00293d10042053ca0c80f90a820004260805b00aa0f7401f88eb1f160054035834923ca03b200ac14f004201549e888f10f920054369868901fa019c077405b80be00840a7941901f2001402a80571f2e009a02ac76b0df603f407b805501dd012e3a684c12832001402483f3009615042d1809510d5015e2e883572a1601aa023c01b0cde000a01cc8f1267e222c0ff8a3f041a0ab2008c04d0022006e001801b0072) (ReplayFast.packedGroup 6 0x16044798f250012085401c80b08023003c261800912e64b1c95d85df0bba098c54c80111761000e01d800f0986000c0238387008226b40b280a1023a023c2c885c10ae64a64b5180b9015a0312005c00f2b2605fa004c0130016002400b80270246008407d800f000a003438f80150956008c0c840158026002c0048017004e008400a80fb0ed61c7c007811f00f6000442d8107003a010a00bc00f0016004c0048019001e0014006801301f6064400a80510af2002c004812300421c7c011400b80420054028801301f6003c002800d0e3e002c00d8123002e06442bc80238ca2054200bc0230017001c010801301f60054028800b020a04440108205001e009c00980fb0ed6005c261800e801703a4007871f0ed6009c08292ab07ba002c5d78110801706440078005001a161438f876b0b76072409281cb064a1ce479382c100ee2424446845f08f2002c44192ab07c201ec41889110475008eac9800e803f19440834019822607642aa841f15da06e40a540178e3e23ac7c585552bba13bc07c83dd00960c7a00ad3cb001d004e00793cb00750046016816b0025003e008811f0002003c01380150102028c07483170266005c00c80fb0e461f3c7c5810705e6015c18f82910041006608287230002041c179801911d63e2c18f8205007d00660248065001a064429880310ab9005e00a8001002e19cc3b5876f01f6048c01d844b018e01e200bc0810002041c1798317001e04cc0518723002a009c3ba88f3121223ac423885b11320c7c0ff801d0076013c00b84e907ba25c401084eb0be600640a7401d8ce603ec0048123006e5a5200ac015000e003c099811101462554058876d004e1dd448488471132007437e86ff0ba61754274831f0042053c1ee80a4803b02c400e800712aa1db40078027121222643ba8847101223ac088813301d2028c01d801f001a00cc15d867f004612d499985a3000205540b4856d03fa01ba011c00712aa003c0138111121222644798133014613a41ee9261029e581439f8106803f001c08880b10eda12dc7c9909f03222864083401d800e25543b6800f004e242444c8775108e23ac08881330146048c17a89db000207fc083801709d249d41ee814f293a00842e98019a13e498400640178146003c25b804500190056058876d001e009c00b81d10e4203ec02880e90d0e001c08894a91232006402f800f004e1db400881330e42242444c8015006600347c9849f02fd006607f83170e42242444c97590dda1bcc0a784e907ba000417e87c3007a008200bc1d1002e02c4008800f01f61a1c39084570eda009c09180e9002a00cc082800d00ee1ce4192880f0322160c2af8007022243040aa94690ae1005e058800f01f61a1c3908027295224641d28150801f00040088081062e099c007835f000601a40148081062e0bfc1b3835f000601a4014804d0066055c391804701621a1c3b6800300d20e1c028857d02765d64468816519960452007c081062e0bfc00880810056048c0128135002e1c8c18b811f020e03ec082873b03ea02c4007805101521cec00e80912eb1003e3b787230afa003c09d975910b6222c34186892126053c12c85e112de19ac010843d07ca117200bc025026a0044091876f01021c8c08f810701f61cec00b80510afa003cbac885b0d061a1c344909301623bbc0a740178032005c39d80110e46008c3db801d2eb2007c09e40258102004471e8081062e0bfc017808100b200ec091876f00561c8c478890911722264083805b01620174082838d0032027c010819100aa2204012405580aa4ed202ec03b010200ac0918059005e041c02d80b10e461dbc47888b905020174010961104a2053a02ec123010200bc0158059020e016c05892650075016e391876f11e220bc47988cb11d600ec02d810505b648dc3fc825b02aa0e440a7805d004219ec976835d03fe040c1478073032e4cec0ad877b03ae248a02ec20502da5ac202dc03b0ede0e3433f80190042174c090814f14da01c4006402f80ca008a00ec73b0ede23ccbac88510d061a1cb4a80b104b24afa008c4ab02a2001c4aa80a3003a03ec008812300460644078800d0ed6235c48c839701b2462c26481550b0615ba008c01d01f61dac0518011001200cc00684b70956008caf981908023004408280a3094201740284011803a00bc02d801100bf000409a405b800e0444140801d01f61dac05183dd12aa009c09989090eea2264423805b024600cc0068f9300bd00be00381110502007407d876b01460f744aa802f004e04cc0748775108e016c0918033001a4c8c02fc4ab0321016e02d89da805f001c08880a30022048c02f8099016200bc250805080bf12ac011405d87ca034202dc1ff040a49a4010405588960172024c0550075011602c80488087130c2ac85d7232900ee0218051007600a41af84c3008a10f42b685730b0616a402d88ab2c1e14bc576405b808601442bc800700520c3c08840458076010c02880070052130c3b7806109864f4420189de8077001c01d82fc805f0f741f2802e8077016c051808100521dbc0038955008616c401188eb112a0004083803b01f20114999800d10c614c425b8f19213e0084b8983dd0b9e071c0958602808b00ec07c80810002016c05180070052010c2d8876f12aa008c479885100b2)) (q (ReplayFast.packedGroup 3 0xc00b801301aa006424a95210ada5984232843a803352941c1922d006900069df8000802f3fe40004015a9a20002009c765000100463b48000801f158c000400d8ece0002005cb47000100267a68000800b158400040039ea60006000800925d2003a000c007001e00049e580508003003c004845700020fec0084001820a004c07480010af2002a000c105002603a422b803b01f60444391800f000a003400180b1008e048c000801f0015000e082801301d2047c0078005001a115c01d80fb0e72044439181010b06000c98e80530245004e08f8457007603ec0888723001e0014006800900260e8c0c840138ed6) (ReplayFast.packedGroup 2 0x3c00684d300121dec00a80050016000400b800712a2054cba5953b0706000c23681952e59000e00b8005070602ac05b800d09a6005400580010006001c0a9974b20fe27a471496ed05dd0036006870f002a00140058003002e004c05193cb294a27a406b80188003003438780010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43605 : (runProg 6 (evenMask 217) (s43605,get4 s43605 0) p43605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h54 h64 h69 h76 h84 h96 h100 h104 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s43605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,Z4942,Z871,Z871⟩,⟨(R u100 Z1751 100),Z5538,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2596,Z6698,Z2596,Z2596⟩⟩,⟨⟨Z288,Z3666,Z288,Z288⟩,⟨Z1076,Z5052,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5642 u32 32) u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2821,Z7019,Z2821,Z2821⟩⟩,⟨⟨(R Z461 u12 12),Z3863,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1256,Z5322,Z1256,Z1256⟩,⟨Z2196,Z5787,Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z7704,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,(R (R Z4431 u32 32) u96 96),Z680,Z680⟩,⟨(R Z1499 u125 125),Z5421,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2368 62),(R (R Z6023 u68 68) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z4965,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1792 100),Z5570,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2651,(R (R Z6854 u68 68) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3719,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,Z5218,Z1123,Z1123⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5715,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2851,(R Z7225 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,⟨Z1319,(R (R Z5345 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2234,Z5814,Z2234,Z2234⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z713 7),(R (R Z4462 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),Z5458,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u109 Z2438 109),(R Z6095 u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5005,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1897 u45 45),(R (R Z5601 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2677,Z6895,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z3786,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5261,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5743,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2869,Z7342,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z573 76),Z4233,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨(R u100 Z2270 100),Z5852,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z749 71),Z4610,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5478,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6358,Z2487,Z2487⟩,Z3323⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3610,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,Z5025,Z1049,Z1049⟩,⟨(R Z1949 u54 54),(R (R Z5619 u32 32) u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2764,Z6945,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),Z3826,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z5298,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2154,Z5771,Z2154,Z2154⟩,⟨Z2913,(R Z7562 u116 116),Z2913,Z2913⟩⟩,⟨⟨Z631,Z4306,Z631,Z631⟩,⟨Z1458,Z5403,Z1458,Z1458⟩,⟨(R u76 Z2287 76),Z5871,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3118 u116 116)⟩,⟨⟨Z811,Z4715,Z811,Z811⟩,⟨Z1718,Z5503,Z1718,Z1718⟩,⟨(R u121 Z2544 121),Z6614,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z887 u20 20),Z4950,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨Z2611,(R Z6713 u68 68),Z2611,Z2611⟩⟩,⟨⟨Z292,Z3674,Z292,Z292⟩,⟨Z1088,Z5193,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R (R Z5646 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,(R Z7032 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u121 Z1271 121),Z5326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5798,Z2210,Z2210⟩,⟨(R u121 Z2952 121),Z7786,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z686,(R (R Z4443 u32 32) u96 96),Z686,Z686⟩,⟨(R u126 Z1544 126),(R (R Z5433 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2418,Z6046,Z2418,Z2418⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z4978,Z910,Z910⟩,⟨(R u100 Z1797 100),Z5575,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,(R Z6878 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3756,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5234,Z1127,Z1127⟩,⟨(R u104 Z2072 104),Z5723,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2855,(R Z7276 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4071 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1336 u92 92),(R (R Z5349 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2239,Z5840,Z2239,Z2239⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z720 7),Z4531,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z5463,Z1592,Z1592⟩,⟨(R u109 Z2443 109),Z6142,(R u109 Z2443 109),(R u109 Z2443 109)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5009,Z969,Z969⟩,⟨Z1903,(R (R Z5605 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2735,Z6900,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z3799,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5266,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5748,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2875,Z7385,Z2875,Z2875⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4249,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1386,Z5379,Z1386,Z1386⟩,⟨(R u76 Z2275 76),Z5858,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u121 Z3048 121)⟩,⟨⟨Z762,Z4651,Z762,Z762⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2498 104),Z6450,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3335⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3632,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1054,Z5037,Z1054,Z1054⟩,⟨Z1957,(R (R Z5623 u32 32) u96 96),Z1957,Z1957⟩,⟨(R Z2770 u125 125),Z6962,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),Z5305,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2161,Z5775,Z2161,Z2161⟩,⟨(R u57 Z2933 57),Z7627,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4318 u32 32) u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1470 u30 30),Z5407,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2336 109),(R Z5947 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u1 Z828 1),Z4922,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1733 u36 36),Z5508,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2551 121),Z6626,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4955,Z895,Z895⟩,⟨Z1763,Z5548,Z1763,Z1763⟩,⟨Z2620,(R Z6755 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R Z296 u69 69),Z3707,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5204,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2834,Z7144,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z478 76),Z3878,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z5804,Z2215,Z2215⟩,⟨(R u121 Z2957 121),(R Z7813 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4449 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,(R (R Z5438 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u109 Z2429 109),Z6058,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4984 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,Z5580,Z1817,Z1817⟩,⟨(R Z2661 u116 116),Z6886,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3763,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5240 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2076 104),Z5735,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2859,Z7301,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z523 76),Z4099,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1340 u92 92),Z5366,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2243,Z5844,Z2243,Z2243⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z733 71),Z4554,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,Z5468,Z1598,Z1598⟩,⟨Z2454,Z6218,Z2454,Z2454⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5015,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u109 Z1911 109),(R (R Z5610 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2744 u54 54),Z6919,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3806,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),Z5272,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5755,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2885,Z7425,Z2885,Z2885⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z4274,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5386,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2279 100),Z5862,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z785 76),Z4663,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6518,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,Z5042,Z1062,Z1062⟩,⟨(R Z1975 u110 110),(R (R Z5634 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2806 126),Z6976,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),Z3839,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨(R Z2185 u110 110),Z5779,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4350,Z653,Z653⟩,⟨Z1484,Z5411,Z1484,Z1484⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5986 u68 68),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z847 65),Z4928,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1739 100),(R (R Z5514 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2564,(R Z6646 u116 116),Z2564,Z2564⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z4960,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1788 u36 36),Z5557,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2632,(R Z6794 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3713,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨(R u104 Z2059 104),Z5711,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2839,Z7191,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z482 76),Z3882,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1290 28),Z5339,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R (R u121 Z2964 121) u125 125),Z7831,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4455 u32 32) u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1568,(R (R Z5442 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2433,Z6086,Z2433,Z2433⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R (R Z4988 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5584,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2665,Z6890,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3780,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z5244 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z5739,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2864,Z7336,Z2864,Z2864⟩⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,⟨(R u28 Z1347 28),Z5370,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5848,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u96 96),Z5472,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2477 u64 64),(R Z6286 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨Z1931,(R (R Z5614 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2755,Z6926,Z2755,Z2755⟩⟩,⟨⟨Z387,Z3822,Z387,Z387⟩,⟨Z1182,Z5281,Z1182,Z1182⟩,⟨Z2145,Z5759,Z2145,Z2145⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7508,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4298,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1398 28),Z5398,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5867,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3071⟩,⟨⟨(R u76 Z797 76),Z4698,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6594 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3372⟩⟩,⟨⟨⟨Z268,Z3651,Z268,Z268⟩,⟨(R Z1072 u69 69),Z5046,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),(R (R Z5638 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z6989,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,Z3859,Z440,Z440⟩,⟨(R u57 Z1245 57),Z5317,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨(R u57 Z2943 57),Z7657,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4407,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1495 u125 125),Z5415,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2362 62),(R Z6014 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z854 65),Z4936,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5518 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2582 u54 54),(R Z6666 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z4945,Z873,Z873⟩,⟨(R u100 Z1752 100),Z5540,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2607 u116 116),(R Z6702 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,Z3670,Z289,Z289⟩,⟨Z1077,Z5053,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5643 u32 32) u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2825,Z7021,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),Z3866,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),Z5323,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z5788,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7775,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z681,(R (R Z4434 u32 32) u96 96),Z681,Z681⟩,⟨(R u126 Z1533 126),Z5427,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,(R Z6026 u68 68),Z2401,Z2401⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R (R Z4966 u32 32) u96 96),Z907,Z907⟩,⟨(R u100 Z1793 100),Z5571,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z6855 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3722,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,Z5220,Z1124,Z1124⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5716,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2852,Z7258,Z2852,Z2852⟩⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,⟨Z1320,(R (R Z5346 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2236,Z5815,Z2236,Z2236⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z714 7),(R (R Z4463 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,Z5459,Z1579,Z1579⟩,⟨(R u109 Z2439 109),Z6118,(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,Z5006,Z954,Z954⟩,⟨(R u109 Z1899 109),(R (R Z5602 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6897,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z336 7),Z3787,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5744,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2872,Z7363,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z576 76),Z4239,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨Z2271,Z5853,Z2271,Z2271⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z751 71),Z4611,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5479,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2488 104),Z6422,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3325⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3611,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1050,Z5026,Z1050,Z1050⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5620 u32 32) u96 96),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z2766 u125 125),Z6947,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z3827,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,Z5299,Z1212,Z1212⟩,⟨Z2157,Z5772,Z2157,Z2157⟩,⟨(R u104 Z2914 104),(R Z7603 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u109 Z632 109),Z4310,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1459,Z5404,Z1459,Z1459⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5872,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u1 Z814 1),Z4719,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5504,Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6618,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),Z4951,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z5545,Z1756,Z1756⟩,⟨(R Z2612 u116 116),(R Z6716 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5195 u32 32) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5647 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2831,Z7033,Z2831,Z2831⟩⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,⟨(R u121 Z1274 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨(R u121 Z2953 121),(R Z7792 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z689,(R (R Z4445 u32 32) u96 96),Z689,Z689⟩,⟨(R u126 Z1545 126),(R (R Z5434 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2425 u45 45),Z6047,(R Z2425 u45 45),(R Z2425 u45 45)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4980 u32 32) u96 96),Z915,Z915⟩,⟨(R u100 Z1799 100),Z5576,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,(R (R Z6879 u68 68) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z5236 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5732,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2856,Z7287,Z2856,Z2856⟩⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,⟨(R Z1337 u92 92),(R (R Z5350 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2240,Z5841,Z2240,Z2240⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z722 7),Z4539,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,Z5464,Z1594,Z1594⟩,⟨Z2444,Z6158,Z2444,Z2444⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3582,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5010,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u109 Z1905 109),(R (R Z5606 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2740 u54 54),Z6902,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5267,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5749,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2876,Z7392,Z2876,Z2876⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4261 u32 32) u96 96),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1387,Z5380,Z1387,Z1387⟩,⟨(R u100 Z2276 100),Z5859,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z773,Z4658,Z773,Z773⟩,⟨(R u65 Z1692 65),Z5491,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2500 104),Z6457,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5038,Z1056,Z1056⟩,⟨Z1960,(R (R Z5624 u32 32) u96 96),Z1960,Z1960⟩,⟨(R Z2771 u125 125),Z6968,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5308,Z1224,Z1224⟩,⟨Z2162,Z5776,Z2162,Z2162⟩,⟨(R u57 Z2935 57),(R Z7628 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4319 u32 32) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1472 u30 30),Z5408,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2339 109),(R Z5958 u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z840 65),(R (R Z4924 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u36 36),(R (R Z5510 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2556,Z6638,Z2556,Z2556⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4956,Z897,Z897⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨Z2621,(R Z6761 u68 68),Z2621,Z2621⟩⟩,⟨⟨(R Z297 u69 69),Z3708,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5651 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2836,Z7171,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z479 76),Z3879,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨(R u121 Z2961 121),Z7827,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4450 u32 32) u96 96),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1564,(R (R Z5439 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u109 Z2430 109),Z6066,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R (R Z4985 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5581,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2662 u116 116),Z6887,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3775,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5241 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2080 104),Z5736,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2860,Z7314,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z525 76),Z4102,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,Z5367,Z1341,Z1341⟩,⟨Z2245,Z5845,Z2245,Z2245⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z736 71),Z4562,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),Z5469,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2458,Z6222,Z2458,Z2458⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5016,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u109 Z1914 109),(R (R Z5611 u32 32) u96 96),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2745,Z6920,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z368 71),Z3808,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5274,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5756,Z2136,Z2136⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7454,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z4278,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5387,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z5864,Z2280,Z2280⟩,(R u121 Z3059 121)⟩,⟨⟨Z788,Z4666,Z788,Z788⟩,⟨(R u65 Z1700 65),Z5496,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6521,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3355⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z1064,Z5043,Z1064,Z1064⟩,⟨Z1977,(R (R Z5635 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z6978,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),Z3840,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5313,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5780,Z2186,Z2186⟩,⟨(R u57 Z2940 57),Z7652,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,Z4366,Z654,Z654⟩,⟨Z1485,Z5412,Z1485,Z1485⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5998 u68 68),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u65 Z849 65),Z4932,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),(R (R Z5515 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2570,Z6649,Z2570,Z2570⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4961,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1789 u36 36),Z5566,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2634,(R Z6811 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z306 7),Z3715,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,Z5212,Z1112,Z1112⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5712,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2840,Z7193,Z2840,Z2840⟩⟩,⟨⟨Z483,Z3883,Z483,Z483⟩,⟨(R u28 Z1291 28),(R (R Z5341 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z5810,Z2230,Z2230⟩,⟨Z2965,(R Z7851 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z705,(R (R Z4458 u32 32) u96 96),Z705,Z705⟩,⟨Z1569,Z5454,Z1569,Z1569⟩,⟨Z2434,Z6087,Z2434,Z2434⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z4989 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5586,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2667,Z6892,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),Z3782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R Z5245 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),Z5740,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2865,Z7337,Z2865,Z2865⟩⟩,⟨⟨Z535,(R (R Z4202 u32 32) u96 96),Z535,Z535⟩,⟨(R u28 Z1349 28),Z5371,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5849,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z745 71),Z4583,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u96 96),Z5474,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6322,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5020,Z1032,Z1032⟩,⟨Z1942,(R (R Z5615 u32 32) u96 96),Z1942,Z1942⟩,⟨Z2757,(R Z6930 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5283,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2147,Z5768,Z2147,Z2147⟩,⟨(R u104 Z2907 104),Z7518,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z626,Z4301,Z626,Z626⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5400,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R u76 Z2284 76),Z5868,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u28 Z3080 28)⟩,⟨⟨Z799,Z4702,Z799,Z799⟩,⟨Z1706,Z5500,Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z6597,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3373⟩⟩,⟨⟨⟨Z270,Z3661,Z270,Z270⟩,⟨(R Z1073 u69 69),Z5047,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z7001,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z447,Z3860,Z447,Z447⟩,⟨(R u57 Z1248 57),Z5318,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2190,Z5784,Z2190,Z2190⟩,⟨(R u57 Z2944 57),Z7659,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4426 u32 32) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1496 u125 125),Z5416,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2364 62),(R Z6017 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z856 65),Z4937,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R (R Z5519 u32 32) u96 96),Z1746,Z1746⟩,⟨(R Z2585 u54 54),Z6690,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4946,Z882,Z882⟩,⟨(R u100 Z1753 100),Z5541,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2608 u116 116),Z6705,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,Z3671,Z290,Z290⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5644 u32 32) u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2826,Z7026,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z469 76),Z3868,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1268 121),Z5324,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z5796,Z2204,Z2204⟩,⟨(R u121 Z2949 121),Z7776,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z683,(R (R Z4435 u32 32) u96 96),Z683,Z683⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4973,Z908,Z908⟩,⟨(R u100 Z1794 100),Z5572,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,(R Z6866 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3729,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,(R (R Z5222 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u104 Z2070 104),Z5720,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2853,(R Z7263 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z493,Z4062,Z493,Z493⟩,⟨Z1322,(R (R Z5347 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2237,Z5816,Z2237,Z2237⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z4466 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z5460,Z1590,Z1590⟩,⟨(R u109 Z2440 109),Z6134,(R u109 Z2440 109),(R u109 Z2440 109)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z5007,Z958,Z958⟩,⟨Z1900,(R (R Z5603 u32 32) u96 96),Z1900,Z1900⟩,⟨(R (R Z2691 u20 20) u36 36),Z6898,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z337 7),Z3789,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5263,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2873,Z7369,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z579 76),Z4243,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1384,Z5377,Z1384,Z1384⟩,⟨(R u76 Z2272 76),Z5855,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u121 Z3046 121)⟩,⟨⟨Z754,Z4614,Z754,Z754⟩,⟨(R u1 Z1672 1),Z5480,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2489 104),Z6434,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3613,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1051,Z5027,Z1051,Z1051⟩,⟨(R u104 Z1951 104),(R (R Z5621 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2767 u125 125),Z6955,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z3828,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5301,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2159,Z5773,Z2159,Z2159⟩,⟨(R u104 Z2920 104),Z7604,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u109 Z635 109),Z4311,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1461,Z5405,Z1461,Z1461⟩,⟨(R u109 Z2332 109),Z5887,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u1 Z817 1),Z4726,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5505,Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6622 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z4952,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z5546,Z1757,Z1757⟩,⟨Z2613,(R Z6727 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z3677,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5198,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5648 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,(R Z7034 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,⟨(R u121 Z1276 121),Z5329,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z5800,Z2213,Z2213⟩,⟨(R u121 Z2955 121),Z7793,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z692,(R (R Z4446 u32 32) u96 96),Z692,Z692⟩,⟨(R u126 Z1546 126),(R (R Z5436 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2427 u45 45),Z6050,(R Z2427 u45 45),(R Z2427 u45 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3530,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,(R (R Z4981 u32 32) u96 96),Z917,Z917⟩,⟨Z1805,Z5577,Z1805,Z1805⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5237 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5733,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2857,Z7295,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z520 76),Z4086,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1338 u92 92),(R (R Z5351 u32 32) u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2241,Z5842,Z2241,Z2241⟩,Z3018⟩,⟨⟨(R u7 Z723 7),Z4543,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,Z5466,Z1595,Z1595⟩,⟨Z2446,Z6202,Z2446,Z2446⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5011,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R u109 Z1908 109),(R (R Z5607 u32 32) u96 96),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2741 u54 54),Z6906,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5270,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5750,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2877,Z7396,Z2877,Z2877⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4262 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5381,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5860,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4659,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u110 110),Z6502,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5039,Z1058,Z1058⟩,⟨(R u104 Z1963 104),(R (R Z5632 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2800 126),Z6973,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5309,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2171,Z5777,Z2171,Z2171⟩,⟨(R u57 Z2937 57),(R Z7630 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z646 u69 69),Z4330,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1473,Z5409,Z1473,Z1473⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5962 u68 68),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z843 65),Z4926,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u36 36),(R (R Z5511 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z6641,Z2560,Z2560⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z4957,Z899,Z899⟩,⟨Z1779,Z5550,Z1779,Z1779⟩,⟨Z2623,(R Z6776 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),Z3710,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5652 u32 32) u96 96),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2837,Z7173,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z480 76),Z3880,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1282,Z5337,Z1282,Z1282⟩,⟨Z2222,Z5806,Z2222,Z2222⟩,⟨(R u121 Z2962 121),(R Z7828 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4451 u32 32) u96 96),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1565,(R (R Z5440 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u109 Z2431 109),Z6067,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4986 u32 32) u96 96),Z943,Z943⟩,⟨(R u100 Z1846 100),Z5582,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2663 u116 116),Z6888,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3776,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5242 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨Z2862,Z7320,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z526 76),Z4107,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1342 28),Z5368,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2248,Z5846,Z2248,Z2248⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z739 71),Z4578,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u96 96),Z5470,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2461,(R Z6226 u116 116),Z2461,Z2461⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5017,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z1920 u69 69),(R (R Z5612 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2748,Z6921,Z2748,Z2748⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3809,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2138,Z5757,Z2138,Z2138⟩,⟨(R (R Z2900 u54 54) u64 64),Z7460,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z599,Z4286,Z599,Z599⟩,⟨(R Z1392 u92 92),Z5388,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2281 76),Z5865,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z791 76),Z4671,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6574,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3357⟩⟩,⟨⟨⟨Z265,Z3647,Z265,Z265⟩,⟨Z1067,Z5044,Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R (R Z5636 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),(R Z6980 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),Z3854,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5314 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),Z5781,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2941 57),Z7653,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,(R (R Z4370 u32 32) u96 96),Z657,Z657⟩,⟨Z1487,Z5413,Z1487,Z1487⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6002 u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u65 Z851 65),Z4933,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1741 100),(R (R Z5516 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2576,Z6650,Z2576,Z2576⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4962,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1790 u36 36),Z5568,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2635,(R Z6817 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3716,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5713,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2848,Z7218,Z2848,Z2848⟩⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,⟨(R u28 Z1302 28),(R (R Z5342 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7852 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4459 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5455,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2435,Z6089,Z2435,Z2435⟩,Z3256⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R Z4990 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R (R Z5598 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2668,Z6893,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3783,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5246 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5741,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2866,Z7339,Z2866,Z2866⟩⟩,⟨⟨Z538,(R (R Z4203 u32 32) u96 96),Z538,Z538⟩,⟨Z1358,Z5372,Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u36 36),Z5850,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z746 71),Z4586,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,Z5475,Z1605,Z1605⟩,⟨(R (R Z2480 u40 40) u64 64),Z6337,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5023,Z1044,Z1044⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z5616 u32 32) u96 96),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z2758,Z6931,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),Z3824,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5296,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2149,Z5769,Z2149,Z2149⟩,⟨Z2908,Z7531,Z2908,Z2908⟩⟩,⟨⟨Z628,Z4302,Z628,Z628⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z5401,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨(R u100 Z2285 100),Z5869,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u76 Z802 76),Z4706,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6598,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3375⟩⟩,⟨⟨⟨Z285,Z3663,Z285,Z285⟩,⟨(R Z1074 u69 69),Z5049,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z7002,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z458,Z3861,Z458,Z458⟩,⟨(R u57 Z1253 57),Z5320,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,Z5785,Z2191,Z2191⟩,⟨(R u57 Z2945 57),(R Z7683 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4427 u32 32) u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1497 u125 125),Z5417,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6018 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3204 126)⟩,⟨⟨Z859,(R (R Z4939 u32 32) u96 96),Z859,Z859⟩,⟨(R u100 Z1749 100),(R (R Z5520 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2586 u54 54),(R Z6694 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4948,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1754 100),Z5542,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2610 u116 116),(R Z6710 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨Z1082,Z5056,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5645 u32 32) u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2827,Z7031,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z470 76),Z3873,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,⟨(R u121 Z2951 121),Z7781,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z684,(R (R Z4442 u32 32) u96 96),Z684,Z684⟩,⟨(R u126 Z1536 126),(R (R Z5432 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2408,Z6034,Z2408,Z2408⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4975,Z909,Z909⟩,⟨(R u100 Z1796 100),Z5573,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,(R Z6868 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,Z5231,Z1126,Z1126⟩,⟨(R u104 Z2071 104),Z5722,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2854,Z7264,Z2854,Z2854⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4070 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,(R (R Z5348 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z4467 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u109 Z2441 109),Z6138,(R u109 Z2441 109),(R u109 Z2441 109)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z5008,Z961,Z961⟩,⟨(R u109 Z1902 109),(R (R Z5604 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2719,(R Z6899 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),Z3795,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5264,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2874,Z7380,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z585 76),Z4245,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,Z5378,Z1385,Z1385⟩,⟨(R u100 Z2273 100),Z5856,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z3047 121)⟩,⟨⟨Z758,Z4619,Z758,Z758⟩,⟨(R u1 Z1675 1),Z5488,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2490,Z6446,Z2490,Z2490⟩,Z3327⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3620,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1053,Z5036,Z1053,Z1053⟩,⟨(R u104 Z1954 104),(R (R Z5622 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2769 u125 125),(R Z6957 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z3829,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z5302,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2160,Z5774,Z2160,Z2160⟩,⟨(R Z2926 u116 116),Z7615,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4317 u32 32) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1469 u30 30),Z5406,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2334 109),Z5919,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u1 Z823 1),Z4727,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z5506,Z1732,Z1732⟩,⟨(R u121 Z2550 121),Z6625,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R Z4953 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5547,Z1758,Z1758⟩,⟨Z2619,(R (R Z6729 u68 68) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R Z295 u69 69),Z3679,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5201,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5649 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z7035,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z477 76),Z3877,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z5330,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨(R u121 Z2956 121),(R Z7796 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z695,(R (R Z4447 u32 32) u96 96),Z695,Z695⟩,⟨(R Z1547 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u109 Z2428 109),Z6054,(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R Z938 u20 20),(R (R Z4982 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,Z5579,Z1808,Z1808⟩,⟨(R Z2660 u116 116),Z6885,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5238 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5734,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2858,Z7298,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z522 76),Z4094,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1339,Z5363,Z1339,Z1339⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z725 7),Z4547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,Z5467,Z1597,Z1597⟩,⟨Z2452,Z6206,Z2452,Z2452⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3586,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5014,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1909,(R (R Z5608 u32 32) u96 96),Z1909,Z1909⟩,⟨(R Z2743 u54 54),Z6916,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3805,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5271,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5752,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2878,Z7414,Z2878,Z2878⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R Z4263 u32 32) u96 96),(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5383,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2278 76),Z5861,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4662,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6506,Z2507,Z2507⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,Z5040,Z1060,Z1060⟩,⟨(R u104 Z1966 104),(R (R Z5633 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2803 126),Z6974,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),Z3837,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),Z5310,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2183 u110 110),Z5778,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2938 57),Z7631,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z652,Z4346,Z652,Z652⟩,⟨Z1475,Z5410,Z1475,Z1475⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5970 u68 68),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z845 65),Z4927,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u36 36),(R (R Z5512 u32 32) u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2563,Z6642,Z2563,Z2563⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z4959,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u36 36),Z5552,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2629,(R Z6784 u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z3712,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5209 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u104 Z2058 104),Z5710,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2838,Z7179,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z481 76),Z3881,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨Z2224,Z5807,Z2224,Z2224⟩,⟨(R u121 Z2963 121),(R Z7830 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4454 u32 32) u96 96),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1566,(R (R Z5441 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2432,Z6078,Z2432,Z2432⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),(R (R Z4987 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5583,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2664 u116 116),Z6889,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5243 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z7329,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z529 76),Z4110,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1346 28),Z5369,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z5847,Z2254,Z2254⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z740 71),Z4581,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u96 96),Z5471,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6245,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5018,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨Z1924,(R (R Z5613 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2749,Z6925,Z2749,Z2749⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3818,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1177,Z5276,Z1177,Z1177⟩,⟨Z2140,Z5758,Z2140,Z2140⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7484 u116 116),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4290,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1393,Z5389,Z1393,Z1393⟩,⟨(R u100 Z2282 100),Z5866,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3069⟩,⟨⟨(R u76 Z795 76),Z4691,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),Z6590,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3359⟩⟩,⟨⟨⟨Z267,Z3649,Z267,Z267⟩,⟨(R Z1070 u69 69),Z5045,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),(R (R Z5637 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),Z6988,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z436,Z3858,Z436,Z436⟩,⟨(R u57 Z1244 57),Z5316,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2188 u110 110),Z5782,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2942 57),Z7656,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z663,(R (R Z4371 u32 32) u96 96),Z663,Z663⟩,⟨Z1490,Z5414,Z1490,Z1490⟩,⟨(R u62 Z2360 62),(R Z6006 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R (R Z5517 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2581 u54 54),Z6661,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4963,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,Z5569,Z1791,Z1791⟩,⟨Z2637,(R Z6849 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z310 7),Z3718,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1118,Z5217,Z1118,Z1118⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5714,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2849,Z7224,Z2849,Z2849⟩⟩,⟨⟨Z485,Z3885,Z485,Z485⟩,⟨(R Z1313 u30 30),(R (R Z5343 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2233,Z5813,Z2233,Z2233⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z710 7),(R (R Z4461 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1575 u32 32),Z5457,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2437,(R Z6094 u116 116),Z2437,Z2437⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5002,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1893 u45 45),(R (R Z5599 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2671,Z6894,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5742,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2868,Z7340,Z2868,Z2868⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨Z2269,Z5851,Z2269,Z2269⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z748 71),Z4594,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨(R u104 Z2485 104),Z6354,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5024,Z1046,Z1046⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z5618 u32 32) u96 96),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2761,Z6937,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z395 1),Z3825,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5297,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2151,Z5770,Z2151,Z2151⟩,⟨(R u104 Z2912 104),Z7538,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u109 Z629 109),Z4303,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5870,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z808 u96 96),Z4711,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1717,Z5502,Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z6602,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3382⟩⟩,⟨⟨⟨Z287,Z3665,Z287,Z287⟩,⟨(R Z1075 u69 69),Z5050,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z7008,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨(R u57 Z1254 57),Z5321,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z5786,Z2194,Z2194⟩,⟨(R u57 Z2946 57),Z7701,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z679,(R (R Z4430 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1498 u125 125),(R (R Z5418 u32 32) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z6022 u68 68) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3206 126)⟩,⟨⟨Z864,Z4941,Z864,Z864⟩,⟨(R u100 Z1750 100),Z5535,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2592,(R Z6695 u116 116),Z2592,Z2592⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43605 ok43605)
