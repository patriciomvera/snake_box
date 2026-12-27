import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543863340) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 8264961085922410414108) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14966972619) (lf 8412697181293080428596) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074449) (lf 7674521151578461880332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 684626317392527492) (lf 981896878281670732) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068316684945203691532) (lf 128654404042796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 135804250415303) (lf 8855355991966666555450) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 8781388850795878055956) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (node (lf 12550758555) (lf 136354072559706) (lf 12550758555) (lf 12550758555)) (node (lf 1843413) (lf 8634103163766457532500) (lf 1843413) (lf 1843413)) (node (lf 3227975) (lf 1044949469739221024) (lf 3227975) (lf 3227975))) (node (node (lf 1677893641) (lf 8634040080386325397528) (lf 1677893641) (lf 1677893641)) (node (lf 14564335813) (lf 8265105209906579554348) (lf 14564335813) (lf 14564335813)) (node (lf 125909316706469) (lf 1071975466422616152) (lf 125909316706469) (lf 125909316706469)) (lf 3506547))) (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 7896125283639350624284) (lf 55528894275619) (lf 55528894275619)) (node (lf 15101206735) (lf 8855491096656953032756) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 936825693675978764) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 1053958870366240852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 9150666026733141884986) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 891795194289324054) (lf 3326223) (lf 3326223))) (node (node (lf 86321931657363) (lf 7822194189957278826520) (lf 86321931657363) (lf 86321931657363)) (node (lf 5033746499) (lf 6715425585324827770924) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 1008923971121053782) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 7453376409769309945894) (lf 3375445) (lf 3375445))) (node (node (lf 1269787) (lf 1080947480969658392) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 1053936877919060012) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8781316786604770230280) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 94567328956460) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8265105201110486532124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698586323) (lf 7896161326730020814902) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 8781650055176219508748) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1026940571136852058) (lf 647215) (lf 647215)) (node (lf 4094074901) (lf 12483084346) (lf 4094074901) (lf 4094074901)) (node (lf 119311441764505) (lf 8855419052257054507084) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277089) (lf 8191327228716233981974) (lf 3277089) (lf 3277089))) (node (node (lf 7822230220957885309074) (lf 8855247886883911794712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15369543875) (lf 8043600165833586163756) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457315872) (lf 8634085152666482901082) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277151) (lf 8781650071668893925418) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 128653330300956) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634058123378647646346) (lf 7896044232040197341236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 7231862342004387381256) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819738704125280280))) (node (node (node (lf 1105927) (lf 1053941277911760948) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9150611967044938924060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564368533) (lf 981884781170737206) (lf 14564368533) (lf 14564368533)) (node (lf 136905708339416) (lf 8191048004439824875540) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 2214731785) (lf 136348770959462) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 125358553464916) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 8412679184486756958292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 8191327230915257237530) (lf 3473717) (lf 3473717))) (node (node (lf 6715326495144419672198) (lf 8412634115505134338072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12027736550504854511622) (lf 7822338316140471222316) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181459491) (lf 1053965465221382240) (lf 7181459491) (lf 7181459491)) (node (lf 3359083) (lf 8560289160376162697290) (lf 3359083) (lf 3359083))) (node (node (lf 2214846491) (lf 6862999529118679597084) (lf 2214846491) (lf 2214846491)) (node (lf 936861435992506508) (lf 7896161325630509187124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449960551) (lf 5534689831825006821388) (lf 7449960551) (lf 7449960551)) (lf 10470088732)))) (node (node (node (node (lf 548869) (lf 12214951990) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 8855256896282189807644) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 9150566944242804670516) (lf 16040845519) (lf 16040845519)) (node (lf 132507124957392) (lf 6272586616372495335436) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 352267) (lf 1053954472319729740) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 102266661453876) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631447) (lf 8412670162993851039802) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 131956428636256) (lf 4094124061) (lf 4094124061)) (node (lf 1745053) (lf 1080980466318491732) (lf 1745053) (lf 1745053)) (node (lf 3162443) (lf 1071984262045827104) (lf 3162443) (lf 3162443))) (node (node (lf 5972959257) (lf 8412697165899917639704) (lf 5972959257) (lf 5972959257)) (node (lf 14564237449) (lf 9150548925446248644652) (lf 14564237449) (lf 14564237449)) (node (lf 1044961022799544484) (lf 630578716770140168) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424633))) (node (node (node (lf 1204363) (lf 15704612970) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 8633995046589074866204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027432081) (lf 8043618185729653817398) (lf 14027432081) (lf 14027432081)) (node (lf 991349) (lf 8191093036038052151308) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 123157516910646) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 954875278034370636) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 1071939182068498454) (lf 3227927) (lf 3227927))) (node (node (lf 117110136283283) (lf 774702705636900888) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 7896017206044386557996) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 1026938369630568534) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490133) (lf 8191291208715307974694) (lf 3490133) (lf 3490133))) (node (node (lf 50031738707987) (lf 9150666008041444212760) (lf 50031738707987) (lf 50031738707987)) (node (lf 99740291179273090748661770) (lf 6863008549512073887796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 7305586267904576503816) (lf 66528037642341) (lf 66528037642341)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 819754097288069172) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 9150548916650155622428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134467) (lf 954863183406465078) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 6124994653782087483412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 99517816152213) (lf 116561923440716) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 8855446073854818779212) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 8781695096670051434518) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 8043600154838469885976) (lf 1237015) (lf 1237015)) (node (lf 15369609413) (lf 8633895976193365557292) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 8634103167064992415834) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440993) (lf 8560199086184591867974) (lf 3440993) (lf 3440993))) (node (node (lf 33537051025421) (lf 6715389547731715719196) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535388921869) (lf 8633913994989921583156) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 7453250292487068925960) (lf 129207851638955) (lf 129207851638955)) (lf 954846692946640920))) (node (node (node (lf 581639) (lf 1116991672963498036) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 9150638988642703196188) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775721031) (lf 8412724203990356328502) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864223) (lf 747678904554356756) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187981) (lf 1117024658312331376) (lf 1187981) (lf 1187981)) (node (lf 8120623129) (lf 136353669906516) (lf 8120623129) (lf 8120623129)) (node (lf 1558297154224209946) (lf 9150548947436481200212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227961) (lf 747687700647411744) (lf 3227961) (lf 3227961))) (node (node (lf 7896026205551422750854) (lf 7896161310237346398232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14430101703) (lf 8412634126500250615852) (lf 14430101703) (lf 14430101703)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819)) (node (lf 3506539) (lf 8560289163674697580624) (lf 3506539) (lf 3506539))) (node (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 6376005711) (lf 954862083894837300) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 6124985642184786214924) (lf 132507192090831) (lf 132507192090831)) (lf 810733704162213916)))) (node (node (node (node (lf 286739) (lf 13691347020) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 7896044218846057807900) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 7674539165976971395084) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 963886877550231636) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 119858847760436) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 9150539925943575281722) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 8781559987581718446100) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532087) (lf 131956697071716) (lf 1532087) (lf 1532087)) (node (lf 53332690034775) (lf 9150666041026793046100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 8191102056431446442020) (lf 3391821) (lf 3391821))) (node (node (lf 119307280507017) (lf 1008889886260592664) (lf 119307280507017) (lf 119307280507017)) (node (lf 15638077577) (lf 9150566939844758159404) (lf 15638077577) (lf 15638077577)) (node (lf 57731273482311) (lf 5534689829625983565832) (lf 57731273482311) (lf 57731273482311)) (lf 3187075))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 8043735265026314502172) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174948497) (lf 7822338321638029361206) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 117656804704342) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 8265105227498765598796) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))) (node (node (lf 99516071190661) (lf 7527082313574408159256) (lf 99516071190661) (lf 99516071190661)) (node (lf 14161633475) (lf 810742497772208172) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 1053959967663243350) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135))) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 129206509478091) (lf 8264961099116549947444) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016101) (lf 8781325793804024987656) (lf 16712016101) (lf 16712016101)) (lf 702645114081869848))) (node (node (node (lf 13221568645) (lf 954862086109429812) (lf 13221568645) (lf 13221568645)) (node (lf 100066766635142) (lf 8634058096983858167836) (lf 100066766635142) (lf 100066766635142)) (node (lf 8043744303020015894674) (lf 8043744286519220420662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147497) (lf 6051225691885624573972) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302663) (lf 1053965467167572064) (lf 1302663) (lf 1302663)) (node (lf 12148048020) (lf 125358016593996) (lf 12148048020) (lf 12148048020)) (node (lf 14564368537) (lf 9150611993433217990732) (lf 14564368537) (lf 14564368537)) (node (lf 3195179) (lf 882790193923620890) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279848181766) (lf 8855256894083166552088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311429) (lf 7822257251347178405932) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1117012562409209946) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 8781587036667273412678) (lf 3391845) (lf 3391845))) (node (node (lf 10478020867438799962132) (lf 8043555121041219354652) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1495239061920104460) (lf 7896125296833490157620) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207784521898) (lf 8781541966586139164680) (lf 129207784521898) (lf 129207784521898)) (lf 1008889888475185176))) (node (node (node (lf 1630343) (lf 918836587893719098) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 102266124582956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 47834326425623) (lf 1026920777444524086) (lf 47834326425623) (lf 47834326425623)) (node (lf 25636487262) (lf 909808493555613716) (lf 25636487262) (lf 25636487262))) (node (node (lf 1712273) (lf 6862891440528599253016) (lf 1712273) (lf 1712273)) (node (lf 1531963) (lf 14362132566) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 8855419056655101018196) (lf 14698504347) (lf 14698504347)) (node (lf 3506491) (lf 909820588183601184) (lf 3506491) (lf 3506491))) (node (node (lf 1677910037) (lf 954846690732048408) (lf 1677910037) (lf 1677910037)) (node (lf 15637995717) (lf 7896161321232462676012) (lf 15637995717) (lf 15637995717)) (node (lf 57731139264581) (lf 1117018059967348836) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408241) (lf 8781650096957661364312) (lf 3408241) (lf 3408241))) (node (node (lf 14966579355) (lf 8633886960198017777692) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 8043744285419708792884) (lf 7449731147) (lf 7449731147)) (node (lf 16108085454) (lf 7453151215494289850380) (lf 16108085454) (lf 16108085454)) (lf 954848891969896476)))) (node (node (node (node (lf 1106053) (lf 14362435670) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 837755299443458076) (lf 15235080355) (lf 15235080355)) (node (lf 12396716465226540220432) (lf 9150611980239078457396) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13651122103079349665842) (lf 765688905285763084) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 42333143932933) (lf 1008922874092453972) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174653585) (lf 128654940913716) (lf 16174653585) (lf 16174653585)) (node (lf 9076798002144061571222) (lf 9150566947541339553850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 8781650059574266019860) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465157) (lf 136349643374616) (lf 29139004465157) (lf 29139004465157)) (node (lf 12483739806) (lf 16643981414) (lf 12483739806) (lf 12483739806)) (node (lf 6510338127) (lf 8634058128869695373398) (lf 6510338127) (lf 6510338127)) (node (lf 3211601) (lf 8781532974780047196196) (lf 3211601) (lf 3211601))) (node (node (lf 118757524684948) (lf 1026904284770107416) (lf 118757524684948) (lf 118757524684948)) (node (lf 1044949476048404616) (lf 9150593961442522431532) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 56631493189671) (lf 6124985639985762959368) (lf 56631493189671) (lf 56631493189671)) (lf 3416479))) (node (node (node (lf 872488965) (lf 837764098019508268) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 8634031075386093895708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107603027) (lf 918834386387435574) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8191264172823892541452) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1117010364392734806) (lf 385035) (lf 385035)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498008) (lf 9150548943038434689100) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3490077) (lf 7674755344256643710998) (lf 3490077) (lf 3490077))) (node (node (lf 117110136348821) (lf 8264952076524132401176) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042086981) (lf 6863008545114027376684) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 9150639020528540401750) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440987) (lf 8191264189316566958122) (lf 3440987) (lf 3440987))) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314768067) (lf 8855256909476329340980) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801099) (lf 972852292208558088) (lf 61030076801099) (lf 61030076801099)) (lf 10201686040))) (node (node (node (lf 11074183301) (lf 981883684142137396) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8634085118581622439964) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623812) (lf 8855401025763917086774) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775456473) (lf 7305604288900155785236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 136353133035596) (lf 12282388631) (lf 12282388631)) (node (lf 136904298930329) (lf 9150639015030982262860) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522861) (lf 972862187813208090) (lf 3522861) (lf 3522861))) (node (node (lf 100615985504407) (lf 8264979098121896673304) (lf 100615985504407) (lf 100615985504407)) (node (lf 56630687883331) (lf 837764095536480300) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 1026943867188707424) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 8781650087062056714310) (lf 3539301) (lf 3539301))) (node (node (lf 10537361557) (lf 8633850931400998748188) (lf 10537361557) (lf 10537361557)) (node (lf 14027432139) (lf 918833286875807796) (lf 14027432139) (lf 14027432139)) (node (lf 7584211051) (lf 8560262102494514708488) (lf 7584211051) (lf 7584211051)) (lf 83572212678680))) (node (node (node (lf 1188963496369373188) (lf 1053944576715079738) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511405016791359471638) (lf 1116992771199909942) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 1071938082556870676) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 702645111598841880) (lf 10134659219) (lf 10134659219)) (node (lf 1414163272303001626) (lf 125358956118106) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1843419) (lf 8634085149367948017748) (lf 1843419) (lf 1843419)) (node (lf 3178821) (lf 999907975236206624) (lf 3178821) (lf 3178821))) (node (node (lf 1677910025) (lf 8043744270026546003992) (lf 1677910025) (lf 1677910025)) (node (lf 14027382921) (lf 954857685848326188) (lf 14027382921) (lf 14027382921)) (node (lf 13134604253569890156580) (lf 1117024657037197414) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506545)) (node (node (lf 53328528793629) (lf 7527091322972686172188) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027448519) (lf 8634040095779488186420) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662138960) (lf 8559955859918876213260) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 90117) (lf 12080701492) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 8412535038512355262492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16040714443) (lf 981883681659109428) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 693631310576697356) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 1008918475777507404) (lf 1138699) (lf 1138699)) (node (lf 1351112876580175884) (lf 131952938975276) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 119311441649815) (lf 9150503897146556252218) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 125359358771296) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843405) (lf 8855464092651374805076) (lf 1843405) (lf 1843405)) (node (lf 3260743) (lf 999917870841004064) (lf 3260743) (lf 3260743))) (node (node (lf 5972893717) (lf 8855401009271242670104) (lf 5972893717) (lf 5972893717)) (node (lf 15638077637) (lf 8412679162496524402732) (lf 15638077637) (lf 15638077637)) (node (lf 128108474179749) (lf 1071978764957499486) (lf 128108474179749) (lf 128108474179749)) (lf 3252619))) (node (node (node (lf 1204359) (lf 15301959780) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8043699236229295472668) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174948559) (lf 9150639001836842729524) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 972854491231813644) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 1080980468130512980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 7896161338824648720460) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 972859988789952534) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 8634085150467459645526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391829) (lf 8191246172719034187814) (lf 3391829) (lf 3391829))) (node (node (lf 32437673631771) (lf 1116976278525493272) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829174317131) (lf 1116987273641771052) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454243941) (lf 675614713043927048) (lf 62129454243941) (lf 62129454243941)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 1053936880133685292) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 963856089010061340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14295916739) (lf 8043735279319965663286) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 8781695091172493295628) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 119856096395354) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 128655343566906) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 9150566957436944203852) (lf 15101272279) (lf 15101272279)) (node (lf 3227941) (lf 8560262110191096102934) (lf 3227941) (lf 3227941))) (node (node (lf 7822230218758660702340) (lf 9150395792063801491480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125907840311491) (lf 8264961094718503436332) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457250336) (lf 8855446081551400173658) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3318163) (lf 8191327254005001420868) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477275) (lf 131951865233436) (lf 33537319477275) (lf 33537319477275)) (node (lf 8634058124478159274122) (lf 8264979113515059462196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 7305658325498614562824) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819738704393715736))) (node (node (node (lf 73735) (lf 1053941278180196404) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1053928081826037788) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295802005) (lf 8634058111277509328950) (lf 14295802005) (lf 14295802005)) (node (lf 16712007896) (lf 8559982885914686996500) (lf 16712007896) (lf 16712007896))) (node (node (lf 5435957257) (lf 1080992562758418538) (lf 5435957257) (lf 5435957257)) (node (lf 1107986125593821334) (lf 14227914836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 50033349713947) (lf 963886875335639124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 8560262112390119358490) (lf 3522869) (lf 3522869))) (node (node (lf 7895918115861830975622) (lf 918817893713018904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821735768159698950) (lf 7896125292435443646508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 1080987063388258400) (lf 15772459235) (lf 15772459235)) (node (lf 3391851) (lf 8781650089261079969866) (lf 3391851) (lf 3391851))) (node (node (lf 2214846487) (lf 7527082315773431414812) (lf 2214846487) (lf 2214846487)) (node (lf 1695823) (lf 8043735278220454035508) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 5682263784414951669772) (lf 7449927759) (lf 7449927759)) (lf 10470121500)))) (node (node (node (node (lf 155659) (lf 12483354682) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 9150404801462079504412) (lf 2886000675) (lf 2886000675)) (node (lf 8781650092566125297862) (lf 8412724202890844700724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 7231817308207136849932) (lf 974965) (lf 974965))) (node (node (lf 614411) (lf 1080976070084001868) (lf 614411) (lf 614411)) (node (lf 11611185293) (lf 112162266251316) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 954865382429720634) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7674755343157132083220) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 136354475212896) (lf 4094074925) (lf 4094074925)) (node (lf 1679517) (lf 1117009263874326612) (lf 1679517) (lf 1679517)) (node (lf 3195211) (lf 7231871364596804927524) (lf 3195211) (lf 3195211))) (node (node (lf 5972893705) (lf 981868288496320536) (lf 5972893705) (lf 5972893705)) (node (lf 15637979273) (lf 8265123224305089069100) (lf 15637979273) (lf 15637979273)) (node (lf 125909249589412) (lf 7231754255613330292744) (lf 125909249589412) (lf 125909249589412)) (lf 3449251))) (node (node (node (lf 1335435) (lf 16107233392) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 8855355975473992138780) (lf 99517413499043) (lf 99517413499043)) (node (lf 132506252353741) (lf 8264979114614571089974) (lf 132506252353741) (lf 132506252353741)) (node (lf 958565) (lf 7969741114352389636108) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 1008923970718318603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 125356540198966) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 8634031101774372962380) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 7231862349700968775702) (lf 3277079) (lf 3277079))) (node (node (lf 86321931657349) (lf 8633850929201975492632) (lf 86321931657349) (lf 86321931657349)) (node (lf 13624729795) (lf 8043591158634331406380) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 8634103164865969160278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359063) (lf 8560226090190170095654) (lf 3359063) (lf 3359063))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99740291233317385855918090) (lf 7527091336166825705524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044900) (lf 7969669054559328321544) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 819754097556504628) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 8265123215508996046876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430134419) (lf 8634031089679745056822) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7305586274501646270484) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 1026943869671735392) (lf 1695889) (lf 1695889)) (node (lf 12148162724) (lf 117661435084876) (lf 12148162724) (lf 12148162724)) (node (lf 136903762043033) (lf 9150593979034708475980) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260711) (lf 738675003700281370) (lf 3260711) (lf 3260711))) (node (node (lf 47832447000599) (lf 8264961083723387158552) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369674949) (lf 8855256905078282829868) (lf 15369674949) (lf 15369674949)) (node (lf 15101272273) (lf 9150612001129799385178) (lf 15101272273) (lf 15101272273)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145))) (node (node (lf 18143888187405) (lf 6862963500321660567580) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336231399437) (lf 8855274923874838855732) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139978) (lf 7453367386077380771848) (lf 130857656139978) (lf 130857656139978)) (lf 954846693215076376))) (node (node (node (lf 1122439) (lf 954863185889493046) (lf 1122439) (lf 1122439)) (node (lf 837764100167843978) (lf 9150666010240467468316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775720983) (lf 1008906378935009334) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 765693303332274196) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14026940557) (lf 85772107743256) (lf 14026940557) (lf 14026940557)) (node (lf 8120606745) (lf 119861129461846) (lf 8120606745) (lf 8120606745)) (node (lf 1558295504352788506) (lf 8265123246295321624660) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 882795691481792544) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 8043735262827291246616) (lf 1253401) (lf 1253401)) (node (lf 118211393151171) (lf 918828888829296684) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 8781650092559614853200) (lf 3285391) (lf 3285391))) (node (node (lf 6375596055) (lf 8264952078723155656732) (lf 6375596055) (lf 6375596055)) (node (lf 7449747535) (lf 8634031088580233429044) (lf 7449747535) (lf 7449747535)) (node (lf 16108085482) (lf 6272559594774731063308) (lf 16108085482) (lf 16108085482)) (lf 819740903416971292)))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 8043618171436002656284) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192721) (lf 9150593965840568942644) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 963886877818667092) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (node (lf 135804116066455) (lf 8265105217603160948794) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 8191327227616722354196) (lf 3260685) (lf 3260685))) (node (node (lf 29139004497941) (lf 10201382936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532063) (lf 136354743648356) (lf 1532063) (lf 1532063)) (node (lf 6510338139) (lf 8265123247394833252438) (lf 6510338139) (lf 6510338139)) (node (lf 3457357) (lf 7231889378995314442276) (lf 3457357) (lf 3457357))) (node (node (lf 119307280490633) (lf 8634085116382599184408) (lf 119307280490633) (lf 119307280490633)) (node (lf 15638143113) (lf 8412724198492798189612) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616135) (lf 5682263782215928414216) (lf 61029942616135) (lf 61029942616135)) (lf 3219847))) (node (node (node (lf 1597603) (lf 16643981323) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 8855446076609906966672) (lf 7896125297933001785398) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 991351) (lf 7969759128750899150860) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 117657073139798) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 8412679180088710447180) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315))) (node (node (lf 117108257235077) (lf 7822230218754297856024) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 8633886968994110799916) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 1080981565830119510) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342681) (lf 8560289140584953397286) (lf 3342681) (lf 3342681))) (node (node (lf 6862900449933387776138) (lf 112160655638556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 129206375243971) (lf 8412535051706494795828) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712081641) (lf 693629111553441800) (lf 16712081641) (lf 16712081641)) (lf 10200743943))) (node (node (node (lf 10000375941) (lf 954862086377865268) (lf 10000375941) (lf 10000375941)) (node (lf 11208507526) (lf 9150566931048665137180) (lf 11208507526) (lf 11208507526)) (node (lf 1744981) (lf 8412679167994082541622) (lf 1744981) (lf 1744981)) (node (lf 8121147481) (lf 6125012668180596998164) (lf 8121147481) (lf 8121147481))) (node (node (lf 1695879) (lf 1053965467436007520) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 13691043916) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 1053954470105104460) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244331) (lf 891797393312579610) (lf 3244331) (lf 3244331))) (node (node (lf 84023517546408279781031942) (lf 9150404799263056248856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 8043618180232095678508) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 8855491117547673960538) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 8191327255104513048646) (lf 3424613) (lf 3424613))) (node (node (lf 10478020867438799962124) (lf 8264916049926136627228) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1495237412451287052) (lf 8043699249423435006004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 7674755336560062316552) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1008889888743620632))) (node (node (node (lf 9739988966106397196292) (lf 954865384912748602) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 112161729380396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232641372183) (lf 8634103147273783115830) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 936830091722489876) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 7895909108658213191704) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 131955757547606) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066955) (lf 9150566961834990714964) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522875) (lf 972885277557686304) (lf 3522875) (lf 3522875))) (node (node (lf 18143619768329) (lf 8634031073187070640152) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277897) (lf 8043735273822407524396) (lf 13356277897) (lf 13356277897)) (node (lf 57731139018789) (lf 9150639028225121796196) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441009) (lf 8781695132953935151192) (lf 3441009) (lf 3441009))) (node (node (lf 1302679) (lf 8855247889082935050268) (lf 1302679) (lf 1302679)) (node (lf 6375989319) (lf 8265105214304626065460) (lf 6375989319) (lf 6375989319)) (node (lf 16040935630) (lf 7674512144379207122956) (lf 16040935630) (lf 16040935630)) (lf 954848892238331932)))) (node (node (node (node (lf 1138821) (lf 14630871130) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8633913981795782049820) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 1053941275965571124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 882782497342226444) (lf 2023651) (lf 2023651))) (node (node (lf 42334217674757) (lf 1026937272601968724) (lf 42334217674757) (lf 42334217674757)) (node (lf 1974417) (lf 131953475846196) (lf 1974417) (lf 1974417)) (node (lf 9076770979996205891734) (lf 8855446063959214129210) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 8781695095570539806740) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 131957099724906) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 8855419057754612645974) (lf 6510338079) (lf 6510338079)) (node (lf 3244369) (lf 8191264186018032074788) (lf 3244369) (lf 3244369))) (node (node (lf 972861642219094152) (lf 8855464059666025971736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1044953874094915720) (lf 1026915279886385196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 8855392004271011168284) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5704933443) (lf 8633995060882726027318) (lf 5704933443) (lf 5704933443)) (node (lf 974951) (lf 8191327223218675843084) (lf 974951) (lf 974951))) (node (node (lf 385031) (lf 1117010364661170262) (lf 385031) (lf 385031)) (node (lf 3557187605) (lf 119859250413626) (lf 3557187605) (lf 3557187605)) (node (lf 12691900407449987481624) (lf 8265123241897275113548) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522845) (lf 8191264178321450680342) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283269) (lf 8412526029114077249560) (lf 117110136283269) (lf 117110136283269)) (node (lf 11953940561512599404548) (lf 7527091331768779194412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 9150666042126304673878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473755) (lf 8191327239711350259754) (lf 3473755) (lf 3473755))) (node (node (lf 8043618172539877081226) (lf 123155772080156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8043708269824413548682) (lf 9150404814656219037748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 999873890375434248) (lf 61030076604459) (lf 61030076604459)) (lf 774702708119928856))) (node (node (node (lf 13221666949) (lf 1008905281906409524) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623764) (lf 9150548930943806783542) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905708339416) (lf 7453178241490100633620) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 9150666036628746534988) (lf 16711884953) (lf 16711884953)) (node (lf 3375413) (lf 999883785980084250) (lf 3375413) (lf 3375413))) (node (node (lf 118208171548823) (lf 837753100420202520) (lf 118208171548823) (lf 118208171548823)) (node (lf 12027664488512300269574) (lf 8633913990591875072044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913024067) (lf 8634103170363527299168) (lf 6913024067) (lf 6913024067)) (node (lf 3408231) (lf 8781695123058330501190) (lf 3408231) (lf 3408231))) (node (node (lf 10537361549) (lf 8855211860285916020764) (lf 10537361549) (lf 10537361549)) (node (lf 13758980293) (lf 8633995059783214399540) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 8560289124092278980616) (lf 7584211047) (lf 7584211047)) (lf 1053925885017407512))) (node (node (node (lf 1188963496839159814) (lf 1116994971498381370) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538124898317) (lf 123156845821996) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748167) (lf 8855491097756464660534) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 6125057704176870785044) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 8855139800492854706200) (lf 10403094675) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 14630568026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1794261) (lf 8855446078252865290324) (lf 1794261) (lf 1794261)) (node (lf 3195205) (lf 1044943972181000224) (lf 3195205) (lf 3195205))) (node (node (lf 48929945346057) (lf 8265105198911463276568) (lf 48929945346057) (lf 48929945346057)) (node (lf 15638143175) (lf 8634031084182186917932) (lf 15638143175) (lf 15638143175)) (node (lf 13134604255219358924836) (lf 9150666053121420951658) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3359091)) (node (node (lf 53328528777241) (lf 7822239228152575868956) (lf 53328528777241) (lf 53328528777241)) (node (lf 14966989007) (lf 8855401024664405458996) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713640) (lf 8781316788803793485836) (lf 202317723713640) (lf 202317723713640)) (lf 1053928084040663068))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 819740900933943324) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 8634058110177997701172) (lf 14966972615) (lf 14966972615)) (node (lf 16175194321) (lf 6051225687487578062860) (lf 16175194321) (lf 16175194321))) (node (node (lf 106507) (lf 1008918476045942860) (lf 106507) (lf 106507)) (node (lf 11611234469) (lf 136350985551916) (lf 11611234469) (lf 11611234469)) (node (lf 135804250415255) (lf 7896161328929044070458) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 15033221216) (lf 4094124085) (lf 4094124085)) (node (lf 1843357) (lf 9150611997831264501844) (lf 1843357) (lf 1843357)) (node (lf 3293511) (lf 1044953867785797664) (lf 3293511) (lf 3293511))) (node (node (lf 2214797321) (lf 9150548914451132366872) (lf 2214797321) (lf 2214797321)) (node (lf 14027366537) (lf 8634040091381441675308) (lf 14027366537) (lf 14027366537)) (node (lf 127558718603460) (lf 5460866824533992112136) (lf 127558718603460) (lf 127558718603460)) (lf 3375481))) (node (node (node (lf 1335431) (lf 1106022) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 8412634117704157593628) (lf 55528894275589) (lf 55528894275589)) (node (lf 15101206733) (lf 9150666023434607001652) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 999876089398689804) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1117009265149542484) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8265096220299510841420) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 999881586956828694) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235091) (lf 8043555118842196099096) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 7527082324569524437036) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 8855446079352376918102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424597) (lf 8560199068592405823526) (lf 3424597) (lf 3424597))) (node (node (lf 32437539397651) (lf 8855491081263790243864) (lf 32437539397651) (lf 32437539397651)) (node (lf 58829979623499) (lf 9150638997438796218412) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 6051207670890045292552) (lf 66527500755045) (lf 66527500755045)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8634040082585348653084) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916691) (lf 8265096208204882935862) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 675621310113693716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 1053962168901124186) (lf 1187979) (lf 1187979)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 1008918473562914892) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309861) (lf 8560289131788860375062) (lf 3309861) (lf 3309861))) (node (node (lf 7822230220957683957892) (lf 7822239225953552613400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 125908377182403) (lf 8412535047308448284716) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401054597152) (lf 9150593986731289870426) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375457) (lf 8781650085962545086532) (lf 3375457) (lf 3375457))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 8412553066105004310580) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 8191102041038283653128) (lf 131407411962027) (lf 131407411962027)) (lf 837753102903230488))) (node (node (node (lf 188423) (lf 1080962875944468532) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 1080949679992913948) (lf 129204227498147) (lf 129204227498147)) (node (lf 972894631594852500) (lf 8855419040162426601526) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958525) (lf 8781343814799604269076) (lf 958525) (lf 958525))) (node (node (lf 5436088337) (lf 1117021359509012586) (lf 5436088337) (lf 5436088337)) (node (lf 3691421721) (lf 128657088397396) (lf 3691421721) (lf 3691421721)) (node (lf 1558297154224275530) (lf 8634040113371674230868) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178809) (lf 8781650062872800903194) (lf 3178809) (lf 3178809))) (node (node (lf 7896026202252887867526) (lf 8633995044390051610648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13893165251) (lf 8043699245025388494892) (lf 13893165251) (lf 13893165251)) (node (lf 15369789635) (lf 1117015860944093280) (lf 15369789635) (lf 15369789635)) (node (lf 3441003) (lf 8781695125257353756746) (lf 3441003) (lf 3441003))) (node (node (lf 6375612447) (lf 7822230220953321111580) (lf 6375612447) (lf 6375612447)) (node (lf 5436465227) (lf 8265096207105371308084) (lf 5436465227) (lf 5436465227)) (node (lf 7449927727) (lf 666609712812425228) (lf 7449927727) (lf 7449927727)) (lf 774704907143184412)))) (node (node (node (node (lf 286731) (lf 12483387450) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 7527109337371195686940) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 1008905279423381556) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 7305604284502109274124) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 1117004866834595916) (lf 1155211) (lf 1155211)) (node (lf 95119165653132) (lf 116560312827956) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804653068487) (lf 8634031091878768312378) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 8191264177221939052564) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 15301656676) (lf 4094074909) (lf 4094074909)) (node (lf 1008926177527169180) (lf 8855491114249139077204) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3342667) (lf 7674593222366639472676) (lf 3342667) (lf 3342667))) (node (node (lf 84122774184073) (lf 9150566928849641881624) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638143185) (lf 8412697176895033917484) (lf 15638143185) (lf 15638143185)) (node (lf 127558718357668) (lf 7453115184498247565320) (lf 127558718357668) (lf 127558718357668)) (lf 3473785))) (node (node (node (lf 1597579) (lf 16107266160) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 9150503880653881835548) (lf 125905692565667) (lf 125905692565667)) (node (lf 16175079633) (lf 8855274924974350483510) (lf 16175079633) (lf 16175079633)) (node (lf 958549) (lf 8560036924712169029644) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 1008923973604081750) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 12214648886) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 9150539935839179931724) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293463) (lf 8191093041535610290198) (lf 3293463) (lf 3293463))) (node (node (lf 99516339658901) (lf 8855211858086892765208) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161600707) (lf 8264952087519248678956) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973726) (lf 8855464093750886432854) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408215) (lf 8781587019075087368230) (lf 3408215) (lf 3408215))) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (node (lf 99740291233317385788735498) (lf 7822239241346715402292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 8191029983444245594120) (lf 136905372803301) (lf 136905372803301)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 837768496066019380) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 8412697168098940895260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569923) (lf 8855392018564662329398) (lf 14698569923) (lf 14698569923)) (node (lf 136356019486902) (lf 8191029990041315360788) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1302667) (lf 123154362843232) (lf 1302667) (lf 1302667)) (node (lf 12148162708) (lf 119860458373196) (lf 12148162708) (lf 12148162708)) (node (lf 15101272277) (lf 1026932872072429644) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 747682203089240090) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 819738701910687768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14295801989) (lf 9150404810258172526636) (lf 14295801989) (lf 14295801989)) (node (lf 123709958062288) (lf 1053962166686498906) (lf 123709958062288) (lf 123709958062288)) (node (lf 3514795) (lf 8191291226307494019142) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 7527046286976412385308) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535388872717) (lf 9150422829054728552500) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139946) (lf 7674728314962298044424) (lf 130857656139946) (lf 130857656139946)) (lf 963853892201398296))) (node (node (node (lf 1237127) (lf 100064618659894) (lf 1237127) (lf 1237127)) (node (lf 1053936882281627786) (lf 98967589650476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48934106488855) (lf 8634085132875273601078) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552814) (lf 882786895388737556) (lf 25636552814) (lf 25636552814))) (node (node (lf 1187977) (lf 6346382606463792283672) (lf 1187977) (lf 1187977)) (node (lf 1405189058061565976) (lf 123159664394326) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14967070923) (lf 981901273845153876) (lf 14967070923) (lf 14967070923)) (node (lf 3391803) (lf 936838887815544864) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768341) (lf 8265096191712208519192) (lf 18143619768341) (lf 18143619768341)) (node (lf 963883583311200390) (lf 8633995055385167888428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1053967672365564066) (lf 1053967664244637796) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3309935) (lf 8781695128555888640080) (lf 3309935) (lf 3309935))) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 8855392017465150701620) (lf 5302214727) (lf 5302214727)) (node (lf 131957436268750) (lf 7231790286609372577804) (lf 131957436268750) (lf 131957436268750)) (lf 837755301926486044)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8264979100320919928860) (lf 11476983971) (lf 11476983971)) (node (lf 12396716473473078771788) (lf 1026919677932896308) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 811059) (lf 738667307118886924) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 981901276328181844) (lf 1155085) (lf 1155085)) (node (lf 1417361) (lf 125356405981236) (lf 1417361) (lf 1417361)) (node (lf 9076798002144061571270) (lf 8855401027962940342330) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 8781623037976501747732) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499295) (lf 15704342630) (lf 1499295) (lf 1499295)) (node (lf 53332690034719) (lf 8412697199984778100822) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490125) (lf 7305793448880598712356) (lf 3490125) (lf 3490125))) (node (node (lf 84122707067016) (lf 8855446045267516456984) (lf 84122707067016) (lf 84122707067016)) (node (lf 1044953874766020804) (lf 1008900881376870444) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029942616103) (lf 666607513789169672) (lf 61029942616103) (lf 61029942616103)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 8412670146501176623132) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8560181039900245147660) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 1053959969609433174) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 963882477289128012) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083))) (node (node (lf 117110136316053) (lf 7896017195049270280216) (lf 117110136316053) (lf 117110136316053)) (node (lf 8338874188302428700867) (lf 8855247897879028072492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1117010363385954390) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 8781650069469870669862) (lf 3359067) (lf 3359067))) (node (node (lf 8043492070650799079562) (lf 116558702215196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 120410416439491) (lf 819754095073476660) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355549880548) (lf 738665108095631368) (lf 136355549880548) (lf 136355549880548)) (lf 10201653272))) (node (node (node (lf 11074117765) (lf 963869285364187188) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 8412724189696705167388) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734814781461) (lf 963870382661222454) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032793) (lf 6272586620770541846548) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695903) (lf 1117015862219309152) (lf 1695903) (lf 1695903)) (node (lf 3691405351) (lf 128656551526476) (lf 3691405351) (lf 3691405351)) (node (lf 16711950553) (lf 1080976068271980620) (lf 16711950553) (lf 16711950553)) (node (lf 3391789) (lf 909811792090497050) (lf 3391789) (lf 3391789))) (node (node (lf 100615582834835) (lf 7822257240352062128152) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412670172895966150788) (lf 8264979109117012951084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 9150639022727563657306) (lf 6778806339) (lf 6778806339)) (node (lf 3457381) (lf 8560262136579375169606) (lf 3457381) (lf 3457381))) (node (node (lf 10478020865789331144716) (lf 8412490002516081475612) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1495239061920055308) (lf 8265060178308352278580) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999)) (lf 1026904287253135384))) (node (node (node (lf 9739988966106397196292) (lf 981886982677020730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 9150611981338590085174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 972858889278324756) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 8264843990133075312664) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 136353804124246) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 999906875724562464) (lf 3350935) (lf 3350935))) (node (node (lf 2214797335) (lf 8855392002071987912728) (lf 2214797335) (lf 2214797335)) (node (lf 14564335815) (lf 8265096202707324796972) (lf 14564335815) (lf 14564335815)) (node (lf 13134604255219359170628) (lf 9150666049822886068324) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457393) (lf 8781695136252470034526) (lf 3457393) (lf 3457393))) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 8412679166894570913844) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7969660049559096819724) (lf 1974385) (lf 1974385)) (lf 981870490002604060)))) (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8855274910680699322396) (lf 15235113123) (lf 15235113123)) (node (lf 14027448525) (lf 1080962874132447284) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 891789696731185164) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 116557293076564) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107536528) (lf 136351522422836) (lf 16107536528) (lf 16107536528)) (node (lf 9076798002144061472918) (lf 9150593969139103825978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 738672804677025814) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 6862963498122637312024) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 136355146301546) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 9150566962934502342742) (lf 6376087639) (lf 6376087639)) (node (lf 3260753) (lf 8191291207615796346916) (lf 3260753) (lf 3260753))) (node (node (lf 118757524684936) (lf 9150611964845915668504) (lf 118757524684936) (lf 118757524684936)) (node (lf 1044953874766020744) (lf 8634103141776224976940) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 65427854647335) (lf 7969660047360073564168) (lf 65427854647335) (lf 65427854647335)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 981879286095626284) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 8855355989767643299894) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 8560262104693537964044) (lf 974935) (lf 974935))) (node (node (lf 385055) (lf 1008926172358901850) (lf 385055) (lf 385055)) (node (lf 33538661834789) (lf 123157785346106) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384981) (lf 981896875798642764) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 8191291199919214952470) (lf 3178785) (lf 3178785))) (node (node (lf 6641530511650192507012) (lf 810731502655930392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13758931139) (lf 7822239236948668891180) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 8412724223781565628506) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 8560262121186212380714) (lf 3490139) (lf 3490139))) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (node (lf 8634004080183119200394) (lf 7527109350565335220276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 1044909887320227848) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810731504870522904))) (node (node (node (lf 13221798021) (lf 1026919680415924276) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 1026906483793362972) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308434414017740820) (lf 8265123229802647207990) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712122600) (lf 7674539170375017906196) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214731789) (lf 128652189450342) (lf 2214731789) (lf 2214731789)) (node (lf 12282290327) (lf 119860995244116) (lf 12282290327) (lf 12282290327)) (node (lf 9150593986187843240088) (lf 8043744303011894837332) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3391797) (lf 7453250302382673575962) (lf 3391797) (lf 3391797))) (node (node (lf 118209782161559) (lf 9150422813661565763608) (lf 118209782161559) (lf 118209782161559)) (node (lf 12027736546106338197510) (lf 8855274919476792344620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024035) (lf 8855464099248444571744) (lf 6913024035) (lf 6913024035)) (node (lf 3424615) (lf 8191327257303536304202) (lf 3424615) (lf 3424615))) (node (node (lf 86321998758028) (lf 9150359765465805717532) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713566560397) (lf 8855355988668131672116) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 8781650052977196253192) (lf 7584211023) (lf 7584211023)) (lf 1080947482513244184))) (node (node (node (lf 10268778629) (lf 954875280517398604) (lf 10268778629) (lf 10268778629)) (node (lf 33538124849165) (lf 125355869110316) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748119) (lf 9150639002936354357302) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 9150287705672744402968) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 128657491050586) (lf 12550824107) (lf 12550824107)) (node (lf 1794253) (lf 9150593983432754987092) (lf 1794253) (lf 1794253)) (node (lf 3162439) (lf 999910174259494944) (lf 3162439) (lf 3162439))) (node (node (lf 5972893719) (lf 8412679151501408124952) (lf 5972893719) (lf 5972893719)) (node (lf 14564253833) (lf 9150539918246993887276) (lf 14564253833) (lf 14564253833)) (node (lf 128108474425541) (lf 666609718516678668) (lf 128108474425541) (lf 128108474425541)) (lf 3391859)) (node (node (lf 53328528777233) (lf 7896026204447548293148) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040730831) (lf 9150548929844295155764) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 7231799293808627335180) (lf 202317723713616) (lf 202317723713616)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 286725) (lf 12214919222) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 16040714439) (lf 8855419039062914973748) (lf 16040714439) (lf 16040714439)) (node (lf 16175145169) (lf 6125012663782550487052) (lf 16175145169) (lf 16175145169))) (node (node (lf 221195) (lf 112159515000908) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 100067638165556) (lf 11611234445) (lf 11611234445)) (node (lf 122609976631495) (lf 8265096210403906191418) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 7674728321559367811092) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 112160387203096) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 128657893703776) (lf 4094124077) (lf 4094124077)) (node (lf 1745101) (lf 1053958868151615572) (lf 1745101) (lf 1745101)) (node (lf 3342663) (lf 1071978764487606304) (lf 3342663) (lf 3342663))) (node (node (lf 48930482233353) (lf 8265123213309972791320) (lf 48930482233353) (lf 48930482233353)) (node (lf 15638143173) (lf 8855401020266358947884) (lf 15638143173) (lf 15638143173)) (node (lf 127558718603428) (lf 5682227753418909384712) (lf 127558718603428) (lf 127558718603428)) (lf 3408249))) (node (node (node (lf 1597575) (lf 1138790) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 918820092736274460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16174948557) (lf 7822257256844736544822) (lf 16174948557) (lf 16174948557)) (node (lf 135255098540210) (lf 7969732107153134878732) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112711552835717) (lf 981902375571374166) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 119858981978166) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 8412670172889455689804) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 1044917583901622294) (lf 3211543) (lf 3211543))) (node (node (lf 99516339626131) (lf 8264916047727113371672) (lf 99516339626131) (lf 99516339626131)) (node (lf 14161584323) (lf 7822230229749414133804) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 9150593984532266614870) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473749) (lf 8781559997477323096102) (lf 3473749) (lf 3473749))) (node (node (lf 50031738724379) (lf 9150638986443679940632) (lf 50031738724379) (lf 50031738724379)) (node (lf 99739700883462732043010058) (lf 9150666019036560490540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 6124994647185017716744) (lf 66528037642343) (lf 66528037642343)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8855401011470265925660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698602707) (lf 8412670160794827784246) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 6051207677487115059220) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 1080983766665396314) (lf 1187975) (lf 1187975)) (node (lf 93091568025196665124454420) (lf 136351925076026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885015) (lf 8634085144969901506636) (lf 16711885015) (lf 16711885015)) (node (lf 3162407) (lf 8781650060673777647638) (lf 3162407) (lf 3162407))) (node (node (lf 7822230220957885309060) (lf 7896026202248525037592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14295867589) (lf 819749697026965548) (lf 14295867589) (lf 14295867589)) (node (lf 15101321425) (lf 1026940568653824090) (lf 15101321425) (lf 15101321425)) (node (lf 3408225) (lf 8781695121958818873412) (lf 3408225) (lf 3408225))) (node (node (lf 33537051025429) (lf 6641602571436743295004) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535388921925) (lf 837768493582991412) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 8781397851398063046664) (lf 131407411765419) (lf 131407411765419)) (lf 918817896196046872))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 1116978477548748828) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761367) (lf 9150566945342316298294) (lf 1761367) (lf 1761367)) (node (lf 25502318652) (lf 738671705165398036) (lf 25502318652) (lf 25502318652))) (node (node (lf 9731940489) (lf 1117021359777448042) (lf 9731940489) (lf 9731940489)) (node (lf 8120623157) (lf 131955623329876) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275482) (lf 8855401042256591503444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211577) (lf 8781695098869074690074) (lf 3211577) (lf 3211577))) (node (node (lf 7896026205551489900678) (lf 9150503878454858579992) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14430036163) (lf 8265060173910305767468) (lf 14430036163) (lf 14430036163)) (node (lf 15369789603) (lf 8855491120846208843872) (lf 15369789603) (lf 15369789603)) (node (lf 3457387) (lf 8560262142076933308496) (lf 3457387) (lf 3457387))) (node (node (lf 2080595991) (lf 7896017197248293535772) (lf 2080595991) (lf 2080595991)) (node (lf 5436465223) (lf 8412670159695316156468) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 6051198665889813790732) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 810733703893778460)))) (node (node (node (node (lf 548875) (lf 13691314252) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 7822257242551085383708) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192783) (lf 8634085131775761973300) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1117004867103031372) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 8855392020763685584954) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8560199058696801173524) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465171) (lf 123155503644696) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 128658162139236) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9150639019429028773972) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7969741127546529169444) (lf 3375437) (lf 3375437))) (node (node (lf 119307280507029) (lf 8412724187497681911832) (lf 119307280507029) (lf 119307280507029)) (node (lf 14564335753) (lf 8634058105779951190060) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616163) (lf 7674476113383164837896) (lf 61029942616163) (lf 61029942616163)) (lf 3506553))) (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 7896161312436369653788) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101206673) (lf 9150422830154240180278) (lf 15101206673) (lf 15101206673)) (node (lf 958517) (lf 8781397853597086302220) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 1026938372113596502) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 128655075131446) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 8043744298613848326220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 7969741119849947774998) (lf 3326231) (lf 3326231))) (node (node (lf 117108525703317) (lf 9150359763266782461976) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235342531) (lf 8412526040109193527340) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 9150611998930776129622) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424599) (lf 8191327237512327004198) (lf 3424599) (lf 3424599))) (node (node (lf 120409073885339) (lf 100066027552796) (lf 120409073885339) (lf 120409073885339)) (node (lf 113813212455107) (lf 7896026217641687826484) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145189) (lf 8559964864919107715080) (lf 16175145189) (lf 16175145189)) (lf 702645113813434392))) (node (node (node (lf 11074084997) (lf 918833289358835764) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 981870487519576092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 9150539923744552026166) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8781325800401094754324) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 123154631278688) (lf 1695883) (lf 1695883)) (node (lf 99517749035156) (lf 123158993305676) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711885013) (lf 8634103159368411021388) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 765696601867157530) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 8633895965198249279512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15369543813) (lf 7527109346167288709164) (lf 15369543813) (lf 15369543813)) (node (lf 1859683) (lf 1080983764853375066) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 8560226107782356140102) (lf 3375461) (lf 3375461))) (node (node (lf 33537050976269) (lf 7822194192156302082076) (lf 33537050976269) (lf 33537050976269)) (node (lf 1495239061920104516) (lf 7822338320538517733428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857655943338) (lf 8191246156226359771144) (lf 130857655943338) (lf 130857655943338)) (lf 981868290979348504))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 1368199) (lf 1368199)) (node (lf 1053944578930204810) (lf 100067101294636) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 52232641470535) (lf 9150593966940080570422) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636552798) (lf 891794094777696276) (lf 25636552798) (lf 25636552798))) (node (node (lf 14026940553) (lf 6641530511643681980440) (lf 14026940553) (lf 14026940553)) (node (lf 171531867439128) (lf 125358687682646) (lf 171531867439128) (lf 171531867439128)) (node (lf 14967070875) (lf 8634058127770183745620) (lf 14967070875) (lf 14967070875)) (node (lf 3440955) (lf 1044926379994693664) (lf 3440955) (lf 3440955))) (node (node (lf 13745439023113) (lf 8412670144302153367576) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564253893) (lf 9150503889449974857772) (lf 14564253893) (lf 14564253893)) (node (lf 1876069) (lf 1080989262411513956) (lf 1876069) (lf 1876069)) (node (lf 3375473) (lf 8560289168072744091736) (lf 3375473) (lf 3375473))) (node (node (lf 1302683) (lf 810733701679185948) (lf 1302683) (lf 1302683)) (node (lf 6375989323) (lf 9150539922645040398388) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268750) (lf 7305577262904345001996) (lf 131957436268750) (lf 131957436268750)) (lf 918820095219302428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362402902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502292496) (lf 8634103146174271488052) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 747674506507845644) (lf 679987) (lf 679987))) (node (node (lf 42333143965709) (lf 1008922873824018516) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974445) (lf 12080431156) (lf 1974445) (lf 1974445)) (node (lf 8191327264458147414166) (lf 9150548933142830039098) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 8560289130689348747284) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856863) (lf 16107044966) (lf 12550856863) (lf 12550856863)) (node (lf 6510338135) (lf 981902373356781654) (lf 6510338135) (lf 6510338135)) (node (lf 3178833) (lf 7674728330355460833316) (lf 3178833) (lf 3178833))) (node (node (lf 972861642219094152) (lf 9150593950447406153752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 972891882010476680) (lf 8634085127377715462188) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731273252903) (lf 6051198663690790535176) (lf 57731273252903) (lf 57731273252903)) (lf 3391869))) (node (node (node (lf 1089541) (lf 810742500255236140) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 954848889755303964) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 8412634131997808754742) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8781541968785162420236) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 1053959969877868630) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438565912) (lf 8634040108973627719756) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326235) (lf 8191246163922941165590) (lf 3326235) (lf 3326235))) (node (node (lf 99516339626117) (lf 8043591147639215128600) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 9150395803058917769260) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 8855491115348650704982) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391835) (lf 8781695105466144456742) (lf 3391835) (lf 3391835))) (node (node (lf 8043618172539944263818) (lf 117658213859356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 129206509461699) (lf 8633895980591412068404) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 747672307484590088) (lf 1925227) (lf 1925227)) (lf 10200743947))) (node (node (node (lf 13221601413) (lf 963869285632622644) (lf 13221601413) (lf 13221601413)) (node (lf 12215181446) (lf 1008892085283848220) (lf 12215181446) (lf 12215181446)) (node (lf 48933972254741) (lf 8634040096878999814198) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 7231817312605183361044) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 927828394321723526) (lf 1117018059967332359) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3691307031) (lf 131955086458956) (lf 3691307031) (lf 3691307031)) (node (lf 15101272217) (lf 1117004865827815500) (lf 15101272217) (lf 15101272217)) (node (lf 3457325) (lf 936833390257373210) (lf 3457325) (lf 3457325))) (node (node (lf 118207768879251) (lf 7896044216647034552344) (lf 118207768879251) (lf 118207768879251)) (node (lf 1630279) (lf 8412553061706957799468) (lf 1630279) (lf 1630279)) (node (lf 6778806307) (lf 9150666044325327929434) (lf 6778806307) (lf 6778806307)) (node (lf 3506533) (lf 8560289158177139441734) (lf 3506533) (lf 3506533))) (node (node (lf 10478020867438799912972) (lf 774704904660156444) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 114912724082885) (lf 8412634130898297126964) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 8191327221019652587528) (lf 62129856929895) (lf 62129856929895)) (lf 83571944243224))) (node (node (node (lf 1188959098322862084) (lf 1008908580441292858) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 117659287601196) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 1080963973644075062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 999880487445200916) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 8412417942723020161048) (lf 1812127763) (lf 1812127763)) (node (lf 1414163272303001642) (lf 123159932829786) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 999919527894007962) (lf 1008922871609426004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 972886377069330464) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 9150539907251877609496) (lf 48930482233367) (lf 48930482233367)) (node (lf 15638077639) (lf 8412670155297269645356) (lf 15638077639) (lf 15638077639)) (node (lf 13134604255219359170596) (lf 1117021358502264934) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3482023)) (node (node (lf 1826975) (lf 6863008536317934354460) (lf 1826975) (lf 1826975)) (node (lf 14027448523) (lf 963869283149594676) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 8191020978444014092300) (lf 62129856913489) (lf 62129856913489)) (lf 1008892087766876188)))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 132505178595533) (lf 1116991671688282164) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 909804095509102604) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 116557561512020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9150611983537613340730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 747680004065984534) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 7527046284777389129752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033730115) (lf 136355548954736) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 8412724221582542372950) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342673) (lf 8191327236412815376420) (lf 3342673) (lf 3342673))) (node (node (lf 118757524668552) (lf 1053925882802782232) (lf 118757524668552) (lf 118757524668552)) (node (lf 1044953874766004360) (lf 9150611975841031946284) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 108203214782563847118798918) (lf 8191020976244990836744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 8043744272225569259548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430150867) (lf 9150503894947532996662) (lf 14430150867) (lf 14430150867)) (node (lf 974903) (lf 8781623033578455236620) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 1008926172627337306) (lf 647199) (lf 647199)) (node (lf 4094074917) (lf 125356808634426) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 8634058123372137234508) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244321) (lf 8781587010278994346006) (lf 3244321) (lf 3244321))) (node (node (lf 7822122132367603810436) (lf 8633886957998994522136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14295802051) (lf 7896026213243641315372) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 1008926170144309338) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539291) (lf 8560289142783976652842) (lf 3539291) (lf 3539291))) (node (node (lf 18143888236565) (lf 10469818396) (lf 18143888236565) (lf 18143888236565)) (node (lf 8634058124478226456714) (lf 7822257255745224917044) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 1071931485487104008) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810731505138958360))) (node (node (node (lf 7231862348606289805445) (lf 98965375467572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 8634103132980131954716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486509076) (lf 8412697182392592056374) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712122584) (lf 7969687075554907602964) (lf 16712122584) (lf 16712122584))) (node (node (lf 5435957261) (lf 131950724382822) (lf 5435957261) (lf 5435957261)) (node (lf 16577388695) (lf 123159530176596) (lf 16577388695) (lf 16577388695)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 8191291202118238208026) (lf 3424565) (lf 3424565))) (node (node (lf 118209782145171) (lf 7822338305145354944536) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736550504384708614) (lf 9150422824656682041388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181459523) (lf 9150612004428334268512) (lf 7181459523) (lf 7181459523)) (node (lf 3211625) (lf 8560262138778398425162) (lf 3211625) (lf 3211625))) (node (node (lf 1302559) (lf 6715425576528734748700) (lf 1302559) (lf 1302559)) (node (lf 13758931085) (lf 9150503893848021368884) (lf 13758931085) (lf 13758931085)) (node (lf 7584210991) (lf 8781695088973470040072) (lf 7584210991) (lf 7584210991)) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 963882479772155980) (lf 10268844169) (lf 10268844169)) (node (lf 1351112876580225060) (lf 11543560236) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 122610110881943) (lf 9150666024534118629430) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 131956025983066) (lf 12550824091) (lf 12550824091)) (node (lf 1794205) (lf 1026937270118940756) (lf 1794205) (lf 1794205)) (node (lf 3211591) (lf 999913472794427424) (lf 3211591) (lf 3211591))) (node (node (lf 2214797333) (lf 963853889986805784) (lf 2214797333) (lf 2214797333)) (node (lf 15637995657) (lf 8043744281021662281772) (lf 15637995657) (lf 15637995657)) (node (lf 128108474425509) (lf 76973665943564) (lf 128108474425509) (lf 128108474425509)) (lf 3424627)) (node (node (lf 10625473221738958618640) (lf 8043600157037493141532) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893198023) (lf 8265123228703135580212) (lf 13893198023) (lf 13893198023)) (node (lf 202317723664464) (lf 7453160222693544607756) (lf 202317723664464) (lf 202317723664464)) (lf 11543830572))))))
set_option maxRecDepth 524288 in
private def p35525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a607b80652051401632390049f6f01647db43bb81260eea058c08d016102b604680ac877b024c1de43c181260f0212ac06f04a9094e037825284af01bc12b4273812209ca135c09104d509b6048826c84e30244138416180da05820b3c06d02cd05a603681688157023405540a9811a02a2057c08d015d0596036816482c701b40b14109811e04220dac08f036906ce04781b28373023c0dc506d8aca0cd2039d06d00e501ee29e807aa14f15a401a46d78eee1b5a852c4c70c8e196a738ce71038206fc6f84e719c3e07147385057809601ac82b436d80e20db2008c2d70021428e28b8b7e8e1b1bd43864fb9809e3ee2040c04d0101428607a816d0299427e0188354a13b0554085509b841a08f234ec63f1f15138e2718f8a81871a74061509981e20fe406b509781e242561fd80d68103063404050938d961a0a848c6a9040540c681880c2a02f0a3c80b503781e21c02385c7930e151c0604880d6877f024c1df469780c6030c34b87910d0601dc003824285330a6406b469b818640dc0a7407581861a5c34d87910f061a0c380807500120d6a1e1c0930785423e58b85e11635415603780d680f701ec82a8202a11b14d420d508b8b723e2a214c42901ad420e84183c2a11300e405150878d0e1b4a81ec3e500c640f2842c0c30d2e1e4438b8418a107009c06b508180c6002403a46a18d42030a83fc06302e6053a7ccc53b1f3141a60b99068a0fb1a5c061507b80c601ea83cc0c30d2e1e4434180768487090c124477d8f321df430c507780c600f4039503980c601d2812c063007e01d2366c53b0835004603190390e861b341238011000e409281cc0630d161ab481c5031a062093283ac60705391a6600b80c30d3219da383c6f50e0d41ce02a828920e3083c11c4f998186106c7cc8696a0df0d047c9506da0aa07fa348c6870d2141ae21e851109cd097e044825e8ddb1e64376506980c603840f181ff029a1aa635486bea06b0234074828b2069419e33387870f321e5a340c6810e5141963d387378f321cda3c4c78b0f111a7e34f80c2a0c71cc43a687ac8e471e643915061860a0a8c17c505f8c7a145c337505d83de0c6282dc2a505f11e8e3d287a31ff941661fe80d68cfb039c33e505781ce0202364c7830d91415635f86878f061a1a829c065018640dc0a946eb8f4a1baa828c0d506311a3e3c9868e9f1718643338f8b0ef5413e825866ea09b18a47fe904b8cce3e2c3d1503f9efa1d3a80fc619203e1d3a81ac05501511b463c986d0a06340d436446c780ce40fa33ec08d009602a233dc707018619f435046758d8e1b3433a867b0d061c1481850498d36030a818d03100ed411e18e904581860d7434d90438f061c02820c6cd0e861c1281fc20b049140f6190835ca0770c842398362a07301cc002814ca06740cc06146a98f061aa281bc6a9206b1e0c34d50338d3a3ebc0a6503180120d72817c5e116611b9637286a58f221a92816c073202b030c80a86828d6b1dac35a502b84462c3a810d0210d8d40a60f3814ca04f1e4436346fd80d60202365c7910df91ac606186b10d331e4c34c46bd8186405435e41b7811e06da355c6ab0ed61b2a812c14d00e6408e35290218f221a0a351c7930d45407e3d2877a84df0244137501d8cf61b3280dc5bd20331e9c3b1c7990ec5090e36680c30cf61a7a11dc23b003e090a0ddc08f0375405e1058246837704040dd50158f221a5a809c0c906310946037820d04a14046037820d04a5403e3d587758bf619fe33f8774a01b18cc336900b9efe195a804c021006608e2803c08f0375401625f865ea007085c10c86268d031a043c7500183f615027ffc15d05c507460d381d09ffb18cc33746dd8f321b727fdc12d1f4b0a9c16645438cce150c7d287969ff3131c7fbc6490cbd3fd67d180349fe7150431684370e921c9422d4ff18c7e19ba7f7c12d1fdb0aa41664feb8b6618227f4c7231f4b1e643a346df8cce3e9436f4fe7881a18227f2c2a91fc704d41664fe18c8e131c32f477f8efe1862392c78b0e493f7e02c823c8de31cf43a686f09fbb1c8439ac7a50e693f6e39a87a50f093f6630c87390f161dfa7ebc4751fab1c84395c7a50e553f4e3c586de9fa30a6c06b4fcf805e00c42b64fcd8c8a12ac7e5c14b08ed3f2633585f90f461e943b74fc78cae3f1629f8fc38f121e2c3a44fc18422083c1814fbf86063ef6048820f04d93eee247848702153ee603580ed01013ede16480fd02791276195849c9f6b024c1ff832b07853ece09e802f047d3ec63818faf8ed61aaa7d6c2a905953eae06780d300693ea6315857b1f4f199c3a98fa58f161e6a7d1c2110426189a7d0c6091f37102406b4e898c36188424c4e4d9d2639342368e8880030024000835b1f3610627cfc0f9027d3e7626a86629f371bf47ccc7910e2d14b6091822b0069127604983ff0775125e24e861d092d0f5e049832507ad14a629680d50a513e5e1fd852e87af0f5c1fb83ba9f2b1124225862505963e4e11b822f00693e461d28f8f89ca3e3633387351f171e943ca4f898f0e1d463cc87509f0f09fc7c2c6670dae1ddc3ce4f83874a13aa7c0c421085e035a7bfc7851efb1e943d14109821206d27bdcf7b19f612946924f7b895212bc67344458886111401a4f7984662a6a7bbc511087a139232bc6290cad) (ReplayFast.packedGroup 6 0x1a6e032869aa2df017401a425f841209e412f516d87ea164c1ae516b83da04040b45169860209aa8b1c73d0f5a1cec3b085d90b7a183c335516181d202b27bfcf7f0cdd456654d8a9d0b522a528aac1f306312846508864922a9454e1e3853ea2a3459428b872119373df43354a119422325626d866294232844282812f22a6456408686470c6216842d98c950bb6458a64acc95191e455c64d4a11a2a64564086864722c20c345089151142a455c50784d30cc616843238a110a2e18c428385b3141a45a450e51518c9245428b0d15322c204343248647178245ac5df91571786454618c81f703e6454426c8662a2a319648a8516ba2c2454c8ac84d30cc614043238bc11786145c2d086310a0e2ef48b485b3179545a62ed9168a2a745848ac86490c8e1994318861b06120c148a9812f09a6279c4ef8663054a168428089eb0a2e417c3d3873709f6141c4f489e3087a3ddc3be83a1074a15444f889ed0b9616b42ea89f322d310447e45153a2c20c14184810d0c92191c8b489e713ca455c4f584d922a6198a8b4d161021a14141828647151e2a4c8ab8a8ca2c7403c3364ff389463fca8b0c647026a458c1849161156e04348ab8ab8a2cf15442bb5165886e128c22d51618c92458c184831903ee07cc8b08abca2c7187c09a914f021a1924323831903ee07cc8b089b71376455c4da516189b245443315157886e455a8acc6470c3e2b041849159229e26fa8afc51720be45762a0915b8e961eb28acc305061204345fb89ef025e2fa421b8505181a455e251905f08b61c943d45155863207cc26d8198a2a70c640fb81f322a3438c1c8819ca29f04b4166514d84560b2a8a5c6490b5a19720a3c0fb036505060a3801d028145262ec866ca28f0d242c25145866e11628a1c7530ec91c3e38783d2a2831e0433f85fea27f188c2c5513d8e521e6a89dc6470cbd44e62898540a26f06bc89ac2a9060544ce39187510aea184c22c51318b5e1612897c2a9059d44b6325849ea2570d2c894c43f08c9449e3c087610b8144961198faca247099c18151218ac6172a88fc6b90f351c3e399870ea23b192c0ae84c90931446e3a3853ea2330d2c2c251178ace00d2274c51309d1445621c91138e724446392845aa21f159c2b28034a21b1ccc3ca510b84ce1732884c5630b0d441e8338656a20b0a8c17d51038aa61702275c43909d54406180905ca1ff019c3829043203a41240068248a1fb022c1f88708a1f7007411c50f980ae02aa87bc68f0dfd43d619090f386ba43c68498076a1df019423983ef1f62054a04fc1cb013d43b601f835d21d7424c81c50e9809602aa873c1ed020206ca872c05d047a08ec019813906a9179e2fb85930bcd438e26b854ca1c3041c15481b288ff05840b4847f033d437e11d823d05560b3286ec0df008a0f3405150a78ad6429a86dc56d0c4d0cb6197832d0c4d43662848142a1af1d9c86ac73909c9434e15382caa1a310141b650cf8dbe0b1a866c06d03e6035a865d0390d220282864c1f502c1431e2b18584a18b180c14e50c387260662860c31301ad07fe0ff809ea17f012c0769035051642f628580ac9f3707dc7cd50bb827e051c07e82caa17314f420b50b7863a0d6a85ac5e901ad42ce07c8168a16300541ae50af881217c2856c2df05b2189a855c5630ba142a616b90290d560932850c2d72051426615182f6a1130f3405050879d1e0e2c742507f9f4608f2354c53908d60804354814ea0fb0c741ae504187f20db281dc1f301f20582818c40701ad3ece7d385788f4b405c35590288d271cc430c41ff8d261b040ff47a1830240e2369d08700ed0c9e19483270c4d1b0e81c90232051089e11386c30da51e7e02686fc8f3b1d2c29f4799849a1e5e820835c8f271a1c03b407b80c601ea121c06704851e4603390308ceb01a433a400187ce0002296c1310a591e2e07184168d9b0fa436643ef87de40ea3c1c0591f651dfe0f190a08eef01c484c476d83c641fa042c085211101de031807680f3018c03c45798c5615e2123c067048d028e04280a284c3022413041ab810e06aa1afc06906bd0d76034835c813f021404f43a981160ea21adc06906b50d8e034836286c301a41b0424b80ce092a127c067049d09260338248849b019c126415380ca054a0a7c065029d05460328150829b01940a643a781160e9a1d5c08b0755028604280a08ed710441e742c78c5e0b1a22fc62d08bd1176316845c88b718b422d43ad81160eb222cc62d08b115ee315857a8aeb18ac2ba45778c5615da040c06d01011d9e3c5877e8ebb1e2c3ae472f8f161cba3a9c78b0ea51d363cc87968e231e6438846d58f321b5200bc783002d1ba63c186e88d871e0c36147098f2241f2339c7910ce51bde3c887088de71bdc37946e38dee1b8a36cc6f70db11aee37b86ba8e971d343a5473d8e9a1cf2398c74d0e611ca63a687288e2b1d3438a46b98e9a1ae23b0c7770ecd1c4e3bb87128eab1ddc3aa46798f4a19e2399c7a50ec11bd637a87328e3f1bd438f47438e861db2362c7430d891d063b587408d831dac36046778f2619da37dc7930df5199e3d086668f371e7c33347978f2e199a3cac7950ccd1e063ce86668ef71e6c33346198f02186233cc77b0c31005e33c80168cef19dc00b46738ce6005a039c0e100c601ca80bc067202d)) (q (ReplayFast.packedGroup 6 0x53a6e7c289015136666cc859b1b4137162ed859e913b05cc070889c9b67082c12146c7851e1b1a6c9c17703c6080a6c7cdd30796363a44ec1c11139362638190431f5e4124005814e9b0f188430d849a916315442ba489d8072432a436c86d1da6071470e486d839606fc70648258c6619aa3e8c1e7231d1e763ce8d951b0a07046c9479d8f3a36240e28db28f3b072c0df8d86868f005400390f285ab0d1c26d87b5068e131c16a460580da01ac72242d585aa491c30280d301a214c4011816b0032050c03686ab0fa11816267834685ab0d1c26786050f3a16c41a384c7102e204c40e862d086e205c4038821104a19147e6855105aa1a4a3cec347098e1e72050d0f701411e760b5806f00da01ac3ce92451b4d1e76037806d02f2061474f4605868e1814206807100d648ec26384cf07320cdc1a384a100da19743188f751b9e37143ce886d0b2e05e4762486d90da2274458843702963f523cec06d00d636b46ed82d70f39373e038806d00d6373c0bc8eb69e6b045c22f4347868e3cd48bc43479e6a0d1a924c43708b10d1e924860500e201b47608f53081a01c4035881d102e11c41ce83970b6616c42d083371056208441284110aa2203c2ba83470eae47a440952498c0a1034038806d00d6207479a8497102e128c409839d072e16cc1a3882b0822203a923c649247943b618e90ec9e47034c068807100da14c4791852e9eeb034c06886470a613da6038806d00d6375c6d6846d1b9d1816302865f0c0a198c31885a10b6620ac4128f578bb63f2279ac0d301a201c403685310a5e191c791c4470935368e0be8da29c8b1aac722817f1d6305d46c84e4580da1aac03587dd9b4605c46ca46ab830a06040bc8e4482a7093c35581528fa301b40358dad02ea36ea3cec59710d91816791879d01a2034c26385311b8a1f44038923b1d621f743028dd49d630344069853100da01ac7584f238f3a034406984c70a621f44036806b1e4648ec758c86d23ee22c26e2c06f00da01ac6e281791d613c8e069807100de17c46ea8f331e46164c79a4dd59baa3d5c2ca8f589bab165c2cd8f748fbb01c40378f691e9a165c79447d180da01ac1c68ebd02f237523cec0d301a21e743e885b3098e0e3426d85f10fba14c42ed8f6a8fa3136c3eb479d89b612843e8923b0f823fc43ce87aca477192432e47e7a4763f323d7c7e70f5d3f5623b8fd508b149163da88170296201a921c233248344fc165523f900e1ed41728802a47b01bc03682a705c548ee3958744a47310dc91c8fd51f9948e608b9164a1031a24381908106b500460bc8010a46f19d41245235840e48ce1498248a463105c3c9c7930e3548be06585f287bb0f74916c325077542f685e80a8a45713840d55229820a122c0b448f786a601642c547f18f021d842de473b8ec21cea3e4c7c90fe223dc08b8a348fe3044c08d896e8f9324ec4f6811517cd1ebe3d787c902361ef23f3d2290fce045c3f85229822a044c428522780da058c01480d6a44b01bc129802b01ad488e31a8656a44310fc90fc64b0c4d41061cd9041073d48762a98574a437144c90d86130c2216f480c866aa437144c8b1920ea43315dc309845a88ab184c22a8578a42f0c3c04e92158f021c4c1ea52138c961252908c2ad02520b3a907c51309c948362eb85590b79482e1a0834f0069427e00e909ea413015c0585207901220d2902c7530ee5480e2d38826a403023404882330519134e269865ea3ff1c843958476a3fb04548e451fb8c8615647c551dd8c5a477275ac5b30cb938062a8862b1f1537f675a8e01078e37f275ac3c907963ad28fcc51d0a2e22fa8fbc14b1d4a06146d651f5a2ea15028f9d13d239947c626a865ea3df3df433651ed85a2043422e51eb8c3247a63948458a3cf1ca430c51e5874a3dda8f1c5d50cd947863a6878723bf18cc32b51dd854a46628edc093012242ac41451d98c460b2a8ebce670382379a8eac8230b4a209a8e9c8050446208a8e8c5530aed39ae12d8e55812239548e881c1038a39aa8e8ce55011a02446f581bf1c31473e1d285bca39b12c48e5c43908b5472621b84a708b5471e322814b094e045423b8fd508b5436604680290036023c86c81dca38b16b432d51c38f0219fc2fc51c18eea1e028dfc7810eaa15d272ac08d0122023c7048ecf039639528dec7610b7d43d61f690f4a37715648dcc25b236f44342df51b5a09619b28ccc307233146ce0668318a36316a4416480990120b9c40251af8a1e41328d6c45b0e421cd4348c51309cd021601c90390d220212340c68108b546ae046808f03b938460e581bf1c2146a63b387a8a34f031414e5111a2221dea8d2d13d08b1441e31491068997191c265865ea347071471151a1842a094a8cfc057015946762f0874d23371e9c8c3519984b61e5437582f68437086c10e8626a32f1d1c2a0519581e210ca8c9c3f10642166c1b151918b360d828c7c0f70d3546361de84fd0785462e118813105a10a1e0748287015946260f783010365461e31d866ca30b0a148c1c20f04d51e8e3d18784a3030d9c01a517980da45e28bfc5530af145f61e483c71bd945ee33f878ca1d743ac1ad417b9bea05ec6f05065a0ca139a8bcc071092d43c61f390f106c145de02c8142a2eb1d2c3cd51738b9a3ed28b8c0f501ee378a342c6770d09) (q (ReplayFast.packedGroup 6 0xc4494192850616450e17389c89cc3096427f89ed228616944f741cf852e4d8c9ac926f24d609640de8145269e073c730811b061a18b41d0936726ea0c4499b83390f361ca499d845ea66f2db461d82230542433a730c2590742046c186862d24f21e6c89387290c26156422d84a109f235c489d9336839f0e849b6862d07424cf41d0830f165e2c94881833909f213c43b28769165a1c9438a83d3079e07240e78e610a6e117a9a7c25907424dac9b7811b061a18b493583a126ea13e49bb833905ce0c449a78c6ca6ef0b9c1888c3aa6eb2e74667809d0cce1e6c6fb86bb0e2a075c1e884f926e714ec6ad536f82360c3412c936ea6e3088c8d1536f8c5a49e43cd91270e52184c2ac845b095e13e46ac536ba6d64db6599830f26c14dae536830f0c5a4cf693c933ca6d349e427f89eca6cf2e9466c8d7326cb088c7c2c09d1f094d863169360a6c700bc13653619666305c5ed833926bf02749aec79b0e2a0f4a9acd26f26b200cc9adc333064a08e42c55359877a3eac10e820f26af16bc2c35351a6a20b1a9aac5a524454d4e10f858ca6a3185c22e534f8f361ca495940eb81d602aa9a6c5d5269710342d08608a6931ca422f534797ae2f642f087f08adb0ccc2b653459cca39e40e08dfaa687482c2c2534185ce27e299fc3f707794cf660b926918294cee25093398b66198a99bcd59094634a299ad13d08bd4cce4f189e726630ce4924514393c627b419c9142a65f145c8fa532d86560ffc1de532b872a01441ce5329880617ca993c439086e3452992c4a514814c8e319863b1ae14c862528d22a63f07bc0da531d8aa64c6e7d385768fe3154c3f8531988064c5e2d78608a62b0b9c4d7531385ce2ac2988c2e7155d4c3e28e84e49f8715047e18656a61b1474805530b8a2e3452984c6290c56306245ac51711694c1e32384cb1f6a3fdc24a84970892112c1e180d502c14c1639b911a9a8f17846a35303804208fa949c02725254c062248034a5ff117c22c82c308a94bf60ae9020a527034c1e14bc9a5262f2297dc4c525f3191c24a52f785ce318a97ac45d25e71ca43ab52f188063faa968cbe325a22faa970c439095e4b0c9708738a5df169c91152ed8c42186c24a52eb8f1216848ef52e98bb6169c80652e783da04040da4fd98ab23f62972c61708b53f767bb8fdd22c94b8e2d485faa5c31c94160845aa5bf4b6c6aa5113a58610e42579112a5bb1ca422e5115a22a4b0a96dcf8d25854b6639d92c2a5af1d8c96ac7710bf14b4e31d85db0cd54b465f6921b17c94b3e2889238a59b34342ed8d06a56f4adc1ca52cb861a26ea964c5d90bc2358a963c5d90bc23422962c5130a2e337293dc5d924f54b0e21c920e9fb710e490784af1fb6477a960c035056e4afe2258626a57b10e42758fdd08b1450e2a991430ae94aee28e8d20a57303e4171512d8896057c89652b5a56a35a295bc39909b61bf295ac5131aa94ace257845ea16742cc0ce5105860a4412958c2eb1229450e8a185c08b8715642f085c2a55f145c2a052ad841e162a955c7290f1e477a954c5d920194a9e1a892a5846a162a951c4270b5e0d241cc52a18c5218b45f7529f8bb6461a50ac305061a285294ec2e718d14a6e6b4929985ce31b294bc59720154a562508660a5270c141868a1aa52327cc1848bcaa51f1e1c32b528d85ce4a2e1758902a51306641c48194a50f2f9c5f592858c5649e2941c2e714054a061738c4a940f0b9c5034969895225a293fc305061a283a93ec761241949ee2f08c1ca4f3154c8935277978a0c244f65275895e128c5fe4bc997920c244f85273895e12c44a1523181c648c223fc1f508fd1aa60f286a880f7038c03d467b87e619ea6e2c63b1b8942060719080a2a318f48a850f181c643c2877c1eb21dd179e1fa85e683a30c240e8521b8bb2486a915c1e9245546461fa9190a113037c84451c7886e471a83ac0f120e9027e020809e8d9b039436643ef80d20fba922c05d24890e9e1f283a6a1e707c487952718b46459a3bfc0650efd49ae93580ad24df007c136526d8b3648da935c0cb04da00cc1de52698ab2449a933c4110a7d49962518458a4c718bc18287808503088c1404f859f0a0a02930c1172391408626484968f4300bc00e823e80eb01d4001800f21d502ce1a3824a80770b5c0bc80f500761e840a680bd0166093481090388f4300ec3568faf203a1a2412680b50f41497e31282e286bf0c741af50b382ce42cc0cf525d81d602ba92dc40324b3171c2f65237868e48da92bc1f70a5d495602c8144a3470ce48bf4ed9861a0c3c59b4ddb9bb6468c76c4d9d8d5636ac0b88d9c9b231aac0be81831b21494e078854ca4a30c0c1428fbea49f046c8ab524d9a160ce466b524b8a7a106a874c0e721d1491e02680f9031a04fa922c2850b0648ce107823ca01718cc805866aa31f12bc88343a7863e0f1c1d3517986060c628bac21504d943ce20084f50a5d0b864d589bd044626b216dc09300da0b8416d90030c4e0ccc01a50cb8c36188485ed00304a53f5604380f703ce1a627bac4a7095612b467e467b810e01a423481e90cf642da448cf75112e12a44484f75895e12944544ed388660e5a762c59b24653ade06380192179391621c84589c3b45d42a24e13839607fe06e81fe9c1b11443134ddb839606fc7094dd388e6) (ReplayFast.packedGroup 6 0x34042d083d90c112d1e186811b0c5a2e6c3f885e106220b9c5a34b93971a2e4c7ee8b8326f716cc852537597224b0c5cc533d8c5a357c96d8d4aa5d7088c98e4d018c5a1e548f08733095e097c6ac4b9b971a444c5c94b2b81320c3408d81bd0c5a073c1df83c101aa0fdc0198031036a0a5c60a826d0ef63f4c3928303053e0b1c286854d0942116c21c8b9b04462be204cc1cf0742340404c829725d64cf41878b2b04be2cc299ec62d07424cf2975c1cf1a02026414b9375061e3b6459783d92652406a817c4030c1134060e783a101320a5c97585531a020c3c595902f0b792cae18787690e7a140c5954d018c5a1fc4316877b0f124d0428184af1a014de60d0829f06054bae0e78099052e0e849ba830f25d62cba9bac1cf01320a5c31683a10f2a1cd49ba9377982a0f0c98cc3d926314bae60a83c30a060f642018b2b165a182439c84af25d5026617883a107820a5c60a809896572cac9618b2ca6eb3004961850318154dbe36b8282a6d71d943a99166a6d30964881535b885a438a97cc30d02364d6c97c5349a6921d5a13ec3390eca1da43a98715234609f41e953678a2e19aa321c2a10c8619e29b2c63517694d8e2578c0ca22f16342c38351222d4d8628b904ea6bb188c7df51c58c8e47129a9c617066e4d4c163535984be27ba8d2c62d23494d36316934d0f354d562a985a10aee295c3a7873304bd4b9697282c6a69b1ca49304feb9fd64d3a0e7c4fd039d4cf699e87f0a6834d5454b533d8baa3fac93cc5e1183d3fae2138fea9a03178460647138aa61d543898761243a0f3c9a685bc8af310342ea8608839f13fc0e789b5039e0a5c2bc8beb1a0230541de83f70806406c93c8d0e9a030a5c0e7857916f632ac04e8beb1a02088c317830b2507199c36c8282a4f30c449404579839e0a5c1d08579182a0ef41fb8403203649e4317830d0f021d8412f831118920b9c6855279964e2fa4950830f250915e60e782970af1281e02a80b08af30e842bc862f061a199c3c086d90ec2097c5bc8cff04460a0c04e8ca88af32c9c5f3830f0c5615e234ec2e7188d15e63f885e117d1073e27f8297039e26b434e8a2913b215e452f8c15077a0fdc201901b14d20c4450345798616088c19c862d0ef61d4c2bc855114c51a7614b84ff039e26b431683a10d3a30541de83f70806406c93c89dd14ce0c2c942527988060fdc31683110c1213e42d09143061647848ce84af14ad333612f8a268d3b0a5c27f81cf135a0e8494189ad0c5a0e8493c830b0f021d84188869d04f2097c52e469d8c5a0c2c3bd8753144a33344fc855304461154150869ca4f327344ea831124f227243d3863f0cda17844eb528389fe4cf41858311268209e4941533d89fe0c448a152798ea24cf2935c61f0cb909e619c862d0f361dec93c87150ea60f4c13c91a2839f0a5c93581cea66f0b9c5a441cf852e073c9ac932d07424cdc667c11b061a18b499683a125f2333c04e935d1ae61e6c38a872907a60f4419b840d0b6642941ca8d2b094210dc22d535d8c5a0ce49ae52f98c5a2db45ce8ba506721e6c394845f08ba128421a843725f22e1299bc11b061a18b49ad8c73999e02743cd871505ce0f4c19c831118e5333e6678311266d4d6e08d830d0c5a2db45ce83390f360b9c3948b4908be117425084a5086a484c5c2535987422ccc187926b26c1073e14b926b039d4d3e12f8ba2a697335c942c7810ec2097a80dc5ad0c11089e1738b3a839f089c0e7829702360c3431683a10cce1e6c3a686bb0e2a1e9c942934b09f213c46668303013a406c30f82af07a2075c75a8c751abe14ec7f84ccd8c5a1e043b0879b0e52199c37183a104be3334111931d058e168430b845b0942198c66b534b861a2e6e31687810ec20e849a5901b04be2e6a80dc62d20354d2e3c087610742097c5b552858c5a0c343cd87290e2a199c37186bb02360e8417384f909e20c0c1579285262e30dc634904d013a0f4429d81d6a50b18b49425347894a12bc68f53178c5a088c98e82c70c2e4a1e32a845aa50b2d1459d901b8672406a113c297044e49ae60a83bd08060fdc98b4c15806600849ad425f8ab217842de4227839e0a5c1d084f106060abc3168c150aa6089c19c901b061e2c8431f902f04bd406e2a9879b0ef61fc438a87530baa0f3c9a585748133406c1138a35013149a62d091e30c110266316809924f1406e3168c15965e0c3c8ce8c149cc310b43044a35861e29b212fd01b0cd9089e3168b25061e4d1a04cc3390c5a1e6c3bd87f10e2a1d4c14883d32346027404c8209044e097a0e7c29726c64d640e78e6124d228d427f8a38946b09641d084ff139e28d41859284a4d313fc4f24e61839e0a5c9b1935904b23984317830d24d618bc12c83a124d139861d0829704b24d8c9ac81cf1cc149ae5bd8cab26ca3402934c30d250a49a467f4e61964e0c3c94341cf852e4d8c9ac8259074218b40e784ff1cc249ac53489f113b228a452f830b04460ce43cd87811f521ca43aa85a125fe4cee2508662a4d713fc935862d2676440c942876506161d4c4e6933d85c2468a99dc9d5061649a452e526f8ea6468a935c62d13c6271c4f6833922061d943b487530e2a468c1e9827d26d1398627f81cf0c5a0a5c9b1935904b239844f889d914be0c2c1118f869cc309641d08e6109fe)))) (q (q (ReplayFast.packedGroup 6 0xc3418589d89f8b144c9854a558132295478cc4cf26712cae1118a7a94ab02642808b9316560e8452a8c091e2f304c28989f1183d3c4e39e87ad1fe1295614b8a5494b33f4c30a82c694ab02642848b931c522cac78b83c1182a0e8452a8a591e253c5e1868b338616277252cc62f0e9a1e049a58a590f4e1d849a78b3314ce3c562898a4a9e27298c6a84a559a96357c52a8d709e1714742898d2696572e4c59580990a02142414b83a114c62cc44f78c0d18060c3c289904c9c53141c04c4ccf84da0c0a595cb930132141c5cd831116552756186830b13a92cae1d08ccf1656356e1738aac999f0b9c5554ccd844629e2663c51d1a3d2e4e27d8098965718a42f08b2b057e1fc2599c30d0f020274111936e965716949b5825e94b34a146b2466984be35920e7c7a91ff9026604c8ae5039e296414b8b33052e19a404c8b9307b20e8499486090b422caa5c9cb930cd329640e78668965718bc595825f0ec21e041858a74965718bc67f8d0116f1298e2f0825f2032461a52cc099039e0e845318b9b0a062cac1888a5919e633f4621ca551a15288e511826c96572cac5f14b9b87820a5c60a4a5985ce29625c9c099039e0e845f1850316572f9428989f117d1298e04c83a1151a298c682829716fa0c2c31787f10bc2342a531c29706222a34173862f188e2cf462485a51a0129761e68e2894b331246218c4514ab144c4f84a519f8a477a4f8c25f2032292a3a1d1e90ead179e28281b50605170e21c8571886e3472215c30b04463c6478a8f171e263ea4148916d0bce1d0c382441f8b664ada04cc1cf083e15c40e7842b0b8602647da82970a060c4428283bf078227c44ec8a5f1452100c0198021064a088c19c825504823c5478c8f0b0b36298a2b8c297166510ae0e785c3083e02641d08297085618b452c8a5113e2333c4ec442b8a1619a220fc1cf083e2cac04c85c3083e073c14b842b0ae2140c28283bf13b2297c51484030616088c19c86090b423ea22b8c50513e1107e2e18099039e0e8414b8571182a0f0c1e0841f0806142c3048a5914a229a42d08fda9447159c9564571874229542b88a9914ba288c6b44a5d949a142c52c4a4d8c664b0c28984af1fb61cf439b85a10f5a1d1c2bcc66b0af214fa2b8c62d171e30146a48d551a820c2c1118633095e2e4c3cd8781149a1ca43aa82bb25fe11542b88f8a94ab0e841df83f7080618242d08a4d14aa288c6ad8b97198e0c2c11183391f5129566118fdb181d29365c78c051aaa35041858633231d288e3168c73174a0c2c96f4713867246922e1c5c30132073c7da83a1052e2ccc52a842b0a0614141df83c101aa100c01980310662182413681b525f6168417083030c3e197c2508a4d0aa615dc3a787570e661ca466693330e2610e45114a4d949a13ac52e4b33982a0f0c1e0841f0806406a52ac6690a160f641d08a5522862ccc99486089667154c31685a105c24d542bb874f17362cca8a1c9eb13d24b649ac4a558c5a27b452a8a4d199e2752275c5e10c7613ac5a3c7a70cd919a61df83f725e1170e0e785c30cd22cae14b8c150a060f02334c1cf0b8610ac04c8297165619a2215c3f708552cae2818b2a966727446808a4c96570e841df84030c122cac2828a2d13ba2d1c5304b2b8b4218b428283112286153418584a123c1288e51189d1168e2932334c5c3013214144d645c3839e19a414b8b3289d7156421c862d0e6e1d8c3be84eb1656170a7eec259060532ee2d783949497178431d866a93a710e48d24669813218b40e783a1052e3f744e98a4b0aa632ec21c9287258613949ba830b06221fc43ca8c6f0cd20a8433c52878aa61cf43cd830b06222d34150863f0c3132ee5c88a53061609e42858cc294972e7c185933c93a718b41d08633250e154c52584391f1a32ec4e9830b1f160a841888aa893a7142c4e952e185ce2d0a65dc3bf07ee100c30485a11a0229ea525c3a125c22e2c525830b04f2142c65d52e18c5a4b849758d010b4a2bea975c50b13a14b86257862d077e0fdc20186090b42477c680878716ca4b6e19c9132a50f2be46398feb86224a727eec3a11fba302460992c30a261cf418887ad1fe22eea7eec3a115222a4c7c6d2c30a2634ae39e87ad1ff9340618592ea8e270ce4389872708b1333e18592da98e718b496192e11f19318e22a8f8a968f0c2c13c4099839e0a5c04c8b33982a0f0c98c83c081330a5c04c81cf0c5a0e84599811b061a2d1c3278311199e140c6808c7304461dec3ca8fd30e6a0b1c1508c6d2586318a639c3a1171e2e5c7ee8c73170934066ad8d4907423f746958c73898e4c1a5a3cb33061a046c3168fb507422d1c28192f918e6333a5a3c62d168e2e4c96f8d68972718b45c982230ef63f4c3a98725058e185430b92870aed2d1e5a38d72966718b41d08c0516664db418785030f2a303c5cdc735258510ae21583be97272e3c8898b96968f35248898d5a965709649bc40998132073c59582970a062d1c9bb830d0c5a4a4c04983a117262e6c3f882230baa4c742d0860907ee0c4c7e84b9b874218b418687950e66097c5864b93861a046c31683a117261fc42ea83a1061a18b43ca87331fd52e4e5c9933c968f140c9bb830d023618b41d08b470ef61e547e987250e660b9c98b8b9b0baa16f4309831108b612bc6344b9b8742) (ReplayFast.packedGroup 6 0x3c5c691825f1302142c91d862f0f2a1d343bd872b0e8e1c945b28cc516d625946774b6b96ca3314317877b0e4a1d343a387950e564294285923b16d625964b2866296cb18bc3ca8735214a06845b28cef20d633925b2c1a10c5e1e5439a86910c5e1d343a387951efa42945b28b6b9aa634642088e2896c31ce43928e4493031be428482b91e2e348c12f862f0f2a1d347be87350e661d1c8528b6b198a2d8456e8f1d13012d8699b8b6096d742940d08b6b16da0e942744b6d99ba145c5258cec96d742940d0938116ca2d865b0863d0a2e19ac52585d91a9d2d968528aeb094615e631e85170af12d8695b8d168df3142415c8f171a46097c285923b0df230ec65f8b6d0c7e0c2c28989738c5e413a37cc50b2476429437c830b16c22cec5b28b630a2648e464a891e8df342942858b6b247618bc3ca8f7d0df225cc0d08b9518624b146954b958c5e1e547be89730bb22e546578cbd1947145c9694b958c5e1e547be8513172a18c43354b6b8a1633140d086f9a47618bc37c830b16c22cec5b28691087218fc1508fd916d51be631786f90c5e1e6c39e874d0f4e32923bcc74b0ef126069858cf092e7330478a8cd492bf328c6188ca912bd259625090a509b625944b9843908b6045c4c089a50a22499a4b9cc4b19ca25cc654c43d0a223f324b2ccab187632dc9678964994b09042898691074a292c6544b95a2a64a6245ac8b505a9097e78b8ca5198a142c2848cc904be0c2c5b38b75172a13fc5c5425f9e2e32946628cc9062218bc3a687950f4e1ccc12f85d91a823c7427f862f0e9a1e9c9ba8c5c9a833c5c652850b198a332412f85d90c5e1d343d3831126ea30d212fc62f1e2e142c3ca8733194a331412f8cc98c5e2e5c6b3830b0e9a1e9c94f8d6084bf13fc6a18cc91ac60e9412f4d238b623c5a662c5ad24d64df2652cf170a1206840d783110a16348c6528cc506162d9c5c58b95874a13ac5ca4cc5834218bc3a687a7198a317431f866d0bc234fa662c62f0f361cf421c8f8325ee0a848fd8cc4994b18bc5ba830b0e9a1e6c3ca87a70e7a1ccc6524d238c5e33e46a08b9708720c2c3cd873d09ce147469184cb22d932966758ca51f063c7421e8cfb19be4a062d690a4a2a70cdc94a89d29f1b1dbc7be86709e2f13fc1134d2b8bb218fc3354c9b8e9a1e9c3354c1b8e9a2f763d3867090c310041de4227844e21845484a4da3d245ec9774861844e2184611850b17be0e9478b48618a16089c2848a9310c2306c5268bdd074a3e325eec4af17ba144c98385a717b1293654583a51499306e2848853179e21441d2851325a219a40d08d2b09d121865f5886310c22f6c96c8c9b184210449568c1a993712bc3348a4d03421a4439c87370e4a1d1c8a98e448cd316bc9be9299056a0adc90544e388461822113c50b044e2c04271830b17322dbc5d283a50a2627c45d144e3a502138c64d862f0cd21e6c39e9337233a335a334c7950e6619a264dc62f0f2a3df43cd873d1ad212c425189a71a721a4428981a1193645d67f88c7c99370abc325830322ea3ffa271d2810c5e1e6c4e983370f2a1ccc7be873d25be19a434881a119360abc2719337874a4b0a334cccb074a19a296fc9d30f361d2c6b48cd925be144c8a952818a1218bc9b58cfc844f089c1888b7985ce2a9a37cd19d1979089e2858b792502089c9c446738ce61be419d42278622089c99b83a518e54cde1859336a7134a043179388a7171cdc3485385866e326c0d08690a5030c449b64b79a7164e14284831125020e943178513048227c41858b78a7174e14284862f16c20c2c9c4c633270f144c82753858a122b7a113c30b044d138e3178cd9187e090431f85130542138c2dc866aa6d7343c9858cac99374dac64d53838872139a9c0c4391f054dfe30891a4a6fb4dac7df85868d2310e434852ff8ace159497f53798686162a9bbc6390c6a31229bac63f0cd94dbe1738aa2a6db0b9c554536b8c46159c667535d9a8a10e467e4d919b2236729acc43723493c167b38f050a763dba9aac2e70f814d3e28b9238a69701b4035819aa653023c0158ccea5b3144c6024bb78a224b6429f83a50e921cbc5db5305a0d614449824bb797f224fc5db9329267b10f47e653338ab2175c2df5329980a14445fc531982720b32987c5170a262fc2425c2e91095301e5fd8bdd180e47946104c1197fe2fcc5ea8c0f1822458e1d29162a6170e9412053078bb2402a97fd2fb006a06b466752fb856a0adc01a52f9874a3aea97bcc5d186a1e5439a8f82a5e30b943ef52eb874a486a96cc511260a3dda95bc5e1230d4ab631985db0b4e3f2278ec3a51e394a662c2935d0b194a1e28e8824a3d3176c2d385f8a3c3145c254900aa2c710f428e916309c9450e7d182389f6b10f49874f1d8bb216f4307866c9c53128c28b853e87a3104404e83d099373efc2c54c1584463ea25c9c5172001297639c872f1f99295619283c088571e5420fc63b0bb6145c64d431b8a264b4a120c7950e6a144c9078611209d026604c85010482295454c4241852e2e4c71483c1064a0c6c0108033077e100c1fb80cb1f6a295460a80ad048209b48a18a5d083e10aa52ec41f1ad110ae6aa8ba51ae63364111842b0a26297478e514394aa2e4c04c8311253214248a1862f0c66413c28992f6a2db31b41728992a287)) (q (ReplayFast.packedGroup 6 0x1996315904e81333f84188809f01320af44af84ff1f8a199433787a70e6e247c1858b9d17063ddc1d2850b16d1247e5fa8c171eee0e942858bd68ccb30041858b8c857b0c4404f82a91fde25945e882cb059a06840d781390a523ee415e8fc512be19bc3d38737270641ac67042bd98be262468a8fc523ed02663328311013e13fc294893f16da142c289809917ba1e9c39182bd06162e145a4863d087a0a843be855117410af65fc8bdb0a122fac25183391c89026615e891f057e247c1858513170e026411d8f1b16530e94539491f8a260c4449c866f0f4e1cdc3b1891f16762ca48f28b24967709dc54583a52205247e2898b87013208ec78d83a515150af62a9831117a22fc41858c050132247c15e8a770a26199431e843d0efa23fc537872d1f99247e289891f16c60e9411d8f1a923f144c11d8ead1e360e9459d814b123d30161888bd118212fc61888bd10a26301460d809915162fc497c4c0586222f446024bd3a2ba19ba5e8d16b02ca00bc15b8cce970f144c2a98665062230841858bd1170e2d2c5e9863d087a0a848d44bd18bb22f443384c218a260c4449c866f17a31e9c3a88bd123a130461888c11057e306e93d89390a2619ac3d387a90ec61cbc496827716522c8499e891a9823144c1888c05061608ec7568a7711fe052c5374c058a260c4411d8ead17e32404543814b151d2f7682f8ff118ad2f4e82f8ff118b124fe27f831116da142c284893f180a1e9c3918bdd17e22f8c5e98c0789464cc2602d05f1fe231425eec30b14f12f462d08c94927f24fc185930e96db0aa45b68964979f24b480c8670976f1d343d3905e975b144c18181a1209e18442734b9b8c5a29725b5c21f059529762898c1a934b144c28b8d1a92bf18f431f8c52927f144c85149398c7a18fc5d749318a26145c4bc492d8aa616fa472c7810aa646f2468c1af125923361b2833488531074214473b8e7616f245ec071206122d622e92f3243922a6937877a912f087c7d6488d874a0ce472292bd0e4e06843b093690605220e7dc8398908b0cb41b647e78c564c723afd2f30af51be624c849b080a14ba351c58500ba08e2334c43723fd13ae0658530813f13fc04f427b835e2592113c4491f2503d63f3853e813f142c07a809f0c9e089c284827b0b5e30ec44b8883117a23441d284eb119909ee07a8af701ea2c1c07a850915be027c07a864f044e0aa421c914f161209ec5b285ab8966243a13dc7650f523c7456740f58a1603d212fc44906ce0cd207ac09f0c9e089c28480f515fa073c57240f5813e193c11382a901ea16bc5b6937c81eb142404f80f515fe2b7412f84111599097e2578a4d15f505b60b6854081eb142404f864f044e073c654409f813e2c1c285809f01ea089c472827b013e03d411382a91aaa144c2848d0f19b235ec208914f134e12c45b5911a81eb142412f85b101ea301467782a9214a0b3468c8579821a455a07ac5b10a12097c07a90a5116a30ec5f5886317f219a425181a12716076a07ac5b10a12097c07a8bdb17d630842088311192a429449f8bf909622eda07ac2a90b62142407a85791956104485282cb0cc633947df84a103424c122bcc2a90b6210e416582cd0cc63efc08684a1034246b207ac5131fde0aa42d88d0d134a10e42588b6b06221cb48528c7b1f9a34da04fc09f15ee027c580825f01ea2a420edc7470f4e15e207ac50915ba0aa42d890a5059a04348ab8aea813f142c04f8b0b04be16c40ed8bd5074a0c4464a90a5176224e45f98c110a5214740a58b9b01ea33120edc50915be16c40ed8c3b214a0b5428e88a883b710e415485b10cba0b343318631021a1284964845b23de1c8204fc50b0a12027c0ed8cad074a310a13dc5af1875076e21c862d013e089c28985ab03b616bc61d802501a2034c446884525263adc136852f074a3e4471c827b1e7116ae28982a9229e486c2ec83a512ce12c45b58bdc83b70aa48a78cdb13520e9496187390e4a047e37c91cc813f097c28485b1192a4294294895f261e027c294831113022f3c5f08bad12662e6c66283a5029603d68b58eba813f4c3c1888439180e29745cd8cc503b606840ec916b0d221ce439e872f0f5a292c04f8bab12623f345e8409f8ade06f41d2809f1ec238e477e8e8d1d7616ac04d816d01ea1d7c351811e980f486c1d28bab12622f4469590631f9929764a08bfb17722974603495f86220aa432e82cb0cc618c47df84a10342144c33787a70f521cdc5b5872f09d20e944af4ca995924bac5734c3b85524ca449292ff0cd244c461d8586994b10041df4c3b835a41ba5cad17b23bd2e3e224862696e70fdc1df4b6d83b20b320e7c51308720aa425781cf16cb1c945b24b6b88721c8c39b938508b12d9637c845a93032f3c5f18beb074a4b424b2c2a9125b3efc7d6492b8e6a139a492c137046e0b3a37cc10d0599097e27f850905723c5c691923b04be259418586f9171e2dec5a48513214a32545c2923912551be64b2830b0df2142415c8f171a4648ec12f90a50a5232544928921167a2dcc5b88513074a10f452e8f76924b48ec15c8925074a027e21c923b0a26486c96189f10e721cbc04f8b4b125a3f345c3409f8a16193c2b78b9b198a3d840ed81d90b5638e47468efd0ebe0374347809e924b2d045bf934f1249259637c85090572) (q (ReplayFast.packedGroup 6 0xac46544485890a11f43134cab82aa065a654c2b3006931e628b8d1c92f74b144bd4c75a4220b3c155803498e704840ee4c678c96112c159862698c72a9c2898aa88ce319c48c38d510a263592613c4af184d317e31d8c7892f7337c28e8cea926324c44c3851d12f5315e28b851315d501d6034807498a72a342528a8e98a303f407f862691a318cc4684c438a1613fc1dd4c3b89fe142c13385630ba21734201829501260eec01390c0984301540564c1b8616305260bc4ad12e92dc65b884a50966248a5b8cb71095a2482608c4391255303e5be8b89094e24ba605c2e51231301628280989803126c864849497f318ec69a4bf184462a125f5c61f0cbd2f9619a92fa97bb154c2de491f8806247a5edcaaf05d224525b4c51d16d12f5621c84371a352f4655182e715192eb621b8aea974318cc3c387a724d2195a5b4c43d1f952d163a892d4925724ac3ca498f8c7a2e7433548d18c7a18fc62d488d8c7a147421e90650cd51a7606585328b73136432f411f887210f4674409f931e12b468f40998b72027c08f80991abe1a7415482af253a302a34ec5b9023e027c04c8d5f0d3a16e408f809f0132357c188914f18d20ba44c7469d9fd6302a08fc09f0b722c3c284809f111a0abc154829f023e16e427f86330c52234434e843912de2ecc5a28b6918e52236284888c968b2d141858bb2970b12a45c2488d8622047c2dc809f111a2e36555896f85ce2a5234ec69d17cd234662f82e71801223627f809f0b72047c8a788d1111a0ba40e7896e970b12d44be498989523382468cc47039e317a446cc5f05d2262208fc5b90132027c5cf888d18320c2c317811f09fe352c985850719a122361548b8c8b7302642dc82a9055e2234468929b181d23462848ba111a2047c5c285b91742047c44682af25c12e8644685b905522a4a468c11f111a16e4157829f17424b842a9862b04460c2c1738d010f361e043ca877b188a194439487550cf23f4c22a9316911b14242dc888d023e2344157931091a316e41548a99111b223428488d10b720aa45c18ba189fe23442dc82a9053e154c315863315222a3421c877d0f0e4d025c1c4af151922362dc84ff11a20abc5c1888d16f116e6284811f0b720c449b68ba10b722a4a5d0cba10b720c448a78ba5921e0ba45544ba18b7202645c68c12973b418c23b4b8da632047a5c3c61709cd2e163158b8c8b7316e45c388d1170a2236289830b209916e646885b9111a12bc2848a8c911b16e454c8509170e16e4546888d0a162a2a5cdc0e521092e461748900971b19546804b87862223442dc8b8709fe2de25c3c4ff15212e161888b8385ce29ba5bfc4a9095e2dc2468c509023d16e698c811f11a216e25b6c4a9096a25e2468c8d1039e0c448a78aa705d224322dcc11f0622453c120caa305d2242208fc099013e047c6af8b9f1a0a35cc31685b9053e0aa41578c1918ea0c2c31f84ff1a9610e41208b69a1162e6a2dcc09f0132047c682862d1ae62e7c6af84ff1a9610e45b48c1906161dec1208b9b0b722e1c1888c7496d3453c188899d18ea2dfc39091cd021a0b3c5b68fbe823f02645b48b99023e304c1858d690aa618ac27f935d0ef62e1c1888c6e96d3047c04c8b690c562e0c59b8ba50aa6026427f8b910872144c5c24b87854218fc3b34b8586222d34150863f23523fc25c1cb69023e2e0c157829f013218ac5c3830b0e9a1e9c27f8b851aaa31f45c5c5131fe12e16111862b06161e043aa86670dc60b1c22a85531f1618fc6338b85048216ec5cd4b87813218ac6118bbb0aa618fc27f8c090872144c3b3873909ca0e942858bde97072da408f80990c5613fc5c18c231aaa0c2c289874d0f4e0c448ba4b838622154c04c862b17060c2c11186670f2a1e0437187350eaa2e1412c8bad18ce0a8431f8c63058d2e16111862b06163e1a5c1c099177630245c18b6d83422db25c1c5130606096493c8bce84f7192c7ff411f823e0264585411f86222da413d82a9229e026408f8d5518fa269c28984b116fe1c843a291cd02fe15025bfc5131efa3fc208fc09916d20aa48a78b7f1f5a087c7df81a10d221ce43a987252346047c285896696ff026413d8b0096db144c789869096d302645744b6788722d925b1c7710bf52d262d28b04915318ac4544b438cae3e248e84b3b896612944bd4a4b8e561e1213bc72f08ed026613b8099013e2c0a4b2d1ef0edd09de13b8099160d257e8f3845c84fb030c3a0851e84ef3f8413b42798b42429213bc4ff01320c442858b6d12be09dc13e8b8119620e9413c850919bd09f62a9862b0c7a10f428e8f9117aa30d41508f8a84ef09dc5c0830b17e509de18885530c5610f428e827d0a1209da13ec43d06162d9c5a183a51272435213bcb2d17aa2f941d2833909ca09f439c91030ea609dc8bf495f8aa618ac5ff8d1318ba257c31e82a10a123e2c21b8cea92bf2ffc1858b8a927f168499d491f8126420a15ec75324e102667f0809f0622026448f82bd09fe24fc4af8fc512e524fe4af8fc50a122f9c316904e923f026448f84ff0a1224fc31583110e9a1e9c4b2851317b9259682f8d18927f18ac3a687a70a1624fc289930b14962edc65a493f8c561e043aa893f16fe33749b88cae927f2b3456e833909464d6249cc2a10c8a1d9a48fc09916da13fc98783111272) (ReplayFast.packedGroup 6 0x386e2cb85951e95382e70581c5037e386a705ce0b03963b4272cce591bdd394e7298de89cbf37d472f81c11ce9395e72b81c11cd9396673781c11cb1394e72981c11cd14a866f68de91bde0fd4103831d0f2d4a7694c8b13163e168c58c529b96262fc454e5299a5322c442d38b0ca53316942d48b16a287013c8a14dab82ea06140c48daaa52f00bc09e5295843609aa949c401245901ce0f1817300e549e626f81b49d6305fc3558eb09d6f078c0ba909102991a560278585047d12ee29e8eb709761bd434a4f9783ea3e5a937c3ff06560db2934c23b213648f61538059059948e687f835d243f003c00a824290c3432c808858a8bbb0c9443045198bba1464335521b81f205928fbc1f302cd47be0ae819c88330f9420c51e7996200d409182cca39b10dc25292ab08b546ee1538f159e2a34528d6c62b220e183c98d51a9826a1344232517582723e92882d1a90cdd4356312861f0931303e6078927095e2482497cb7d173212c44974c0f896a12cc5ba4b7196e2303a5a2c5d9168a4742854c61f059542561e385f8a0f3176c938920525c541a6225849a9ed34a7c81f92709ea70c243a64e4d9ab62a5a6cec5d90c662396807914891734b5c2de46f18e8e1e9c29f85f70cd5139e37884e6914f18ac472489183f60c2470e486f8ea21c8c3a6857b058a1172433c06320f121561f3846d216d1f7e077806b03ee4252137c3ed06420d6a10ec26f04d608742e547cd83ce053a3e0c5630b9911c6344903880771f0401d880305d6479c3da403b902e1f0401d8803103a0bac0869157102613443da42d5a2ea207201dc0d301a214c4013881d00da01ac238819b00761f3442a87df10ce0b5242ac4ab1b391f3632f88b8807701b4035819b00761f3425a8d9c807701b4035819b00e201bc2548d9d10ce3da47a98f2f1d8239348dd803a88e3008c00c847122fe050a238c4fb10de0b542388855117201b403582eb033a1f32238c4fb10de0b5406980d10a6220c47b4863d103a0344038806f00da008c00c84a91ea63cbc76091bb08e246b444881bd027a06d40b58ee120521ab480e90a9049602d400386c2912318f440e84a900de3cbc0368ec100e23d4c23891ad1ed222440b981e320d200140394891903a12a478148518b9a096488247bd87ea081c3cb4027804e200c42887af85d61ed2030c3a10b95009e44887af0f7a47344288027103a32bc2d0881321aa018421c88a680c310dc86a402782d6034c0688531018e01c4037806d00d601840138023003213442838f2f1d82375c7a98509077602ac0da8f5d1c763b84045832107da00e406d81e720721a0c36586a50e120d7412290289123207442887bd0952205a3d7c7bd10a2193c8e680d301a214c427d84ff11221ebc0118019028a479e036806b03291ebe0118019028a1ebc26e8e92a3cb069c83551d989a2065a8e6c7bd102e145c40e51bda2ca04340ca51bb8b364a5a8d6cffd05ae2e728bac51705a94356038806b22ea1e9c3d687230e96116486a853ea2eb18c4337486f903a145c28988a690cf145c3e648518f7a1f0640e87c105aa20c2424c34b22611f0628b88168f7b01b403586470c961ef43e0886710de0b9442487de8f831ef4325880300da01ac17382eb0f822126260819c8f7b191c40e806d00d6008c00c884922ea219c42884af22fe1ef40a18d9ca2ff01b4035819ca2eb21248ba917f0c9601b4035819d26a945fe17591759092192c323886f22ea4d2c978517580da01ac0118019033a050a424c64b0c8e2124433886f05ca13243ef48498c9645d48bf88488f47144c3d1517f85d213243de51758c960b9c17584c90f8145b6325923ca2bb143c65751538c46186c171511b854619e2342c68500ed440e3408656a1f71c8c92450eb89b63fda86ac337081a0e62864cfa5047d131632384c4a14718bc98450818c9216e2819c065206536260328d888f2f166c3cb8ec48edb05cc8408faf0eda004c00290ea8fa3021c3e85099809e3fd2845c53f22b619ba844c62b0e99421614a80d6898b131432d5083855a0b32837c5f30c114196139828ca0c724241758a8ca063057c1714cc99952332280cc15505c53ffe30e861f0215039e07380ac9fd715941a2858497f318cc5fc4fd9887211727e6c15b03393f2e2b3822d0b0d3e0e02d814298f33c2c63c8d449eff159c9ab4f3988920cd278ec15702152e3e3258b8e9e37466469c4cdd846e33725b0cb6125853c5e11c8f15841a09ea13fc25b04fd3c4e02c82389dfb0e945314ebf811e02441814ebb9952111c90f4cb78ac6161c65b805d0b093ade022908884e3083c13846a38c4608443514ead83de401a746c02f21f538e61e08565064a162a5aac30b060a2d52714cebf0a763aa26b3c4af12a9355618290989847308c59b4d518c66441a6a0c5bb04c134de1718d2383e6058a113cd0d1992089a5f2c6250c462f9262fc66f1fe2317a34ec0c90d39347631792a097f318f45fc4d1584a609ea689c4730fa13436153921e99e70c1c82d4571823e15c46794cdd9f2632c466e4d018bc246ea191c323196133be1718ceb820a189a611cbcd04b6308a66ec1270599332632592be998b47642c34cc184d6174265fc5870c4615942b382cf197b049c01a4cb78ac61744838858699630aac1568034995f18cc7bf91de9953))))) (q (q (q (ReplayFast.packedGroup 6 0x200473588ce81370bc4041800126ba168404d88650352331204dc09b05e2020c9ae86990052006c2d085a7027204fc0a192010a0a06a42c6889f10824b7c19b830713a506a60419201043e3e1a09cc85f02721f8a04dc10d01061a643148029003606f418481a7027a04fc3cd86b903aa141c04d809d1021026e9008800810746c4000c699011a023c00081dd26aa020c04d88c5262223042d288c281371a64000808d082a141404188cb226a023c0ee8139021a18a404d9311240221e445087db10860c1c8f9409b813606a420a4083882a020c04d81a984ea1eea04dc2971001020e000808d082a142c282808f03ba04e489a9355021a1a64041887310ea21dc04d88708107000404684150a164804282808f03ba04e49aa810d0d32020c41e8a73107e20ec04dc3a52225020e000808d082a142c282808f03ba04e49aa810d0d3218a4183881b01061f1c43e91f31109020e12d8307011a023c34c8629012602441d28e311dba026c0d4910d012602441d28ef1011a38c406e80830b82153c2b0855f26ae3ee46e480630d09105686c8001a6ba1a6400093550f9e1fa472a8297106e1efc426825b10c64c4420a47cf80024d543e2cfa51cb11eee00d802b1cb21ec611e90d2800300048ea451584b6449a20ac85d0b4a217a000c00126ba00a400d93110a2a04f420a45158a2a4c4400086990c5244d490087b10f761fb43f787fb0fca096c1d283070a021fdc3ca91270e6a184c90747bba26a024c04787c514e6210c3dd8839074a069c76a81fb0a0220fa3e2d135012602343e787d3013a1f543e28879074a387c0fd850110ed1f56046808f034e096c70187db03f6140446547d390e2096c44447cfa26a024404787cb10e21f1c0d38ecf03f6140444247cb81260234048808f013a38c470483a5034e21e23d8d135011a02443e787f5110220f404e933b1c3207ec28088be8a2b4c44000935d0052006c09f8415226a480428a87f5107a4cec72a4515a6ba000400d8029027e105489a8093012214543d887ed0fde1fec3f283a504b63a0c0bf8ef08a2b44d4046808f1caa383c3ea85151142222443c8843022a02740d38de28a2b44d499b8b28882b21643f4884f10c60e94707400180024da206fc4272681000634c8093011a109c1f08507069200049b886990b4a1f62000c093011a109c1f085030a0e0d2400d8029027e0f142fa86990c9e023c20a87cf0fea22fc44a88c103f604544698e0f0b4a39cc6f2836f0712137406f886d1b2a119c00090f4882b024c04683e10692006c0148507027e16843048337226a140c1e285f50d32193c04787f311a63954707836f09ba21b423383ed064209bc37f90430e161c6c1d48ddb0a2a1f4c44c8415022a4e2228ac6990c520234041808f0e9a274c3a387cb10e6226c80081fb1122069c12e85a50a2a41147014ddba26a0c3c184935910711fce2ea86990fee1fcc72287211efa496a469cddb1cbd233e41493111045232e34c88d32622232c2d288ce8fab1a643e787c7074a1f6c98887d49c1f024c046808f1ce2396c76a81cb1c1d1f663ec84b3113d1f563ea85a50fb14e26046808f1ce639740e08df29cb7024c046808f1ce2396a9c2c30b0fc94df632a8698a6e31f54259889a8f7f1efc34c536b852e3afc04c862326394d769ae869890970c1418588388f87006c015823e8f7f0c4442587bf05ce1f0a425c2eb10954da634c880526bb0bac3dc51d5a3aa1a627c3d3110d3218a4414880d1002096c1838f86a6b30a5c90091b1904646c434c535589f600a400d84ff027d1cee1d2873b09c94d06049808d06920f8299ecf530f4d1fc631587f0a3af17c42e7466189b6192433046998d3220d2728d1d71ca13b2e70a8ecb038a399a935c8b30a2e233a34cc0cd0b4248ec048808f24d645e20d2c1a3034a1a6299dc87504b6231299bc25b10ea0e944384dd18b2e374270bc1c51c2d4ca611c86230b0d396689a91b290db21b472c48df9bce15cc6f648dd89f214c2443c8df119e237446192eb110d4c7604980910ba108060e08200a08b01a406f9044a26b02440479134a633111c27b49398c5e10f41d289390eca16f298bc12502ae13040cd53118122024c85552a586a64a92985c26726130a34983c0e9015509a67d68fed00b209a2982d1a12196173297fc30f0e99487619c921ca5f314ec0f28202a5ef265c20889669f133e2493852f183020b0c480528d92024a3448c509386d2126a595cb2b1605407e80f857480f3424c03c40a181be09bc1e480a0a5c315448df4cf799ee12d44b852df895e12cc4c852d9947a045c4fa4995895e12cc4ca52d79d7e46ca96acb4916050bee151825b05f54b4631f8309236942568a4903f23a109a61338269047913ce2eb909524190cc619884f307854b3e6288034a59313ec4c3427f860e09fa899d133251d4b1613183028163014c05852bf85560b2a664ccc900694af60f381e103d23a92955c43f24db192c0ae849aa4b7144c4124fc78c6e14447e34b9d8c7a2e743374fd7886e18f482f851709462e727a5c4f90a0a06d2073c04b01cd3d2692484371fad3c9e15282f69e4b17642df4f218c06496a768c5a30bb618ec7e44e07839606fc7034e6f9a6a268c2538d0a9cdb0fd49364e698c5a1d3270dce1b1e4a3d242cd8f649c37386c79085931e4d) (ReplayFast.packedGroup 6 0x3412b86fd05a605ac0cc815109920e2446e8df90b12237c577400d9bca36146f08173001a232c6fa431787d2219a006cd8501c205cc0068dfb04a608346f3803d20721a0c35281df03de22648b8814e801b36140b980e103be003446186c30006001401e90331bce0a4418b8dea8d87231407088c30d8624be0f78de291bb0df44608dee90ab1abc383836082a337941c9838b06fe0e446fa8ded1bde37cc0a88fb110a9232e6c281df041a379c01e81f303de07dc6f28de122e237dc070846b2072408c0a748c782f23782462c1851bc900361fa83eb001a37ba461c2d304ad1f3e142829c862f094418b91848a370dbc6f640e385260f8c20283f907fe37dc6f98df101c6146c34b4079805e00040f98219042e083416e90cd1bce224c0b083e3007a119c0b580791bde48a43e740798b2601e41b048c188e622b60fb8df6866317341984899842a37ac1068de708ce00cc0158025112a37bc2398df710be3e6a44ac40706d9224e0f981689123165c059488987ce00f43fa868d0e3e1a0c36580e3111237ec2fb8593083643c481e8df10802145c6fb4889881237dc01e87f50d121b046f2888581c6061497c488186fe37e2024c049063a03941f380690e361c7c8218855216e378423384691bee46840fa8deb0112082414880170d4203cc43a81688f4b100c04980d703de378c3d28f211bd521e6190835c82a70df46f7400d86ea37ca005c00b001a054a43ac1e310e70b746f04871820633aa435c36f1be92196104828f0491217e0768d851bca03c46f980d910be37a4432886390c6094a432c0d901da36146f2885f1bd221ac6f7886504a521ae6f280ed1b0a05cc0f1808900c603c46f980d9019603243b6847320ee119c6fb86830d1a1c2438f82911bf642bc2fa908d0a61219606c80ed1b0a03c46f98de510be37a410b8219006605cc065836d08f637d483b853d0d121b046c9486387ca0f9c1f48df11bde37dc243926e90bf078c147801090bb05ac0b981611bc120e6233847310712166017825290af0fa47cc484f9bca36146fa818720f521360fb88dd0a65212e0088de8908716dc1394841812600046f88df9072237cc1bf81911bdd1fae2cb85f10c0637e237bc06b01da035a295c0f11be6379406c80cb019237b48be90250d061a3437b871f074e105c26f85350a7614ac6fb45498fd6067c0ae85491be60f9c1f28def107f49bc6f8454987c605740ac83751bde0fcc2a48df690530a3c81b8dea8a93152429847eb905237cc1bc87eb1bdd20a603683e51be2024c1f483eb1bee37ec03f8f9a8ff70c9c8b7419181ca0c841f2806b01da0e2c8be88291bee20fc3fd81e303c237846f18191011e37d47cd90b91bf61c6c821826f06ba119c2cd916b05ba37a23fdc83f02d60e2c8be87fb01ca0f9429e90b90e3b1c743608202907f20a46fb838b22fa37b407680e507ca0e4c37e8df5003a42e438d904304de21542338de103ea058a414c38b22fa03941f2853b082e1c6c821882904dd20f61ae85971bf120ee10a820d051920e60b48de0906f0fac6fd47eb87e61fac6fb482988d21fee1c98df48feb038c03b47f38a2e2bc23f7c0891b65005600a8ec48fdb0a4c73647eb87da0f9c6f88df301261f7a3f4c3791bdd1f967bd8b1e8fc707946f2451b8a36106a34bc08b07ca1a5a3eec1e11bc91f661658fa50ce3016409f448d8cda18cc3384481896612d467a447b890211ec3134487890e123480147d58faa36e40bc8ea28fab062c6d147d3981e24ba3e7c4930c4d1f1e0ad819a8f8b192c24c47bf8f7e1f144e78117138d1f160898115164d1efe49088ed0236246a3ddd17d1d0d1e4e3c98e8b079637ca3c9c3cd078e37c238cc0e30f2610620a8c1e308da0542385c3e72495036e02e8354810b036c04243a98e321c2c1d446ab80b6051220cc3c708311a664808909023623aa342d1a120220a32009c69b1b12004c1ad451591f228dc08b89ee820f041c0d944ed834e22321edc6ab1d621f7206fc3db09da4a4a041c79b066e4b72000c8270106475400d802b0b420a5c000913526523afa000d1d526221a6404182970d0a20042b788cf0002037c40883a50ab218a428a880c8d0b2004183868510191ec6425884d060e20da342d135180a15822e0c3490b19020e34c92031059000600080830b8204d43e245c18106170490080010d3239643e290d31ff604348dd88190d0a20543148437094a4442342d1351bb61fb418387e48b83006c0158e5926b21ec2041c0290036020c2e0814509fe206a2afc55f10a5170627d881a8ac3158418693848ac31fa41878836882b105425284af1159105644984a9113104e620885448107206c046808f03ba1a6404191d5262204e43f488631caa383c2dd84148abf129442b44158c5218cc14b8837061e46d209cc56f0d321054046808f03ba0a5c17387eb062204e43f64415852e13ec34c86290b423954186937d23b60b9c3cd877b0e523f4c20a811b266a4d4c22d4415907621ac12d831110e5075619c92b2835310dc252845a8107020c8d8409b82364d12041d311105213ec046808f03ba1f8c7078e552622033c2dd8805102a046c04d4001a6ba201404180010d321f149aa88c70b4e230a04dc5ef2689020e9b48083226a2032041d3690136020c2b792010273023404781dd0fc6)) (q (ReplayFast.packedGroup 6 0x2d400a8deb07c6019c0808de3010e00241218def080a0ffc2038df71be237ec0f484e121fa16ec35086830e1a061a121c0b91bd202d400a8deb04160f8c03381011bc6021c00480f31afa09246fd8409080637dc6f881e90186412412186b5208616642ce922b04de0bcc17a846f1f15092610583e30202378c0048ec50b361b3c3f7870703d209246fb8321080237c205ac0b9020204141af80c11be60fec1fb84f7016908663e68d84816b378c1af8df307ee37c41fd8df709c237ec0ee8de51bd20d7c6f983f91bde166c52781fd084234fa00ac1011bc61f741f180b91bd2019c0808de3010e0024061869f20921a8435a901d20861c3405a8dfb04320ffc6f7859b002a09261f1835c843304046f1808700120f8c05c8de900ce030c35a86a10e1a02d46fd9049208603cc0178df1049209cc178922b043109266f88dfb07c6021c00480670d421c348248687208616dc0c384e1043337dc2028def0b3621e20c3c3e3075a0c8418f8def1bda0dcc1b7884e816b0f8c079802f080e10242018def1bee37c4270922b064202d2060c0230052003406c835f01ae0ff46f940bba162093a05cc2dd002d02d61d682f11085005e0178254801321640118029005e00346f48293051e37ec6f58017001209b414c85ee801337a41478deb016a0c0401880290046007497d8017052637ec01785c5001237dc426844b2582124408540099bd20a3c6f582931bf6171c6f885b7016a0c046f182f1001a00a400b86f71b0a008c6f282171be6030407984e124561acc35b86870e1a0eb41d58009064245f46f7836f030e37d205acde9001a00a400b802301ae0a3c6f5802f052a09aa00bc0231bd2085c6f9828f1bd60a4c6fd80b501e600bc00684091bee005c18c827305a60acc6f285c50a7633bc16f8eb71bc1005e1498dfb080637c42038def064210246fb8023042e37cc1478deb018202ec05c80f30062007401482f125f60c046f184e124561acc35b90430e1a0eb41d385b71bda49446f38207002e00f46c2838b1079085e1498dfb001a0ff4414421580c614dc1f4835f0e121c5c3c584b7078a0cac1ff849d09be09f4233836c82f701e42438df7042e086423d8df50a6e37ec10a8deb052202241f5835f06e20dfc6f68d8500c608348b984472006124c6f0817b03d64054812420d87d610346f88793096e16ec18f83a880f300cc1b6926f112a032c1f184051be237ec6fb808b049237a410a82191bd6174c2dd807906f60dfc1b88df51b0a37b48be8537063e0ea43c54079842a37ac148820d1bce08646fb835f1bf212e46c2803d062e07ac03c8de0897337e46fb840d06e60df46f2854d0b12237c9b94249811610146fb83e306be019c14984b91bf217dc6f281e510ad038e2ca829304921b3c38f80e289730dec1bf83711bea36146f6917d0a6e00fc91843318b6a4a746fc424587d60fd41f88df31bde37c40498776809337bc12285930b3637e46f48393202237d46f380490bb61b32122c53b03ca143c6f7831d07ce0d7c206800d06ba1c0c82187410e361b342fb8df9072637d42a684690a3e177c26f82450cf602244558de31bd6125c18081ba85b7024c00684010dee024c20084b91bf637946f78ded001a361428d859b1bd2404482a90cb1bce017c8d0825704a637ac017885f06620b6c6f0451b87ce0d7c0c290ec89731004206800d0dee0e6430190ae896f0d7c2068df10f260f9420b4261880e003437b80011101061e0708187207101a61fa8069052202240fa424586be01a41c58de51bda079482341f586be37940f286bd1109077e1488d4083870d7c00681c31b0a077c6f4901123424894129829d1bce37ac2048401040a09d401e8dfb1be20a442dd86d304c1077e2cd90af1bf5070e0068de5108206446f884010ded054e6c4835a829f1bdc006c1f51be600341f488ac801b07d46f9835f001a37a40ef8de5118607cc0f781f71bc2378c8b88df70a7605d40a98df508d61aa434d814f03860a4c35786f5097212dc7348633168d054e28d8d85048a054a352c1771be90e3e83d86830d4a42821afc0e51bc9092e107828504d9091612588c103ea37cc6f280e507ce07bc6f1824502ea1f42122c24503ea37cc6f281f71bee14ec1f380e50eda36141af8df5001a37a406a8293051e37ec6f5838906c237b4821871b082e106c3c985f524b109160f78de3010e07dc6fb81f51be637941f380e50eda36140068de9019203442cb859b1bf237ec0c88df102ea344c12287a486bf37940fa8df303be039429e8177212205dc44c41f583ea092e0f98de083eb0d7c28d8d8503ea231c6fc800d1bd2052416b81991f72379c10387e904950d7e28d838f1b0907d63678707118e37e428d8d85001a37a41c78379070a37d46f78ded0b2e0d7c234846d03ea37da3f4c5970fd1231e28d83911b0907d60fa8de0918b0ddc6f74867850a41d228dc51b0f9b03846f2451b8a3637bc3e688671131146e462851a8f9b07cc463451b8f9a37d446590250a35232e0068de90d061a940f981ef1bc242846f147cd83ee37dc83d86830d4a07cc0f78de11bc611ac8b887cc9187021c497421b843609ca44cc1df03e607bc0fb8de122e2374c6fb400d83e60032433cfaf0d1241ea006c00d04a51b0e0bc8d8482a305d46f2400d9bc2032400f8219041a) (q (ReplayFast.packedGroup 6 0x40446f3825721a60a5c54c8a810b5e40aa024c6852189001e0098d85001a000402480b71bd201bc05d90111bce019c6f785931bf6001c0714067802636140608066816f0124000800d0b2a165c6fd88bd1bdd012602480131b0a01b46f08179032a1f5a024c0010026361400680491bd202ec8088de7016e03b46f78777018237ca076c0131b0a00f487a8df107ee038e4448df2809301246fd8001001a035c14980010026361400683e3016e48dc6f78777080a0ffc6f98df71be217dc34b80e303d2082c6f18deb060246141038de6816f004c10c40498002004c6c2800d000e37cc06b835f07c6101c2018def1be240f43828707203a1a3487a803d1bce40446f480131b0a000c006889120f60b4c42e8de4802703b40248def02f637e405b8de90b2e01246f780131bf605ec6fc80011bca01ac006800702a637cc06b8df106be0f9c20483211bee0d740f2853b0e06410c360871b0406105c0b5917d00a3014437e40b782f637e40008de500d6003412b825310ea007c07680d70dfa05ac41d80b70bea0a7205bcde5002637ec1fe8df3081237dc29d835f07c61c7420d4049816e004e076817b1bf2004c2c98def06f237cc2ca8de9234237ac0008de5001a0dcc1be8ded1bea14f410683ff20a9004e00980491be60e1407981052542379a082c0491be6004c6f783f5070a37b418e835d0e0a40740798de901de01ac00681050d8e37aa082c701050a108c14e40f3a34240440bd8df9009237cc1c28de7002637bc1fa8ded063a0d7437f86d101de00040068deb041241541fb84231be20a7413a81de8093053c6fa80131bde05ec6fc85f706be37941c48ded01e601248218df70e360b6c082414f802637bc0bd8df90bee0d7c1fa80011bca1c2c38d904306ba0d8419084691be237dc200814e820b10646f840138baa004c0bd8df907f237cc2fb83f902f6182458b401382f637e4000814e801f0f9c0f1817708da04140078012820b05dc082417b9bca21040c3817b1bf5061e1c88df31bca003413081531bde06446f8417b871637b41c88df31bca0dfc6f78049032237dc16d8df082a7100c37b410583c611b40a940f387ce41f2060c0c11bee0fa41af90111bce00f4079840707fe37ec6f881051bf217dc03b87190d1a37b438f841b0a6e21aa082c17b04a503ce00b80c3801a4892060c00d080a005c91240bb801a415400bc01704ad02e623f8df6802f40446f391a11bd6217c43940158ac6162a005c3fd1bf218042f8400985a60b741268de8800f03c482c40038062000c6f781051bc6001c1f183f307da0f9c6fb8df11be613d41dd842521e5001e0038df7017237ec0d5800b002e00546f0800901e637940f181e68173000c6f788591bd2166c0038df70016005c00a8de1001202d40c34017800e37dc00580151bc202d400a8de110b237a416b80151bc2119c00480f3002e37ec0d580b8802f21646f480031bde00546f080650012166c00b904920861b2405d4017800e37dc0828de3004600a4006808b1be2100427a869d01ad002e0118029001a03641af80d707f637ca003c007002e000c6f780c11bf6166c00a8de103d611cc00480f30186002c82940c1835603046f241ab820a378c018802f0112022c6f581ab1be1030606080151bc207ac0018def08e6002407981e782ea1a6a0d5c4030b8e09cc0d883c2830f43fc90f8362820b04146fd88591bd200546f081e7001200a400680c1030e1bdc0088d84830f04146fd80151bc2079c04380031bde019400483e3080610243508df11bee1c1c190847306b504160018def10b237a42cd80151bc2041416b80c2820b00546f088591bd20b5c0824151a07a37c2082c0031bde0fd400a8de103ce002404380650d421c1c34f901d10b237a42cd80ba8187000c6f780151bc203cc0118029001a03641af80d71be60fec1fb8df721de37c205cc1512065019e1fc8df2802f005416b8de08007000c00a8de100ce000c1698016816f09846fd406785ae37a2001c0151bc2019400480f300060f8c20283ff07f2101c6fb8df11be637ec0f5808b06be1a84829871f08d637d41b7837b1bda37e42fb84188007000c003c8591bd1000e05c8d8500ce3ebc34486ad203a001c05b800281730de46f9800304c220da003c00900ee001c1234067802a378403380b583c63792033c0151bc203cc0a686c306fa1a946f24003802a378400480f3004600a400680d70dee03646c28de502e6078c0a690331f5e000c23840159bca090c6fd800d048a04046f181e1010e00240148023001a005406b80d9017237a403386a10e3e02d46f781871be2090c6fd8103018616542ed926f1bf23eec1bb8df70d9a37ca061c0b91bd2019c0808de3010e00240148023001a005406b80d901861ad405a8def030e37c4082810301e600c43c887ef05a637ac18c82f10356137c1e185c90c4e124c1b640b5848637ec0148023001a005406b80d9017237a40808de30012166c1fa80b4830f090c6fd83f10052008c006801501ae036405c8de900ce04046f180870206002407981871bde09240af8fbb063237dc17881e90d6248aa124c1871bde0054018836c830f090c6fd80b91bd2166c0c34243802a17c4006802900463f420c3c0290046003400a80d701b202e46f481011bc600241f680b58fba48e200ac0b91bd2) (ReplayFast.packedGroup 6 0x12bc53a428182ba40240718ca91e2d09f629b92d284df46ec86942618a9e183c8f185cc849f18bc2588117049e18bc08b90ce849f185c888424da14e1742124cf8d0bf5091e31182b305624d0a122c7c52426057c8c042439ffa08a63d386ed0e6e2e1c17c4219861e0c245af421780e20c8a10ac62d266908366e683c91b95010e6fe8eb2807300e402180451b81082e00f802f027d082628a8209022a046c49e420992e2044c5f4420789fa0f0c1f042058b5e4422101c49d072e07d61fb83ba83d3096c99941e7867222d20efc0ff2601074688782330b15070e184911f03a106ae07d81b481d7014c07540ab80a602aa033c067227e0b3a0c8c5d1051a100c1ee4187806609aa0bdc02f003a08f20bbc267051905ce20885f882a70ccc1e041519a8e3522060c1370181053e65882ce820b162431182ce81e70ce42ba40f1a47a434a076c6112221038e02c804f0335038601a81232191030e153827a818308c489740bf822a444205ec031004204f205dc0bb022a045c4f940bb9476044c5f640b9816e28c40898be2816f045408b89e881673dd405984b3096a337a05ad2df19ed02ce7ba8d271eea12c467440ad9a2e145c69f408b934a350a044c411255901ee03d899712ee128c4c2407b80f62cec4b6407b895e25a203cc0791d4a05e46dd4079830a05d46d640778b4615442fc92050ae901d614787ee80df36ac3ea406985460c3411182fb04b60a040e282c680cf0d141a9846318e9018e187935e80bf0c3c7c24049869611943109130807f186c88c403d84b60a9418382f6802f0c1c5e1401384ce1742008c23102760b3a006c62d1821002e63c866a800f03a402a80ad0a1640d2002c5eb0be2100c2e84003800637a400b800680070014001800d051e37ac0058de30602462427f90068017002c6f08007002636146f2817301b20e3a002c005017e002c6f0800701b2004c6c280f11be6218c4254005801637840098d8502f2002c6f080b5002237a401f800b1bc2001c06c80131b0a018c8168005007a40cc6f382d304a100fe001800d0112022c0438deb1be2378c18084f1200d00460058de1000e03640098d851bca078c008400b802636146f2818500be37a401f902700920b4c80b8deb0016192c0038de501e237cc0098d85052a019c1359295040a11f41238df5017a01ea033c3110091017e16e8049800e012400b8de88093003400181610016004c024803f0d96001c6f280f11be6002c23380d90026361400183e7232209bc1b08dfb1be2165c6fc8f211bd60a3c03a81e5017101260cf84831bdd00fe34180071bca03640098d85030a41ea005c00b1bde000c006816902c615240b582d3000e03640098d8505ba37a483d8683204e02cc00380cb0b361fac6fd400b800600340b1800b002636140b4854902d6001c1b7852b107d002e001800d02c6004c0cf400989de06d2003c0131b0a00240058df3000e03046f4400780be379c0038deb009200fc0048071001a209c06b403f851e02240058df30012004c6c2806307c610140fa8df6800f002c6f9800900e2001c6fc80131b0a003438087cf248a0ffc2fa8ded1be200fc38c405f801637cc00480710092003402f8683204e219491a8deb1bf6101c380405f8026361401e87f48017002400383771bf100260038df91bde00240058dfb00ce37a41c18ded063a0fd43cb87bd0416379c4338dea801300246f78049001a37cc02f8df100d237ac38080131b0a40f4383868d06be181483d40699bde01240098d851be6017c6f8903d0e0a407403386c71bd1019e00480c280bf37cc02f8009001a024c82a8de91bde01240378dfb00ce49646f5406787ce004c6c2835f051e48da02fc009001a024c82a8de91be637bc0038df90c0601bc6fd40099bde012400380131b0a019c6f48de5001237cc0378dfb081201a46fb805f0e0501be149806e8013004c6c28de501c20f8c06980cf00c6000c006800b212e0fdc10b8dfb1bee37c40f2808b2092410c364919307de20e40048de080df004c6c2835f1cd901a60098d850016100c0a88df280cf1a14003804907c637e40098d85218a0a746fd85f50c0e37cc1af8675068e3b146f490111bce00f43fa86830d1a1b2c38f903d083637c42008df70a76379202fc6c1110901260248de9000e37e4006805f0c06181c6fd8df30526166c6f7807106f60dc46fa8ded00ce1c0406b8deb0126083429e8de480cf10141ff8df71be2022c037405f853a01246f480071bf2004c6c28063001a019c6f9835f00d237bc03883711bda00fc02f8deb01120a3c105806f1bee101406b808f005a024c6f1836d1be2123c1f2831f1faa3782037c3711bda0dec6fa80131b0a1f8c10a405f800e37e41b880710026000c00682850e02017c1b2836900f23eaa034c007009237a40338df306be37e40098d85000600342cd83e7038637ec6fb8069066201bc6f58f21050a37c46f3803d00ee1a0c365826f08ce11cc2348de11bea136c0b1406f9bee004c6c2806300dd01a66f983e704ea004c6c280630ade01a46f382851bd601be044828f03e901a6103803d0fea08a4362868a80cf37e40058dfb0b362312024c0071bf240448d080491be6181c146829c8093001c6fc91a11bd600340248dfb244a019c6f780131b0a432c0348df7038610042e88df10b76)))) (q (q (ReplayFast.packedGroup 6 0xfd43a1c60f0c221d0c2ba4759a5b64a3a3a0cfd305b91c7e0868fec8e3b189c2fcc019214d11ce07992f326610b563bc8172841b0c040db40d388e60bfa068c019026e32f2063cb1305d62a52038c0f902c501b6438816280d708346c5401980d600647f0881680d7006416a801909aa006432f861f22fe3fdc91f82cd0a021c7201dcdaf030a3a9a012c2eb1531008e0bc81751b79006601288310f6a1f54038881d007600943da80d301a201b403587c5003245b429888170a2e01e200cc02300321d040a1407180e2204c26680250f8a1ed2038c025004600ec00c84530bf100ee01287af1061009641880250b421e4440e876d102e12a431b86570f0e1c8c038810d0e3e04d401d4071906200943c8881d0eda205c25487cd00da01ac8ec4027886e0ea2012c83122fe031c25080270eb21ddc2648813102e1f8421b8637004a01c414e87d784663312038c62900e201ac14b92a30ffe203c6628685843e0c7a012c7590fc218a400c802510421a1441582970ffe08f418782d1021a4442342c5a90cae440c3c3810d0d0a3fb440547d585d2201a3e8c51724cd1f362d0881d00da01ac40988170c6e195c3c387232379009e3c880268f5f1ed43d782e91f4a201a3d7c7af1005147e312851e8f8b01b4035806e89cb0f1c27247bda1a61e967d683188f330c241d344e78612139a3cbc4d51fed1e4626b917e8eb301b403587588f17137c1dd4027804e01c4036803b09923c8c810477789a204d49a5476d80da01ac264819c8eb304b40ca4741897a133401d471f902e06a4409471d804600642fcc505027d156e2eb85f887d3156c1f4471b894a492236cc5510b4615d2220c9d5165e0c3c4f640698e9e1d6437586d90dc601a2084c44102111c664ed830d16691c5e183830913b91c2e31a86391559113e26881351f4a3f949a591b31fc61894385844e8e1b2ce418789f6889f0eb48f3833f089d1c2e1558fe28e1316c4267865a8d831b042fc404989a20122383cb7f170212945ba470596562a4a0e5c1cb1ca1071638281c5038239ca382c003037e38820e5cecb039606fc70246c5a61e1b145ff445189f2140422841ff813a000a0a6c1dd0132401a07bc0f70299011602281fe8df7357c69791571a091a9e325849b1b0e1894059433b8d4e1bec19d47038c5618b4682470186724852059cb8f199101ee059807a8dff0394232468386121a0a236c3090fcd113e22291a8889b189c0f5c44f089a00d2050c4af15cd010e6fe80431bfe0f3475c40418082072c05041e38292078c95e81eb1db50536236814c8deb12942578aec8a67438c27c85328ddb1024299446d88da2152369cf091df6166c77746758b6219d2368d2550d56162a1efc3df21f11b3e009840322151b363d392d28d970c2418289f48d93357428b8d2c8d8f15ac13285cc87cf129460b42ff87ce43dc86e410783de0bfc08346c58a3a2fca361c5690ad60392360c3c70b791af64e285a5137d1ad635a8f010a6f14dc78246b780d6013496746b58a723c12359c30513951ac622384988d5f2e7c5d38f691745174e2b483b90ba51ab602790de8d53375479946a5817623ec08d8940838f071c73446a1861e2d4234fc69f0d42254c25289468d43129c2598c5a8d3f251462084ad189d06ee0dd81dc8d37077427f8eac837713fc0dd469795522acc2578aa28d1b18bc88f81d68d170ce49a480f28d13100c916468785664272342c62b1ea51a0e21c81a7001a444429c81c28b6f16dc3c3467b882217fa2f3c4c902ba06642f3802f01fa345233ac349218d19ce25791ca8cd73e8c11f460582b60662300c54f0ef917de20183ba8bdf00c401081448bcf05740cc91ef009a05122e4cfcb2685139e0d3843909ce416a121c1a7048502e605c896b023624da2dbc723239516762ce92d9022a044c5f7459d92ee23f408d89428abb072c90a45498bb20922295c62d0c5e2a3228fc61f0935146e30f8625043514569488305061a287227ac2e7153113be18683091781040e0818892897f28544f58a1506122f0a25cc43d0a3a11d225bc637087a144432b8a4b08e903960928133006903760f080dc801f039400744938c7a4d9a1d6c4d10759123e21790e287cf0f9c85b44878a0a4daa241c4c1255507b625e912a837707b40dd447f80d64262238c62d23d511ae7fe8c5e88370acc67744198c7a2da220bc4f90bcd0cc628484fb0369080602c8ff481bb037410040078516001a0f8c059027a14248bb400983e203ec0ec800885270a4c19843ff8c3a497a1b1c5510b4a12941b143f5867212bc89943f3a6fe463a1f8c67f02e50fbe2a88c070b464bcc07943ed8a2e422a1f5c647097e196a1f4c5510aba19ca1f2c25307bb40442b385868787176c179436386c649221d6c133069a11921d5c5b121490ea63169110874f069c49540bf8c5a02fa1c7c40d21c50df6187877a86df07bc0db4363a5e615d21b0c98f0f4e05c439181a886bf1024837435d8236117a1adc22322cd0d1e1a38d790bc235ea1a3c5d90bb635da199c5db133d0cc61fa859b0f310c8e8f381311f4907960f28cae863f0c3c04e9282862f158c17dc34922610bd62f885ca85e725942fc40778bb601da178ce8d24a90b761518305058d0b6e85e82e285332fac16542918bb609220e6c1cd0a81089e1538226851f) (ReplayFast.packedGroup 6 0x13ec60884989703168413f8ccd00023fac5c08bf299bb38ec77081c11e05332600085a119913336327827f17e600042d0829b01e2434c11788c71782137465f8cc98fd2331e4158584997f00042d08031197d2f0686980f1000216841918be506821612463d0d3045e03c414d85a10002091c325826f17821bf43ea87e9118e0d9c1cc4cbf918e32f66558890996317a49164c898b42161c0af8b749677168421180cb06d2224432582971d1a402459d847d191132ae44a86089953057c16d4c89800216847d1847f0fd20e6263ac0010b4216347bf87e898bf16ac56f84b5121116ae25785aa9677168400082471675305e1a584d116fd30460fb86f8981f161c1a78be497ff13248494bf38caa0c4414b8001118e2fae5d08629125e1d325f2c0010b422dd40aa882a97c332142548c86978704846554a33a64a28ca5e0cfa501f22cea5c3c2fb0c3618841a490c7084e170414b860920de450c20392a286a749bc1f0413d81f204f402c83529703434c7d281290fa92dfe2d08feb0002161431085670dfd2dd63118b7496ef4bfc0ed4353800216842c6858706a620aa351c6230d452dd630d8b3a96d31f542b2822696cf081c5b2d02f07c11a8e351858696a3057c59d4323845e0c8a59dc3e505c52cae2b380e496531684540cd1507ba09ea525d3170069039e90480e7073d28ee51d8ce3095a25c251dc4b3094a25fa518c339042928561d2928493ef0c3408d83a893e710dc28b8b9d22ae04340a481948b1f145c2c7494192822c0c28b8aee92832d2428b894093a712bc57049898b4a2d244bdc4af15c524f627b918d059612360198021047909fe188831504fe4a6414b8501091a3e9449e892b885a168449590e308122212246c969253209fc21683151256438c204929904fe168473044819a5235648b28cfe84ff09fc4e985d52532193c00085a1118e0a5c4c480f121a608f40198213090218cc44a848d22ea237c5778911160612b428b8bd303f626f246fc64f0c52169435e897b267a2b02246c4dd11bd1206153864f0c52000440789f3091a1e9c2409175137a4bfc53e44818c9e12343d4848115c22d9c57c49f38c5216945a48ac114fe2bec3198307270d27ae49a8e9293d317a43f0498984fe25a646285a512cb2a5c175891284ff0c5413f844f13a64a6414b892b125e17a4203848309f625a213fc9d3253225948698fa5054e09bc18a892b0bd20a5c319810d043e17544c4866d0f4e1ea436a8aef0f222b94644827f16ed25964e99299062a24ac203840925fa0a5c497896492db18a43a68ba092cb18cc37a86290b4225b43a6896503b62c0a4eaccc71a79274e94c85a10002272e4638608931316945a4894122ae2b8a4c2c4bd06d222424bdcb4920be25024b6cb49116a25024b4c6330c521d343d38969209e19b44b68cc702a125b67e2904e92d318a42d28b49270e2bea4b2caef128316945784481816a16942408910843b08742e7492f925e0c2c1828a70927b14140a0820b21a603c411e493781961bf249ac93105d61b12499d0e7263124be544830714d924b66668a90925700043f048fb8192032c29744eb819213aa46fc39d2656237614d86fc919712d4254890a918f0c5446148c58c9e031e063891086f30de40ce48c3884610c406b48c1a1f61e9a45ac5170c52413a37ac6f5116922f64c48cf4916b2b6c2548ade915b25ec41248ab87323e0c1ed4899885a494c448c39d26561bf2444c2a702c603e416648858a8e1822439c13b10e522064408933095a2f82440c4a5096624d243cc50115cd06e607d81b890cf07ec433487582923f5a25cc51d0c6e3df439588250b2612e2439c129006902fe21b80be90e31a742474693856640622c7c2a30c6a18a421b86930292065408691650e423df488d858f10491a4e4c784770b1e1a4a378c51723921c8c37848658a2e18a4432486b883634da433c51717a521963a686f090c714b4165485f81f604fa42ec3b9002521662ec817290af104490b422986122e2c28981a7045121563148d510ef608547e9857305b9213e3489139037e472a426c30f21111ab609682d1052e1ab40cf484b825a0b4414b86ad0329210e183908890830ee42e5483f834e20fa130c25904c11dd62ec8774907f1e54375905a907b18ac8df483b90623efa1e3c74f0e6624b2035c06b1b1e0f1c1e68d8c907337640bc8ec28a2314442a1483780ba437a418c1b5035605ec89746a781d202ba00cc0190d4d113600c844c83d700640f540b3803202ca37fc0190dfd1b0e00c86c28403006410040e5803203922e4c0190b910a0600c828086470064191424d80320932123c019048d053e00c814e83a300640e840e1803203820efc01903bd091600c824480cf006403347fb80321fea415c019221d20a600c90849043006485a481d8032479a40bc01917c9204e00c8cbe901f006475d480b80323372113c019044d201e00c90c09007006465847ff803231d23fac019195110a600c84288fdf006497d47eb8032445a3f4c01924151f8e00c8f9a8fc300647e847dd80323e82296c0190a591f5600c8f928f9b00647ca40d78032035a3e2c0191f0100d600c8034888b006422247b58e3e472a3d7c5f922151e4621b84a516c90d8e19c83628e8716a419c87430eb11de620685fe8eef184c079476d8672)) (q (ReplayFast.packedGroup 6 0x2f141838b2e8207453c42586ad0992040a0eac6290f361ca40ea82e9121222a647f890523ba24520eac0b91a2e348c0ea8d4690ab02e432a8d8b1a2e35646918d47150e2aac42a82c31151363640180d10599362e1738b571519362619c92169b0b356468b825b12dd19c616582cd02f619c26bec0b9135d357664984ad12b1356605c8a9e9a930c3c314879b0e52351c05c81d583aa22a45554d4781722a820eac0b9043e0b445508aab155204340ea4b23861e0c245914d4393560c34536496f817229ba1aec0b906ba345a2b9c5a101ce34f411d862912de0b9c54c89ad151602743cd8e270e2a15cc1e983a51a8313ec5484c11817219541aecc110c5234f43bd87250ea608ec05c85a106ba348c26880e7135e2a1c5558aa10446027471340e7a4ba039a1aec0b906ba0b8450191a313f10d7605c8a8715562a8419c835c9a7b0c2c18789ac93bf0c2c18789de9a4702e45514d1781722aba689c6370c72315267dca7f061e26fa67bc4510b1133be2ea925a99d730445c8c2e7172132fe43982cc98234a2c5434c0f8c6619b25f2c9c3061e2a0a5e0c30f061627825c3cb07158627041148afc96ff0c2418389aa96af2a6453691dd15112d46182830b16ad2cc618987e096530ba448849eb868616124cac62305b51d063a0877a8e330c343a64591a096124a2c4cb31060e0c3c5e3809913dd11461858305061a2d6404c89d686c30c3c10a427f932a33ec25a8974820b0c2c182871901322d7205cc1050a0227ac2c880b908a2041413f815f07be2e048698233045e0d8425cc563062209ac00287c086c3162427c84b90b4e2bec57884390a3a0d8494344b995e62bfc58b8bd50a3a12e44c7872102e2472a4f5c64b08a20a9c13f85a113d608bc11b8b51199127ae86984508b2311445e0827e88a302e419184510b2116264f585d9211d11462c4810504fe168426b8c0f08a215942c08b29208201f45f24b2984fe159c68a445184fe16842c28341165204145bf845097032b8c2d38ae688a34a240aa845121592dfe13f80b90b4216143198c0f020a135c3148505062249540aa819d070a438c2878b7f0b4e2fac8274b7f8a2a413a594c589165209fa540d149211e19b24f9cae7094a2bca2c4c27f0002168412343f989ae067a0afc13d15b612b4484413d894a12cc485410584fe057c1a583f9020a08dc000822f088a46a47dc813c87f304f41fc815f017209fc2c483df1a2e348c25a84ad15d91626027834b19d5057e2c48fa504fe02e42c483f92022057c0868cf70b4e2c14571915715e1162605c83230b12164617583de8b1304f41fc804f017209fc00085a10b120cdc1a087f515020c44319832312f627cc5628b0915ce2c5c57982a3086e145c23885911e91162609e83f9009e33ac13f43f9a1a602e45c3827f069e16846088cbe86472a5c2d38a9a827b02e413f80010b420c8c250897b069600fc1cf839b07f2163409e82a70b12211209ec5a1069604f48208b6980662e0209ec5a1069607b4284911916fe04f45ba497b8142169c4bd8b0481430284584432399de3e94677827f06460d2c082822f046e04a4664458983da04a45b44105800216842c481050aca159c4394cef9a2609fc1918cef1a4709fc05c8d1707be0c4417589f31535345e325843f03da14247db813d05b533be1a580010b421344677828120124102689c27f0b420c8c378c34b0b19163e064829c87cb186c311862105b603e469143df9226169c48b4323864602e41ef827f0b1e0f940af86f1021a3e92378c63319ee169c4898b0515c61bc45784cf799ee2b9a0afc2a70002192c171815f16d10c8e2c7827f07be000468983410645344e1ef858f04fe08dc6754cf79612455c5794ceb8b4233aa2c7c0b90b1e32fe45a85a712c927ce31985a7160a2bc45f58864916b2a6c17589168b1f0f9405c827f0002194418888b5069e0d043fa827b13e62fac2d38b0915362b9c562858f15e52fae54b8305158127ae4f58b1a93e718a43a68cbf0f4e169c5f58b0513e62bc245ac31107be09fc45a8cef8b4208d4675cbe50b0922d605c83df000222d4264828086a710a41a98398916b18cc4978cbf0b4e2c1445a8af0997f2c2445a8af287bf434c1ef49eb8b4e2c521efc311181e02e413f85a1170e0d3c884864f197e3f2c2c38cc916ea03e40af84dd20ca0a541ef84ff0a5227ac29489351bae4bc478f4cdf8b42163265fc629125e1d343d386510cda423c2d38c89a2922c52607c5a104fe303c5c34c1197ca161a5f5cadf20be2b6a5c3c5a10b1a09fa5c0c031004233221f2c27f0b420f9259dc2eb151524ae0aa928881730a5c05c48c7850a42aa05cc0b904fe16845c0842d0a020a6c0788fa521a604341178cc9024603e418888c716ea32fc2c284a1066e18a45d087230e9a117c455cab7060e29d205cc5a104fe2e042168e6105362e1c60880d5080e333449586fd01720e641a08bea8173168413f8b811cc210b414d8b871822102420380d51256226466686fd0942141400085011d1a20ac2c2833709f22cec0b1906311562e84391845f2492391405c88f297d709fc5c085a1170e3984216829b1822101c666858718ea32245f28cbd09422e04216831117d533362d0842d003a0d3c9958c750732135c7dc4c118b4241bc8848cb7201213e41dd4bf3897a) (q (ReplayFast.packedGroup 6 0x6a4522495592aa1294259895692ab25542568c84930700f45148759147125ee193891f80b60d52191c3fd073101d62ec8b62807b02e401e8a3500ea247c4ea83228f4b2fb41828c8e87a32a6c1828ac480eb261451a8075007a02e41e8830f13061e9463a803d146a01d41e8830f13061e9405c85a713ae2ab2432cccf062606ac166479187360e5407786fc87bf2dfc6a343d19506169c53f43a3860a0bac48e4105813204145e58307166907f60fe8a1d060e276a0fec309061e2d7203ac0b90f22169c03a8aac813f2e1404f40e78bb2124a03aca350f22169c27a803d05d20f7c60b8791007a16842d38b23160a0ba41ef863901720004314897b0f361c543a587d70f4a260c4328af10992339c53f8b15160a2b4c07383d10272104404e83a303fa07e490b833704ae38ac51180751c652c8e28086390f22169c01e8b811cd21e9c64449d785d20f7a3c8c03d13ae1e4451ac03d25311e4601e8a350f2230443d2c12d229e0b4415582ad046e33223c8c03d25321e44608844f13091e462d0800118222614591803d0f4a18e44bd8b81162e15643eb879115e63394673c3490b0a17042b38565046e2072672c4c9007a2a0c4c185a115ae039c04e85eb211e38fa3c8c6290f211e964c2803d0c9e140c282929d007a02e42d086290fae2b5c4c18a83053a0c7c064821f0f491e4621b87910ef533360fb831898eb2ac4174891698e30a2c8b04c458696119488c856510e5304601e80b915620ba401e8916874f10f428e83a6972342cc5c1c1f303392c8e01e8b1a8f231e4414f8f8a93c3143c87149839386169c4df43e787ce339c2598982938f2c8c4e3830713c126164c2803d064526164c285a70172356a5accb831525193632684af096a2512594c11b0351286650c8a3585ce2a6a50cd3131771261601e89851535277e184883e93af02e455849d5a626169c27a4985817200f4989445997aa11624b7cd03094a34b24b4c19f01f206724a0c4bd225124f67e289d4926712bc2548ce4923f16843eb48638552218c7f6403d852e00f246fc15b03ee408242ac5a510a922f643685971133394c7038e171d9913d627a80b91559081e21385c106920bec81a8565040d215648982e915590d7e30886390c6a4ddc1af8c3890974d1c45e47138c724d921afc71318e1040e31a8d12807b00f42848103007a00042d0835f06ba2494409822f199200c4405464d929612cc622435f807a301449940ad815a144c95d435d8c460aac15681d58fd244c2081c03d0a12040a0b3c91105d22aaa081c03d0a0a040c01e809912d2142c0ea4109957e16945604103807a02e4081803d0a0a026442a803d0172141404c8d8e807b059c2d0803d085a0424730906f080e0d7c6668409245e140405c864f0002226437e84c3073219341a08803059a331409f858118a1059e2d0803d085a0424730906f080e0d7c6668501017205042168e6120de101c1af840901aa48bc44c86fd0986059c1ed890105ce240a084c03d0a020d742d0803d06be042433882a910960ba42b9c9110b4a244a1aec65506b90d7e21690e306be39821aec03d0a060d7417384f50b4a2a5201ec655007913d61738a96807b168401e84f50696163442485670c4618842b948a7914e275c1848b58914f0c3c1838a188ae716847f58001197e02e411c83ad19d500f627a803d1312113c084c0b919f625b42d28b28807b168427a85070172193c000803d0ae60aa42278fed1f5a04ec094823d1f7e0c4c01981090402230c14d87e1130a19322b9c35d0ae613445c8403d8c5213d428386670de6237c25e8573089e212c1748905122a00f447f484b8172345c6c28aad15561784453457386ba0b9c2b98a6c86bb0d744b744f5927a212c2d08941123e143451a8c11131213d24e9c30d061626aa27ac0b90c9e18a43a687a713a64adc27a869693a7274c17389de98230aa411b822f1f7e06c46644a358b42161c7bf8c750c4606c466749dfa6c62fa24e9cc6b095e312248fc29b084e13f43048d590626247a4b6c9af061e29ba49ec9d312da02e4608893d13be0b9c51a89ac93bf277c5374c1199f6169453e830f1379274e4b686290e9a1e9c42589d3127a30441738a97233a2a62608c0b9155e4adc55649d38c521d343bd87a70ea6274c1738c110b4a4adc5874c11952e2c345698ae3162a3eb410f91a293a7345c4b78d231afa3524608496d90961684213906f0c1203542018d5909fa20ec4b689899a7a350a41dcfad055220ea425c655109525064c489d325a9212e6c9884b126624f600085a1198a08dc1178cc900620ab416680fb01fe143449e860920de102420184f6927b108c99f84f703ee1f82499c0b90c52362c5908aad155e2a7c6808a6e9097364c28692d510aa18cc2d081d511be1324425860920de101c20484031266125a425c4c9088e000420684310846041c845850f127a433486a4107820e07bc0a3c1470599075642581d491bf250482688df1b2b2dfc55f4855925e21526c9c0b91b1f1684213905120dd35662e08349206a0f826a3c9b1061e29c25d4c2cd16730d3419f880296432ce4183830516412ce659c830b1751300631282ad18012d4616582d1026e200a597c0d1059d22ae7758dc100e63aaa454c1f703e6125a425c84b11560ba4454484b92de0c1c6ac46ad96a2) (ReplayFast.packedGroup 6 0xab434d8c7180aa31c26b3c4b51acd39c6588836386c62b5a5bfca7d14e629d45bf8a769cdf2adc55e83f5156939b62598958923f247c06d82ce9cd70c2472fc9bd137626d43b689b29cb70ba447549c993760c2455e4975962e2c244ba8ae68e1b1c3418389c89abb2b748c78af692af255c6ae4e578c52470272acb0317962bba561cac5157a2b0c5608a2f156938fe71f8abe975b10e45d6425184aa094495f48f3953e0ba448244ad91e612d42564e5388520f82728c33925c10d8e5738af306c62c5a71fcab715822ae41b18ab494832ce48d4401180220b2c115880292af12d42548956895b12b45204cf9a64233e269ccd391ad2128c6874e33845e0752718c13b025220ac4244e2b8696005269eca851a7a2712465c8cb15da12b44874e278dea2c2c57a84a315d1075641581d49c432bcc57f8f771611350e0bd8d4281df0e541cd83f701dd1c6e4bc871b12d5387e2d090c700790b5616a81389c3333f419c8cca9bcf1e0410a867f1a22379c2fe4e1784ce06aa707c5a11ba50c9e193858a9c1b28f4524916514b50af615e877a9c172fe48274e098f8a0e5a703c62b1f65381628e8c9a975312f421f8ba908c9380e6978d0522ca357a6d1cda319b521164228d7283d707ac01a4dff9a6a342c2518d649bfb382c72b80029bf715443bb4499806a077c07c84989a634c2c029817688670e7c1b48432864f0c9c7064cd38cae1e1c39187511686459c6988cd32662341a1dcc8210b9907ae0f583b8830f17e40c380349083345c04885f9108200d26fcc7710ab5227e44f84a5116534a631b86351a51324e20482f4984f309c6154be197c212942578c929bef35cc6688d711dfa352a6fac62b25c11dde19c92f501e505be19c806b8eee03ca021c79300d605bc0214df3867e21ca5cfc4050a9917162b585c4908b327c12d8b9e8b8b17e42e280911a2d0cb61968fab108937c61d7840a9bdf022c94f80ac9913343c6448c909bdb4b1c9664deb8c3a186c19a4de98c460b32077c0ef086511563c08215234a1d5422a4187830e36ca6dcc0cb0be117162f585c51b710ee61dc833491bf0d9c46f4de799fa34442088cac86570cac1b282f49bcb16a43b64de3908e096c43d4927992e3c6c5c449239352268c7b4899c807713dc01d902f23192486490892722ae248a6f0c621263a11126edc5511ba5376698e88211a2d37566b285171a69374e315931a8b87170c1d44dd19ad2145c69c4dcd97f2002a6e5c415114a235425188ba9b9346146914dc784d634b26e1cf97072d37062ed91b49b7b10441e1c63b078536e62b48d171f5617c26dbc3471ee136ce1d985d09b5f0d9c1cd4dad83ea12741ca4dab9346342c2588d649b470ce468848f1861e0c1c4784d9385960b448698925097a42ea6c7c5230a991c5e56f851315b9086638b8219143d07f60fe9106842f085c24f4d8b8822293210bc18f0929016e02d821699f73d7c67d8f3c9b0b153429287dc9afb032c14e4d5b861e0a0e04e82829ab3244c48b92e9123132fe40382728f7748b417a47938f261eec7424b87970e245241cc2e91541062e2ed8b1482fb20e40c5817d1b5d164e0118d590b252e1e4878907122e4bac4864803900632fa2c9cb871b86164c6e34d59804606140bc8d499d42165c74f4d47877214326a1d2331a2d34f6316831e9a5b00142e64d25921624248ab890e9a47345c2f880050ad23eaa68bc5cd0b9e024c2fc4d15a1521972689c61f0ce12e1e2ca8dd087b32e1c557403b87b24cfa011c023007534060819106874f0c241d34cfb8b763dca673c031004204fa672d0bb05a1329e350877a923b0c2448e46838c5a1a0a4d2c17505ae36da02dc05b00ba0b42179c5d905e5022e4d2808a991f2b641d28b009913096c5be408b9a4a14740454c8585960b3402c8f9e93b327641684c118b1e0c62600c5a30aa21a2a5f6c82b0fea4882076c0ed220d2f2e31b84a9220d2f06252910686bf0d7c8834b8589a20d2c2c5862108c92e063a887230aeb15d43bbc61308b906963bb81a496ff12943ac41d181220234146414fa40208cc0a78131024607441a18a5e829f08cc167814f0c464de20a7c23324020b3c0a78623254d051e870814696d70a7c7ee40eb81d60e7a097c12f1d7e0ad40724b638466480492182cb06820d3c4014b5d853e2daa15ac2b504c606ae181831303552d4626b81989683182c3ea87ea966b1fa42c54b238b5e1702479c8f5095223ca514c233069628a252fc803059529164c8841112c528e6183918e946b329c2088cf493072cf48e58b4092eb18d48c746a59306297a05dc6a5017625d2519c61f180128be2eb8172924b187c60083671005204e90085870c4624944094a29a42207442c5862300211c663178718944718bc88d476d895e1db225bc4a9096d27ae2548fc68fd7182c3f546f18b5e1bc2437c307178108360f7820c8e0716c401f460b8aca27aa28dc6290e050bf617e851a834b18bc4374087810e06921f9c4af07e506460c885cc81c3038411f40ed8c1603b23ecc2a70fb1287651d8e6e8c8718bc3214a1b854e3452507c5af048d074690081d09017202c5a849db946612bc2548a2e93b3016c85d46a193b20c2435049d9941e0c1c4e749d7a436420c0b249d593aa0c3c1838a1a93930c244e449d596b60c244ec49859472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e359874c880f14041798311016e1c6c250840705ee249c4f983338a2a0cca4f9c2f3062202dc38d84a1080e0bdc49385e713e6062e6ce8bc90316395a4e3c29d09f221c2437d2b115310cce83184b3122e395c43783329307162c1c385868e371c6c14b80b705e60bdc493831111c718cc450d1070a2b2f246ce85148e370bcc17b892706221c6a440c58f1e9521be2ec8e5690b313ec385410581320414954863315320c2c4504451972a1142368cc510da11c6e6a886b3938e21bc18686b28e233f2c139470b887e1304325815d0df1114604c845102091626188827287a32dd42c340b7802a0d2c05b42058c5218cc8da40b7816e158c00a931122120bcc17b864f07a21284385820507161624388807b17861eec69687e904ca35f2388c4a123de16ae2d590628e1702dc28682f3016e0f4400a85898ac64c441a78341101e1bd21e8c589002a44242d7870b187602dc19b82f7124e0f42385c589002a44242d780b7066e0bdc49388e307a318cc32b83d1220d02de00a834b016e14142b180152622442417982f7124e081438588e309f206443f48c6713ce22041f3895514760c142ed8e568e17158c102801509f235f43dd40b7802a0d2c2828015066e158c988910905e60bdc493858909f206443f48c6713ce418c8ef87870e46391422f80b70e351626179831105ee249c1f9c92f1aa10bce17985090e150bce179864f172e1a5c1f982f713060a5c5cb82f3155228645578aa1124e21621f9c2f313061c2c17b8927002a30ec1028505066e28bc2c48aa9153e2a8c18283f28b1314142c442f393060bdc493863905ce2e5c3888a99052e28645498a8b08220bca4c1c70b0a122e5c5ad864f0d2e2e5c385898301320bdc5ad8b211c192d6e385850913060bdc5cb870b01320b9c31c8927156b2a4c546892f231d260e00a834b0e222e5c4c18a2f8c9e1a5a4c1c633124e0bdc3858b97040a1c4400a83370b12195c3c387231aa213fc160830b130516265dc858923bd1c4600a834b172e0b9c38882f716b11c4617b8b97040a0b9c31c8015066e249c6fc86568b132eac3888bb087a337e41e88305156911462c4830506162d542288b5b145e2d3a2c4ca99002e1c6451785889bf32a6c545871115252ad655e871115692e5e282870a96f7159c41580a520c922865bd8b9716b60c148c74719964a0c1c5de4017802e2cb2388c78d0cfe1e1c38888a08e171c6475d8aa31d760bdc493870b1bf228646ce8aae90b318cc32b917b10b11c2e75d82f7124e08144d78a870e160c3475c4ecb866e3ab275dc2f7124e0b9c75d8df91d8b28646ce8a989d771c6417b82e7151a26b41028ebb1d870c3c14b8a6c9d770bdc31c89271d73463c6448e0d0942101a706c9271aa1101e21685af053618242f9842d080e10249ad88909bf30bdc38c8015221233ac4f3c38b070e067c4b486aa89df13bc4f34d9393ca3d4c5df471985ee249c280834b0de200546448d9311724c4c55089af155a2abc38c84111bf122e645c8c889b270b9c45cca8b15362a6454b84110bae156427d88b9074a2a426a3c4d10dfd34061738aa499134db45494c5b87424482597c8ef0966273e597830d0616273a597cb27061e279248dca3113c523be477830d061623b2477c91b061e23ba518c30f061a2c92471d30b00ae05da450c76b02e60e842ea9120892b09cc98442f796c6434c17b8e59092a194631185650ace2cba24ac58b21a6396417b834110150bde8698fad1cb2193c0b78349248105be45088e305960b44312829f0c3e188c15585d3021a0f7c31482f702de00f43288655021212545518a311541125633386f31e4e46d412c85d50b9905be08686290ef61d4c3928495154605bc55044959aa2128431482e9209a143c24a83671d162424520c9071ca2244a2e9c2d1089e04ec6c942f787be18a455f8aab14fa26f40b38667233220fc9688e8b0de60bdc5878af90baa09642e949278b42442401e48a1859629044718d010a36234410c82ab053e199c3cd86f30e52351c168810d11423adc7458e031c1a316c9688f270baa413c12c8c790ba632244939165086e386422e48a18a361e6c39488a098b7316c61f8c4f180e31ba6a3cc9f1922325c6418339086e47b2680c8e31482140410c8d010c562c4a680c8d1198313ec63c904e972712ac5c94a4185960aac31186331a0229041688e8b1d6e389c1ef9107007a351c6604eb7982233349ad4a419a020b2c3128a409a03238c68081671d6e0b4408686290ef61c9475c82e910722a8c34f933115493ae648481a912153406471850102ce3adc42a8d009d6f23cc38683091cb534067528d0091c70b2c31182ad05562cd2450c9c515ea2ba48fe891891170ce445041e78002238c44581e711450c8e2038322832309940c84eb3961624642588ae8864f158c1934ead8b5e1632075d05701d514ee29d91409d5713048944ea59196246457a84ab16153a864e28ad9013a2a1274fc9170822241a6b9ccd11a960e946b94673921e2424339890c9d17048c0988034878f0f1c8e84831855220c46674e8794ee06a453a4e8585520c0c418c313106107d624e81f507313a0e7d190da9bcb327464884a3192d0c9693780ef064a247a306cac5156e2afc55e8de5156916fe3b1874d0c5a18346878c890b7d39ce8a7812d05a2) (ReplayFast.packedGroup 6 0x303227ac04b02de32242478d51095e18a43bd875309ea0b9c556835b14dd13d63148633151a13ec9c38a90891f169427a446980960094314846921a602e46a8877b0ea611ac25a890111fe0d6c489446b8e0a459c582446982de33aa1fcc62906671e54179cf7d253d060e0c4818303ad01ae11191ac80971404035804b062202e486980250bce0ccc4d882f315de2b842528d5085e7009402590d300d60ccc18889b105e6074419642f3804a012c869806b06660c444d880b91aa2012c05c90d300d6179c012865316fe088c26b8311136218a4179877b1ba63f4c30a82c7021a115c5a8819f136a439c87481ca8667179c18880b904862f145fa89ed17ce18cc1848bc08487179c18880b9066613bc31b83f9094a13e45f18bbf13ca147412143f98c52195c3c38d9325b6278a199c5e7017235442af832d862a41343e289e085e718cc60a8b7e80d7009402590d3118a02e431482f305d6241c475830d0f361dec39487530a02418c19c811b00d50bce02590d3004a231417985011202418c2598a9b0e862a2a191d0e921f20e5a190d2d308d23712179c04b052e434c01282f2827b04f483142f3817214048318633118a0bcc59788ef0eb22cea179d0631aa212cc3148a408097009432782f3253a012a0fac30d262905de4548318809b22cc93b404b85e60094314804b05963eb4280804d09ae1ef40fb81f30a9a43542068e710bfe45043b78f7d1c7e4a7c18489be809b0b2c7d682ab0a02188c327816f05a20bcc01285b513b233946738053009a419427c81f50b960c8c17a404b8a02012c17980250c5205dc762404b8a020094314804b02ef0b9c5518aa1155a2aac19089ae80970cb4675829505e628640128629152a0ccc250804b06320fe40fb87710ef21532025cd31261605dc025819e87f346cc6c989e320a2433419c8199021a2e02199c2f3143233ac38986570f1a19fc2ff840d065a438c0fb8ceb07f20c62196c0250c520cb417389d315462a845568e5115550cb6179802519d62864196833307be15846be8807091e2a5c220c50f05210cce2508a190c9e18a43a691410f4e10342a6850f08d50cb650c832d139e11043a1891a865b1c4c8834321861a3942179c297064205bc675842d05e6135c1994321864205be3278e591f5a05ba190c50119d60094540935b0a1e3ff43d38751209a15844e78441064212941968b8111620b045fb4a8199d645749ad4837906e08ea29bc40d0a6d101e0ad840694673fbc739401796aa005a518c2a71465218e89a8862911307cc44448138466204a384c5691b651c0e3818708945710fc5f9468d861a1a32512c62b203d28863168d88906f0b2441b40bf894e02fa29bc50f0a6d1c063168700911322248fb43ed8c7a0fb2121c30904851ad628786b493c7278c7a98bbc93630c3418289b0942f2cb4592876d164d27a621e873a932705dc14a808d014a201c36786230bf206b48914927a616007401084fb11c6188c98f912291c7004c36783ba834b1d440d248b3861a0c1450b43f9a61634c40bb804b07f1228632780250f4b0a5c94e471b960e2b543b68ae4826704cc832471194563d4c64046c184ce34b2292c5d90d8112560fd81d6890710fc325815d09060eb416d83670fe911664b08a25172632ca1fac3f506721c142bd41a5867206921c7c50f071d114653e85a514fd105654a830b14f9101e2939020866707dc2a6432d8882273c252833914622882190d35b0a4a148c3f042f38b42000401e89e91cc1086e34e9252831f186c349882a80c31754030418b82ba0d2c4ca858a829b18dc31a88b28267014c24a4105887e130437f40b78ac6174465887c081571c4498440258156142401240ab8156009405b82f7124e041414b8505026609fc83184b3095e36744c94133804a041405b82f3052e141427f8e39062a0a5405582f721b2035c2f58311124e477c3c28f7d195e143c6f78369225a102c5bd858b0706161a082c0ab004a02dc17982f7124e0c4486c81050b5e0a6c7568f7f07a2467c3f480f90375041628285ab0c52477c228906681570bcc0128505015602dc17b8927020a0c4427f813303160cdc37a86330cae1e1c3c687850e4619fc7be814c8317162c430861b0ace1a4c832808d16f505363199107029a39149248459229234620a6cded0bf61e92082c0ab05e6009428280b705ee249c09986330dea0412099c4c90c9605748f7899513e504160829106815700941798505016e0b4c49385af26ae0a5c14d8ead1efe13fc12983d11c72188c30d8565233e0d3c18a869302ba05343f48fab065a063c20a85f31eaa3dcc7988f5f06420a4a012c13303160d2c1798311016e009414a858b10c21884311861b0ace086c8329309015600740f68d36804b0bdc05b818b05e60c4409984fb0de2101c38d87a705ee18cc5c38a81004904ce0c582f3062a101c42c84d10de20d2c5c2858b02660494311861b0ace15944ca882b1f560cb40c680c51da5062e0c582f3062202dc17b892711420ccc47148a1880e0bcc18880b705ee16bc9ab829707a218842b286b321ce14348d7803a83170bcc17b85e70c66101c05b8311062a249c59088a103163dea590c5af26ae3ab47bf825307a2188430d8565069e1a4c873850d1f5614c401d49958c42265238dc6290e3527ce2c5838b0b0d)) (q (ReplayFast.packedGroup 6 0x87c3148450849b0d7c235804b043e09342278ba504c213c414b8c7508222d145ed44f1809608c4115844f174a0a5c63a84f109ea0ba472d87b90612200c479856909f6238a27ac633120612d43bc44f18c662e943148795220e3df425a84f484c311ac126844f09e209844b682e91cb60c3c47f44f188d6113c319835f174a012c10f84fb09e20ba472d891311fe15441878dd289e323bc8838dd3096a15444a6424d89e211ac1af804b043e0934130830f0a5a174c3b682970e362b9c2088b448ba711ac025835f049a0984278830f0a5a18cc10f82970e364254584452d94f61db453a42618096087c48d85d2849b11ac025824d0462098415491352246099c7f680fb10be14b40d585f910b909863ac835f049a012c14b821f0c1a1db431986290f2a374c7be86eb0aa2312473782611e4d1d66235835f049a012c14b821f174a1d6430682a904ce218c7f6856910ba06aa3accfa906722b7a278c35f1cbd0936235804b02f639641af821f0a1a09341ef8742849b0aa47f6826900b2093427883028b9f145c51f435f86be173c388c5a515a5173e1af846b00961c4c22784d70eb20a5c14284f90b9e2b546ce8ad68b9f193c02582310b9e1754607804b043e18a43d387ab0ea219fc2bb92e30a9e238c38847599d6e0c4c27c88b310751c4e41c890686bf193c025821f06be169494e8629052e1146228831f137d0d7e280835e879f0c7c47f435f8e2622e42358759079e0d7c6ce8ae4879f012c10f83390af61d3c3ab87511efa1c543b882e911023fc427c850f21c610341e785ff15fe0e9458d488198ea01d448a475988d6012c45c871313a62204118822b05d21d6448489b5102a0c2440e8ab70ad21b023acc639043e0ce43ac857b09421d3c7be84f9046218e432782850cda17542e748819cb205ec24683df05523fb43388059103a22047e049d38096087c3a149c193be2ada471c2a92246238c18980310369253e51b8309191522e6389846b0096087c45c891b052e05ec1ef82a906263d2c7df491b85d2012c10f891b089e1f9c48a491b8096087c3f38fa906722b9245cc4f9052e14043a188a191420f7a3a1cdd31f52154419c8ae28e27246c02587130a02087c3a184f911720ce46268d9d189522e62bd874f0eae1d447be87150ee23ff428790e3081a17fc1e78c65074a31ea3a1c63318ea2a8c19c8759096615ec4a7875100e91c4e48d846b009622e44b684f90462140410f864f0c661d0c26b82850b9e175433687a70f561d4433f857b25c60ce438945cf8b9a345c2e785690b6a427c6d6474398ea2a8c7b487430966253245cc04b043e140445c49759fda09a415481aa924f2cf418789fa923711ac025821f1236174c14b896c923713e42808297117223be450870c9173374c7d4855106723122459ceb7114309a4742406980d24742235c39d08d616a4459804b11424c4a459c46b0096193c8ac88a1852e08ea3bcc6570edf1e3433f867a8ba71f9c557446b8ba6012c10f862908d60c3417391ad1f52374c3bd84a1066e0ce430a85511fa60b1c086876f154644a46358bcb18a91dbe2808aa288d72a5c025821f1ed2012c235823a8ba74c544d645b7874209642e8445d8a3a27a21adc5b723bd05be19c845c809700941ad816f21a6012c2afca95061a26f2025c02506b605bc86988c5009602e472a8b03017218cc8c7856115c105be1ad804b004a193c5c681671f5a05bc3bc87a5089e1834012835b0c9e2e340b787a50096157c581435b86b6174c869876f15160c344d947bd93ca0c245df476f8f7a174c05c90d306b6012c012876f1312228418689b1057e270c72f892708222d144e048a1a1a626b4184831115111ef62e990d30f7a0d6a3b7d2cb1525174e1ad804b004a1dbc45085d310720e747d6860d089e241a450c76f06b616a44508be4916328041848c2a8ba722c47d6876f06b6012c4e4876d06be19ec3b987890ba5183672f83090c19174e0258fad139200948d991df096a12a4459844f0ba6242a459ce6b156d22c60258c890eda1dbc1ad81f5135a2a34184830f151229b44938c890eda22e4546476f8ef21dba3dec29713111de614b816e8edf0d6c0fa8ec313591c4e63a844f1899157e0b782970c5218cc6a8874d231e12d43b8835f0cf6241c2278ac886bf31d42278ae686b7012c1ad835f052e11a605c84690abe02e45e586290e9a18cc6a8918f0e2609f4578856115c509f63d3877104fa47a2389c0b915e615844ba455f8c5235443a684b50f4e13d448b4469960a0fe4584439d95160b9c550435f80960d6c012864f08d20b441af8297253a16d47d691b305960aac30f86250c66193c314874d220e463c3b887a7094212d42af844f1d16389c1b3849b248e0e74206897523d22b8a2afcc7509eb4a7c489435f80960d6c2348fad23660b4416582ab0c3e18945a48ba5089e0a5c74580250c9e16d402586290e9a0d7c3b884a11c4e0d9c24d9247073a103458291e9161111a6314846905ce2ab43a687a7253e11aa234cc890c521d343b8846908d70a5c50c4469951610448f48a9686b711a402580250c5213d486980b90abe354423584af09523e9c389856114ee0d6c578471395c60d6c53a446b8c523e9c235455f81723544329855f062202e46a884a901722ad45478561862a21622afc7051bb6) (q (ReplayFast.packedGroup 6 0xa5c24790d30456087c7d280590172183431980eb024e36340e48717016a3da413f41c98c9e434c1158fa500b20a9c05c85f9171e0cac03d84dd0cae1e1c3a882a7171e434c10f856f04a60c942bd886b066e37aa075c0b901c6193c247860d0c661c6c14b90d3043e3e9402c856f0fb2217c84f82db0eea193c2b7807b09ba2d0c352910701d63b8c0e48e3c85b73e943ec80ff213e339c1538c8521a601643ba82db09ba186c1929041126e0bd2306c0e30e360a5c24790d30456087c7d28059054e02e44018129088a1c7c6f986350c66232c5a186570f0e1d443064635817217e438e84fb065618c419a80ef0942195c3c3875122ce02b4657448f81c60a5c7d28123026a3fec869822b043e01648dd82851a46123a144c33d0e120ecc1448e52891f043405c8311091d11a643e91cd10fd038e234850501c60a5c45a84690a06012c10f8f6912c911a60718297017222d44b2863508d216ac32b878d0cfe176c97144698a1211a407182970172012c45a89650bb64b8c3b9878923be141c2d5446981c60a5c234821f017222d44b281c70a1216aa234c0e3052e087c05c856f116a1e0c4b281c70942232c32585ab225210fc02e866a8487140c3a140e381c6090c23487438a0a012a234c50301c5090e0718297043e140428185050bce0c4405c856f048626c473890790e862b4a0e6c5070095038e234871b0ade07340ae84c901c6179c8f78199062a074437b83638a1613240ae864b06d22ffc97e862507f625ec1ca40e38f86038a0e6c469052e073441f850b06c520fe23480b90c661bd432b878d0cfe4b8c2ed86f5017235441888bea839b11a437a8297017218cc32b87870e4607344e18a9b15e62ca457341cd817218cc37a86570f1a19fc97185db0c661bd432b878f0e961e1c3c481cc8c1b459c58a45d381723542234c56109e20a5c10f86330622142423484bf1362183425484ee839b1c8c315877b0ba6073241cc69300691ed6319874f1efa19ba3d2c5050a021dd23bcc2970b691dd632582a70596321480882e28e3f12f427d843f054e0b2c02c88031be609141b388fb00321bf46e140e382ba073c07187f51e291c6e14b864f0ade16d238bcb430e3513c628385090095123e236863323be2d0c3c387510e4615dc4c2861308b613c2236cbe113b611b4247412b814a04ac03e81bb03291a4606a85f28ce7216c257885286431d6c3d383208ba70afc2e941cd981a2fdc5f489ef0a2e07348b2460d8172195c3c3875122ce42244f7830906222f1a2e9c7230ea2459c2bb90890c260c34160845b146d172e64985ca83eb042412681f51466183428285d28c1b093408481f5146621522e9c1090a121c4c5d2876d0481169629485b5015a3dba247c93319f111ae1d9833d0ad2097a126c48f0212141408481f50a1209321ecc77b14b2374a126cc8917a21db41ce41f58a1604220e7c033260506fe6b38e6d190d04260df803d049a073c28185a50ade13f44ba8109155a2d2457d8229137d073e24781be838f3e2491141bf849a141c2e981bf0c1a071c3bc81f5039e0f642578add136a08a42358ab687b318ac4dd8af713be2af41548fad1fda087c0d5825907b22c120fac60d038e1de40df85d303ea12bc4fd871f0612309c235c2a91f5a3fb412581aa83eb06fc30681c703ea1de42e9871f11620aa47d68fed043e06ac12c8c6b07b317841e341f5989612bc63641c78ba618340df863323be1e1c3c6878f0e461cdc3a581f5039e2d0c883821f1f5a0f7c14b8775038d073e5728afd160e073c1ec41f58c1a07d20dfc5d30c5615bc30681bf0ef225d4235867313921e8c25789c1136919ce3198d5d270e26ec41f8abc88d7183451781be85f3199c37981a705f106fe23585d30c1a18cc8ef87870f0a1e3c39187371efa1d2c0fa81bf038e441c33986910e2e4b4c57146918f4a1a42339c9b90f4621341548fed1c2e19ca3d2d1cb087204346f484508f4726e41848aba8d232bdc3da89c8838f2b9c57f8b09109e270a0dfc60d03ea477c3c385d3049a1e8c5518633220e477c3c7874b0f0e1cdc39181bf0d22071c133870910c5071e8ef87870e6e1c8c3d28309038e30a23d2c9ff0a2632ba348cc5d0f6a22c20dfcba518c626bc80081be83eb477c3c387370e46174c3198bd11912441c0fa82e7135a2a440e3d1cb038e1a420fac1f5150d11ae30685d30ade11ac3bc8297145e2284319862b0ef635743a987a515be2b8c4da822922ce225c55b47a58c561dec3a98633095e10e45828e0116ba459a3bccbd1095e3222235c5d30c1a477c3c38779052e1e8c339884d08d519ce53c8a7b14ea26ac11481cf14e106fe5d2890d0ce624240df88ea8f4715bc47790888ef31e1c14b898921111d660d386908e3f18cc3278697220d1c4673480748c1b140c12645d389fa0932296ce2d0b3638d227ac2cb05a20aac74544f1a1120c24646446b93721e8c4dd4451a4b60184907435f8d9e0a5440341bf8d2206fc89c424d8ade0934228835f0b520a5c56b435f8ade11ac0258451043e09341af8713159e113c3198ac9095e195c3c387510e460a5c2bb918f0c26183438f845a88a315bc12687110ade11ac126835f0e2626cc2278633159e2b248c7830f14e509861308b4f061e2832130c30706122732126c24d0c9e1e9412685a50096) (ReplayFast.packedGroup 6 0x34da01bcff709b619242b78037054e434c0bd92691fc234da01bd23b0b6600dc01c8ff7098e0a740748d7d24763fdc1c98315062215bc11d86490a6201c44ca80b500d21a6c0868d25039636d40bc8e9c816b02d403c84ff01b224b2036ca9105ba2aea034c649005e094c20d4037a47616cc2c7923b1fee0e4c01b83110ade1684324803902823f8403683db11d6240448288ff00d2245206cc56f0a261c1201cc4cf1fed00de91d85b3062224bc7fb923b0072142c1c6856f062a06f4188823b094219247f084cf07260e1c6be85f1260a0a74074807122a6106c0d9869b028600dc31588ab01b206ec0e5c175030a36920ddc9070672242206cc0d91dda0f3470a41b3816a0f6c08681b304462a340138a8e80e301c40dd41b38d6229d206ccacf265e2b2a05ac0b511fd01ce23e90ac80733fdc91d84cf02820e1c1c98fe10622163c06c81b302c60f6c14e80e9007202ec3df8209016a3da201cc56f0476000c4908039016a365c73381cb00e6391a06ccd7d0be23fdc2b7923b099e05041bd838707263f8418886490c560b4c01782b304a60a74435915301b203a4873833304761c241708e7f1cfa39ec740831d05251c2643688990f3a1fb49a2433381760ccc10447078b46403c8c346e586220fd2365c1a720c11ac60138a768d0f14a434346a5856640c2350c97719fa07ec51e468798f23a4a036c06d1f9e058a339c2ef0dca40a2337c18502fe367a335c60f0aa64ad433743bb8be208741dd80330ad2371a329c3b7067e233231ac5eb1b6d183619583b3066917fe2948c791edd15ee2f08c9a8aeb18f470244f18c5610aa034c22300d112b63158fa90ef60b0c3a987250ae9123e18582c117462e645c48ba70bb64542236d27f0f7911a63658bcd061a287a1fac3f5166e0c1c5e643f586160c145af43a382360b721b7c8c109250be61118dd2851f176c8e14243a07e1b620e3cdd305860ea20e1cc1324ea2fba0dfc36f0d0d01ae65c8ccb190628b48f28cc2805b15bc016806b0056006c11e90d3048602e40e181bf00d600b4400856f23a616ac18887b12359070e035856f005a006c015823d09e106fe035801b005600b42b7823d048615bc016806b003600ac11e80b90622434c0df81c3003615bc015823d00961ec427e8d510c1a19ca0e1c1bf005a01ac2b7801b005608f48698801062202e48d5810d07ea0a3c33941bf80d6033427d85090e1615bc016806b003600ac11e90d3062202e440c87b10c563544070c4a910ee22fc1d387f680d700b42b781c3054e01ac07081bf0a0a19c20e1c06b005a15bc282857a837f140403540b584462402035c06b21a600b4188821f01c202e432781c703861f4c0df83071ba6154405a41c3805a038403580f121a6087c2b7848d062208f410981c71f4a0434153862b0a120be425a8189119626ec55e81c3101e2bda17cc0b90c5611a46e983a30c2a23d44ac82f9259111a6478891d11d90e8e05c862b1ba6184c27d9221095a2db44ab89310f31071e03590d3005a0c4410f8fa5021a02e48ef87870ea21c8c2bb8613038e116c53a8843156d071e05c875122ce00b428480b9114e46b2035c1c701c216ac188806b038e00b405c8633156901ae070802d01720c4403583a31aa1071e0168509091d038601681c71ff60c4407083df065903860e3802d0ade434c93480c3091a113c23480f124660c447fd80e10426087c05c862b0bfe194c38389db08da0c3c2e68dd30baa15440568c9a8bff087c05c91df1aa21e1c3a89167114d11a60e38ffb005a15bc86992690622030c05c84fd089e1bd48ef8d510f0e1a8496d8260838f00b42b781c708d215ee11d8503009511a60e38469005a02e42bd83110d6617fc5ac860d8c561e5439a90890f4e194c1478d5d05861f9c7d48dd308ae153c3098ae508a22b7a2ffc02d0dea0c44359815d0c9612848d786b08b4b088c1ec457b805a071c05c89891aa1123e2b781cc88d315bc01681c7039b08ec0e641c78a0a00b405c81c70942142437a815d062206640868b59051f15bc49783d90e0a088c14743d98c560f620e3c02d017214248ef87870ea21c8c6a881c707ea142c50b43f5817200b48ef87870ea21c8c3198d51038e0c1c188856f177e142c1fa8718838f0c2c0e38a7487e70c441f94325a3be1e140f3cf7d20bd071e15f82c1243101ae185806a81d714042b040e3a4f62a62016c0e3005a03ac01481c70393141428087d8838f03ac0678029012200b407190d3043e3e9402c810d0172140414b850309f217c468b91bb019e03342348533081a071c2ff87710ea24744445857a838f228c5ea81e681d700b428181c701d600b407181c90a0a1dd20e4c297039202e4869821f0c66334c16dd0d320220a5c1538505190a454c13fc2851a590726869821f0c9e0f9c7b48a1c838f02e438d80e321a600b410f84d7062a0a543e280d721c610142878395066e1ed42bd40eb8a0200b607190d31f4a016405c848f01d600a4016813f0a16207c40a876d102100b605c871b01c6434c7d28059091e03ac06286fd019e00b40148091052e087c153856f0be2345c0e3864b087e3a0a0e3c633019a232c0388b4300461f6a075c48f0392038c38d80eb052e142c32790d3043e02e42b784fd0eea01ec26e85290b4a3dbc0e3808a8393141c075c0e30e36)))) (q (q (ReplayFast.packedGroup 6 0x5e476442ef8ad2217470b40b3801615bc86980b308260e8c2b7800b21a602cc01b802d05de168414b8311062a12340bd88c308c218ac20d4461801615bc869831506220a9c01b802d05a63fec8ba8fb91112137403d839f081e13f448f441b97f20a5c2d082190536043c58e904f236a17846ea4413852e49a21d1c3a3052e0c54153864b11860b8c869826f1f723e94078823d0426142c87282a71a1a1214245839687470a9c32582e321a609bc0788c85087e0a5c83f42ef81660a5c00583a31ff600b401b90d31f4a113c08682ee874702cc00590d31f723e9401b802d05a60e8c8ba8127062a137403d8163062213fc207c52918f2401c6eb8ec11dc205e433943a3852e434c10f80f1054e15bc11e83a30ce1077e2e884fb08c2118c10140b3801600dc2b780b304de4a7401b800b01663fec016844f1f4a0434869821f03be0c4420741df8c56077a177c21f0c560c4410c81df9ba61dec30985510e4a342c6ff845a816700dc2b7929d001602cc016803722ea0bbc209864b00163e94093917521a6087c07882a7006e00b42b785b5083608ac0ef871d0bd60d1c3fd8f470a16368c7b4924c8837002c869821f006e00b42b783110d5e0c1c56344139f4a0434869821f1ba6184c2a88dab0752342a177c00b016600dc016856f22ea01ec26e85b509fe17fa059c0370ade4a740058037005a0bbc059800b05de0c4401b802d0eea082e03d820b0612296c47e8a3d04ee2922105c07b193a25746488277192d02ce1538fa504160434869821f01e242246e987470a9e184c059807b075225dc67e8a3d172633a2177c037001600b418882ef081f00dc01683d9938a0c2456342efa1a6087c1538dd30a9e0bba1d8c919161627145c98af48747084c188821905df42246e987470aa248844d18d6514ce2e4c69a400b806e00b441a800a816302c40cf400b806e00b454e800b0a0a19940058501006e00b4188862b08d2179c28184f90ae2199c3bd86e30e4a0bbc56389c507462ba2177c2c315d205bc56c421da6b6221414d87e283a714042f3400b806e1554188802d006e002c2b7929d052e0c5414d87e103a62b1c54287171639074e2d081a38846043e410860881b317a427140a3854618f40d3843d111a47942ea87390e7e1d9c379854f10a1002e01b802d153a002c01b802d01460c5414b831105361f845f883f50a1203648448dd30f4e13fc33540d9904208741d88dd31f52154492640a38016199401b802d052e028c3a18bf107b2374c2a88d0b0236299a051c4830e862fc43158dd30c1e3302005c02d006e2a74188800b0a1200b401b8ae9158e0c1425683390a162b62005c311001501ae4e2841b15d2389c57a811b004d002e01b802d001619944e28037005a18ac234877b0e4a2c2c574811b22ca179c57a400b821e199401b802d0146002c1888468801718ac3f3908907b2374c7d4879b0ee21e9c086854f0c1e184c19b873d1d5613ec00583111d5613ec63c806b0e09002e52d8a4914d2294c00580611eed01ae75584fb18f21e6c39e80d90cf6141c03540d9993a1e646a240a3806e05ac01682d3057e2c7c17789c50dce1ba434780d90c56199c35d874d0ee22c2c419882f044a09d48a085fb0cf6103c20985df2092028c0fc81a303a5043e08780370aab00b454e410f821e199401b802d0dca00b401b8bf102d60b4c1ec8dd31f52011c2aa855705de20bc4198ae90dce044433b47439db22cca38dc11b15d11c2e5be811b13b9043e0168037153a0c44284802d006e0fd4332816b05a6043a382cca114d61e646ab410f97e20bbc4178833150a27143738c1b07b2374c023810f0aaa155c33b4665806e00b454e8705006e00b433289190a022ba408b829706222a141118ac705ba2c6436d85510c76288c21c868d89f22c02332c705006e00b4346829712322c2c542866515d11a3601b8705005a0a5c48c8b0b150a1a343854717854618ac8cc468d822607ec346809d0a0e2b622d2c30b0b491c1601b802d0e0a2a7213bc4370c7a145c13b4705806e00b42b787050a0a2714186850115d21c5c94e84ac8e2f0ce42818ad88e0b00dc016891916161c5c57484b10e091c5e01b856f0e2e4a7401b802d16162c7c315850715b21c6620891408e2f00dc016830d0e1714244e24709875205fc8fa470581b2045c18283a9042a10e419c8b010d6313f456c466584460c2c12744558a2e199220dc30501b30c4456340378c9247c401b4069854e03647d280690456434a159c2b31f4900de875803686670ce425641c7976e0b048ab4037806e071c7d290d304560ace15386491fc201a213bc27702fe05d48ff916484ef10dc2a08ff30e9205c413b41c78072071c1598a92863b45947f48b928567192475a81c71fee12847f08a9b151e2a344808a97086e145c2ed833302e2263a0e3cff7094248ec2d08fe106220acc5768adf160a2af421b8551060a071a159cfe10622192475a82b3063a045c199cff709423f8491d86491d6a0ccc8ab8af115e6300456543339fc20e4c285814109fa315c294866f1ced0c76315890512160b861828bb6856718ac5738ab715c62b6c182842a85274694309883c839718ec31e8af0836718ac22a40d9854e036405a82cf02f604de8088d3681b30a9c8698fa5026e049c84d8d36816b082c034c2532572) (ReplayFast.packedGroup 6 0x14a422e836909420d2c27685570a0e16142c683e51f722f4c845866f1d3d155e25084150a520c442d085eb17f232bc2a4c469068e14ee6c18c9a89db0d2c00384c18ac609fc00a446193524bdc1f6445d89822c2a20ac93518f10eee381836986d2002c1dd84fb1ff211721ddc3690776002c20a845d8bce031a20ac00b062201342658ff70f922b842508af908720ea21ddc369001640142b080c686d3002c1b483bb15dd0fce5888aef23c2176c58643bb80162c0c05c8311009a2f2a1b4c55700163fdc25084cf09b61f245708311009a009c577431ba2723fa48e541ff8c961a9209cc7230c82428c60c88d911ae341470184a3086e04e20f8c4110575074e9918cd11a5e35c420885171ead04f603d814109ba167427e8686802f357c6978a61133a35d46b88b9322b6328a003c13d000e03ac09e8017000e1414281804b0476074c4e3413d800e14140058017118a07c40038989017204f46a884a10b5e10b414d8891062a0da43f0413d931218cc05c8501027a441a0f8c017116a0c4435983f912c9062e21b851d0aea3e3c2ea8c5b068d02fe58f85491639005e0038505002d02c654e89c513ee2ba200bc0b1002e02fc325818b0bcd02fe00b80b1000e02fc0e9c5af0439073657a8ad91602117458e4189a2a6162a05fc007138e005a054c0a9003a01543f54017800e02c405f8017098616bc216829b1b09005e00380bf0a0205040e6859d0622140c26184f90b1e35f42f886a7036e0eec1a380171cf24d140c488fc817f073437281d312322bd405f89c483a7140400341cd8f2e001a075c50503a502c6003800b0f2e2c4a01bcd791aae336c50a8d7a802f0d1c2f58e94800f005c01b800700162c0c05884c0806f005c01b800701d60734058c4c901620a0401241cd817216ac1f940eb80162b8425781fe806f001c28380eb03da009401b8509017a01647468bec802f001c0f8831b039a1bd405c8017000e07c418d81cd0dea02e400584150ade17548064415864a2bba0e6c5090092073218dc0070636105437a80b9002d1056003831b0c5213ec2848311074f2bb455e8af7074e26ea18dc0070636118437a85d28637001c05c850906221acc127cbcb15e609f457841ff801602e420a41f1800e232c05c83f2806f192c0c54007806e2c2c18d80070c9607c40ae84c9050215a44ca935683e30c6c003803700162c4c54281f106a607fc5ef86e517de49cc4a18d1d0f361ae412784ff181210e42898708849f250c4fa859d013a12520ffca8515d20c2c317829b0b5e1e6c39e824f12ce07fc27f898d25860e841d28cb7134d07fe4b381410b3a02bc0ff88fc849f18bc3cd8729049e12c479a821f1d950d4e2d7842706922c8c2858883218e0da410341f18de207b474681f0863700dc5858037153a00dc003862f06360d4c37287951efa179c27f82ec86a700dc542830b06362ba42ab8b1f123212c41278117042a087c19b801516320c4458e853b158d0c6e01b862f09f614243a187951efa0bb658f8b1906362c02058c3490c96057426489950502162a035c67d0161001e176803709da15a42d7829b0092001c1a9856f0baa01ac67e8ccb1aca35a46098b991a4e156422e8d4509fe296c057811b013a000c1788ead07a20554355406b86a6012468e806b09fe026463c83f51c1519862ac873a80d7012468e85af00d62cdc5fe81c316ee27d2035c04900d517fe3a687a71b9915be2d789ca86a70a6c2d783151186043a003c5af084e0d2459182fb0c12431c310861b000e1a448a18352809316bc42480491fd62caa2b4c0370aaf002c58944ed85da00dc0058b1315ea2c2c2d78a0f09da01ec0ed87230aad155626e807b028216748b286a11ce913b637888491d1a186c09b42ed806e2c2c01b84ed153a0bb42aa44ed89f6142418883f50ad230945fe8c1f181227d45e685db09d915a65fc84fb18f225ca2abcaf512322a749308ae88aab2c7c57a8b1901662a7213ec6291aa21d3413e453b8ab2176c185862f237107a61a3874d0f021e9c3b08bf91936124c6ea8dd11a762e240f48c9689c72b7c5768b291375130654982eb121d12b62b18d2c891f178454c44858ab246da0c5c18b09820a0200bcd510622005a075c00b01d62312230c311125d105620a8d5085db0c2c2478b7c85b716c433042bb8a2e037209cc111023a0aec92483e90ef9037629f915b25a502ce317842a806f192475a8ff709b648ec2d88039062200dc18a8ff7094248ec2d0800b16061ab426383931afa14c414e80e900e202cc285802d01ba00b43a691f51c3a1d1c3648139146a2584659934d17ad00de91d85b11fee002c26784c7006d037629d86c8816701e44cd8291133100de54a89bd16062bbc9278ae0805b18b43178be68017002c01b802d1069002e00582db04de002c16d8ffb02d602cc29a8037057200b42b782d321a603c47d282ed02460c4418a9035230a041c37484f90f8a1afc43890e30fc6345c23082970ef24a741a38f091c860374773446181e20c4486991851f4a048c27c8871062a1f1487187e31a2e113c2b88ffb0a06043410f89c7043208742d087e71a1e35dc6fd8cd885b702cc00587a505b5106e2808c84817f02fc57442db81661404282800b054e434c444821f1f7200dc016856f0ce21de414b82db253a248c2f583471bbe)) (q (ReplayFast.packedGroup 6 0x112479c849f010b1004297406d8ad2162c0f180a5014d00de7e58253006d014e0078053005a001c0368fcb04a600dc3f48121125501b60078053000e00b4042807d071615a41888253031e27cc0368155031a42fc34d406d800e00b4042805300fa0e2c2b4800f04a6063c4f9821f00fe0c5406b831106fe142c1c985a1008a0a5c284819507fe04340908035066a0e8420083b7076a01b437a87e5038637946ff8d3924fa498a036c3510c66195c3c3878d0dba1c8c33f806d1586472c16e8980810b16840228007001e014c14b802d0a120c4409584ff0a1602145e1819f033a20ac08682df05b202ec1168dc900e218cc37a8657215a1e1c3c284350e463df422d8ded115902ee012832700e10216003800f00a60c44016850909fe14a418a850b105204ac2d08045052e12841c3838d06f621840c78983043e0a1414584ad000a102c1d083c100621a6c08680710c66195c3c3878d0dba1c8c39b867f1c4201b48e58ded0bf501c663c80be80a70c44022802d001e014c28484dd00f60c54042905700e23ee41e8408589fe10542948f031ede375c05c81851231014e0038311005a014c82b838b0ad23ee40f140538b42001c14b804508ba003c02984dd00f613fc28584150a523c0c6578dd715ea061423040538a12003a022c0bd005b003c0168007001614247f080c702ba132414b91ef033201fc2da831506c6035a016c00f000e002c284802d052e4a7458183f3008a35d41e281d2808b4a741f98d2f1ae235d428b81390d9900b6005802d1fee128426d8b0315de2b840e38277127500de2c28565008900660e28ed7038a384472e400f800e0a5c0298085001e001c1b483ab1a3a006400f802f0066159c1168fcb056215a40a2880f004a4c244f985a1062206442348347234217ac01b91c304f64bdc2ce80d28033003c02985e706d2003c003808504a607fc3f483110756014c07b8fb9000e0da4042800f04a60c440c983ab03fe014c3f480f7046a00d41b380a704be112466480bb215a006205dc5eb001e0da41d5815908ba021402984a101760c540428007170e0ed441440bb8282034c0bf80ba82b305641a34193801e0da4003808504a607fc3f4805307560c4407b82351b9102ee05d859d05aa2cea0acc8b50bb6259207bc1411a3a009400a859d08d20d1c2f59065236a415c31d891301a736840c28e78810b003c1b4800706220d242b48084814f18842b281e0810b029c129831503fe00d44158343010a3ce41b58828810b0ebc414400f81ee014c00785ef06d20d042b28585032a00cc042802105be0b64226850c810b001c1b4800f068215942c5858500a617bc07b819502b20a242f58429052a13f429480d706ca37c2007c05301ee0da4003808504a6034c02285a1001e16241428014808b16142c6861b046a20e2007c369000e03dc007805305b6021425680d30622094c68e8045009608d401a815522a616140c9810d032b430c0ca41938dea18cc32b87851efa1e1c39186dd0096087c6078ded01c626c4972404585b611a41a3874d0ee20112069c00706d203dc0078053010a094c3f4815522a6034c4f382850b0d034e16d808504a61a4c318815522a60d3c19b83111a5a4c2410f9289021a06fc06980b9032506fe68e86f50386379423487408327034c32b87870e46117c6f6900c81a7347423483471bcd02167e589e70ad101162fd8d3b0b2235aa007c05301ee0da416d8007069215a418a831104a610a4053803502aa454c2c2858b09fa09fc2c485eb02aa0ffc18881bf062a06dc29485a10d2618c40b58275010a0dfc0c9828b01a6011437a8de5068e31e469c8ec71eb23d047b5825d001d01162948351008a022c97480ac81a714a41d886f5074e01147518ef31dee034c71140858d2605541888315036e18c41e2816b04ea25a4250828b010a0eec32b87851efa37bc65743bb8bd614a41a38c791d8e3b946ee889d1c81021629483b10cae1e147be83bb010a37bc71243bb8a5237bc6dd43b18bd614a41a38c791e0d0e9e1a886570f0e1e343c787230cfe1d2c2a28b0509c62a642ad8b0886a331e431a424f8a26173a053c01f046a0d4405381e2827b00d4129869281ef014c1b480bd00f6117407b813d017222d44b291df0bb61e348f0867f02e62b2a09ec45d15ea15543918747076103de1b480bd00a601ec09e80b9116a25942ed900b09fa24d205ec5b12475014e003836901ee10fc0f6834b062215a40298483017a0782029c569046a014c0f1c01520c9078632587f5195200d207bc4fb01ed06e618a882881ef0eec0038529062213b40b5845306d209d416985490a0e305c1a585570ad2158437f8465075a15940dc813320220c548568829260e06741f1836503823fac1c880f6838331e436286291362093c1d340f78bd601140e080f716120a4458240f78952078c29e8f291dbe3dac7a68ebd0b36078407b41e39df23bd471282ff1dfd07062f583471e0e3dac7208ee51e8a070425d40459d823c0c71d8cdd1e86078c02245698ace08b42c545618c424a9422245578696158c00a92a5045a11146a383150ca620a22a4c4d109db13ec1dd8007082a14a4188836917f213b42ab8549017221bc45a88cb255115262f585488aaf158c952834b0a0e00541168de108ca02f47dc8203118d13b61dd8bf9082a) (q (ReplayFast.packedGroup 6 0x1340228ae08077122c23e850b12f61e4201bc64b087e3e8c38f401780e600dc05c8007002e3fec86982a71f4a049c09b86490c62043402c9175001638cc570803b00d901ce00380171ff6434c1538fa5024e04dc01b80b90c9218c430d810d22ea00ec039807d045e0c442858dc70a0a195c3c6867f0f0e1c8c8838ac3060e3a1a039c007002e434c7d2810d006e3fec1538127026e18c405c91750c9200ec0058ae100db195c3c3872300e500de00b80071ff645d486982a71f4a049c09b86490076043402c800b006e38cc28286fa8077141403d4037800e005c2858ffb21a60a9c7d28127026e192428280c6802f00ec05c8037000e029400b823700da0a6c2d78e330062048c18a88c30c1232f42ea84a1201901b605d800700da00ec31980b9016200dc0528017021a01f405580ff138e0c447138d510cae1e3433f87870ec61c8c3c48629194e07f4453826113aa13cc22f40ab8c6602e403e8311015628ec4aa83e716e20c1c1fc40bb807602e401b8007002e01b403e81350a020c443198ea5015502d619581ea807700ec07b80b1000e005c03e806d017600dc0528237045e0a9c07f85eb068e041c091882b138e02d422686310622086406940b58622086405a4107868e01ec27c810681ff08bc03e84b8807702c401b8007014a005c11b822f00da01f414d85af1c6600c409180ff01f60c54188826b07ca230c1dc87dd0c1200ec2ea810796322c742ac81cc81ef02c403680bb000e005c052803700fa03dc188821881ef01f4117810d018e13e4188826b095a0d1c2e185bf2336342a069c3470b7e2d1a05ac52918f202d205dc037000e029400b8237045e01b403e81350a0204a41f28e330622086427d852918f20c446e380ba818f2b6458f8b1915ea07c458540b1800e005c036807d0a0e02c428180b90622389c05fc633015502c62838017006e001c0528237045e01b403e80b10246140c71984fd0a5231e41888187043202ee2f58347016b360c2ff40b187ca0bec117807d0a060c4426e807b0416371c2f583471b0207a458540ab8cae1e2431483df0ef502968698006813f2b6469e8ae880fb08cc869406d802e001c01b86490e060a9c16d80b4806f3e940034017800e002c86980f11f4a005c875844f024600dc2819011062a0c4408384f90f8a461443890e301ae143c20287e30802345c03682971b2a0cb45308c9f1a9635cc42281a71db901b694e85b5009a32bc4b782911b3a35b2026cd711ae6386a01bc007002e113c8758fa5021a002c01b8297253a0134694884b0cae1e1c3c287231efa1204391806d00e706a4577406d99ea33846518d02809b357c6b88e031a5e35d420f8720806f002c8758fa5089e04341888d950df602e4694884b220d005e0038fa5021a03c486982a70016005c3cb90111f72222418a831105c60ffc0a387c50c6200dc3388ce70a061de41aa829720820e6494e84a124de434427b8b1315c2195c9938680808b40341ad8150806f140400bc0071f4a0434005801715de00b6581915715c1005e003802d052e002c00390d3005a08ac159929d09f6005c04f893d195d00b68698fa501e20a9c005823d0ce205ec2469233042600e409b83110c6236542838fb903be13ec6fb80b9013e441a00cc5db051e0e3c64d400f8c362652003c00f005a420400380eb0a020a5c0dc8311008a135c28284210a9a143c20084050812448400c80371f964cac1a0813d0c6201b405c804c8033001c007802d0372108426b854d080a0114204840122420a5428185050646143c18a84f9062206dc14b850101d6420413a85a113ce15a41cb807d00322d442f7813d0c6201360368caf00e6129482689b109dd0066840818d0a9a10042049121080a143c5fc804d00da01cc2528019148e0a4452140199bfa21b400c845705fe000a039c46d1bda0812036cd1d08d2014e1a391b4809b34744698caf08d2292451e818b14a501160078007005a0c440dc90810a023474075800b15de18f426b8505084201342a6850f209d00b6003800f005a0c5426188290f8a363a016c00f0a0a001c01682970016003c3cb80c70a0213e4022858d0b0a431c11a8fb90aca4104281854b0942054c9838053116a4ba44b24053828201ca022c007001e002c3cb80c7005a3f2c12982470a02050427c8311069e0d243f480450b020c540db886b05be3ffa022d109015500b6007800b0f2e031c003850109f20c44022856904a6014c2c5806d0c46186c0164053800e003c0058797018e0c4427c8501008a014c7dc83150f8a0e5c5cf81b8810b49bc2d7832b112a4482039cad90b3a1e4a036c56903c6140c98340458b5e34742c183490096011457a846915d2129c0c5898c80a71e5c00580c717f216bc2808d1d06220e1c2b4825300a6007411a831502c60622029c00b018e15a425085a10a064c1c0f1857f050a34b40ac900d08d246d2022c583009615c4058402d803a34da007c053000e00b40078fcb017616342c28235014d003e00784ff000e003c0168053008a01b42bf82350ad2192c05f831503fe00d4224836704be02940398085048902fe003802d008a15a4129406d862201b2022c02d0b06001c02285af0afa0d3c0298341101e02ec0c885eb0692009452a829507060dc42d0831501ae102c28780be8177094c0ff87e8814b) (ReplayFast.packedGroup 6 0xd1c58c804f202201040c681450502125c2ee850503be06fa020c3471632119c0208e1b1afa0ef2020c04115b207341e48e370b2e38ba0f1c1dd02420784020852d0792336c2eb8cd8800b072401487e9041e160400241c99f72072402790110056074c11986950c4609ec96b41d3805608e489a80c323650726014804f198d071668e8b1919ee00f43a6877100162c1450c839d038605ca0dfc1c91ec900a60df81c50b020d2c1a480291f71048645e89c480831b4c0f08f5b1d360104721402987120dcc2258031005200bc0ab926d204241a430f81d301f6048474582f103ce078a0f4c03d03c228641ce85db0792390a0f3c5cb080248b4293882883c7494466641e19e563db42cd8f4e83bf2c2c56c81cd08222c7a0e9c1572511073679685971ea1072679b8ec91eda390c16b83c9187d07160df8031005200bc027829b052e014440e8e8c837f3ee403f8157005e132480881ff218e112c02790a503723a3434a82970a9e186c6c38e8917fe0d5c28781bf0c6600f42f58a190386209479b8ec90f520b5c3ae859f1559070e2ed85d9162907067a38e4307963d920dfc04f03723a3414b8029005e00c40828d1d202207fc4038053953a2acc563830500a506e60188029005e20720dac30104e506a626f83d6827f050409f80591f59066e1649254832b18ac3ca4193801609345c6419180162aca0c7c5d51081062e57389c3122e2c2407f8afe831316bc18b80b7218d061613384ac81ff07ec07f417f8c7e4e1a029c63f00a501a62d784270692081c0548b64807319247f0803900d1059e005816682db2c0c577851702da26f40c28189122205fc8004189830a2c0c5888aef0a2e417c3d487ad0f121d2c9338ad1161a4bbc58984fd09b62be42948ff704ae10f47978aab05ae2e720c2cb1116062bbc0c28ca3161906165818aef09462b84255891102da1e9c2278a950abe18bc3a6416d96062bbc0b6817f83ce1d120b6cb1116062bbc28b850b15a2499c251850915c1058e505811b189d056657a82e7151d054e00f929682a33a9c754803d068d053626f8528828f335c9698cda827b1c2c59b413980e64d5a09bc7431db227d2095c56306bd041e21e851d21ad03fe258831a81ef08cc17b40f195a22c3c5888b0325d62be2075cab318162a72070c235045a00d2069c70d042a27ec6278b3d186218a418f407d80fa193462784b118dd03466198c3506de30c2063c0c7226216bc2b28563267e0e62063d32d0ac644c205fc00b03e902ee05f85af00e602ec4ba9184817f083c8c18e6104da02442f48b308177083c41882708167002c08440738a16083c1358505016602ec03940bd99560e6205dc505016616bc048820f218e0d0402e916918e2077406882388167026413840b184864b4a055d1230c46004a02ac349002a158c17d82f52156032c20e850b07c201546e74047886e18ec28b84a309260dbc4c787a70f521eb4391872f0e96459423a8541008e1dfc1ac833a814b128c28b84370926263c3d387ad0e461d2c0b691c881372eec00582e5156501f6326895280f712242488fa280e709a411d40718f0e1e1439b8f7d08a101167f68fc1047d00ee315862d15c100de18981b5199d009e222846480370ff42f84017861a093a005c017000f0a9c01d82cb237600ec01380171f4a043422790eb000e033c066800b003648044e3842d0a65009e00b8fa5021a00ec22790eb1ff6001c89a802b0016286c00d92011b96000405f8dcb1176229410c802680370004457889b239a236a00ccde311cd005e01d8017000e033c06680c5003600ac91280190c960574075800f07fe011488e925709fe00dc14b823926ad00de2659311019a00a400d802b028a013426486f90936066c27e837f06e61a540124019800e005c00d802b00320a5c8a58239006e140c0384037802e001c00d802b052e08e4378914b062200da038c025106900de6e587b10002354441a4019800e0c4401d80172622000401b90810a0a14040268d1d1032053428a8d51113e129400c88a2806f001c01d801726220c44000803700f6372c03984ff00e220648fc8cae80e74c446e5800100e620640a69107097e2f244d8927b23c101ce03988e080f7033c06685312622000404980910a0e13ec28488870382134403986291032053407091071eba402c79d85bb179101ce2348869117623a405988d4809b00a400d8145019e17cc046808f10d222941a3809b0ff9011606688588077001c014803b039200ec00b800724024c4406782a70be600ac15990d3062201140268073100218cc000880d103e28e440a407391c221ec4738847114a18ec18385e100db18b48da404d800e005c0059221097a15fc41a8001012602443dc88cf103e12d467d4045800e00a406780cd018a489400b802b0566006c37e8fa5011e0c44988800101260b4c91383e50a620ffc27b804522ea372c26e840f195e40348fc926b0bc222da022c007018a005c90080290fb2212414e403b800e00dc40287b905d620d201bc0bd002f002c4118007800e00dc00b90d301e208bc0538226806f00dc00b800721a6104c1d14037802e192c00382a70016434c0788fa51fc209bc08685b5253a1e9480881ff05c600dc3ec803b1a1a3e8c38e8201065215b419785eb0a16011497683950fbe0e6a022c4a109fe))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c35841038bb61c1a075c5d911c9034603e809b01a2034c1748b0a81a7002c5d2899681a301f406882e50136243a068c0d101362a4a068c09b121e01f404d865d0cc634547f08b050c3e186c25084cf043e2bb41668adf021a472439387210dae1cac20c8af701a22c0c7b48b09052e13fc33840d18fae451c53d8acf09fe356c4dd40c780162e9203ec09b00162aa4002865d0c8e002c552813f000a198c25084cf001609dc551406980162ac2026d157188d0016002800b032201060fa8166800b050c00587d71cb2010430583491016431c002829b00d100160a1800b0fae39640208b41055a034404d860b0b8208dc117880300fa202c1a490c7009a1c3409f81bf03f6077400281750a2e2e4c08187471cd2313a002c349218e17ac002802302a2387c0bc83471b7d010606881430016396404d81c903861f340e6807d00820d740058ab3155a362c558404182860b3406881c3005208bc0ee800b0fae39643e681cd046e087c002813f0136008c06380d31afa17c4020826b0f8200f455940418286070c0028029045e077409f8023059a08dc0208127199101060a180d1038600140208029059a08bc0ee813f01361f5c10f8237001639643e681cd018e034c6be85f102fa03ac2b1847b0b262ab2069c2cd00161f5c72c87cd039a00a41178237053607543f08319024e108c08780ea818f0434005807d1cb2163c0ea812701f60c4c0fb850d2632034c19b80c683bb002c0ee903b059907760058e590c460ab43f4858482fb002c72c87cd039a00a411b8005124a0b3408681d3024e03e409f81bf0016026c03e87d702fa077419b81df048225b410a41df80fa2d341b08c4e83bb002c70f8ab283a700a411780050fd236bc3ea41cd805208bc25e8c4483870344005813f013623440ba8517038612ac28481bf03f62f4a0e1c175001601f40e141c980161c4c61f41c38016070c13b82408387002c13b8c4e82eb002c55240d18286002c3eb8e59027e026c32e86630e06429468a861f0c36128410f8237045e0b34086914702ea07548988127066e0e0480d85d501a2070c59f8c4106c227f20e1c1db014a1b544fd892705062cf20bac10d001607140b2d1571549050e037813f001619743318703214a186c0ba829726ae44c402e83891d1a050c0b283da82eb198c25090a50e06070c09f800b038a09dc0ba8bae838b30c46268c4903e231020bac00b02ea2a920e1c3490b0a186c32e806e8207040c01e8fc282eb12c428b863d24c205843918175232d05863349260827f002c48140eb9f5a3fb47df80fb027d026e04d805b1f3a246204dc05b0a0a002c31481090136059c28187d705ee1c4c10f80eb079e396a075c00b00b6240a04dc64f0242016e04d84c500b601be0058ceb01d5016e04d800b0986016c16682d1055a3ee46c881f302c1016e04d84c30a0a016c7dc8fb7083601ba02dc4c50986141400582cb1f5a00a430f8623055628c48d9850106ce016c01d86b7073e10342168425253a012c1ec8b19051e2c7a04dc1c31f3a002c0e28ceb013507167ce81c300162acc7ce8505037e002c31481091556140c3eb802515421a1453741c38a023e74174850515ea06fc57491c70a3a1a320dfc1bf05d227120dfc00b135d05760058a6e8243002c9464071887201c2080c34b1c3d03160058a18817b16b432e861b05f502de0058cea814f3ee48988883065e02f204fc1c3211d02564498198807343ac01c407b8b623452028c193253501367d68fed0faa03ec6674041a02200a62e08025214a01045428297005101062e08025214a00a43788ae90c5a4d5c8848b1d1632467441a830b061e2a7432889c48053163485285c1004a442458c8029150a2b6419b834b15d218b402084ff138a2c7c27c88571615010656c8337163a2c7c2ac804d191e3a8490687690e2a1dac2828b0a805342942e08025221216342c38337069e153c58c8029012a010498484ff009b2c7458f8ad9191e175c38785bc8083025412c8b1d163e2b6499987690e2a0f4c1ea8c8f082213e45854029804a2c64884828d04b22c7458f8ad92666175c3b087630f561dc42fe92d3081a10442878b0b09861532002c00500520104048808d051a469a020c0050b1a0e241a5834f06e60e1419b8029000a17040129109214a119c2c380410c4620ac9768d87163203e408085dd02ae0b3c82b805103ba032c2ce81210bda078c84340418b0e0f74053825480530014756935706e60d3c1c48d87005220ac0ab88dc805300142e08025214a20d2002d011009e0014020804d000a00a4027821f214a20ac2e481d51c66161417d88490422083c1c2837307120a6c37e8281043a01ec6ec8407016d01ee34887dd0632301428684470c4e18c468e809f007a322478284af0d6a273c827404d800a00a4027804d105616141c28608809b0014808804f0083031437e829703a50016808804f214a3ee4264807f03920e141b9834906960014067931103a617c4119804124da05741ff4041812602348d98ebf0c4a187c24d8081235601340df8826800b07242c0834106960d247dc8029214a1fa407087d5000a083c2e684c900fe0e141b98041007a013c808807b03c2071497e854d0d5214dc64441c5a33e40442ee81bf9c36002c0f4407b838a153403d8505028a0662020c5cd233e) (ReplayFast.packedGroup 6 0xd4c6ac41e59232243c2338ea50f6e1ecc11c83c50692244c70f86370cae1e3c3a587851efa4abc8f08ca30a2e07942f285e3173614fa11cc90f123208f431487b9004a090419b8583068208e439280b7000a202c07b8e5b06fa23fa120c919004a241c233890f047a137431b8ea51c3e195c3c3878f0e461d2c11c82410fa20182120c5af226215948209057009e38f437e83cd08623d9a11ec0a7069613ec080890d13d612dc283840d1d3e0d5c65d4239921e242421b926483d717d40f190051215078e03081e303cf10f428e8ed125a61e9c3a8873709ca1b620f1c4fb121904b603080bd8b5a12848a58703017a04b468a8e59043e07c4119822f046e19740188d8d0c36161419b83810c1217540ed836f0daa2b2453a8d5b136904b626d914b025a136c25086410e0614ac8a585ad03b6078c0f3890905ca2a8a0f3c723086e49849248903066e0a84300913083c7145c2d68a8712022a3405284370baa3f9c07a412d955a2a5c172891281a7002c55880d3122d0186096850900c1062e0c58b1e80c302840f589c3025a002c558900501422a6c150830d00d22c24096862f15e60b9448b84d309f6186c0458b1715fe10f48fd85911f1e018458d412d814204b40f5418b81420312096c06915ce028454d862f1612002c55882a10c7e04b464a84cb0b622bcc58b8b11086e145c2a89104825b002c558806915ce028454d8b09122e045c258934f15e60eac8528b110b422c5c2a8868b15ae13f4285818a81a702841728a9a8143028458f806916123f8457980d3089e136c573865f0c3e15e416640d381422c7c7f08af3162e19040058ab100d22c2448b81e309562b9c28488671385028600580a10572034a050c0a115e601a458484a90c9e145c41681e70212245c58882f7045e08dc40e83411c3e32ba050c64f057201a4416812d03ce245c227826f014207d458882f71ef208bc11b8be5103a0d0470f8d50825b0ae400580d383ea2c4417b8f79025a034a113cebf100d03fe08a80fe843b002c5ed420ba63a0ee2103c00b0481066e5b481ce800b001406840fd81fa066a100c0c5184907fe153892483fb140451541f1846e38ca0f4c179134901a628289c300d2245c0f484cb210216e426c8af31562186c58b850115ce10dc28184f915ae2bfc10d851d09ce0a7456286c11636423c33041e983d207ae0628b1e83d301a448b89c3089e2b9c281862d15ae07a458f804b043e0c7c54180f7017e2c420f4c069122e135c27c8aff089e2b9c4e184cb210216e414c8af3138e2ac430f851d050a0b3427381ab158901a603481e782d6034c58f406980d20b9454d887903c705ac169862d1fc22bcc4eb8b1704a210dc253814b0c8a07a40f38aff0832472c398810d03c60b3414f861883d310dc39387210eaa1cac23b84790a2e2c2426a8f9d0a063abc2d085b115ae16640798b1083cf3f8457991fd09fe270a0f1c1e30c1e079c579814b0832147439681610e462a6c8e4810d059a2c5c30f85510cba16c458841e79fc2078e1748b1e83c3002c9b741df8ab2473a0eec00b1911018e02f85b700c50626317830b0f3504e62b1813909fe0622090ca290241073664a80d083931b64179874e83870b740058c2e814f029c26784d11231029e26881c3014e034e0058c7481730f1402540a789a2029c05c81010a12042448840a7801602fc06984cd097a134425081cd12fa251c2d786f1069618e40538657081a1e3c3a581c8839b034c2508324839313ec498853e81a7134426684cf01a5070e26684cf09a2034c25086330392195c3c28f7d038612f4268890b1946141c4b141c989a216a408089108387133425e84d10942070c0e485a9122107262088a5109f624c20e1c4a10822293425e84d10696387c528851712fd060e2d88f9c82fb0ce42a885a30db211cc3a88320817713e405d4167801646ca05dc0bb0b5e4d6c04d40bb82ce02ec0be869d0fc502ee05d8523085a16bc837417d817616bc0a18e6082cf16bc73041518aca162a090c05b0241050e06785f28177158c17d8563017616bc730913109f21a2205dc5630ba244843019109050a32dc27c80ba827f18f421b895e825b453c0968fed001639641ae8c1080b704fc58f829702d6016c037814302a22b1c1548fad1fda19c402c84fb24663a120a8c16b00de016c0058143037e2c4c542862b156618fc152815109f22c0458c81a70aa233cc3778767087214045744151950a0c3c585822903f6199c58084fb0d7613f45748ea1022a075a0a1cb13150a18ac0058ab3028613fc563850516020c1c0bf8b0a8287142457488351f5a3fb4282817b021a016458580991d6648cc2fc85d1226e0e8488a8b00827f016c58981031631043e2ed8b1880b705ac0378b63021e016c2d78b1f163218ec2ed8a850a022ba428281bf061e01b2087cb0b02d601bc5b1810f163e04fc1e2841102862a140a881bf1d4207ec187879b1c3a1ae40c1415182d6043c58f813f082214247598b1901ba144c27f8b00828718b40b5813f078a01bc5b18ae90a120d2c0df8ea1248207ec5038d7e827f04fc3168ad90a0e2ba209fc13f02d601bc5b18a8515b20c3c28581be827f043c56c874d0f4e13f4176410f82d601bc0058b631cb216bc1ae8cc5059a087c11b8e33021a2a140938129037e2ba407f862d1602)) (q (ReplayFast.packedGroup 6 0x342088d217242a07e470940d18cbe1874232833709f6141c280861f059a18c433185b300c2176c0688a9315ee18bc1868e0481a3176c2d08517194602c43d585b10cfe05cc56840a3a2aa0662034c06900ca197c30f810d059a198c2d08631227626d4280850709f626ec4d689b3002e0342034c065008e197c30f810d059a142404a8a8d05ca2422032c06500d2141432f861f021a0b34331913b1fee26b408a80b7033e06648b5850321d20e2c46984571bf901a605180650236141433185a109f226e499c851d052201a2051c0650a0a44ec051811b136d028e32f861f021a0b3489d8a8e80cb44ec03280a30cbe187c08682cd151d028e08b811b00ca44ec4db810d0145019633180650b660182032c4370cbe187c08682cd0bb6019454984a3014a145c480898f02920662032c047021a198c32f86310236044408e811700ca028e04a80b680cb0a844dd85db086e18b4251851719460dbc15d898f0f4e1044032877d0aa20fa42d887f8808f44ec7fb933903e608f40e280a3023627f4504817d008e28020bed3391fee07140f980a30236282489d89fd047a197c30f810d059a198c0be85b103d505f60be850313f1028e0518ff7154507160519339021a44ec7fb8505012a08e46208adf128a12ac28581c4847314140869339012a08f40f9913b1fee045c4a38239129508f605181f3021a3fdc624811b022e281404a894c814707cc3179339021a197c30e913b1fee1424280850709f6119419b80a318aa281461c8c7718d6318418684110aba1442051c65f0c3a04347fb84fb0a0e1404232850903e64ce4318861b0cc644ec55483370c5e08f462c8a09187a022c632830d087a3e4463d80a3185a1b045a582c300c508f62d080171866145c05885b1186d005e2ed862f08220a3c00b8fc883e73fdc32f861f021a0b3454340958cbe187c89d8ff7033202548b581f3003a31cc285828722f108e608b810d1fee011c4a888750331011e28b84a325a6176c06e87a708221d440239271058a13c20f5cbb30236280a04acff70129078e25583ec82bf057c00581e3095232220f1c00b02be3404547415f82be113c37a415f8c9e3a94280815e83b74614134824a83972a4c20880f5086e10f460184fb17d103d625580f4837704e4602413f8aa20be2020c00b0081034699c8060816f060c0378025122203440e5813f016e2424483818306662402068c93f01a2009448881cb016e04fc48481bb052504fe28481a503b604fc0c18f190d3103462d080d103c6242c31e8025122202dc22a41e384f206920edc025122218ac05b8061034a1e543bd875d0e9a1e9c0ed81831202009448886470c92244c48589030aa2190c2d192d308de37120edc1a5016e0094488862b0ef61d4c09f818312020b0c0ed865c827f072c4838183004a24440378fe11216244c09f84cf2672078a09fc0251222060c03789130aa23f8448589010016240c15081cb0c5624240dd813e83b7009448885a122ce244a0e5c4fd121a060c48080b7004a244428389090872002c48182a10c7e380448941838396142c0c141cb920e06940e580610306009448881db1fc21424487890b12260fbc48441cb834a060c2828eb5121e02dc01289110c5618c432393611215060e012891103d6060c0e580250b66197414b8d12830702dc01289110c56060c11c890f1fc22edc485423980c2076c0c141eb816624620edc025122213544898299043e3da20e5c1cb0307060c48c41cb814e009448886630b660184489850703d6241a0c1c0250166244205bc0251222072c0c18907016e2424053802512223f844858663122616cc0f14183816e141c48440b78306076c48c80251222244c2d1806126f6242c2d080b7047223fc18389051f3a3fb42bc890e8473009448889130306168c0f2c29700c1076e0128572839702fc48c41838306069648c8025017e24420c1c453016e00944888fe10072242c4818913039610dc2a88183120a0c2415288eb144a142c0dd4183804a24442a88437016e3fb408691570eee243c2818906816f24041828905061623fc18688eb004a244405b891513260a5c10f80611ed2244a05bc901060a241418688eb016e243c037831112060a8401289110a16154c28489090376060c2d090a5121610dc32284a308e1060e480830d11d6009448880b7121e01bc2858907034a48743b887570e52301c485937b00c23a7c2ad8912816f07944804025816e00940c189190472240407b88ff061e076a11cc0b7004a079618681db8a0a23aa05bc0b70307060c01240b79232009405d806107f2244a012c0250b6202dc012865d0c36451a05bc1e5004a018448780b7025a4a0448540b7816e2424012890f047201848e285ad1216196c21b84a30c36076c2c28723228908e611c81e58bea243c74f80b71212079448584a30576244a11cc90f016e24240f2890b094617d401285b10cea0d242e0860b013e17ac28b90411ee2013c27586fc83cb0eac01240b78e06009648787b9004a02dc75281ed09f62434489851300de079471887a725a6018205bc025123218cc05b81e502024a3a0f2c025123218a407b850911d64bfc47f402592320794012821f120e317c48786290f7202dc07b88ff122608e41ae81f1059a049c18f88ea8473018474f8a4c83cb246462f81e51216) (q (ReplayFast.packedGroup 6 0x772029c04b01c2064a023c509001620d40828569056a428c029404580ba141c25e8011128213ec01a8047024a10fc28083ad0a12002c034815b25ce06341cd8607232a033c1fd8319042e37ac02240698a0e017425e8501092e0fec14b919480bb10fc28384bd0022250427d8035008e002c1cb807f0102125c24d861f1bd604bc666404796e6127465283bf072e40840658080806b141c27d8035052e011a01ac0330069011e008843f075a46a402e81050982004421f91a9039e011a02ec02b262201a2023c011200a250421f8501075a142425e8507002a074498486c304ca04141b3825f0b6a03ba01ac56b00b900462278011067e0d2c21f83ad0a1212f428384fb08c600d40158068806b02549848265041a00d40ab81971ffe011a04ac23f04260176132805c808b00d43f792c480230cfc25e809511520044231843f075a1424283800b03a24c2488082fd0632098c78e8034802312f404a88a9069610fc1d685090016118c27d801120424b9c0228318802313ec28084bd115210fc1d68509001614bc0679051175208fc3d08010812b12f41b98b83012a0dcc1a58507087e0eb419f800b0162036c017822b04223e8c1078647066213ec18190a30a020a5c02981f501e1036e21f83ad149502c60158319226a08fa04ac3710a12141c025809507d620d204ac00b0a0e142404a8319067e10fc1d687ef0162039401a8157021606d498440b18a0e10fc1d6850904c64c2204ac373097a3f32034c23f03a101762e685f70ba1011e1b9838920d100b602e804f072d005e185813e80234c7c7e040098cc616cc33180690b62197c30f80170a0a002400880950ce10046058804700d23fdc33185b10532087c0308f69002e002472c865f0c3e0b34282802d1f72176c2d086310022140c06d866d07861ea4206875d072e0d5c2cf8559161d02c6034865f0c3e0b3400b8505001200b414c8fb90cc616c430d8503012a13e406d820303b6174204ac501002d00b62808ce6802f01a414c821f008e01847b486630b6244ec577804700c2176c32f86310cda01a414c821f008e01847b486630b62005c2d0913b012a00b2052c33d0c1902562ed844f0a0e142458187ad0e961eac33f817308b101a602680691202018489d8a8f008e025496987ab0cfe176c33185a10bf50256026850f0a2e02c45494069809a44ec547806100d2011c2a8804d002e198c2d085db012a2a3421b8777014a2a4c2818a8a812b141c54581e71a8101a602686630b622a52004c65f0c3e0b3414c8ff7016202540fb831900124942026c6630b660184034913b1fee2a947fb8663002e011c03485b10c5e038c18682bf1ed2280c2828509009a31a2071c0470bb6197c31891b481a3061403ad185095901a603485350bea011c331913b0b62040c0b640698cc616c402385a105ca02dc0348441016101a65818f69057e01961798194808f198c2d88047002e198c03285a10b4a2c32032c065008e18bc89d8b0515e20b84331865f0c6229fc2d985a10c362b0403482970d8101a603080eb1629019628086630b622b8c02386630b422c3428289bf0a062b4c1868332808f198c2d0804700ca01a42828a97053216c410f80d119fe28dc315807523a215dc683861309f233b44ba851d0f32322a03ac0d1152e01a428280470cc616c467f862b0b6634242d087550ea21e0403a894f1a0e13e44ba40d18a0201a654b804700d2141c571406995a62c14032804715c6198c2d9865f0c3e0b3409a80a10822078c05b4047808e019689d8af0808f005c33185a1086e011c14c85b30b62087c8ab80651ac635bc281806919a9019603286630b622c32032c6630b42005c14c821f086e01940348ad2812b0a6432f861f059a016433185b31fee396489d8123138e02c485787af199901a619c875f02dd019633185a1002e16c414c821f0cbe455c21b862d2276140c03291d11ac213f42858975015a34fc52b87991579019631687570eaa1d4439480751ac21e048e484fd0a1626444ba8a10808f005c0238ff700ca025403480b10cc6168432f861b22763fdc27c821b199a4ce414e86c1183a038c12440b18cc644ec7fb854d07222e42034c51d00d102564f78bb51202471c28b851d152601a627c8c0280cb005c2828047a2ae2a4a00bc65f0c3e04341668017152e01a40868047012a005c571811b137d011e03480170cbe187c08682cd041214143178065008e0b944b881c7132101a633185b3002e043432f8501227613ec056850700ca011c30f82cd01622f6460e81cb00d22402058c10d0cbe18742328337002e140489d84fb015a141c2848065008e186c31780690162044c4c589a11322258c11492eb148a256c4cf92170f761b3c49440b194ae289c5278a6511f2104421e80f480d3043432f861d08ca198c1c5819e80cb005c32f861f021a0b3430e913b17ee18bc0328ce30a12140428384fb08ca290c6908cb5015a0cdc08c830d02264ce469984110222150a032c65f0c3e0434166913b002e2fdc08d8117148602544bf401780d2019489d8adb0cc616c42d980690cbe187c08682cd0b4218c430e913b0a12140428384fb08ca0cdc0588af30392347c00b8cb281632fec5fa86c5016101a6032865f0c3e0434166866300d214ac54682c1058616cc2d88ae7057a2b82034c069021a) (ReplayFast.packedGroup 6 0x124173864f00d60804005853503260e74208808100ce004406b8b591499020602482e70c9e01ac100807f00160e7420884a907d9019602482e700fe009c0de804b043e002c032407f80920b9c28185070c9e01ac1008b5925d20252035c027037a01ac02f819280d70124173800b004e06f40258297043e01963148a6d063e0e72024c193004e06f4005880902422a1c0328a6f00d6012402f829b01020e7402580af02360274071406b801601945378027150e0c3431981210c9e18a40628081023639a43bd87870e4a047403384c900d62a84281807f0d2e195a035c1bd078a02e404e806b01c70bc400140c58016009c543830d0c66193c31484fb0a0200e49c380e280cb009c0058a87061a193c14b806100ca140408080e304fa0252032c629004e002c543830d00ca0e743ca87330e9a1dc414b80610ef61c947e981bd0096087c040811b26a20b7416392e5153e185432a81850a4a2aba032c64f052e0184013800b150e0c34281809500fe09f407140278016009c4d780270016193c0c98a870c66141428481e101c61a5c0328657231e0c2c53782970a1601843b7839c804f0b9c0138509021214145498639032602045ac80650cae1dbc0628297037604e45ab4065807a387c19b8065022313fc01c41098016142c1ce40e789f600e2070c4c31c11036e56285a9157d035e54b80f714fd034e63f8c7d25d630fa059c4c902ed02b66cc8d9a811713f401c406596c239141d0872122423df46774055a62207dc80980d6807300e47f08039008e015401c804d03062bac01c8009099e128407080b315ba2eb40a58b9c80ab00e40268055006a240202ac039009a002c02a80390012133c0268065011600d4498408b8c7e00e400484a101162b7c4c3814b02c1022e06d934f016d00e6580800b03ea00e457c8aa701a60ba4548802501ee3fbc0778c1080ab00d44a4403980aa00e4580407b8bb64b4201cc03901a62a4202ac009099e135402684c700a9019601a897880ab26e408a80b68073022c02a80650072002402684cf0ce2187c1548eb518210196073805500f63f84004804d052e028425084d521121d1c0328a4f131634fc056900080ab015458040e781162be2059cc5715ed022e02a8b01016601ec38183ab021219d4281808b01ce18b456e40e795d61d343d381111a7e039c6a6411188562bda045ccf11a36354c6a7808b0c5a18f42bd41098e0616c47ce850c816701540118b0080bf16bc591842705f60d243058563206a2d9a02ac05f01660154314800b02122a9c55d881b14f22be415282e905ee08dc1179199004a2bf40dc818680bf012c10f80b30c5201ec088800b02122be44dc8a79159a081402f85d504b2096c3e08afc80c70cdc031411180aa2aea03ec2e900f902ce07b800b02122be202ac0b315f20154154812e80ab0c444ba8aa705ee08bc10f80f7226a0aa431489b914f20ba47f6802503563a2c12c805500be2b3203dc07b15f204440598b0082231e8c03d812d13720134088813a80f704b409f814301ee08cc0a4830900f6294a0a4c07b1931050e0a189d106122d4a0a1c307061e284a09fc9b902764494096413b861e29e2097c2f701ee08bc432412d93720c34548411595d62bdc08a8adc82530ce40d9412581aa032c0d14115822a0c72091c3f5013204da08ecb2903c102f601a80a6804716b464a914b001216b42fa90a504ae048407a8d1513ae39640f88031023a202c05b8023039a01f405e812d03d207ec6a48af0824300d405b411d912a0dd480d4119a622050a074cc7101d2467c2c640bd817a26da08bc44320d9044e66c8b6f04b6320a088c009099e3eb47f682a903b608c418181d910bd042e2ea91b4820b462c52f822b103903d668a804d1f7103c6075800b052e4d6c27c81f7199a25d441d40ef8b5e002c00e8e5903e23312075c50b146501561d9805481c7002c0ee8c6e803b00740dc40e180162a9a06dc03512d5034e0058b78819f064c55940b18e362a7204ac00b1c9902060f08a8c80ff062c55985a71559019e0ac8174804f0b9c4d640199452142401384fb226a141c42387fd2622232444780190f95009e013813b025201fc22187d514bd009e1a58067046e08bc013805b014d01fe1a591a900df016c0d2406994d61764534405d857200d2009c5c50025014e0088ade809b136c0044045852e00aa01ac03505ca0ba402d8009094201142678fe1151a09dc5474045806a0b94174805b008e2a4a01ac03500162ab201ac045006a011e26a8008806b011401a804d1fc201140b5807d0cb200d4023830d001616c475a806115562aa42788aa4808f002c0238505135d011e022803502d601f42d0800b135e011c2d68aab002e0a5c0ae404782d618ec0058aa900fa168406985db0cda142c3d583f1154101160b5806e806b002c543402b8122024c06791d680233f84015801100dd00ae0058e59005608ac01a833f10e62ea2015c035069a0cfc0058e590ffe002c72c8035067e21cc008802b008d00d602280110a0212f42838fb900120a5c14a80350b6a28a40374047897a04ec0ff82ca808b1424283804b0022250428084bd00120a5c14a81210b6a1e7c01ac433073500460228367087e141c28484bd0022250427d8035024a46a4280800b00120a5c023803d00a6221c062839d1b7a)))) (q (q (ReplayFast.packedGroup 6 0x47a0a3c50f02ea065c2818159030a00f409d80890cc210e4025411f827600f40ac86e10db61d847be81df028d02be0d48159034600f42ac81970a02140c282850f0a46061c08f813b0e76038408080f1015e0c340cf41a9884206a20d1c421032e158c0d181a9a1c600da0d1c4010b95062e28180a30be2011406480cd83de0662064c0c9019a065c28185f10ac612b489086c70f1600c43e78b34808b141428185f10146062c02281998276063c7328e9909c23a42022c0451051037e0cb850502b2028c0cc85012212061425681750466037c2f8801b0b8e0354204818b0346438c0a041a39d1e3a5c2708e6281bf44241198175218e140428280a3224206a406f90e30282065474d4199832e140c28280a3027617ac28081750332067e5b1806a83333a6c01e82b90bde06347b283a501de0384080830d0e21065e2818163011201840ac81c90672140402541958bb60182051c5010a0a011c0588047021a00dc7d28fed09ae028a058c0b101c5064e1fb878a81b316bc988829b01b2201a0c8c4df0a19063e26f83be831b137c1e0418b89be06da01cc4f70071061e2908038830706c401c417d835e00e20bbc4470071041e31e81068123024465f40cf8016033a042c563010902a6155914c811b02340544117868a045a00cc703003102be3168574815302a4057412ba62204aa0bac4f9007105b628b8146813b0a8c150809c823b027c04e89390239052e14b814a82d7012c069c5070111001600280d282c70014589410f800a043a091c0050245044e00281128033001400c4069800a01a2058c0050161058600281c282bf00140c8413d800a04f20aec00502c505660028b18828f00140a34157800a3a820aac0051845052e00283f4826f001409b4149800a11a20a1c0051c3104fe0028218827700141a3411f800a047a097c0051e1504b60028868824b001469d411d800a325a08ac0051a4d04260028bfc8203001465640f7800a2f7a078c005197103be0028cda81db001466540e3800a2712070c0051459036e0028a5a81af001453540c7800a313a062c005161502fe002882e817300145be40b5800a2e62059c0051ad502960028c6e813f0014641409d800a30ba04dc00518fd02560028ac68113001456c4081800a2e2203fc00515e901f60028b3680e30014542406f800a27d2035c005153901960028ab280b70014505404b800a2ba2024c0051a210106002805a807b001458e4037800a01ba01ac5f906bd00ce01881f10919009e27e8974801f055400740259d1a159c27d8036800b193c0058027000a00d401e80a10082012401980c7004a14041748aa50d3e13e455680390bb64c32019c0410092009c01e8035000a00cc327844f138e2b7c7138aed14f647340868d511fda0c1c55e4041807a00d40028033017e01044e38b02807b00d401380bf007a01040788b02807b00d401380ef0176031a01ac035007a012601382f7045e08dc0058e590b42387c1a0881d00fa009201ec03d0a6a01240028633006618a432b878906fa0c9453b403d8a6a00f4024c00502bd00f601a800b0c9e009c0198e5905ee08dc117803d0682387c0028049154a26dc53b82e9030635447f783071571012600580350c9e009c72c82f7046e08bc01e83411c3e0c9201ecd8d103a06fc0124035804e02fc020803501d626f201ac0bf006600145778a7d0c520c3c5db4005804e002c0198e59017e193c3148035000a010453e844f09922b84257803d0092168494e829b01d604944de87e125fe433445483791741012601a8005004e02fc020844f15c212bc8ef878700162aac31c803314fa18a48c792ff060e26f47f78abe807b00d40028027017e01042278ae1095e00cc53e800b155614d4314803d161e477c8ee8787157e4bfc04c89bc800b001401e802700160bdc1178237006a3964024844f003a03bc40e87e91056027c1b38f39074240342578ae514c62b8a024c03d0016009410e82e9096a2ab42f0900c800b002c0138633006a14d4019864f0c5201240b582e9096a29bc55680050b4216bc32b80a10f0e176c97f900b135e13fc63140498ac6002c01382f7045e39643e68237006a060c227801d01de20743f48cc9014202941b38f39016a0e8401c85131fb62b240448ae2806b009c01980350092031c53d8b0501de02842ed8205061e0c1c4dd8fef1579012605d800b0066304401380330016141417b822f046e39642808fed021a0124103802501360ba425985a112da03b2024c0bb003a20743f4836711be35f437b80e0806b00cc013800b017e010458185030a0a03c427c8c110096076c7424033804e002c05f80f70082208c00e8105006a13241b3804900662c0c28185050166012c45482850552105a024c02701ee0a5c94c4033804e03dc05f8041089e2b84257800b006a0a5c0508823020a00cc55586392316007432b878d0cfe4aa458785f908d601c45688039031e05ca01ac02701ee02fc01a829702d900d601380f7017e2bbc020844f15c200740058aab0c52140c28284d701e2012c4de8893050a13e40cc8039021a0b244ef91cd0356036a013c00b0c5200d401381bd00920b9c480807f009601940358a9309ae064c4048285052a140427c803913be2a2440383130842153428785230dda314c3e0803d195d01ae032827500fe) (ReplayFast.packedGroup 6 0x46341f08052811b0a5c0348003063101a686992690185017e030805f052e057c1698eb7006d017e05d829705523eb47f68059246605ec189841680ab18fc08791b48083014400c403f801602c402a40298082029a013c00501c5006631786670dc6002c02a40159f5a07940358015007a0014071862f061a1d343d39149062200fa00ac297025600460b1815902060182001c0170002006415c80b100320ae409b800b0c5e004401380010032005415c85af053600a40468002804f0064000800b002a01a415c81370c5e017c008c05100210056030800b011e006415c81370c5e000403881890ef61ca47e98093004e00f402a821f0446058c00a83371fb2012a049c17500e2023c00c8091007a009e2ec802681230ae409b862f0122087c1118163002a0cdc07180c510ae022c04440918c5e0042047c019000201a615c80b0804f009c01fc63f00c9009e00c82b9026e18bc8da401980ea000400c8159004e18ec036804a804f06540ac4019807e0364034803f00d600040138159011e01d40b185510a361e043aa80190095023e0ac81630aa2146c35e804b00e201d4062808902ae1e6c51083390d72381c10f912f021a075c29e821480d3000405d850302c6146c0ba80a300a701d43cd8729009610e40b78088807f01ac01e8053000200fc28d81590c76178403a91b4807f0aa400080bb00be16bc0c880291f7e060c0f8401981e60222009c06b02920c3400980e101b6035c034817280231b7c02a40018016006400081ed0b5e2124378803f0c46159c02c81fd01f24b5c0ea4001a00a00442848075200a023c0b181590aa218ac049821f0cce1aec04e883d0002140428480110a0e401404d8b39059e043409a80910349026e25e85090022141c802843f0135027680284bd0a120044283843f066e140404dd1a92252069408680918122038a049c501011e40140b181590aa210fc70383372352069480284bd0a12058c0ac85510c56141c0089129021a199c6e986bb0d7a02460ab84950189023e80281630c56141c00880510a12020e044807100930c7c07140198a024014008815900321424024807580e20c3c07140498c76058c31580e7032a326c28980c480334014024810d0022002c00c834b0a1204dc035862f0dbe015410f858b02a2159c03282e5034a481c0724055858e0a840324049a00a00dc25e912900221424802833703da113c09b816302b24a746fa4035821e4dd2017c5af005100ae1d28112802f142c00b850500160444284804b0c5a00bc0308065018a022431f8513082200d425881a51fde056403581950055005e00281bb0a1600bc0b185050092088c1858017011214240258e270251014e89a812c809301ac7f78036802f141401b8fef001600bc0b1862b02b20124243863b02220314029806b0616144c64d8595002d014e2828005018a095c028823b1dd21324787853d0a723c3478881f7118501260ac80371fde058c017929d002e01aa022c4030f1500d628980dd02b100be002807080570c2c64d40058a0a044401780050156448c0498034800b0a5c01e850b000a02cc0158311013500ae07783a50a2601140b185530c5618fc0248617241e1cf43d68b8a800b142c017804502c600ac01e85d9000a03b41d2916317ba1fc408a876500221d4c392814315be468c7ec821f021a0b14897806a800b00f42ec804502c6154c315851325d6014c0788011020210e40028259179d001628985f506060a7c15791050c7e0012029d2eb0bea10f431e816d0f4e1d8c3be8b6b1e4900ae2fa802f224600ac01ac62306bd00be062804502c618ac0d08297001600bc0358035007a154c285803d0a26001431f82a100924bac2ec8d2b111a1e9c078873700224e0c080404981de0e9486b8107087204940088048806b0a5c02281631326087c0ac8f6900c100be0058297035a068404780c1006a142c289803d000a2e2c3d38737270641ac01783a509d23ed49c08053022901160888159187600f42858efd011100be07880110201007e283850b226a0aa406280e3009603fc0d28fad020a3fb40a7821f05de007c0b1803d04b2176494e83c6803f0c4c18180fb24f1000e17881570005003e0cb80af02ea007c007931101921f12007c197005e08cc035862f0a0a007c11a822d085e05d405780a300aa037c280804b199210e403a8149001e186c0418584801f02bc00f842f00aa037c0008197005e08b411a8cc90a0a08cc281807502ea14040258439033600f4035821f0146152c2a385f10276003c0668044801f05642ac862f0da2050424c800f0c76047404e86790db60b7203ac2b7044d0156057819702ea140c0c78505003e00bc11a842f0146160c1bb85010a8e015411380fd102e023c08c819880ab007c0cb85470a020e341c8802f046605d40578505031649544b48140805f007c217819702ea02bc281850503a2151c01780550ad2201c099818a80ab00bc1a7838326123f2c048402fa2120e0c00a401f80ea01540e8850102ea02bc2828503014620a401785ed003e0222017c175015e032200fc03d031e04ec1d28e910266007c01780a9028901d614a805503a202bc4034055832e08cc0908197046601ac10f80af0a06141405190e30a0205d4287814700aa058403a811e80ab08cc0a4850f043e0b4c15082c700aa)) (q (ReplayFast.packedGroup 6 0x24267804d1fda3eb402c800310be0c0c6738fb9016e3f8400687cf03b6032c2758db90b620db403c81cd0b261fca001c001009a3eb47dc80b71fc20034001817d029a003a001cfed024e0aa47d6800d06063f0400181db1f5900460008009099e013400680231d6a16cc14d82970c3e186c68a867100e60044189820b0131004600085b31a2a396414b80331d6a187c00484cf009a008c338905118863f840068ccd01ea187405b89d720ba00e4007c00500f1001e00080070012133c7f0800d155205945514003800244d43f485b1000500360238000800b14742898aec8007431c40980988003005c001800d00220a5c002800f06960564000926f003204ec00a8feb0042000c000834b003200f42ac850706ae18ec2d0859f0eb61d743b98012802b004414b800300020034007834b003204ec2f5850702b218ec00a80e6802701ac317800300621424009874c803302148634017802e000c0068011052e17ac0688e2a802f00440068003002e38ac14287c0802f00340088297001e000c28381590276005c0738002802f00f400180010c7604bc00a8117074227c200ac00300020534097803d000a01ac0c680171ec60c3418283a5004e027a008c00d002216bc008800d0006001400a834b0006141c3518feb017600042c68585218e039c7de8509004a00f40c6812f029a3d840158f3e802b000c2d080150032161431080bd08c900661a58002802b000c284801502a63c4c3784015982e000a008c0030a020044006800306961684863813b0bd6007a008c003001a141c0028001002a00442ea813b1c561f040429121201241c40738193005200b2008c005001a000c00885eb1c56000400a80850ac600648388d2c8033000c2838db9001a17ac7158c21000a3a3480485630696000447b804f01ce011417a801b001603541cb81690112010c05340118006056431d800d000a004428080191c5641cc3e04019803a000a008c003001a00140088e2b0a02048c00181590c760062008c003001a00140088501003f056400280030c760076091801981ce005e0018001025e053429d4011a012000c1a585070002448428080e7025e05340c98f6b1e8a39041e68010802b000c006834b218e17ac09d858d0006141c00290091afa31c41de81c1011100460698002801b0044001845302d60a5c038800500a2428c2848048800b000c22780368007056400c85db0c76000c006807100960c1c03640038006005c04a40038096025400680190bea000c01b89c71c4e01fc0028fed021a10dc1d4800d00e90016002806a801b0014035800d16c6058a006c0190bea003400780c4801b012c006808906720064208807702b100360458503002a142c04a80e30096069c18480c50a26003200ac019000a01ac2fa8503003e022a002c01d012a0014186802e800b0014317800b0032005402a815c802b00d431786670dc6057c15082c7043e005201ac041007e001431782b9026e02d4001913d00690106025801d012a09d402082b90006019a020c03f086e001406284a313ee038a01fc03f003217d4007403f8016007400c85f500ca0b9404a81a50006271a00ec00501c60074182862f0f2a1bac3658174803b0014317801d0016006406d80530149007631783050e9a1e9c01f800b003900fe0058019000a00fc182862f00aa016a01fc62f0032002c01f803d0bb2010201fc0190016046c341803f000a14d4048807080a701ec0ac403f800a18bc18280190cce1b8c3cd87290f2a1bac3a687a7057200fc10f80530112104402b816301c6088411280b1009602fc380816f019e025c308843b20b64dd428c85df010d015e18280050c5e006402e828d2612015c66f871880bb18bc18287950dd609646aa4053800a038c31783050f2a1cd40258759011501069688064806b001415c80b9027a4594040402f81c6001601780050a0a18bc0628095060a002c032817f022100be00b80190bea002c608401d803200d4063401980c2007414b8019026e0104017821f1a3a1b7c01f4019808200bc10f801d00c20a5c11d8e8d0376142c2d7814b01d21a6c08680188083007403082970082014c00b813680a7007403082970082000c084802f1a3a08ec05d8bb715250106030801d052e01f4017821f1a3a010411d85af02720c5c2b190c700de018c07b404182b2018400e814b052e347401e8155091e1212017c061008200bc03082970082000c00e806b00e20c2c028805d00320694086800b0992181418c4041803a01ac030829700e20c2c02980bb01460102029c07f003a01ac030829700e20c2c68e8bb701890076030805f003a014c168810d009603148ab807e80a7018414b800b1cb200cc029822f046e207401b405380c2017c00e82970a36012c03880c500fe455c5db810d060e3fb404a401d806e0a5c001801d0992014c2d7816703a5014e2648297000601a48d98053059613d41b3851f02b60c62029c297000601a48d980eb027e058c264801d043e123402986250c3e0b2441b847f02b21f1c2a888c31c1e0e7a029c297043e03ac28d8053084e020a029c29701d60b3481a8fdf042604c4919810d000604fc28d84c9011a03540ad819d115207bc0fb837302b218ec029808b02ee00e4996810b0b99014e14b848d0a36058c0298d430baa29740624053852e) (q (ReplayFast.packedGroup 3 0x5c1c9837b000a3ac4009800702e206046d48db10b36369a003c0ad02f23924727859b1c9500160868001002202847f080170b62003412b804d13ae000c0038009099e00ec00a80050222003c58289c90c7e3702007c00104ae013405b8009002e0e4c00880a11fc2275c001800703d20e3400a90510be2003c2ed8e28802f00047f0800d002a00140088257009a275c00190510be2333405b865d039a03d430e800f20ba00e49378592802b00047f08257009a275c0088003199a02dc00a80f500f10056000801104ae3f8402689d70006333405b8009072601e2009caf122be2c12007c0011fc21fca001c0010552) (ReplayFast.packedGroup 1 0x8003009a0482001c00b00020034004804d016e12847f089d704ae004400190510be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35525 : (runProg 6 (evenMask 217) (s35525,get4 s35525 0) p35525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h80 h84 h94 h96 h100 h110 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s35525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4124 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,Z4959,Z780,Z780⟩,⟨(R u71 Z2018 71),Z5391,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2910,Z6912,Z2910,Z2910⟩⟩,⟨⟨(R Z188 u84 84),Z4524,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1101 u54 54),(R (R Z5069 u20 20) u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2223,Z5539,Z2223,Z2223⟩,⟨Z3337,Z7094,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4752 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1487 95),(R (R Z5170 u20 20) u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5775,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3645,(R Z7481 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u28 Z560 28),Z4872,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1855 100),Z5278,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2596,Z6697,Z2596,Z2596⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4166 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z5003,Z873,Z873⟩,⟨(R u100 Z2061 100),Z5412,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2961 121),(R Z6941 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,Z4576,Z269,Z269⟩,⟨(R u57 Z1239 57),(R (R Z5091 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5584,Z2242,Z2242⟩,⟨Z3390,(R Z7195 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z467,Z4774,Z467,Z467⟩,⟨(R u1 Z1672 1),Z5193,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,(R Z5797 u115 115),Z2429,Z2429⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨Z599,(R Z4895 u115 115),Z599,Z599⟩,⟨Z1871,(R Z5303 u115 115),Z1871,Z1871⟩,⟨Z2666,Z6747,Z2666,Z2666⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4236 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5022,Z915,Z915⟩,⟨(R u121 Z2115 121),Z5464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z7035,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4628,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1300 28),(R (R (R Z5110 u20 20) u84 84) u115 115),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2272,Z5729,Z2272,Z2272⟩,⟨Z3472,Z7287,Z3472,Z3472⟩⟩,⟨⟨Z489,Z4796,Z489,Z489⟩,⟨(R u100 Z1741 100),Z5214,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5819,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3754,Z7686,Z3754,Z3754⟩⟩,⟨⟨Z654,(R (R Z4917 u20 20) u84 84),Z654,Z654⟩,⟨Z1922,Z5331,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z6798,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3990⟩⟩,⟨⟨⟨Z88,Z4298,Z88,Z88⟩,⟨Z1046,Z5045,Z1046,Z1046⟩,⟨(R u110 Z2175 110),(R Z5483 u115 115),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7065,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4704 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1387,(R (R Z5151 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2310,Z5755,Z2310,Z2310⟩,⟨Z3568,Z7392,Z3568,Z3568⟩⟩,⟨⟨Z540,Z4853,Z540,Z540⟩,⟨(R Z1790 u36 36),Z5258,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2525 57),(R Z5843 u115 115),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3801,Z7840,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z707 7),Z4938,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1973 u118 118),Z5373,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u63 Z2836 63),Z6884,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4132 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4963,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z5395,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6920,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5074 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2228,Z5545,Z2228,Z2228⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4758 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R (R Z5175 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5780 u115 115),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3661,(R Z7488 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u28 Z565 28),Z4877,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1859 100),Z5283,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2610 u122 122),(R Z6716 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z5008,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z2069 100),Z5423,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6956,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,Z4594,Z294,Z294⟩,⟨(R u121 Z1268 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z5712 u115 115),Z2248,Z2248⟩,⟨Z3425,(R Z7201 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z476,(R Z4779 u115 115),Z476,Z476⟩,⟨(R u65 Z1695 65),Z5199,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),(R Z5802 u115 115),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3713,Z7624,Z3713,Z3713⟩⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨Z1894,Z5313,Z1894,Z1894⟩,⟨Z2677,Z6757,Z2677,Z2677⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z5027,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2123 121),(R Z5468 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z7040,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1322,(R (R Z5138 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u100 Z2277 100),Z5735,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3501,Z7292,Z3501,Z3501⟩⟩,⟨⟨Z493,Z4805,Z493,Z493⟩,⟨(R u100 Z1750 100),Z5218,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2485,Z5824,Z2485,Z2485⟩,⟨Z3760,Z7821,Z3760,Z3760⟩⟩,⟨⟨Z660,Z4922,Z660,Z660⟩,⟨Z1928,Z5336,Z1928,Z1928⟩,⟨Z2764,Z6823,Z2764,Z2764⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4308,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5052,Z1067,Z1067⟩,⟨Z2194,Z5488,Z2194,Z2194⟩,⟨(R u63 Z3228 63),(R Z7069 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4724,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u28 Z1404 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5759,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3583,(R Z7398 u80 80),Z3583,Z3583⟩⟩,⟨⟨Z545,Z4859,Z545,Z545⟩,⟨(R u100 Z1796 100),Z5262,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3808,Z7846,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1986 7),(R Z5377 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,Z6888,Z2854,Z2854⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4148 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4970,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2044,Z5400,Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z6927,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4554,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5080 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,Z5549,Z2234,Z2234⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩,⟨⟨Z450,(R (R Z4762 u20 20) u84 84),Z450,Z450⟩,⟨(R u96 (R u95 Z1580 95) 96),(R (R Z5180 u20 20) u84 84),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2402,Z5786,Z2402,Z2402⟩,⟨Z3672,Z7498,Z3672,Z3672⟩⟩,⟨⟨Z581,(R Z4884 u115 115),Z581,Z581⟩,⟨(R u100 Z1863 100),Z5290,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2616,Z6731,Z2616,Z2616⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5013,Z907,Z907⟩,⟨(R u100 Z2075 100),Z5454,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨Z298,(R Z4602 u115 115),Z298,Z298⟩,⟨(R u121 Z1276 121),(R (R Z5099 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z5718,Z2255,Z2255⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩,⟨⟨Z480,Z4788,Z480,Z480⟩,⟨(R u65 Z1703 65),(R Z5203 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),(R Z5807 u115 115),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3722,Z7628,Z3722,Z3722⟩⟩,⟨⟨Z644,(R (R Z4907 u20 20) u84 84),Z644,Z644⟩,⟨Z1900,Z5320,Z1900,Z1900⟩,⟨(R u100 Z2706 100),Z6763,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5032,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2131,Z5473,Z2131,Z2131⟩,⟨(R u28 Z3080 28),Z7054,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z327 71),Z4658,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5142 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2283 100),Z5741,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3519,(R Z7299 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z518,Z4810,Z518,Z518⟩,⟨Z1757,Z5225,Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z5830 u115 115),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,Z7826,Z3776,Z3776⟩⟩,⟨⟨(R Z675 u46 46),Z4929,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5364,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6868,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R (R Z5059 u20 20) u84 84),Z1074,Z1074⟩,⟨Z2204,(R Z5494 u115 115),Z2204,Z2204⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7076 u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4737,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1447,(R (R (R Z5160 u20 20) u84 84) u115 115),Z1447,Z1447⟩,⟨(R u110 Z2330 110),Z5765,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3595,(R Z7428 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u28 Z549 28),(R Z4863 u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1847 100),Z5268,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2563,(R Z5855 u115 115),Z2563,Z2563⟩,⟨Z3827,Z7850,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z746 71),Z4948,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),Z5382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2876 u87 87) u115 115) u127 127),Z6895,(R (R (R Z2876 u87 87) u115 115) u127 127),(R (R (R Z2876 u87 87) u115 115) u127 127)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4156 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4974 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u36 36),Z5406,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6934 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z265,Z4564,Z265,Z265⟩,⟨(R u88 Z1224 88),(R (R Z5084 u20 20) u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2238,Z5564,Z2238,Z2238⟩,⟨Z3384,Z7171,Z3384,Z3384⟩⟩,⟨⟨Z457,(R (R Z4766 u20 20) u84 84),Z457,Z457⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R (R Z5185 u20 20) u84 84) u115 115),(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,⟨(R u63 Z2409 63),Z5792,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3690,Z7545,Z3690,Z3690⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4889 u115 115),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u100 Z1867 100),Z5296,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2629,Z6735,Z2629,Z2629⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4200,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z911 u84 84),Z5017,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5459 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7024,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4614,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1288,(R (R Z5106 u20 20) u84 84),Z1288,Z1288⟩,⟨(R Z2267 u36 36),Z5723,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3456,Z7278,Z3456,Z3456⟩⟩,⟨⟨Z485,Z4792,Z485,Z485⟩,⟨Z1729,Z5208,Z1729,Z1729⟩,⟨Z2461,Z5812,Z2461,Z2461⟩,⟨Z3737,Z7675,Z3737,Z3737⟩⟩,⟨⟨Z650,(R (R Z4913 u20 20) u84 84),Z650,Z650⟩,⟨Z1914,Z5324,Z1914,Z1914⟩,⟨Z2731,(R Z6789 u80 80),Z2731,Z2731⟩,(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4284,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5038,Z1023,Z1023⟩,⟨(R Z2157 u46 46),Z5478,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3105,Z7061,Z3105,Z3105⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R u95 Z1379 95),(R (R Z5146 u20 20) u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2287,Z5748,Z2287,Z2287⟩,⟨Z3534,(R Z7303 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z525,Z4819,Z525,Z525⟩,⟨Z1779,(R Z5230 u115 115),Z1779,Z1779⟩,⟨(R u57 Z2518 57),(R Z5838 u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,Z7831,Z3783,Z3783⟩⟩,⟨⟨(R u110 Z685 110),Z4933,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u110 Z1952 110),(R Z5368 u115 115),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u63 Z2827 63),Z6879,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4032 u115 115)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4408,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R (R Z5065 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2213,(R Z5501 u115 115),Z2213,Z2213⟩,⟨Z3321,(R Z7081 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4746 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5166 u20 20) u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5770,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3632,(R Z7471 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u28 Z554 28),Z4868,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1851 100),(R Z5272 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2585 u54 54),(R Z5866 u115 115),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3831⟩,⟨⟨Z762,Z4955,Z762,Z762⟩,⟨(R u71 Z2010 71),Z5386,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6899,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4126 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4960,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2019 71),(R Z5392 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u88 Z2911 88),(R Z6917 u80 80),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z194,Z4526,Z194,Z194⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5070 u20 20) u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2224,Z5540,Z2224,Z2224⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4753 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5172 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5776,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3647,(R Z7483 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u28 Z562 28),Z4873,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1856 100),Z5279,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2602,Z6705,Z2602,Z2602⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4168 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5004,Z882,Z882⟩,⟨(R u100 Z2062 100),Z5413,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2962 121),(R Z6942 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4580,Z270,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5092 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5708,Z2243,Z2243⟩,⟨Z3413,(R Z7198 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z469,Z4775,Z469,Z469⟩,⟨(R u65 Z1689 65),Z5194,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z5798,Z2432,Z2432⟩,⟨Z3708,Z7615,Z3708,Z3708⟩⟩,⟨⟨Z602,(R Z4896 u115 115),Z602,Z602⟩,⟨Z1874,(R Z5305 u115 115),Z1874,Z1874⟩,⟨Z2667,(R Z6749 u80 80),Z2667,Z2667⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R Z5024 u115 115),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u121 Z2117 121),Z5465,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z7036,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4632 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1302 28),(R (R Z5111 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2273 100),Z5730,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3491,Z7288,Z3491,Z3491⟩⟩,⟨⟨Z490,Z4797,Z490,Z490⟩,⟨Z1744,Z5215,Z1744,Z1744⟩,⟨(R (R Z2478 u46 46) u64 64),Z5820,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩,⟨⟨Z655,(R (R Z4918 u20 20) u84 84),Z655,Z655⟩,⟨Z1923,Z5333,Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z6811,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4300,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5047 u115 115),Z1054,Z1054⟩,⟨(R u110 Z2180 110),Z5484,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7066,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4712,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u92 92),(R (R (R Z5152 u20 20) u84 84) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2313,(R Z5756 u115 115),Z2313,Z2313⟩,⟨Z3570,Z7393,Z3570,Z3570⟩⟩,⟨⟨Z541,(R Z4854 u115 115),Z541,Z541⟩,⟨Z1791,Z5259,Z1791,Z1791⟩,⟨(R u121 Z2538 121),(R Z5844 u115 115),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3803,Z7841,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z710 7),Z4941,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1977,Z5374,Z1977,Z1977⟩,⟨(R u63 Z2842 63),Z6885,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4134 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4964,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2024,Z5397,Z2024,Z2024⟩,⟨(R u57 Z2933 57),Z6924,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4544,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1114 88),(R (R Z5077 u20 20) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2230,(R Z5546 u115 115),Z2230,Z2230⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R Z4759 u20 20) u84 84),Z436,Z436⟩,⟨(R u62 Z1518 62),(R (R Z5176 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5781 u115 115),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3663,Z7493,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z566 28),(R Z4878 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1860 100),Z5285,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6723,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4178 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,Z5009,Z895,Z895⟩,⟨Z2070,Z5424,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6967,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,Z4595,Z295,Z295⟩,⟨(R u121 Z1270 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,Z5713,Z2249,Z2249⟩,⟨Z3427,Z7207,Z3427,Z3427⟩⟩,⟨⟨Z477,Z4780,Z477,Z477⟩,⟨(R u65 Z1698 65),Z5200,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,Z5803,Z2449,Z2449⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩,⟨⟨Z625,(R (R Z4904 u20 20) u84 84),Z625,Z625⟩,⟨Z1895,Z5316,Z1895,Z1895⟩,⟨(R Z2687 u36 36),Z6760,(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),Z5029,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2125 121),Z5469,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z7046,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4652,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5139 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2278,Z5736,Z2278,Z2278⟩,⟨Z3503,(R Z7293 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨(R u100 Z1752 100),Z5219,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u110 Z2491 110),Z5826,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩,⟨⟨Z663,Z4923,Z663,Z663⟩,⟨Z1931,Z5337,Z1931,Z1931⟩,⟨(R (R Z2766 u118 118) u125 125),Z6857,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4332,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u87 87),Z5054,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2196,(R Z5489 u115 115),Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7070 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4733 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1410 28),(R (R Z5157 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7403 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z546,Z4860,Z546,Z546⟩,⟨Z1802,(R Z5263 u115 115),Z1802,Z1802⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,Z7847,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z723 7),Z4945,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1987 7),Z5378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2873 u87 87) u115 115) u127 127),Z6889,(R (R (R Z2873 u87 87) u115 115) u127 127),(R (R (R Z2873 u87 87) u115 115) u127 127)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4150 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4971,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2050,Z5401,Z2050,Z2050⟩,⟨(R u57 Z2945 57),Z6928,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4556,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5081 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2235,Z5552,Z2235,Z2235⟩,⟨Z3376,Z7167,Z3376,Z3376⟩⟩,⟨⟨Z452,(R (R (R Z4763 u20 20) u84 84) u115 115),Z452,Z452⟩,⟨(R u96 (R u95 Z1582 95) 96),(R (R Z5181 u20 20) u84 84),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u63 Z2404 63),Z5789,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3675,Z7504,Z3675,Z3675⟩⟩,⟨⟨Z587,Z4885,Z587,Z587⟩,⟨(R u100 Z1864 100),Z5292,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2619,Z6732,Z2619,Z2619⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4183 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨Z2080,Z5455,Z2080,Z2080⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6978,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4604 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z5719,Z2258,Z2258⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩,⟨⟨Z481,Z4789,Z481,Z481⟩,⟨(R u65 Z1704 65),Z5204,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u127 127),(R Z5808 u115 115),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3732,Z7630,Z3732,Z3732⟩⟩,⟨⟨Z646,(R (R Z4910 u20 20) u84 84),Z646,Z646⟩,⟨Z1903,Z5321,Z1903,Z1903⟩,⟨(R u100 Z2709 100),(R Z6764 u80 80),(R u100 Z2709 100),(R u100 Z2709 100)⟩,(R (R Z3977 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z5034,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z2136,Z5475,Z2136,Z2136⟩,⟨(R u28 Z3081 28),Z7055,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z329 71),Z4660,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R (R Z5143 u20 20) u84 84) u115 115),Z1341,Z1341⟩,⟨Z2284,(R Z5743 u115 115),Z2284,Z2284⟩,⟨Z3521,(R Z7300 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z519,Z4811,Z519,Z519⟩,⟨Z1758,Z5227,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z5832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,Z7827,Z3778,Z3778⟩⟩,⟨⟨(R Z676 u46 46),Z4930,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5365,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6869,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4024⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4384,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),(R (R Z5062 u20 20) u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2207,Z5495,Z2207,Z2207⟩,⟨Z3317,(R Z7077 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z387,Z4742,Z387,Z387⟩,⟨Z1455,(R (R Z5162 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2332,Z5766,Z2332,Z2332⟩,⟨Z3596,(R Z7464 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z551,Z4864,Z551,Z551⟩,⟨(R u100 Z1848 100),Z5269,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2576,Z5858,Z2576,Z2576⟩,⟨Z3828,Z7851,Z3828,Z3828⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4949,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u7 Z1995 7),Z5383,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2877 u87 87) u115 115) u127 127),Z6896,(R (R (R Z2877 u87 87) u115 115) u127 127),(R (R (R Z2877 u87 87) u115 115) u127 127)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4160 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4975,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u36 36),(R Z5408 u115 115),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),(R Z6938 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z266,Z4568,Z266,Z266⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5085 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2239,Z5569,Z2239,Z2239⟩,⟨Z3385,Z7172,Z3385,Z3385⟩⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨Z1659,(R (R Z5187 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u63 Z2411 63),Z5793,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3691,Z7554,Z3691,Z3691⟩⟩,⟨⟨(R Z596 u92 92),Z4891,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1868 100),(R Z5298 u115 115),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z912 u84 84),Z5018,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u57 Z2091 57),Z5460,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7031,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z312 7),Z4616,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z1291 28),(R (R Z5107 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2268 u36 36),Z5725,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩,⟨⟨Z486,Z4793,Z486,Z486⟩,⟨(R Z1735 u36 36),Z5211,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,Z5814,Z2463,Z2463⟩,⟨Z3738,Z7682,Z3738,Z3738⟩⟩,⟨⟨Z651,(R (R Z4914 u20 20) u84 84),Z651,Z651⟩,⟨Z1919,Z5325,Z1919,Z1919⟩,⟨Z2735,(R Z6790 u80 80),Z2735,Z2735⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4288,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R Z2159 u46 46),Z5479,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7062,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5148 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u100 Z2288 100),Z5750,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3563,(R Z7304 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z526,(R Z4821 u115 115),Z526,Z526⟩,⟨(R Z1787 u36 36),Z5231,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2521 57),Z5839,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3786,Z7832,Z3786,Z3786⟩⟩,⟨⟨(R u110 Z687 110),Z4934,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u110 Z1955 110),Z5369,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z2830 63),Z6881,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4416,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1084,(R (R Z5066 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2217,Z5503,Z2217,Z2217⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),Z4748,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u61 61),(R (R (R Z5167 u20 20) u84 84) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5771,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3633,(R Z7472 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z555,Z4869,Z555,Z555⟩,⟨(R u100 Z1852 100),Z5273,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2586 u54 54),Z5869,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3833⟩,⟨⟨Z771,Z4956,Z771,Z771⟩,⟨(R u71 Z2012 71),Z5387,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6900,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4961 u115 115),Z811,Z811⟩,⟨(R u71 Z2021 71),Z5393,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u88 Z2914 88),Z6918,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4528,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1103 88),(R (R Z5071 u20 20) u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2225,Z5542,Z2225,Z2225⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4754 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1507 62),(R (R (R Z5173 u20 20) u84 84) u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5777,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3649,(R Z7484 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u28 Z563 28),Z4874,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1857 100),Z5281,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6713,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4170 u20 20) u84 84) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z5006,Z884,Z884⟩,⟨(R u100 Z2067 100),Z5415,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2963 121),(R Z6943 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4584,Z290,Z290⟩,⟨(R u57 Z1248 57),(R (R Z5093 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5710,Z2245,Z2245⟩,⟨Z3422,(R Z7199 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z470,Z4776,Z470,Z470⟩,⟨(R u65 Z1692 65),Z5197,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,Z5799,Z2434,Z2434⟩,⟨Z3710,Z7621,Z3710,Z3710⟩⟩,⟨⟨Z605,Z4898,Z605,Z605⟩,⟨Z1879,Z5308,Z1879,Z1879⟩,⟨Z2668,Z6750,Z2668,Z2668⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5025,Z935,Z935⟩,⟨(R u121 Z2119 121),Z5466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z7038 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4636,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1305,(R (R Z5112 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2274,(R Z5733 u115 115),Z2274,Z2274⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩,⟨⟨Z491,Z4803,Z491,Z491⟩,⟨Z1746,Z5216,Z1746,Z1746⟩,⟨(R (R Z2480 u46 46) u64 64),Z5821,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3758,Z7816,Z3758,Z3758⟩⟩,⟨⟨Z657,(R (R Z4919 u20 20) u84 84),Z657,Z657⟩,⟨Z1924,Z5334,Z1924,Z1924⟩,⟨Z2758,Z6815,Z2758,Z2758⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4304,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R Z5048 u115 115),Z1056,Z1056⟩,⟨(R Z2186 u122 122),Z5485,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3190 62),Z7067,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4714,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1397 28),(R (R Z5153 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5757,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3581,Z7396,Z3581,Z3581⟩⟩,⟨⟨Z543,Z4855,Z543,Z543⟩,⟨(R u100 Z1792 100),Z5260,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2541 121),(R Z5845 u115 115),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3805,Z7842,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z714 7),Z4942,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1981 7),Z5375,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2843 63),(R Z6886 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4136 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4968,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z5398 u115 115),Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z6925,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4546,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5078 u20 20) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2232,Z5547,Z2232,Z2232⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R Z4760 u20 20) u84 84),Z440,Z440⟩,⟨(R u62 Z1519 62),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u110 Z2396 110),Z5783,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3670,Z7496,Z3670,Z3670⟩⟩,⟨⟨Z574,Z4881,Z574,Z574⟩,⟨(R u100 Z1861 100),Z5286,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6725,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4180 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z5010,Z897,Z897⟩,⟨(R u100 Z2073 100),Z5428,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6969,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,Z4596,Z296,Z296⟩,⟨(R u121 Z1271 121),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z5715,Z2252,Z2252⟩,⟨Z3428,Z7212,Z3428,Z3428⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨(R u65 Z1700 65),Z5201,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u127 127),Z5804,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3718,Z7626,Z3718,Z3718⟩⟩,⟨⟨Z631,(R (R Z4905 u20 20) u84 84),Z631,Z631⟩,⟨Z1897,Z5317,Z1897,Z1897⟩,⟨Z2703,Z6761,Z2703,Z2703⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4260,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z5030,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2126 121),Z5470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7050,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4654 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5140 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2279 100),(R Z5738 u115 115),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3505,(R Z7294 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z514,(R Z4808 u115 115),Z514,Z514⟩,⟨(R u100 Z1753 100),Z5220,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5828 u115 115),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩,⟨⟨Z664,Z4926,Z664,Z664⟩,⟨Z1937,Z5338,Z1937,Z1937⟩,⟨(R (R Z2767 u118 118) u125 125),Z6858,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4350 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u87 87),(R (R Z5057 u20 20) u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2198,Z5490,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7074 u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4734,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5158 u20 20) u84 84),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u110 Z2323 110),(R Z5763 u115 115),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3591,(R Z7406 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z547,Z4861,Z547,Z547⟩,⟨(R Z1817 u115 115),Z5264,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2556 u115 115),(R Z5853 u115 115),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3824,Z7848,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),Z5379,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u87 87) u115 115),Z6893,(R (R Z2874 u87 87) u115 115),(R (R Z2874 u87 87) u115 115)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4152 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4972,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2051 u36 36),(R Z5403 u115 115),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z2946 57),(R Z6932 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4560,Z247,Z247⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5082 u20 20) u84 84),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2236,Z5556,Z2236,Z2236⟩,⟨Z3380,Z7169,Z3380,Z3380⟩⟩,⟨⟨Z453,(R (R Z4764 u20 20) u84 84),Z453,Z453⟩,⟨(R u96 (R u95 Z1585 95) 96),(R (R (R Z5183 u20 20) u84 84) u115 115),(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨Z2405,Z5790,Z2405,Z2405⟩,⟨Z3677,Z7539,Z3677,Z3677⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4886,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u100 Z1865 100),(R Z5293 u115 115),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2620,(R Z6733 u80 80),Z2620,Z2620⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4184 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,Z5015,Z909,Z909⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7020,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4606,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R (R Z5104 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z5720 u115 115),Z2261,Z2261⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩,⟨⟨Z482,Z4790,Z482,Z482⟩,⟨Z1706,Z5205,Z1706,Z1706⟩,⟨Z2454,(R Z5809 u115 115),Z2454,Z2454⟩,⟨Z3733,Z7631,Z3733,Z3733⟩⟩,⟨⟨Z647,(R (R Z4911 u20 20) u84 84),Z647,Z647⟩,⟨Z1908,(R Z5322 u115 115),Z1908,Z1908⟩,⟨(R (R Z2714 u84 84) u115 115),(R Z6779 u80 80),(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4278,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5036,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2145,(R Z5476 u115 115),Z2145,Z2145⟩,⟨(R u28 Z3091 28),Z7056,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z331 71),Z4668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1343 28),(R (R Z5144 u20 20) u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2285 100),(R Z5744 u115 115),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3528,(R Z7301 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z522,Z4816,Z522,Z522⟩,⟨Z1763,Z5228,Z1763,Z1763⟩,⟨(R u57 Z2515 57),Z5833,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3780,Z7828,Z3780,Z3780⟩⟩,⟨⟨(R Z677 u46 46),Z4931,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5366,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,Z6875,Z2825,Z2825⟩,Z4028⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4392,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1076,(R (R Z5063 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2210,Z5497,Z2210,Z2210⟩,⟨Z3318,(R Z7078 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4744,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R (R Z5163 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3613,(R Z7465 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u28 Z552 28),Z4865,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1849 100),Z5270,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2581 u54 54),Z5860,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3829,Z7852,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),Z5384,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6897,Z2878,Z2878⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4162 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4976,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2057 100),(R Z5409 u115 115),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2956 121),(R Z6939 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z267,(R Z4570 u115 115),Z267,Z267⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R (R Z5086 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨Z2240,Z5570,Z2240,Z2240⟩,⟨Z3386,(R Z7188 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z460,Z4770,Z460,Z460⟩,⟨(R u1 Z1663 1),(R (R Z5188 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2413 63),Z5794,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3692,Z7558,Z3692,Z3692⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4892,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u100 Z1869 100),Z5299,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2633,Z6744,Z2633,Z2633⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),Z5019,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),Z5461,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7032,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4622,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1293,(R (R Z5108 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u100 Z2270 100),(R Z5727 u115 115),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3469,Z7284,Z3469,Z3469⟩⟩,⟨⟨Z487,(R Z4794 u115 115),Z487,Z487⟩,⟨(R u100 Z1739 100),Z5212,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2472,Z5817,Z2472,Z2472⟩,⟨Z3739,Z7683,Z3739,Z3739⟩⟩,⟨⟨Z652,(R (R Z4915 u20 20) u84 84),Z652,Z652⟩,⟨Z1920,Z5329,Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6791 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z5042 u115 115),Z1038,Z1038⟩,⟨(R Z2161 u46 46),Z5481,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7063,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4696 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1384 95),(R (R Z5149 u20 20) u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2291,Z5753,Z2291,Z2291⟩,⟨Z3564,Z7337,Z3564,Z3564⟩⟩,⟨⟨Z529,Z4824,Z529,Z529⟩,⟨(R Z1788 u36 36),Z5232,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2522 57),Z5840,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3787,Z7837,Z3787,Z3787⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4935,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1957,Z5370,Z1957,Z1957⟩,⟨(R u63 Z2833 63),Z6882,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4516,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1093,(R (R Z5067 u20 20) u84 84),Z1093,Z1093⟩,⟨Z2219,Z5504,Z2219,Z2219⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),Z4749,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1484 95),(R (R Z5168 u20 20) u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5772,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3642,(R Z7476 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u28 Z556 28),Z4870,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1853 100),Z5275,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2589,Z6029,Z2589,Z2589⟩,Z3835⟩,⟨⟨Z773,Z4957,Z773,Z773⟩,⟨(R u71 Z2013 71),Z5388,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6909,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4130 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2022 71),Z5394,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u88 Z2923 88),Z6919,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4536 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z5073 u20 20) u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2226,Z5544,Z2226,Z2226⟩,⟨Z3353,Z7147,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4757 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R (R Z5174 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5779 u115 115),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3651,(R Z7487 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z564,Z4876,Z564,Z564⟩,⟨(R u100 Z1858 100),Z5282,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6715,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4172 u20 20) u84 84) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z5007 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z2068 100),Z5421,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6955,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z292,Z4590,Z292,Z292⟩,⟨(R u121 Z1265 121),(R (R Z5094 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2246,Z5711,Z2246,Z2246⟩,⟨Z3424,(R Z7200 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z472,Z4777,Z472,Z472⟩,⟨(R u65 Z1694 65),Z5198,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z5800,Z2440,Z2440⟩,⟨Z3712,Z7622,Z3712,Z3712⟩⟩,⟨⟨Z609,Z4899,Z609,Z609⟩,⟨Z1893,Z5310,Z1893,Z1893⟩,⟨Z2671,Z6751,Z2671,Z2671⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5026,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2121 121),Z5467,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z7039,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4640,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1313,(R (R Z5113 u20 20) u84 84),Z1313,Z1313⟩,⟨(R u100 Z2276 100),Z5734,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3498,Z7291,Z3498,Z3498⟩⟩,⟨⟨Z492,Z4804,Z492,Z492⟩,⟨(R u100 Z1749 100),(R Z5217 u115 115),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u110 Z2482 110),(R Z5823 u115 115),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3759,Z7817,Z3759,Z3759⟩⟩,⟨⟨Z658,Z4921,Z658,Z658⟩,⟨Z1925,(R Z5335 u115 115),Z1925,Z1925⟩,⟨Z2761,Z6817,Z2761,Z2761⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R Z5049 u115 115),Z1058,Z1058⟩,⟨Z2189,Z5486,Z2189,Z2189⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7068 u80 80),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1398 28),(R (R Z5154 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5758,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3582,Z7397,Z3582,Z3582⟩⟩,⟨⟨Z544,Z4857,Z544,Z544⟩,⟨(R u100 Z1793 100),Z5261,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2542 121),Z5847,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3806,Z7844,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z716 7),Z4943,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1984 7),Z5376,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6887,Z2848,Z2848⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4146 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4969,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2038,Z5399,Z2038,Z2038⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4548,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5079 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,Z5548,Z2233,Z2233⟩,⟨Z3373,Z7161,Z3373,Z3373⟩⟩,⟨⟨Z446,(R (R Z4761 u20 20) u84 84),Z446,Z446⟩,⟨(R u62 Z1520 62),(R (R Z5179 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z5784,Z2401,Z2401⟩,⟨Z3671,Z7497,Z3671,Z3671⟩⟩,⟨⟨Z576,Z4883,Z576,Z576⟩,⟨(R u100 Z1862 100),Z5288,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2614,Z6726,Z2614,Z2614⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4181 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z5012,Z899,Z899⟩,⟨(R u100 Z2074 100),Z5429,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6970,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,Z4600,Z297,Z297⟩,⟨(R u121 Z1274 121),(R (R Z5098 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,Z5717,Z2254,Z2254⟩,⟨Z3430,Z7223,Z3430,Z3430⟩⟩,⟨⟨Z479,Z4782,Z479,Z479⟩,⟨(R u65 Z1701 65),Z5202,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),Z5805,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3719,Z7627,Z3719,Z3719⟩⟩,⟨⟨Z635,(R (R Z4906 u20 20) u84 84),Z635,Z635⟩,⟨Z1898,Z5318,Z1898,Z1898⟩,⟨(R u100 Z2704 100),Z6762,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R Z5031 u115 115),Z943,Z943⟩,⟨(R u121 Z2128 121),Z5471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4656 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5141 u20 20) u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u100 Z2282 100),Z5739,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3506,(R Z7295 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z515,Z4809,Z515,Z515⟩,⟨(R u100 Z1754 100),Z5224,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2507,(R Z5829 u115 115),Z2507,Z2507⟩,⟨Z3775,Z7825,Z3775,Z3775⟩⟩,⟨⟨Z669,Z4927,Z669,Z669⟩,⟨(R (R Z1945 u46 46) u54 54),Z5363,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6866,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u87 87),(R (R Z5058 u20 20) u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2200,Z5492,Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7075 u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4735,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5159 u20 20) u84 84),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u110 Z2325 110),Z5764,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3593,(R Z7421 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨(R u100 Z1846 100),Z5266,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2560,(R Z5854 u115 115),Z2560,Z2560⟩,⟨Z3826,Z7849,Z3826,Z3826⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4947 u115 115),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u7 Z1992 7),Z5380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6894,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u36 36),Z5404,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2947 57),(R Z6933 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z262,Z4562,Z262,Z262⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R (R Z5083 u20 20) u84 84) u115 115),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨Z3382,Z7170,Z3382,Z3382⟩⟩,⟨⟨Z456,(R (R Z4765 u20 20) u84 84),Z456,Z456⟩,⟨(R u95 Z1591 95),(R (R (R Z5184 u20 20) u84 84) u115 115),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u63 Z2407 63),(R Z5791 u115 115),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3689,Z7541,Z3689,Z3689⟩⟩,⟨⟨(R Z594 u80 80),Z4887,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u100 Z1866 100),Z5294,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2623,Z6734,Z2623,Z2623⟩,Z3874⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨Z910,(R Z5016 u115 115),Z910,Z910⟩,⟨(R u57 Z2086 57),Z5458,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7021,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4608,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u36 36),Z5721,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3449,Z7275,Z3449,Z3449⟩⟩,⟨⟨Z483,Z4791,Z483,Z483⟩,⟨Z1712,Z5206,Z1712,Z1712⟩,⟨Z2459,Z5811,Z2459,Z2459⟩,⟨Z3735,Z7632,Z3735,Z3735⟩⟩,⟨⟨Z649,(R (R Z4912 u20 20) u84 84),Z649,Z649⟩,⟨Z1909,Z5323,Z1909,Z1909⟩,⟨Z2719,(R Z6780 u80 80),Z2719,Z2719⟩,(R (R Z3979 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4280,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5037 u115 115),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨Z2151,Z5477,Z2151,Z2151⟩,⟨(R Z3092 u64 64),Z7060,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4685,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1349 28),(R (R Z5145 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2286 100),(R Z5745 u115 115),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3531,(R Z7302 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z523,Z4817,Z523,Z523⟩,⟨Z1765,Z5229,Z1765,Z1765⟩,⟨(R u57 Z2516 57),Z5835,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3782,Z7830,Z3782,Z3782⟩⟩,⟨⟨(R Z678 u46 46),(R Z4932 u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1951,Z5367,Z1951,Z1951⟩,⟨Z2826,Z6878,Z2826,Z2826⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4396,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1081,(R (R Z5064 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2212,(R Z5500 u115 115),Z2212,Z2212⟩,⟨Z3319,(R Z7079 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),Z4745,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5165 u20 20) u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2347 u125 125),(R Z5769 u115 115),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3620,(R Z7470 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z553,Z4866,Z553,Z553⟩,⟨(R u100 Z1850 100),Z5271,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2582 u54 54),(R Z5864 u115 115),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3830⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4952,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u71 Z2007 71),(R Z5385 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,Z6898,Z2884,Z2884⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4164 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4977,Z864,Z864⟩,⟨Z2059,(R Z5410 u115 115),Z2059,Z2059⟩,⟨(R u121 Z2957 121),(R Z6940 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R Z4572 u115 115),Z268,Z268⟩,⟨Z1235,(R (R Z5088 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2241,Z5575,Z2241,Z2241⟩,⟨Z3388,(R Z7189 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z461,Z4773,Z461,Z461⟩,⟨(R u1 Z1666 1),(R (R Z5190 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z5796,Z2423,Z2423⟩,⟨Z3696,Z7561,Z3696,Z3696⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4894 u115 115),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u100 Z1870 100),Z5301,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2634,Z6745,Z2634,Z2634⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z5021,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u121 Z2112 121),Z5462,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7033,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4624,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1299 28),(R (R Z5109 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z5728,Z2271,Z2271⟩,⟨Z3471,Z7286,Z3471,Z3471⟩⟩,⟨⟨Z488,Z4795,Z488,Z488⟩,⟨(R u100 Z1740 100),Z5213,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5818 u115 115),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3741,Z7685,Z3741,Z3741⟩⟩,⟨⟨Z653,(R (R (R Z4916 u20 20) u84 84) u115 115),Z653,Z653⟩,⟨Z1921,Z5330,Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6792 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3988⟩⟩,⟨⟨⟨Z87,(R Z4296 u115 115),Z87,Z87⟩,⟨Z1044,Z5043,Z1044,Z1044⟩,⟨(R Z2162 u46 46),Z5482,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7064,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4700 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1386 95),(R (R Z5150 u20 20) u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2295,Z5754,Z2295,Z2295⟩,⟨Z3566,Z7389,Z3566,Z3566⟩⟩,⟨⟨Z535,Z4849,Z535,Z535⟩,⟨(R Z1789 u36 36),Z5233,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2524 57),Z5841,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3794,Z7838,Z3794,Z3794⟩⟩,⟨⟨Z705,Z4937,Z705,Z705⟩,⟨(R u110 Z1968 110),Z5371,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u63 Z2834 63),Z6883,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4042⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4520,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5068 u20 20) u84 84) u115 115),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2222,Z5506,Z2222,Z2222⟩,⟨Z3335,Z7088,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4751 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1485 95),(R (R Z5169 u20 20) u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5774 u115 115),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3644,(R Z7480 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u28 Z558 28),(R Z4871 u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1854 100),Z5277,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2590,(R Z6041 u80 80),Z2590,Z2590⟩,Z3837⟩,⟨⟨(R Z779 u32 32),Z4958,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z2016 71),Z5390,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6911,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35525 ok35525)
