import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900818890580885556) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1117002666804641864) (lf 1450151) (lf 1450151)) (node (lf 8707854109071898132676) (lf 5682272791614206427148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859795)) (node (node (lf 112711552966797) (lf 1026932874555457612) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 1103509461182251016) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 7674611227969055965204) (lf 14295802005) (lf 14295802005)) (lf 3244301)) (node (node (lf 30238650343447) (lf 1026937269984591896) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 1103512762401538096) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 7674728328156437577760) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 4228112411) (lf 9150503893848021368884) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 7231844327605877866504) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1908841) (lf 3416479))) (node (node (node (lf 1204363) (lf 918834388870463542) (lf 1204363) (lf 1204363)) (node (lf 1342104577746755618) (lf 1117009264277127252) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7449862223) (lf 7674566187574735667212) (lf 7449862223) (lf 7449862223)) (lf 7986667575)) (node (node (lf 1695919) (lf 1026938371845161046) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1103478675661520916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 7674539171474529533974) (lf 15101255893) (lf 15101255893)) (lf 3424537)) (node (node (lf 1261025489527685140) (lf 8412526031313100505116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 8781559997477323096102) (lf 15101304993) (lf 15101304993)) (lf 3211601)) (node (node (lf 123708011454621) (lf 9150620987438333214772) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047094345) (lf 7231871349203642138632) (lf 7047094345) (lf 7047094345)) (lf 15638241481) (lf 116557292929048))) (node (node (node (lf 4630683653) (lf 1116994971498381370) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 1117012562409291866) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 7010438369321756573716) (lf 123709085573321) (lf 123709085573321)) (lf 134156258083004)) (node (node (lf 3422724115) (lf 126453166243942) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 1103509462121775126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 7674593214670058078230) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 1286173) (lf 7822230229749414133804) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 6493920521460625080328) (lf 12953575601) (lf 12953575601)) (lf 13134550210374361710628) (lf 3277151)) (node (node (lf 11476983971) (lf 1026920778115612726) (lf 11476983971) (lf 11476983971)) (node (lf 15638012041) (lf 8560081958509419560968) (lf 15638012041) (lf 15638012041)) (lf 15906676941) (lf 774704907143184412))) (node (node (node (lf 40133852209157) (lf 918844284475113544) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226795) (lf 1117019159881777254) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 6272613642368306118676) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 29139004497941) (lf 85770362912792) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499317) (lf 1103503965503078436) (lf 1499317) (lf 1499317)) (node (lf 15101305037) (lf 6493974574551758274586) (lf 15101305037) (lf 15101305037)) (lf 3326257)) (node (node (lf 88521223348365) (lf 918828890439909420) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 7453160220494521352200) (lf 14161633475) (lf 14161633475)) (lf 61029942616103) (lf 3309935)) (node (node (lf 125905692565637) (lf 954868682575216704) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 8781587002582412951560) (lf 44535388872717) (lf 44535388872717)) (lf 62129454063665) (lf 810742500255236140)))) (node (node (node (node (lf 548883) (lf 963869285364187188) (lf 548883) (lf 548883)) (node (lf 1908903) (lf 9150548943038434689100) (lf 1908903) (lf 1908903)) (node (lf 8707854107422429315212) (lf 7231799293808627335180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053)) (node (node (lf 7527046286980976582794) (lf 1117004866834595916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 1103472078054785036) (lf 3959857203) (lf 3959857203)) (node (lf 5839151127) (lf 7674728321559367811092) (lf 5839151127) (lf 5839151127)) (lf 3211535)) (node (node (lf 10256777031044749778962) (lf 1035953265466703896) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 846779546229620890) (lf 1103503967650562116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123160269340878) (lf 8560289137286418513952) (lf 123160269340878) (lf 123160269340878)) (lf 3227975)) (node (node (lf 6375858207) (lf 9150539922645040398388) (lf 6375858207) (lf 6375858207)) (node (lf 6912860233) (lf 8560009900915381501960) (lf 6912860233) (lf 6912860233)) (lf 66528037642343) (lf 94567060045848))) (node (node (node (lf 1597587) (lf 1035927978913873974) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 9150593984532266614870) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 6494019602851450667020) (lf 14966972619) (lf 14966972619)) (lf 16577650871)) (node (node (lf 11879456909) (lf 1117010364661170262) (lf 11879456909) (lf 11879456909)) (node (lf 12148170901) (lf 1103503964429336596) (lf 12148170901) (lf 12148170901)) (node (lf 16711868617) (lf 6493974572352735019030) (lf 16711868617) (lf 16711868617)) (lf 3244315)) (node (node (lf 1269787) (lf 819740901605031964) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 7010393326728413020168) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 7010555475006696325162) (lf 6913024067) (lf 6913024067)) (lf 3375445)) (node (node (lf 123158188531868) (lf 1116991672091082804) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120437257) (lf 8560036922513145774088) (lf 44535120437257) (lf 44535120437257)) (lf 16040878283) (lf 119855827861528))) (node (node (node (lf 11074084997) (lf 954868683179196480) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 1026943868799320160) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 8191029990041315360788) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040481)) (node (node (lf 5570224147) (lf 136348502524016) (lf 5570224147) (lf 5570224147)) (node (lf 12282388647) (lf 1103473178908606496) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066907) (lf 7231916392896497319958) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 18143888187405) (lf 7527091331768779194412) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559201) (lf 7674512142180183867400) (lf 12953559201) (lf 12953559201)) (lf 128108474425541) (lf 3514795)) (node (node (lf 1351717) (lf 1035927978309894198) (lf 1351717) (lf 1351717)) (node (lf 12175256455500821782594) (lf 8191210127429340741640) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1648379043718676558) (lf 819740903416971292))) (node (node (node (lf 145140366901257) (lf 963880280748900424) (lf 145140366901257) (lf 145140366901257)) (node (lf 16040583343) (lf 1103464381204840456) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 7453205263087864905748) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 83418980840616371454885892) (lf 94565516541976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581237) (lf 1103489671985922086) (lf 1581237) (lf 1581237)) (node (lf 14832738461) (lf 6493992588950267789338) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 103914386137229) (lf 9150593961442522431532) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042054213) (lf 5903651732698609958920) (lf 55531042054213) (lf 55531042054213)) (lf 7986798631) (lf 3391859)) (node (node (lf 161635054706722) (lf 981890280339488832) (lf 161635054706722) (lf 161635054706722)) (node (lf 130306155323595) (lf 5903624713299868942348) (lf 130306155323595) (lf 130306155323595)) (lf 974899) (lf 963864887317676076)))) (node (node (node (node (lf 1138821) (lf 1035926879402246196) (lf 1138821) (lf 1138821)) (node (lf 1351817) (lf 8486529211176512684116) (lf 1351817) (lf 1351817)) (node (lf 663631) (lf 6051225687487578062860) (lf 663631) (lf 663631)) (lf 8523817079)) (node (node (lf 1187979) (lf 1026937272333533268) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 1103486371706159116) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672278) (lf 8191291198819703324692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 100065692762246) (lf 126451354222616) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107373) (lf 1103509465611436106) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 8560054952304818077732) (lf 53332689952801) (lf 53332689952801)) (lf 3457353)) (node (node (lf 53330676293661) (lf 981883683269722164) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468229558850879554) (lf 7231862342004387381256) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 62129454227529) (lf 100064886702104))) (node (node (node (lf 872488965) (lf 100064887291958) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1026938371241181270) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 7010555458514021908492) (lf 62127843418185) (lf 62127843418185)) (lf 2040055)) (node (node (lf 14026940553) (lf 1035951068658057312) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 1103469879702585366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950537) (lf 7674566193072293806102) (lf 16711950537) (lf 16711950537)) (lf 3178785)) (node (node (lf 10404369013426501148690) (lf 954848891365916700) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 864796144299327662) (lf 8190984947447971807240) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892579) (lf 7674728336952530599984) (lf 1892579) (lf 1892579)) (lf 3490133)) (node (node (lf 2885984291) (lf 864791192469504054) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 7453250292487068925960) (lf 14027399365) (lf 14027399365)) (lf 130857723248842) (lf 125353386082328))) (node (node (node (lf 13221601413) (lf 1008911878707740736) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1035953266137808996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 6272586620770541846548) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991297)) (node (node (lf 14161191059) (lf 136348502573176) (lf 14161191059) (lf 14161191059)) (node (lf 12282290327) (lf 1103509462792863776) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253801626) (lf 8191237156723686408214) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331)) (node (node (lf 88521223397525) (lf 837764097147093036) (lf 88521223397525) (lf 88521223397525)) (node (lf 565315) (lf 5682272789415183171592) (lf 565315) (lf 565315)) (lf 130307497435301) (lf 3539301)) (node (node (lf 10773132750418740527108) (lf 9150503897146556252218) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698520779) (lf 8191237149027105013768) (lf 14698520779) (lf 14698520779)) (lf 16040911023) (lf 954848892238331932))) (node (node (node (lf 1400971) (lf 1035937874518523976) (lf 1400971) (lf 1400971)) (node (lf 167133284016172) (lf 1103473177297993736) (lf 167133284016172) (lf 167133284016172)) (node (lf 186922681647172) (lf 6272631656766815633428) (lf 186922681647172) (lf 186922681647172)) (lf 3178761)) (node (node (lf 810733704834072708) (lf 98963563118616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328237236) (lf 1103478677137915946) (lf 136352328237236) (lf 136352328237236)) (node (lf 69825498701911) (lf 7010555466210603302938) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 8117414157133615939724) (lf 1116987273641852972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377247941) (lf 7453178234893030866952) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777063) (lf 3375481)) (node (node (lf 15503581351) (lf 1116998268758130752) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (lf 1666396739890462770) (lf 1008900883859898412)))) (node (node (node (node (lf 1138823) (lf 837769595577647158) (lf 1138823) (lf 1138823)) (node (lf 1908913) (lf 1035944470044786772) (lf 1908913) (lf 1908913)) (node (lf 6375989323) (lf 7674539165976971395084) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 1433739) (lf 981902375571374166) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1103469879568367636) (lf 12550824083) (lf 12550824083)) (node (lf 14967038103) (lf 5903651740395191353366) (lf 14967038103) (lf 14967038103)) (lf 3227927)) (node (node (lf 18143619768341) (lf 6641602571436743295004) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 5460866824533992112136) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 6494019617145101828134) (lf 15101321425) (lf 15101321425)) (lf 3260747)) (node (node (lf 10625756967207516225564) (lf 1026919678603984948) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1646665) (lf 8560027915313891016712) (lf 1646665) (lf 1646665)) (lf 13282196226605860044872) (lf 105562444922904))) (node (node (node (lf 1409392645) (lf 963872584167505978) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 1117010363788755030) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473473078771788) (lf 6051207677487115059220) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 2007229)) (node (node (lf 7674638256168252833928) (lf 1035953267681312868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1103478675795738646) (lf 34638307581975) (lf 34638307581975)) (node (lf 136353804878024) (lf 7231862349700968775702) (lf 136353804878024) (lf 136353804878024)) (lf 3178789)) (node (node (lf 120409073868947) (lf 1116978477548830748) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 5903624711100845686792) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8560226106682844512324) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 11208532131) (lf 9150548930943806783542) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 7231916385199915925512) (lf 13490495625) (lf 13490495625)) (lf 130857051963562) (lf 136348502523928))) (node (node (node (lf 1122439) (lf 1116998270033264704) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 125352782200932) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7674539170375017906196) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 12013756563) (lf 837755296490422296) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1103486373316771876) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 8560226081394077073430) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 86322065875085) (lf 7896125292435443646508) (lf 86322065875085) (lf 86322065875085)) (node (lf 811075) (lf 6272568599774962565128) (lf 811075) (lf 811075)) (lf 9003074083391570215076) (lf 3342697)) (node (node (lf 12148121765) (lf 1116994970625966138) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (lf 7584210993) (lf 1116978478555529244))) (node (node (node (lf 1206988891270258692) (lf 954875280248963148) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12953460911) (lf 1103489669972656136) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 6272640663966070390804) (lf 186922681532436) (lf 186922681532436)) (lf 3293449)) (node (node (lf 954862087519248516) (lf 102263037575192) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105016045559979) (lf 1103489672657010736) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424395685918) (lf 7231871362397781671968) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391803)) (node (node (lf 2214846487) (lf 9150422829054728552500) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 6125039683181291503624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071984270166999206) (lf 3506553)) (node (node (lf 11879637157) (lf 1026930673720262728) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301325) (lf 7674512144379207122956) (lf 121510062301325) (lf 121510062301325)) (lf 2007219) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 900818890849321012) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 109959619412040) (lf 11879637129) (lf 11879637129)) (node (lf 8117504253868195217548) (lf 5903633720499123699724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859763)) (node (node (lf 6346382602072256233604) (lf 1035940073541779532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1103512759717183496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 7010555462912068419604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 47830836387863) (lf 116555749425176) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844221098) (lf 1103496270666399806) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008928926708973774) (lf 8191237162221244547104) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195205)) (node (node (lf 6375596059) (lf 918833288486420532) (lf 6375596059) (lf 6375596059)) (node (lf 5839069251) (lf 7453205256490795139080) (lf 5839069251) (lf 5839069251)) (lf 62129454243941) (lf 3383707))) (node (node (node (lf 1335435) (lf 981884783653765174) (lf 1335435) (lf 1335435)) (node (lf 163830185680930) (lf 8412697199984778100822) (lf 163830185680930) (lf 163830185680930)) (node (lf 14027448523) (lf 7010501415318493364236) (lf 14027448523) (lf 14027448523)) (lf 16712130775)) (node (node (lf 927837190414745734) (lf 1035945571099918422) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1387137825643986964) (lf 1103486372243030036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868629) (lf 8191048005539336503318) (lf 16711868629) (lf 16711868629)) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 810733702350274588) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244535) (lf 6124949611188743929864) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101206689) (lf 8191291208715307974694) (lf 15101206689) (lf 15101206689)) (lf 3244369)) (node (node (lf 123708011454609) (lf 1035926878798266420) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416009) (lf 7453232278088559411208) (lf 5436416009) (lf 5436416009)) (lf 16712016073) (lf 116557561364504))) (node (node (node (lf 4630814725) (lf 102263910547514) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 119855224062042) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 7231799298206673846292) (lf 123709085556937) (lf 123709085556937)) (lf 69826438225983)) (node (node (lf 5570207763) (lf 1117019160485757030) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1103496268250480666) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 8191102048734865047574) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 18143888236565) (lf 810742498443296812) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575585) (lf 7010429355525432049672) (lf 12953575585) (lf 12953575585)) (lf 1603336999258325028) (lf 3318163)) (node (node (lf 12013887651) (lf 9150611981338590085174) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249731208) (lf 7231979435594699227144) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906676909) (lf 810733703893778460))) (node (node (node (lf 145137145552900) (lf 954873081225707592) (lf 145137145552900) (lf 145137145552900)) (node (lf 16040452267) (lf 136347898544240) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 6493974571253223391252) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 46731190542357) (lf 810742494416699416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581239) (lf 1103509463061299236) (lf 1581239) (lf 1581239)) (node (lf 15101304989) (lf 7010483408616565243930) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 103914654638229) (lf 9150539918246993887276) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 7674521149379438624776) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3342703)) (node (node (lf 8412526040113556504708) (lf 963875880890449984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920104516) (lf 8560289124092278980616) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7583965233) (lf 819749699509993516)))) (node (node (node (node (lf 548899) (lf 963869285632622644) (lf 548899) (lf 548899)) (node (lf 15637733513) (lf 1117004865827897420) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898083468) (lf 7674521151578461880332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007269)) (node (node (lf 7527046286980775231620) (lf 112159246762060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 1103473177566429196) (lf 3959873587) (lf 3959873587)) (node (lf 7986733143) (lf 8191237155624174780436) (lf 7986733143) (lf 7986733143)) (lf 3244303)) (node (node (lf 10256777044239291973655) (lf 125351842578456) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 855786745484361882) (lf 1103509465208782916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610177982670) (lf 6272640672762163413028) (lf 122610177982670) (lf 122610177982670)) (lf 3260743)) (node (node (lf 1318945) (lf 954862085505450036) (lf 1318945) (lf 1318945)) (node (lf 6912925769) (lf 6125057697579801018376) (lf 6912925769) (lf 6912925769)) (lf 62129454243913) (lf 94567328481304))) (node (node (node (lf 1597603) (lf 100064618741814) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 8486529212276024311894) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 7010528436916257636364) (lf 16040714443) (lf 16040714443)) (lf 1117028512710705334)) (node (node (lf 14026940557) (lf 117656804900950) (lf 14026940557) (lf 14026940557)) (node (lf 12685058213) (lf 1103509461987557396) (lf 12685058213) (lf 12685058213)) (node (lf 15101239497) (lf 7010483406417541988374) (lf 15101239497) (lf 15101239497)) (lf 3277083)) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935570974) (lf 7231754255613330292744) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504023779) (lf 7453277332776530870314) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 123158188531856) (lf 837769593765707830) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729259970569) (lf 8781397851398063046664) (lf 57729259970569) (lf 57729259970569)) (lf 16040878251) (lf 119856096296984))) (node (node (node (lf 13221568645) (lf 954868683447631936) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1117015860944175200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 8559964871516177481748) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1040449)) (node (node (lf 10134659219) (lf 136348770959472) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 1103478676466827296) (lf 12282388631) (lf 12282388631)) (node (lf 122610245001371) (lf 7674638250666331865110) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 1279039888305635348) (lf 819749697698054188) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953460897) (lf 8191020976244990836744) (lf 12953460897) (lf 12953460897)) (lf 130307766132933) (lf 3375461)) (node (node (lf 29140078338083) (lf 1116992771199991862) (lf 29140078338083) (lf 29140078338083)) (node (lf 1486230763086635074) (lf 8560145008904202862600) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 13503584177088541540430) (lf 837755301926486044))) (node (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 1103466580228128776) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 3416479)) (node (node (lf 117108525670547) (lf 1116987273641295896) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688373) (lf 1103496269055787046) (lf 16711688373) (lf 16711688373)) (node (lf 1826911) (lf 6272640667264605274138) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 6936696433977169445004) (lf 9150611975841031946284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 6125012661583527231496) (lf 55531042086981) (lf 55531042086981)) (lf 131407277777123) (lf 3424627)) (node (node (lf 161635054829607) (lf 1008911877164236864) (lf 161635054829607) (lf 161635054829607)) (node (lf 114912724082829) (lf 6051198665889813790732) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 963864887586111532)))) (node (node (node (node (lf 1204357) (lf 1116991672695062580) (lf 1204357) (lf 1204357)) (node (lf 1908901) (lf 1026937270790029396) (lf 1908901) (lf 1908901)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 1103496267310956556) (lf 12550856883) (lf 12550856883)) (node (lf 14967038163) (lf 8560226080294565445652) (lf 14967038163) (lf 14967038163)) (lf 3277077)) (node (node (lf 117657878806662) (lf 136347495825432) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685107357) (lf 1103509466014089296) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 7010555471708161441828) (lf 6510338081) (lf 6510338081)) (lf 3162443)) (node (node (lf 53330676293657) (lf 1008905280094470196) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468229559387750466) (lf 7453223270889304653832) (lf 1468229559387750466) (lf 1468229559387750466)) (lf 66527500738633) (lf 102263641554968))) (node (node (node (lf 1409359877) (lf 864793392365174842) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1035945569556414550) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7674728317161321299980) (lf 62128917192777) (lf 62128917192777)) (lf 2040041)) (node (node (lf 11879587985) (lf 123154362925152) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 1103472078725873686) (lf 1499191) (lf 1499191)) (node (lf 1117015867253227720) (lf 8191075027137100775446) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3211553)) (node (node (lf 102814874558611) (lf 9150548916650155622428) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583406) (lf 8559919828922833928200) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007363) (lf 8560226103384309628990) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 2886000675) (lf 9150503894947532996662) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 7674611221371986198536) (lf 128107132035269) (lf 128107132035269)) (lf 130857723248810) (lf 125353654517784))) (node (node (node (lf 11074183301) (lf 1035933476472012864) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9150621013826612281444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 6493947549655459119124) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 925793)) (node (node (lf 10403111059) (lf 136348771008632) (lf 10403111059) (lf 10403111059)) (node (lf 16577388711) (lf 1103473179177041956) (lf 16577388711) (lf 16577388711)) (node (lf 990912328639266970) (lf 8560172038198548529174) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309867)) (node (node (lf 88521223397517) (lf 7527136367765052981292) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 5903633718300100444168) (lf 5033730115) (lf 5033730115)) (lf 9003074085041039229124) (lf 3178857)) (node (node (lf 10773348923200854310916) (lf 9150539925943575281722) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 8560172030501967134728) (lf 14698537163) (lf 14698537163)) (lf 131407076245678) (lf 963856091224653852))) (node (node (node (lf 1663115) (lf 1117002667811340360) (lf 1663115) (lf 1663115)) (node (lf 167133284139057) (lf 1103475376321282056) (lf 167133284139057) (lf 167133284139057)) (node (lf 186922681647124) (lf 6493992585651732906004) (lf 186922681647124) (lf 186922681647124)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 1116991671687872536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1103496269324222506) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 8191210137324945391642) (lf 53332690001951) (lf 53332690001951)) (lf 3506487)) (node (node (lf 8117414155484147122316) (lf 94566456623148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 7674539163777948139528) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567) (lf 3408249)) (node (node (lf 15503646887) (lf 105561572900928) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 7010429357724455305228) (lf 121510062301381) (lf 121510062301381)) (lf 2023669) (lf 1026915282100977708)))) (node (node (node (node (lf 1204359) (lf 864791193073483830) (lf 1204359) (lf 1204359)) (node (lf 1908873) (lf 9150621005030519259220) (lf 1908873) (lf 1908873)) (node (lf 7449731147) (lf 6272613637970259607564) (lf 7449731147) (lf 7449731147)) (lf 8523800663)) (node (node (lf 1695883) (lf 981902375839809622) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 1103472078591655956) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 6272586621870053474326) (lf 16577650839) (lf 16577650839)) (lf 3277079)) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 5534653800828964536328) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 7674728331454972461094) (lf 15101321377) (lf 15101321377)) (lf 3342667)) (node (node (lf 10625756967207516225560) (lf 9150611980239078457396) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 5436416069) (lf 6272640657369000624136) (lf 5436416069) (lf 5436416069)) (lf 128108608659657) (lf 109960223064088))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 8412724223781565628506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716473473078771784) (lf 6124994653782087483412) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1941725)) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 1103489670912180246) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354475983048) (lf 7674584207470803320854) (lf 136354475983048) (lf 136354475983048)) (lf 3195173)) (node (node (lf 837755303000948874) (lf 85770363600924) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356162593) (lf 6051198663690790535176) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 8781695125257353756746) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 11476967587) (lf 963870384271835190) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 7453277314084833198088) (lf 128106595131529) (lf 128106595131529)) (lf 1941733) (lf 136348770959384))) (node (node (node (lf 1237127) (lf 105562176995392) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1117018060370149476) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8191048004439824875540) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 14161240211) (lf 1026906483658555416) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1103489671851704356) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853197) (lf 8560289131788860375062) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 103914386186389) (lf 8265060173910305767468) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 6493929528659879837704) (lf 13624713411) (lf 13624713411)) (lf 9003074085041038983332) (lf 3162479)) (node (node (lf 15369347237) (lf 900825486107148352) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 8560199052099731406856) (lf 44535388921925) (lf 44535388921925)) (lf 62129856716849) (lf 1116978478823964700))) (node (node (node (lf 1207006483456303108) (lf 963882479503720524) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12953460909) (lf 1103492968507588616) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 7674593213570546450452) (lf 14295916741) (lf 14295916741)) (lf 3326217)) (node (node (lf 1237015) (lf 105560632983576) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1103496269726875696) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 7674593220167616217120) (lf 123710025195735) (lf 123710025195735)) (lf 3244351)) (node (node (lf 4228128799) (lf 864790092018352180) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 6272613635771236352008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108013067185963174) (lf 3539321)) (node (node (lf 1368229) (lf 9150611991234194735176) (lf 1368229) (lf 1368229)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (lf 2023651) (lf 819754097556504628))))) (node (node (node (node (node (lf 548869) (lf 954862086109429812) (lf 548869) (lf 548869)) (node (lf 15637815463) (lf 1117002667207360584) (lf 15637815463) (lf 15637815463)) (node (lf 8707800064226900869260) (lf 6051207673089068548108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691)) (node (node (lf 7526974222789667537028) (lf 1035940073810214988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1103463281961631756) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7674638249566820237332) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 47832447000599) (lf 1117009263874179096) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844221082) (lf 1103509464806129726) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123160269373654) (lf 8560172043696106668064) (lf 123160269373654) (lf 123160269373654)) (lf 3162439)) (node (node (lf 4228112407) (lf 8412670159695316156468) (lf 4228112407) (lf 4228112407)) (node (lf 6912811075) (lf 7674566185375712411656) (lf 6912811075) (lf 6912811075)) (lf 66527500755045) (lf 85770966892568))) (node (node (node (lf 1597579) (lf 1008906381149601846) (lf 1597579) (lf 1597579)) (node (lf 163831125205026) (lf 9150566962934502342742) (lf 163831125205026) (lf 163831125205026)) (node (lf 14966989007) (lf 8781388846397831544844) (lf 14966989007) (lf 14966989007)) (lf 16577781975)) (node (node (lf 9731940489) (lf 117656804786262) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 1103489670777962516) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101255881) (lf 6051252714582900473878) (lf 15101255881) (lf 15101255881)) (lf 3162395)) (node (node (lf 1261025489527685128) (lf 9150395794262824747036) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956091) (lf 6272523563778688778248) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714698912) (lf 8560289140584953397286) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293521)) (node (node (lf 105563922071696) (lf 1116991671688364084) (lf 105563922071696) (lf 105563922071696)) (node (lf 7047028745) (lf 7674593206973476683784) (lf 7047028745) (lf 7047028745)) (lf 1117020816129425608) (lf 117656804573208))) (node (node (node (lf 9463472261) (lf 900825487650652224) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 1117012562812010586) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 7453160227091591118868) (lf 123709085556881) (lf 123709085556881)) (lf 1040505)) (node (node (lf 1812127763) (lf 1117019160754192486) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1103509462390210586) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 6494019608349008805910) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 18143888236557) (lf 9150395803058917769260) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 7231790284410349322248) (lf 106115691323553) (lf 106115691323553)) (lf 1603338648727093284) (lf 3342687)) (node (node (lf 15235113123) (lf 1026920779055136822) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7453340364479616499720) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 810733704162213916))) (node (node (node (lf 1188989885655097348) (lf 954873081494143048) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12819226791) (lf 1103458883646619656) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7010483405318030360596) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 46732801155093) (lf 918828887084204056) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711688375) (lf 1103478676869480486) (lf 16711688375) (lf 16711688375)) (node (lf 14832804045) (lf 7674566195271317061658) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 121506840682645) (lf 9150548925446248644652) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412161093) (lf 8191029983444245594120) (lf 46734412161093) (lf 46734412161093)) (lf 6913024039) (lf 3482023)) (node (node (lf 56628540137507) (lf 963875881829974080) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 5534689831825006821388) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947) (lf 954857688062918700)))) (node (node (node (node (lf 1161964990027153412) (lf 981883684142137396) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450149) (lf 112158642667596) (lf 1450149) (lf 1450149)) (node (lf 1695823) (lf 8191029985643268849676) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 647199) (lf 963886877550231636) (lf 647199) (lf 647199)) (node (lf 3691405347) (lf 1103475376589717516) (lf 3691405347) (lf 3691405347)) (node (lf 6376054807) (lf 7674755343157132083220) (lf 6376054807) (lf 6376054807)) (lf 3260687)) (node (node (lf 10256777044239291965458) (lf 1117018059967332376) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559227) (lf 1103496271471706186) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 7010528450110397169700) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 35736342732825) (lf 9150548929844295155764) (lf 35736342732825) (lf 35736342732825)) (node (lf 6912925763) (lf 6272631650169745866760) (lf 6912925763) (lf 6912925763)) (lf 66527500755017) (lf 98965106622488))) (node (node (node (lf 7158066364012550996100) (lf 1116992772475125814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1026938370301657174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7453250294686092181516) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 10805715081) (lf 117657073336406) (lf 10805715081) (lf 10805715081)) (node (lf 12685058197) (lf 1103512760522489876) (lf 12685058197) (lf 12685058197)) (node (lf 16711950549) (lf 7231844335302459260950) (lf 16711950549) (lf 16711950549)) (lf 3440925)) (node (node (lf 10404224882845128286226) (lf 954848890426392604) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405495) (lf 7453115184498247565320) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876195) (lf 8560081977201117233194) (lf 1876195) (lf 1876195)) (lf 3424597)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 6494019600652427411464) (lf 57729796874249) (lf 57729796874249)) (lf 16040681643) (lf 123154362794008))) (node (node (node (lf 10000375941) (lf 963875882433953856) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 123153758945376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 5903651739295679725588) (lf 941365585509941392) (lf 941365585509941392)) (lf 991345)) (node (node (lf 10403094675) (lf 9060728944) (lf 10403094675) (lf 10403094675)) (node (lf 12819292327) (lf 1103489671583268896) (lf 12819292327) (lf 12819292327)) (node (lf 999920078253867210) (lf 8191210135125922136086) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411)) (node (node (lf 1279038238836817932) (lf 9150404810258172526636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194305052832) (lf 8559955857719852957704) (lf 869299194305052832) (lf 869299194305052832)) (lf 130307766132901) (lf 3391845)) (node (node (lf 29140078338053) (lf 100064014762038) (lf 29140078338053) (lf 29140078338053)) (node (lf 1486237360290619458) (lf 7453367386077380771848) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 1648386740300070990) (lf 864776899690758172))) (node (node (node (lf 1155211) (lf 1008916276754251848) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 1103469878763061256) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 8191075026037589147668) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 117108525670533) (lf 94566456066072) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039989) (lf 1103509463195516966) (lf 2039989) (lf 2039989)) (node (lf 53332690034775) (lf 6494019610548032061466) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 8117288054694580748428) (lf 9150620983040286703660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 7010456377123196321800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608643239) (lf 3539315)) (node (node (lf 1324114369164140578) (lf 1008911878103760960) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 121509793849541) (lf 6124985642184786214924) (lf 121509793849541) (lf 121509793849541)) (lf 811059) (lf 981879286095626284)))) (node (node (node (node (lf 1335429) (lf 1116991672963498036) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 9150611997831264501844) (lf 15637717129) (lf 15637717129)) (node (lf 7449747535) (lf 6493947545257412608012) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1103509461450686476) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 8781587009179482718228) (lf 14430134423) (lf 14430134423)) (lf 3162391)) (node (node (lf 963870385950048390) (lf 8456634392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 1103509466953613406) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 7674728330355460833316) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211)) (node (node (lf 10625612834976808796184) (lf 1008905281033994292) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1468229559387799624) (lf 7674584199774221926408) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 66528037642313) (lf 102263909990424))) (node (node (node (lf 2483101701) (lf 900822189384204346) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1117010363386036310) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292552) (lf 5682272796012252938260) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2007277)) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 1103473178237517846) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159665344712) (lf 8560009908611962896406) (lf 123159665344712) (lf 123159665344712)) (lf 3244321)) (node (node (lf 120407060603027) (lf 1026906484464451612) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550638) (lf 5534689829625983565832) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859779) (lf 7674755369545411149892) (lf 1859779) (lf 1859779)) (lf 3359063)) (node (node (lf 3422871587) (lf 9150539923744552026166) (lf 3422871587) (lf 3422871587)) (node (lf 114912455598217) (lf 8191120055436793167880) (lf 114912455598217) (lf 114912455598217)) (lf 130857723052202) (lf 126452897726488))) (node (node (node (lf 13221666949) (lf 1035933476740448320) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1035953267077333092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 7010456383720266088468) (lf 1728595) (lf 1728595)) (lf 925761)) (node (node (lf 12013723795) (lf 774704900767711256) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 1103475378200330276) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 8191264178321450680342) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 103914654638235) (lf 900814491930394668) (lf 103914654638235) (lf 103914654638235)) (node (lf 614467) (lf 6051207670890045292552) (lf 614467) (lf 614467)) (lf 9003074085041039229092) (lf 3228009)) (node (node (lf 11611185315) (lf 1116994970223247418) (lf 11611185315) (lf 11611185315)) (node (lf 14698504387) (lf 8781532959386884407304) (lf 14698504387) (lf 14698504387)) (lf 62129856913489) (lf 1008892087498440732))) (node (node (node (lf 1155085) (lf 1117002668079775816) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154988) (lf 1103478674856214536) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1531270608053633044) (lf 7674584206371291693076) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227913)) (node (node (lf 954862087519248530) (lf 98964502642712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 1103509463463952426) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7674728324857902694426) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 1116987274044571692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 8191047997842755108872) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941351) (lf 3449251)) (node (node (lf 127005875298467) (lf 1116998269160849472) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 7231790286609372577804) (lf 130306155323589) (lf 130306155323589)) (lf 2007267) (lf 1035922481624170540)))) (node (node (node (node (lf 1335431) (lf 864791193341919286) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 1117009263874408532) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 778319) (lf 7010483400919983849484) (lf 778319) (lf 778319)) (lf 8523800631)) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 169328347856932) (lf 1103473178103300116) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068439) (lf 7010456384819777716246) (lf 135804653068439) (lf 135804653068439)) (lf 3293463)) (node (node (lf 18143619768329) (lf 774704905331245084) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 5682227753418909384712) (lf 12685058205) (lf 12685058205)) (node (lf 123710025113761) (lf 8191237165519779430438) (lf 123710025113761) (lf 123710025113761)) (lf 3457357)) (node (node (lf 106113677893777) (lf 1026919679543509044) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028805) (lf 6494001586253917896712) (lf 7047028805) (lf 7047028805)) (lf 15638257893) (lf 109960491499544))) (node (node (node (lf 4630618117) (lf 1008908580441292858) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 9150593986731289870426) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755400) (lf 6272568606372032331796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1941693)) (node (node (lf 1543675923) (lf 1117018061242564708) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 1103492969447112726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354475966664) (lf 8191093041535610290198) (lf 136354475966664) (lf 136354475966664)) (lf 3227941)) (node (node (lf 981870491076804746) (lf 1116978477951549468) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362477601) (lf 6124985639985762959368) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727339076) (lf 8560289163674697580624) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391835)) (node (node (lf 12013838499) (lf 1008906379606097974) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 7674638242969750470664) (lf 15638077641) (lf 15638077641)) (lf 1941709) (lf 9060728856))) (node (node (node (lf 1368199) (lf 105562445430848) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1117019159479058534) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 6051252713483388846100) (lf 6107586627) (lf 6107586627)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 85769423388696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1103492970386636836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 6051252716781923729434) (lf 14832853149) (lf 14832853149)) (lf 3260721)) (node (node (lf 103914386186381) (lf 918828889500385324) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 7010438362724686807048) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3244399)) (node (node (lf 15369412773) (lf 900825487046672448) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 8191291192222633558024) (lf 44535388921869) (lf 44535388921869)) (lf 7584161873) (lf 85770967695388))) (node (node (node (lf 1207006484530044932) (lf 1008918475777507404) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11879686289) (lf 1103496267042521096) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 6494019607249497178132) (lf 14295916693) (lf 14295916693)) (lf 3178765)) (node (node (lf 30238247673875) (lf 1116998268757737496) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916399583387) (lf 1103503966308384816) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 7231916398394055458848) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 6375612447) (lf 864790092957876276) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 6493974564656153624584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365787996326) (lf 3187075)) (node (node (lf 11208532105) (lf 1035937872975020104) (lf 11208532105) (lf 11208532105)) (node (lf 121509793800333) (lf 8559955859918876213260) (lf 121509793800333) (lf 121509793800333)) (lf 2023635) (lf 837768496066019380))))) (node (node (node (node (node (lf 286739) (lf 954862086377865268) (lf 286739) (lf 286739)) (node (lf 1368201) (lf 9150539935839179931724) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898132620) (lf 6272568601973985820684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1108019663920054450)) (node (node (lf 7527046280383705464964) (lf 112159515082828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1103464381473275916) (lf 3691421747) (lf 3691421747)) (node (lf 6376054867) (lf 7674701299961603538964) (lf 6376054867) (lf 6376054867)) (lf 3162383)) (node (node (lf 10256632915856673923090) (lf 116556688949272) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 855787295844155546) (lf 1103496271069052996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269373646) (lf 8560226086891635212320) (lf 123160269373646) (lf 123160269373646)) (lf 3211591)) (node (node (lf 6375596055) (lf 954862084565925940) (lf 6375596055) (lf 6375596055)) (node (lf 5839118409) (lf 8191075019440519381000) (lf 5839118409) (lf 5839118409)) (lf 57731273498697) (lf 85771235328024))) (node (node (node (lf 1335443) (lf 1008906381418037302) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 8412724221582542372950) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 6272640659568023879692) (lf 16040730831) (lf 16040730831)) (lf 16577781943)) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 12685058227) (lf 1103496267847827476) (lf 12685058227) (lf 12685058227)) (node (lf 16711950551) (lf 6125039690877872898070) (lf 16711950551) (lf 16711950551)) (lf 3195163)) (node (node (lf 1261025489527668744) (lf 810733703289798684) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956087) (lf 6493884492663606050824) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 8781650069469870669862) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 123156108116112) (lf 98964503134260) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729796874309) (lf 8191102041038283653128) (lf 57729796874309) (lf 57729796874309)) (lf 15906463915) (lf 117657073008664))) (node (node (node (lf 10000343173) (lf 900825487919087680) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 9150612004428334268512) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 7674521155976508391444) (lf 123709085524113) (lf 123709085524113)) (lf 1040497)) (node (node (lf 3422740499) (lf 126453166358630) (lf 3422740499) (lf 3422740499)) (node (lf 12819292339) (lf 1103472079396962336) (lf 12819292339) (lf 12819292339)) (node (lf 1558295504352788506) (lf 7010555464011580047382) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711)) (node (node (lf 15944730714125) (lf 6863008545114027376684) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559217) (lf 7453151213295266594824) (lf 12953559217) (lf 12953559217)) (lf 130307766132963) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 1035927977370370102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081278531) (lf 7674701293364533772296) (lf 50033081278531) (lf 50033081278531)) (lf 69826572574823) (lf 819740903148535836))) (node (node (node (lf 145140366778372) (lf 963880280480464968) (lf 145140366778372) (lf 145140366778372)) (node (lf 16040452263) (lf 1103463281693196296) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7231844334202947633172) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 46732801187861) (lf 954857684640038936) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039991) (lf 1103486373450989606) (lf 2039991) (lf 2039991)) (node (lf 14832803997) (lf 6272631660065350516762) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 103914654638221) (lf 963864886713696300) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 8559964864919107715080) (lf 55530505183301) (lf 55530505183301)) (lf 7449927719) (lf 3359091)) (node (node (lf 161631833481250) (lf 981890279399964736) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912724082885) (lf 5682263784414951669772) (lf 114912724082885) (lf 114912724082885)) (lf 974931) (lf 954857688331354156)))) (node (node (node (node (lf 1106053) (lf 1008905281637974068) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 1117004866230616140) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 5903651734897633214476) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 18120032286) (lf 1008922873824018516) (lf 18120032286) (lf 18120032286)) (node (lf 12282405043) (lf 1103478675124649996) (lf 12282405043) (lf 12282405043)) (node (lf 7986667543) (lf 8191264177221939052564) (lf 7986667543) (lf 7986667543)) (lf 3293455)) (node (node (lf 118209782145171) (lf 125352782102552) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107381) (lf 1103503968053215306) (lf 12685107381) (lf 12685107381)) (node (lf 6510338129) (lf 7453250307880231714852) (lf 6510338129) (lf 6510338129)) (lf 3342663)) (node (node (lf 53328528777241) (lf 963869284760207412) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468220762757857346) (lf 6493992579054663139336) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 66528037642341) (lf 98965375057944))) (node (node (node (lf 1089541) (lf 100064618856502) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9150611998930776129622) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8560054939110678544396) (lf 1712209) (lf 1712209)) (lf 206716307161192)) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 12148056213) (lf 1103466581167652886) (lf 12148056213) (lf 12148056213)) (node (lf 16711852233) (lf 7453205264187376533526) (lf 16711852233) (lf 16711852233)) (lf 3490077)) (node (node (lf 10404368998033204142098) (lf 9150539909450900865052) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691405487) (lf 7674476113383164837896) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 7453340386469849055280) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 2617548835) (lf 864791191529979958) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077006856) (lf 7231889363602151653384) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 15235375275) (lf 123154631229464))) (node (node (node (lf 11074117765) (lf 963875882702389312) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1117015861346893920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 6051225691885624573972) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991329)) (node (node (lf 12013707411) (lf 9329164400) (lf 12013707411) (lf 12013707411)) (node (lf 12819292311) (lf 1103496268653133856) (lf 12819292311) (lf 12819292311)) (node (lf 999920078253867162) (lf 7674728322658879438870) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 1279039888305586188) (lf 819749698637578284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 8781316786604770230280) (lf 1597507) (lf 1597507)) (lf 128108474179749) (lf 3457381)) (node (node (lf 55528894341157) (lf 1116992771602710582) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 7674728314962298044424) (lf 13758980291) (lf 13758980291)) (lf 16040911055) (lf 954848891969896476))) (node (node (node (lf 1269899) (lf 1026930675263766600) (lf 1269899) (lf 1269899)) (node (lf 167130062790700) (lf 1103472077786349576) (lf 167130062790700) (lf 167130062790700)) (node (lf 1744981) (lf 8560009907512451268628) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 117110136348821) (lf 1026919677798285336) (lf 117110136348821) (lf 117110136348821)) (node (lf 2040001) (lf 1103512761730449446) (lf 2040001) (lf 2040001)) (node (lf 69825498701915) (lf 7010528444612839030810) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 1035922480751755308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 7231817306008113594376) (lf 125908377182403) (lf 125908377182403)) (lf 135805726957799) (lf 3252619)) (node (node (lf 15503515811) (lf 9150611986836148224064) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871749) (lf 6272559594774731063308) (lf 130305886871749) (lf 130305886871749)) (lf 679987) (lf 1008900883591462956)))) (node (node (node (node (lf 1597573) (lf 98965375664180) (lf 1597573) (lf 1597573)) (node (lf 1450121) (lf 1026937271729553492) (lf 1450121) (lf 1450121)) (node (lf 647243) (lf 7010456379322219577356) (lf 647243) (lf 647243)) (lf 8121147447)) (node (node (lf 1695889) (lf 1117009265149542484) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1103464382010146836) (lf 12550824099) (lf 12550824099)) (node (lf 16577716439) (lf 8560289130689348747284) (lf 16577716439) (lf 16577716439)) (lf 3211543)) (node (node (lf 117659959222406) (lf 136347898544152) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559213) (lf 1103512766159634536) (lf 12953559213) (lf 12953559213)) (node (lf 15101321437) (lf 8191291207615796346916) (lf 15101321437) (lf 15101321437)) (lf 3244363)) (node (node (lf 10625756950164884652056) (lf 8486529193584326639668) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1468229559387799618) (lf 8191093033839028895752) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 13282160193960349040712) (lf 105562176487448))) (node (node (node (lf 4630585349) (lf 954865384912748602) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 117656200806486) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220488) (lf 5903633724897170210836) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2007261)) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1103475377260806166) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983060) (lf 6272631657866327261206) (lf 136354475983060) (lf 136354475983060)) (lf 3277089)) (node (node (lf 120409073885339) (lf 1026906485403975708) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 5682263782215928414216) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859747) (lf 8191291225207982391364) (lf 1859747) (lf 1859747)) (lf 3408215)) (node (node (lf 6644097059) (lf 8412679167994082541622) (lf 6644097059) (lf 6644097059)) (node (lf 15638012101) (lf 8560054936911655288840) (lf 15638012101) (lf 15638012101)) (lf 129757540335786) (lf 9060614168))) (node (node (node (lf 13221798021) (lf 105562176880704) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 1117018059967430756) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7453178241490100633620) (lf 5839167571) (lf 5839167571)) (lf 794689)) (node (node (lf 14161207443) (lf 819740897712504856) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1103478676735262756) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 8191291199919214952470) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 121506840682651) (lf 7822338316140471222316) (lf 121506840682651) (lf 121506840682651)) (node (lf 680003) (lf 6124994647185017716744) (lf 680003) (lf 680003)) (lf 9003056068993060733092) (lf 3309929)) (node (node (lf 15369281699) (lf 102263038017594) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 7674755336560062316552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856913457) (lf 1035913685262712860))) (node (node (node (lf 42334217805837) (lf 109960223506504) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 1103486371437723656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 8191093040436098662420) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 954862087049461892) (lf 102262098051096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 1103486374122078256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 7674584212968361459744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 2214846491) (lf 9150404814656219037748) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 6051252706886319079432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108016365787996386) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 8486529204579442917448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 7453151215494289850380) (lf 114912724033677) (lf 114912724033677)) (lf 2007251) (lf 1116987274648551468)))) (node (node (node (node (lf 1597575) (lf 900819990092513334) (lf 1597575) (lf 1597575)) (node (lf 32438613270563) (lf 116556689178708) (lf 32438613270563) (lf 32438613270563)) (node (lf 909391) (lf 7453205258689818394636) (lf 909391) (lf 909391)) (lf 7986798647)) (node (node (lf 1695879) (lf 1008923973604081750) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 1103475377126588436) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553951382) (lf 7231817313704694988822) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408153)) (node (node (lf 18143619751945) (lf 9150359765465805717532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12684992669) (lf 5903588682303826657288) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 8560199068592405823526) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 123705863938193) (lf 1035926877858742324) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899512329) (lf 7010510420318724866056) (lf 4899512329) (lf 4899512329)) (lf 15638257865) (lf 112159246352408))) (node (node (node (lf 2483200005) (lf 102263910432826) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1026940570264436826) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 6493929535256949604372) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 1812111379) (lf 126452897808486) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1103496267982045206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 7231871356900223533078) (lf 1794139) (lf 1794139)) (lf 3260709)) (node (node (lf 981886983751221386) (lf 7527082324569524437036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575613) (lf 6272559592575707807752) (lf 12953575613) (lf 12953575613)) (node (lf 1603338648727339044) (lf 8781695136252470034526) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440987)) (node (node (lf 15235063971) (lf 8486529194683838267446) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8191147077034557440008) (lf 14027399305) (lf 14027399305)) (lf 1941677) (lf 9329164312))) (node (node (node (lf 1122313) (lf 918844284206678088) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 126452293828710) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 6125039689778361270292) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 1220629) (lf 1116978477548142616) (lf 1220629) (lf 1220629)) (node (lf 12953510069) (lf 1103496268921569316) (lf 12953510069) (lf 12953510069)) (node (lf 15101305045) (lf 6272613645666841002010) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 121506572230797) (lf 9150503889449974857772) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 7231799291609604079624) (lf 15235326147) (lf 15235326147)) (lf 7449944167) (lf 3285391)) (node (node (lf 15369281669) (lf 954868681635692608) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8560226073697495678984) (lf 42336231399437) (lf 42336231399437)) (lf 7584161841) (lf 85771236130844))) (node (node (node (lf 95118293082253) (lf 1026932874287022156) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 1103503963624030216) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 7010528441314304147476) (lf 14832804037) (lf 14832804037)) (lf 3195149)) (node (node (lf 47830433718291) (lf 105561572507672) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015911276699) (lf 1103509463866605616) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162959) (lf 7453367399271520305184) (lf 123710025162959) (lf 123710025162959)) (lf 3350935)) (node (node (lf 2080595991) (lf 900818889976905780) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 7010483398720960593928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846502) (lf 3219847)) (node (node (lf 15637733541) (lf 9150620998433449492552) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 8781316788803793485836) (lf 130305886822541) (lf 130305886822541)) (lf 2023603) (lf 864790093830291508))))))
set_option maxRecDepth 524288 in
private def p24982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4229424180e209026a9c0b51aa50f5e03983d6811701b4045408780da021a2aac60b0aa90ac630782b083ef01740fb422d80e208b26a2c0711a89045e02d811680d70164035408580da0212041c06d010502260368088822b016c08a411380b6044a2a9c60b0aa5156e305855a8aaf182c2ab45598c161562241c60d090504f6037813c827701bc09d4d59809635626a0c05d1a813a2629a802c9d0f032c0884e858b7a190236ac7650da93a0e32085c105d2078a0b6c5c10c8105ae0b6863f02d5307e60f814502862fda60fcc1f028e31a2740c0bb0223016c08846d9867609ba367c6d90d9d39fe329819a9cfb146c0d341a98a3606a273dc5070a1238ae23384d28dfb1d0c37e46c583021b14715471b8dfe1c6a352c77d0d4938b66ca82331c591b2611b803b00f1198e00686630d9139e6014837e9cef017416881109c2300ac1bf4ddf8742377a1dac04b07691d061178e5a811f023c70887409ceb02dc739c425014536fe6df807c8df709e405146c58d8a1bea349c75f0d2539c62ed84369cdf0ae46ca468d8d1a023a736c065071e39ae38286709cd308642bd4e67890a142a732c3d90899394e0d78e528a1f143c21d4e6386aa0f326e1cdc3011d398638387158efe1c5272fc0b301451a1e04786870efa19c403380030f0137160478dc5021139760328709800a0e3a345c08f0d0e1a2c3be876f0ce21c2472c838e9cb7176c6c84e578302395a72cc00500cd373e15c8dce9caf031472ac2b91bed394e2b387809ca300d40334e4f806201f2726c0670cea1b42725c1811c79392620b8e329c8f103c1aa8e4587460e42721c41d0ac638ca720c71f086d38ee04780351c7538fe29184508d231a440474e3d811e38ee343877d1c7319c40334e37890212f271ac11d021135462888d509c670e943304e318d0e023a717c1b30f0136662b38dd88f0336640f447698f021da42f84e2d80f21a0e34186c89ac7014c6b14e2b85ea0caa714c6750db5389e08e80689c4b00d40314e23823a373a710c33b04e5387e288843a9b9f373c3a186c903ce001c0018da69b9f19e434e8dce9b87370c0f54e1d8d321aa26d8c00d011e36c432e46d38e861b4a70dc05b0932044a70cc0cb1c051c3e37f870e9b0b36147064dbf9b7e023a344c689011d36ce17a808f1b6604b26a8c08f087635443434e178c8a296270ac6750d01384e2768a488df31e0437c46858e4e1bfc34246838e861a0a332c6650e4d198e3a186629c231d7c346473d8f021cf2347c68f011d1cae3c0872a9c1f0a2414f42f785120bda366c2230d9a1df436b826e8d8b1dbc3628d949c1b0a2414e4e0b875600dc0334e0985160ca417b4d8d814e3632703c4270145381621685069c07016c16781109beb0a246fa4e018efa1b326ffc56703d537f63b786c49bf71ad433ac76f0ce937e608e81949bef023c6e2810c9beb0a746c182f68def1e0c37b4df384c20cca6f8c669072d37be0d781e89bdb1b3c36c82709bd7011c6b34de98066018a33fc77f0cfd36466c882709bcf1dfc3674dc39b861b126f2c177028a378e047807b1b7f1a1c3be867c8d8308dc13846698e1e199604786690d21196e36086c90cb61994338870d1b7d378600181e88cc3023c343868b0cb6198433887091b7f36fc0334ddf811e0e443458ddd8ede1c226edc6c90e861c326ecc1b303d1375e2b38355072d37561aa848d072d374e2b381e89ba3148c0d54dcf80c600040834dcd80f209bc6e5c67f0db31dfc36c4dc980e6371e21180a29b83370404746998ede1a626e2c6991b871dbc3454dc18d1a06fc08346df8cca1b7a6dfc0050721363603681611b191a563be86949b7b00d408e8dbb80c6363e0478d8f0ce11aae3af86aa9b47368c3604db982fe041a6dbc77d0d811a9e3bf86a68e0b1df43824db5825e023c6d9c6a71b631dfc3444daf868a0cca6d6c6ab0ebe1c626d5c67100c536a600080628d371a6c3af86c69b4f041c6d2c0630d2a368e3be86709b4306cc6cfcd9903cd3676345808e9b3719943644d998d92023c332868e827f01bc09f4d9785c60cda6cac1b303cd04fe069813e9b2709bc6c8c08f0dae363e3be86869b1b01340414d8b812a0cda6c4cd890deb191437a4d8992ea191c4b84d8780de04fa37ac64d12e519be33786f49b07360c37b414b8256052a6c2c7730dcb1e0437246ef8f061bba6c1c7830dc51dae22c84728e6f0414160472d8ed617c2351c7750e5919ae08284c50e7a19ac39b84908cdb19b4351473b8f061cea6c0c7290e6b1e0c39a4d7f853e1bac336873108e535f614f86ad8d5a1b9e3ba86e69af7116c2624d79894e142a6bbc6211aeb04142484d7386321902229c2610459100627285c106e21002224c449012e114a6b8c45708e109060dd8241045935be00181e904e235b6360877d0dad35ae18883089ad30c5c3204d6780b202b40354d658e1606fe3af869a837b06f40df86069ac70abc0784d618c6612f26afc059016a0efc0354d5d885a028a6adc4e1080d35660568d5780b20ee40354d5589c2102a6a9c51d084a11426a8c77d0e3d353e12e85d29a9701cc1ad8d4a9a9b14742128506876b016405883b500d5352e1f3842307ad352618f86409a8f13a43204d45838208b23a6c7810e99111e22084470145350e2318465005935060e0825f03ed) (q (ReplayFast.packedGroup 6 0x1e1c3e280e50fa122de31081050fb60b0244bcc3517ca051461b47db987a0bd461a47378c421cda3ddc8411bea3de43ed812b115e1eec26b88b68f7721046fa8f790fb604ac457882d00e601bc71584d109a622a4275845508c2225c3dd8621020a038c2488d8108e53de6036806f06323dec7bc81709ef7138c45b4f79834222da7bbc0e51afd3dce14f8ecb8dda1cca396c06d00420044037872c9beb01b4010801100de3b2c3ed831905d220546fa8f730ff23ddc1a5872d8e5a05aa7bbc07300e233a40e78ea9117933a6036807100de3044673823319d137d61748815105a07246fa832911a53dd623084d29ee70c64036807100de092c129834b0c7605c2765cecb1ee605040368021002201c403782e90f7603c440a80e117ce313c11a8c509ee705040368021002201c4037820d05d21eec078881501c22f9c629823318a13b2e3fc806d00e23b2c3fc831700da01c41068f718b7e0942765c27b049515ae2b58606916f3b2c45b4f6f8e9e14f266fc06d00e201bc6098cdf029231427b6c0311deb105c77a4f6b80e61fb476c87f09ecb193c3f84c1780da01bc60b8c1d9eca31940a38c1c99c719143ef4c17982e338a788c60f1e2138ae039806f1c55209e32788269ed336e41604c198292050c60c483f8c9a20fa7b3c64f1079305e62a8149182d3d960a1814517e5071602880868387070c0e286069ec73c7c18f80849ec3105c1aa83971cc20f327afc51b0a11375e0d786588837106c6eb4f5d818a37127adc4190e913d660c48d9c9eaf06bc0e84f55860204ea7a9c4e107de190211ec257047a3d460dd822c871b03140bf86891b3a37dc32e8dfd071a07b27a7c04900d53d167a289f49e9b19147a649fd8b26163c4fe4f4d8c9a297a4fcc5890b1a16144fc4f0b8c9a191450149f590fe27d4323864b13e127d6531865513e921fe32686450ca227ca437c4671e15217e437885f06d221fa437c36b06ca21ba7a5c3dd07b62fd27a4c71b00193bc605a80a717f10b1620883a31de20e5215ec2bd0bd20b127a1c3431e853d1e02980f69e8b129c0d54f43812a0cd27a0c17f018a04b270fce1f0d013cfe70a80789e7b084c5ef4f3b80e209840514f39817a03145f34f3780ae00b279ac1b1046a0882299c5330c4e181a367c26f0d9e0882799c1b10462088a798c41f0abe0e42797c5db04e53cb606981149e570c0413083309e530c042294f27894212941bc4247848e02a40434f2589d202040ba4f238a4e14fa790c45708e503e623384ce81eb03e400980f48703098c120437786ee005c1c04f1f8156021a78ec6ed05393c6e1e88ed885230a441844f198e561d3429e85eb08e13c5e23084829e2b0dc42414f138c52127a788c3150c81360e6c18e0e9e1f14b42d84f0d89ba3c2e09b84ce9e1314bc01647218e061c82783c46109993c160cf80a29e07089c2d94f01844e0c0a77fc459098d3bf61308301066d3bee20d87489df301b405380a29def136c2694cf399e605fc77b4cf39df232740c38cf29df306140c0818919453bde0c1818119993bd61aa83a51de70e44778ce6b00cd3bbe7778b5d03122d92777c185030e2f22776c0b51ce53bae24687631aca0432774c5310b610cae19d868f0dfa0caa773c4e302e93b9673580649dc7034c08845018a02119c2664ee1812e14c474d4edf8baa157c2e44edd830a0ae40834edb8a9e0edc1bd4ed988ce135c27d84cc9daf03340a8813a9d5316ec7544ded846206c46f646638cc607a26cfc1811b3d3a2629b8e889cdf37f47374dd1869602cc6e84ed58e1e0e3a769c1670c813b4621283bf08a11cb607b84e702e1130e396873f09853af60598ebc9d9f06bc7128da303cd3b3601081109d97194c4654ec9868e1902763c5bd0b6d3b1629685529d770ccc19a83131d753b0e02d80a29d83149c2a14ebf85ea06040964ebd8696069275dc29306113ae62e98eb78a6216da75ac351071d3ace24281129d631bfc3654eaf81960452359c19700f619fc3594ead83d2002c1c84eab885a3a6a6aec2691ab93aa629685b69d4f14c42bd4ea59bf6065a751c3e100f53a86246810c9c831d247204e9f804e078a74ec51908a13a6e13485d29d33126408b4e978b6e14b429b81e29d2b08bc0434e93856637da748c2f3066d3a3e27286409d1b019c6d18d949c8b183c30482f08edb158c3b68dd8849f028419b424b849e18f41254ded9bda088a71ac269066938c62a7837c9c470bcc19c83309c3f19d40314dd581560fdc043435f84e21954137435d86be0d743034dcd87fe19026dcc6ef0dc51e0e01d82371b991dfe6c78de88efb04746dc4775845e1b623b7cdfd03cd1db66ed83908ecf05e46de47658826387a3b1c4191ba91d860bc8e348ebf05e4711475b88223912396c7750e591a863ba86a08cbf1dbc32f47558ede1d5235ec76f0d791d263be8e308cb31df432c47138efa1d6a380c77d0e251bb638086ec8e731d2439c47318e921cc2357c7490d5d1c763b2871c8e231d94388474f8eca1d3a333c7830ccd1bfe37f87628eb31bfc3ac47458dfe1d12393c6ff0e4d1d0e3a187608eaf1d0c3ab46b78ebe1ada32ec77f0cb91c0e3bf87028d771dfc35d45f18eda17c2333c7670be10036333800c8cbf197c006465d8cba003232cc65900193a2e17a8181065536e60628db888a7) (ReplayFast.packedGroup 6 0x31aa1d5c09f0a0e142425184970c1232dc319898505de0eac26d8c790c810eae02e801f001e0de466a8c2d1a0e340467d83ab0ac6218c4388c0710bd30b602d811d185a314266ac059170a2f7c5e7839d18a131e604e80930b8a0a0c02e805905da31e410e4c838126320c60882eb19ba18cc251805919aa26145ee4cd599c60bbc66a4ce3823a34241d28867020a0b9c40f4ce1812606ac18c81a699bb0bac6088059013e024c3198cb719ba11445ee4cdd85de006c0078cd51936331266ac05b19b632cc1d28c50998b046c08e8c6c905f016c02c8b65105e2e1a65bc09319070bbc0d5482f82322d2a175c09f095214246088633190612bc02c86090126016c00d800f05d62d9466d8cd70762113c668803705de06ac659811f1dea312466a80f301ee0fa43c942eb813e12a42848c11095e016400d800f196e331417282eb105e03dc0828b4b111a03944044cc5813e142404980590036003c0d58b870232326c5a54cb78126006c007811b023a0bbc0d58c6d19370bb407b4c83813e027402e855d0ba6320c692855f1a4d320e2b185671a7d20be4128649105d31fe4558649113931f63208c79801e00742e085c503c531c618f8f2498a7137409b816e903720940c9881a98a321b43cd81931089306e60d87ac989f047408f8c41874a312a61ec11d023e311a1d5cd010756341a617c89d03262132616c3a519b130ae603837c8f270c746a3478d861a0d3239cc78d1c1a1e4a379c7390de51f3e3e187ce985303944908c279d96383a424c7a1111e064c4244c1b8cae1e5a60ac4911b0211c2609c7b50f360e2c3d24c118f6e194c3d64c0f913a195c4264c0780ba14ac2bd4c0190da195c4224985813e024c228492b88ae24846c08d769243039479049018cee1c2c1d18e5c91df001403245af8b5a16bc2bb465b8cb607a246dc045014a01aa45bc5cf0a6215da44fc3f10da30d6c1eb465f817e051c0974223807606c411a865f0da2088a264c4c91b0d226e0418087107f0c4c6a3483d898204c241dc17f018a043241cc05509020dfa41bcf050ff92016402883711b60394495483781c2039c480480591de248407189848f9f1e143d080e70f191f0e40287c301ca1f3a402c0e301c22012413c05b022600840514823861a1902410c45f0c52181a2f3c5e70bd235fa3fec4e30a491fc631e863b02e205bc0268086870314b475483810b611fb618f85c5010209423f5c0131cf11f9e028808a8fc701cc0388eb68fc33c743a841d980da01c413d81d904951ca6394873509211f0603980710b6a026c04c807300e23ae23ddc89b113e13bc45647ab8c8a1934467479580e601c4754806d004a00442de88368f173b3417787bb0f2a1ff441087e305d21f043c584e70f551e2e3f0878b05160084008807100de1f9c07b80e5053e1b8c37586ef0e6222dc41384728f830ba43f0878b05161f043f388391eed1f0641187ab900e1fb417487e10f1601bc3e087ab01c204ac61a81050fd6193c25087f0907301cc037845508b2134c3f648378812101c221837c904f11643f5864f1ed5208e3d98f64904309ec18b806d00e23dc2406c74f0dd11ff6177883f0f751f6e14380e1053d1f2e143829e8f57008400882e901e11e5617787bb1d9a1eac3ca88188f670c64036806f196d1e5630b80730042004403882e90f2a1ff414387b301e21f2c070829f0dc61bac39a87310c9e20f43ed8837100e20ec2508839020a116c2488c3d188a130462747db80e611cc790845910723b6441d47b386321cb40d08f668f570bbc3dd8ecd00da01c403782e90f560c64396834b068606843d9882718020ba418c872d06960d0c3d9809900e601b403880230fb620844068823046e301c15c8c269047331415c8d18901b08240fb82071019208603680711a5208dc615480d8aba06044068c2d185e3924592480d8aba08dc01d8bad1a5a3bd469547db85d20c64396834b06861ecc04c807300e2008c3ed8d0d1882343c0c0820903ee081c688855d1c922e323edc07300e208bc008802310191ece117807300da004403880230f660bd4685880d18451ece1178073002201c401188208f570ba411782ef0f763b34039801100e2008c3d9834b0686338c3ed87ab10433054674880d9d52078a3d5c021002203c4036812b05ea1eac5f9823319051f6e04881a706920d0c1a58021002203c4117806d00e2008c03787db0ff61e440708a9f18a22fbc63e812b00ee08dc411882118e2135c74147db80420044078806d00e201bc600812b18521eac5f782370fb51eae3e888070f56038440647db8fb631fc63882b903f631e2600cc13193633b467782b9046e33ac0fd8ce68f670bbc3dd8ce30042004417480f1045e3b34039806d00e2008c0378c1b19ba313c6298c01181e04643c78ea903c61ecc0e78c1099bb0ba4010801101e2306c04c806d05ea0cdc60e4c53846608d40a48ce1041a3372627c06d00de2f9c119823518a608346274c2980da01c4614814718f9342e11a82311861337e190834c982b01b4037823504623052611cc230466344a60dc07119be306c0a2814718c1306e66f806d00e22fbc0a18c1a996f138c0d081709883343465b82b91a1522de14588b6900f01cc03784d91ee91f6e3ed8897068631023e8c7d1100e1e3c07387a2900f038c07088068fa3))) (q (ReplayFast.packedGroup 6 0x72e1ac805916960324242805900ba2cf402d8b3514ce0e6400f800f0926125c0e584fb0942146c28b851916722d240bc8cb7075610447938c15189e190459b80c51cae37dc5a182b3185d072e02c805d167a016c59a87ad116a34645a483ab08220e8415d82b70d1e2d3c36f8d9b050a15a41c2862f0ef219b409382191682084c59d81cb035e21440f3833b056638d45a141cb86720b8c174826f104a203c0e581cd01f90a1614288b08577016c02c8b35012606140bc8b4319d22ce2142c05900ba2cf402d8b3514ce0adc15d8b4f050a15aa1acc05916960e64686805900ba2cf402d8b350a362ce428c8b49196e0eac20883a1073618cc0c9838b0912123c1ab80590c66017459e81af036e06d459d874b0ee2153c2a0862f11750d5e0bc8780836b06dc0da86668327064c45342bb9b3a37741cb800906b20d5c6fb82bb0e8d0ade2b38d9d1bba0e5c004835906ae37dc15d82b70e8f18bc33387708327191445540c98732027c04980590a1a10cc0c980c908a22d22064c50d01911a863208f11063203c2064c433032603241cc82eb013e024c02c8451172a38dc5e7839d1e7914561ce8bce8193064c21982eb019214543a386a1024e33aa064c1930732027c0498451019122e62c685931171383611b8dbe9beb006c00780f701e6183c3c940c980b210cc5ee839905d638dc5e7835100860e7402d805916c605e402e8ba5035e37d4063c6890d1e1e0432e8d9b0ad2159406380c903ce199c07e87710c5e1ee26fac05d00b22e9402d8b63013e0e2420b81e917ae1b0c32e80c516e634b62658506832710cc1cc82eb00ba016c0c98d2d1c6e37d41cf8e0d130a346c66781af023a38943388db70ece0e240f44e0d85d638dc7064d318126340469f81a7069634c2706c09f0126114468082191a7e069c698c1611a620ce40a08783186537d61cf819307320bac71b84331bea084c6964df5813e024c2288d149b1f19244684d818f7a1ee2696c43307320e7c1d28d2d130a34e23dec6450f7934b60c9839905d638da607cce10c81064e2198399013e024c0c983a50afb114464945798afa17ec2bc419388660e6400f800f073e34ac4c28c891a5a11fc0c9837b181e35de1098c74981f0bac6bb8d810c9e0ba46074d818b8a35a26bbc05d18f606bc02d8c471a7e31ac61e81790ebe38946e782b30ce2321c6db8e3503d2159c64a4d3f812606aa0c9c05d18f60bac049853906e2153c63a8035035e34fc11781d30d7a1aec36d86730432321413780630672064c0d58c6a9a7f024c007808717f234fc11b8d478432321269fc64f0fed34b61cc82eb097934ae00f800f0c1a182c1be8aa49a4f00c46dd4d25803e003c7184d1987322612689c1690105344624284b29a1f00c470f807a9a1b0bac25d4d098a961902677c45f19db139478a4ceb8c9e1ee2311c4cb189d10ce21982eb0c4533a61a181aa99cf1694109855d1722338e0d78780993739841e44c5186260cca627c01b027a20fc6c34c2f813a0cfc19a4c1b855a0c641784c0f8fee204c0e788ba910721ec1c5888298032dec59c8b19028a2cda5bdcb7b163e051c5b44b7b8292050c58e48498c9e1f62415c1cf0a89188e32788c885d718cc175431590562092175c2ef05d6306c18a84a90946300404981ab0036003c1d18cd519ba046464d83ab80b20e845a64315862a306c1d5810505de11d432b864910b511d6173882487570bbc6074315862a338c1778093183606ac175842f00b2188c1d58c51023e12bc1e1884906c630bc31084570e5211d21d5c09f00b60eaa40dc00b00063bca311c2ef0126306c0d5809f00b6206c1d5c50919650c566278ce305de024c60d81ab05d610bc02e805919ce0acc0828867109a227461784af07860c545c48b7906c60eac2b182b905762dec3118b7e99cf0bbc04981ab013e01646738509170d339e177881b1835338e1778093183606ac17583a319aa30bc66e810510370b9c40d4cdd80b601641d08b6699ab01641d08b8898370bbc60d4c538626314a381c36d0e0619ca65bc3a300b20e6c5a24c838ca62332627c09f00b601642848b64905710cc41540fd820203f46d84c15803e003c2a5837c96f720a444988a308ae041460a487787460e845f148718b861902429c7ad08661eda422cd8f1c4920463f08f228d8b38a413846239c6a15f21d5c09f0c46142218ac09300b2064c0d58b8685d730441758c830756338404f85090946125c242809300b618cc616887108960c54362811f023632d41d2886301ca0bb440046c598220bac04f8c830a12121424b84a3075618cc0498ce1185a21c4225831505de1b1463783a510ee192c42246c580b6313c6284315985a338402e8059003e003c18a8b39169a2cf42b1869b18a20e745a2837d180e214c0c988b08d37016c02c8b3500ba2cf404e801b003a0ce418b830d06320cfc116813b16862cfc59b82b90d890c5634d831506321f0a34dcce10c7a182404e805d00b6016400e881116f22e245a98563017a0bb43e1831f062608b41998b7b16fe06cc0c282b903da1a6c086481180ba016c02c801f001e2124628811901ca038c5ab8b670ac60e745af837d180e1f5e40887930fad21c6319805b00b20bbc4388b8518f32d8c08c8b48985b006c00782ad01ed21c602d801b001e30b4658811b1936) (q (ReplayFast.packedGroup 6 0x2d1e0c3841d00ba01645a48b3d169a0f9c2b18b47187319a43b148b5819219942be8745091a143420e839900b218cc61c88b51192229c27c84a11a4a2cea61cc633019219942be8745091a061c20e805d187230fc1fb83f1191a31ea61fcbf90a4631745f44c39883a0f643a281870432123461c8523042630fc6318dbd18e530fe0188c3f18bb04744554c3f80ba317c1c48c5c9873321c642474580b20f6402d8b35188e0e941fb852318962f9461b817d0e8a086461f474580b6016459a8031074a312c02e8c3b0712084c61c457d8cca0e64064805b0afa12344c28c468afb1994064841d0732017402d8745074a15f43198985188e31ec0c38c8b17f20fc4646cc8d191f0d540f2c3a5115636740308ddd018e0e5c00381e51bed322e1cc898507b2351c643c03100ba31ec1c48d768afb027c049857c8e8b01644c28b488ccb032420e839900b601641d183a1166a2d342468c8706e219942868d608ccb01642a78b3b00b62cd40c383d909f2171e332843889f3016402e8b3d035e016c59a81870d221d1427c8781013e027402c855d0b8e174c5a74c8787460e8402c8b4d0c66032402d8b35030e017459e841d073216942ae821319c62cea459c8b30942229263bc34902aa0692624c1af03cd2eb602d86010bf6127a5c6c01b1b0e0c4c09e48bb8e661bb415248b58c8a19344664165812605940d348ab8e9237143388da8912312344528595114d222e00d800f06360c7c0784889839e0a94406854487eb027c04983f508991fc601a82371c3e393a0b1c01b001e0ab40b180f08f6f13841bc46a1862204ea2a6c3df07910e260d782370711145e049800f1a250e266df807d07121a046fe81e88397027402c801d045e08b40e58b2104622c920e5c233046e2e3207fc235175903be00f800f0c1a182c1be40c98f6e072c1cc8059003e003c06480ef0a32147c28b8be3073a03fa28bc0590a2e08645df451780b229fc04f80930036003c28b844d0b7a1a8228bc09f01261134319805900ba2e9c53f809d0036003c00e83e917a216f432082ad01e20bc40a0831f02d20c4c1598b31045a00f47168bb487d312042a640ef8192072c1cc8059003e003c0778bdd073603fe45d8bd081df072c3db80c907d20e6428d851701de0e6c07f805d00b2007c00788bb174115363f88df481ff104400f800f01fe000c2a68889090237d41bc48898446016c02c801b001e2f4c5af8b810c8218cc0bc82ad01e2306c6ce82b30edd1536208809300b6016400787f117a62d7c5c0863302f2339c2e085c30a9a021c5c8803b165503fe02d805901fe1fc45e98b5f170205e4319887d8822016443cc5bb19cd1fc62408c5a81ff088c07f86410c661fc442842238036003c307822290a3027402c801b001e00741568c2d01e2120418f8313045a2eba07fc059150203fc5e947f18822151e2a3860f10a1151e0d9805b00b2006c00780f701e21834240864116be056c60d8b6f05530acc1c642238c1a03da07fc481185a1902077c7b70a2e072c06483e9013a017402c801b001e007453e8ba517be18cc1548481179e03bc32082ad01e2050418f8313183605a411682b3165e2ecc01e82191c5a2ef2077c5bd019201640e587b707d22f7c1548481179e0d44250863300b62d8c02e8ba50a36024c0078547097e1fc407782af010a2e545978043035e03fc5eb84cb16e6169c0628223176503fe1a8841707be1e7c43d83c901fe3d223f8c0590036003c07888790fe2132c0ac8bd707be2cba3f8c0930b7e1fc243cc8890c8a222a2a3c0c900b2072c3db83e917be0aa4250809f0a150aa602c863314fa145c1cc801b001e30b407b84b90c820aa424b849318b6181c5e785470b7a217e42f887906ce22421f4c39900b2007c00783a1073a22ec5e740c9873e03221abc09f01260fa422640c983961edc06488b50a32146c624851710fa22ac25084ad09020d5c3d24c6d8ca21e5a1abc7b90c2a017402d83a3199e346c1d2838b070e0d5a455c3990036003c61680f701e6183c15781410c82316c1d1805b199e34540bc88aa98b7007c007837d0b820de2624c399003e003c45d8b438746340245ac399003e003c45a83a311762c2669b85231a0522ee24088ba916b21f41cc805d00b60e8c1d288b50a3e2c2425084ad09021e943dc8cd11a3a0e2c1c3861506af12243178771036b06d41ab4b09813e024c5a18b09185a190460ac5bd08992d0e00f800f11770df41bc85c11be922d602d801b001e34dc66b8d3d090205e469280f31a2e0504455cea51c4921f61cc801f0036003c43e848106fa0de407b80f30c1617043c9487d80b60e8c43e8d37199e146c08e8d0090fb14642918cd1023a340a428c2ad0c811fbe18f87ee8f6f0324175874b916a1934459474790fa10c445945418c6636020e6c79f08621eda0e5c399013e024c0e583a3074a07346498e9d192d07360e580c9073207344c283a30126017402d8c4718f61eb408e8c6b03560d0c1718c87057220920e6c39903960e7c1d1805b039a1464319851b18d630f46c04359803e003c15dc59d06f90736695805b1922312464585230a3e31b4662828507b20fd41f381cd191e316c20b8355189e12fc26683c908f61c5c69286751c4a31da142c09f012611320e6c3d907ee2fec0a28d0e83970d640e584a705d5) (ReplayFast.packedGroup 6 0x1a6e0d9865c8a83007c00784df0f6d0fa62ae8dc2871b052435942b7842615620eec56302b719a407ec39701e7002c3c040c9813e03cc049839908a207740ad83e9044618cc1cc80c909d6016c07984bb097a11f424f8625071a03f415684850cca160402e8059083a145c15b839b0a222e845ea856711610ade02e8059174a2f842b382b711850e3604f809d0ba50ab602c8b8107362e12111c05901ff14545e9839b17bd03f606484eb00b6056c02c81dd07d203cc04981ab06863bbc0d3816102a20d2c19c8ce1073218cc6b084bb08fa127c2ff83050426107407e80fe83970e6c5d24163965e0e6c59540ff97720e6c5de40fd8396364a079c15b03ba03242a080ff01e60e341cc805b00b203f45a28b5f1702061c24685230446058c28a8bcf055a21f45e940fd80b20e744268523171203f41abc21916f903f602c805b109a148c5a9848d16720e745c486330cca1074079838d09d60e64124864104261d1434d80fc8493016402d8b530cca1074275824906ae157461c8b82909b0d441cd841d013e027402c8517030e1234348870f072e15742b385d317c1202632087f3813e024c1fd844c81ff0324275818b03ba056c07980ff0a4a0e6404f809318291f9602e85478c4a15ea079c01b001e147c26f84e301e60fa207fc0c903ba056c2a080ff071a190228bc05b00b22d7c1cd8b628a2b0e8428a44f98732217a1f4c059196e2d221c6c0590036003c307860d01ee299a156c0590036003c3048633094e12b45a68bd3111a03cc1b4836509c622840b6887a8493027c049863b0a4a11342e085a482d30e6404f809300b601645af8b1b07360e7401e8b6316ce1134109821907b22d541c48b5a81ff10740be809d00b6016400e824901fe2d7c59a8b67055a0fa4319821311160504189816918362d5410c822d16360acc0218b5b1c5a2d62124c0590ac60e745a282ad07d230b418c84ad07560bc207fc48d013a016400e80ff055609241098b4d16660fa4616820d11160c4c2508bc1045a1fa41198bb684930164124851704262d3207fc48d09d610740be850d071a03fc10c854709f21d16156816907d113e60be805916762d0427c8d908a8f18e431e809d01260164007801d045e145c44d8b3b168208b41188b3e871b18f402c8b4d17a62e642ad82ad185a222c25087451012073c45040ff8c660e3410c863d013a016400e8b4117722e3c59382ad07d2222c1898745045a03fa1c6c63f0c7a016434d80fd168a2cac5c888510076151a07ec63d00b2006c1a88745063e0c4418d83e902762cec59b81af00860e3407e8f5c8e8b1fa45d684a10ab21f941b487f28d3701640e5830f06260fa459d8237163115060ad81dd01920e6402e805b00b2006c0078b57167a2e8420e8187091a0e6c1ce8ba51752147c2a082ad185a222c10980f10942145c10c83130fd2072c5ce454180b20174538809f01261904226821304320f641fd8b8b173a2c8c0218e0c87d3006c00780f0850b0ae43af422382c619020f2cea500c501f611b807c82cb148c4c2415b874a0e8c1cf80c9083a077402e805b02b6333c68d8d39030e1234319821303c9056e0b283e9073e077402d852302b6310c08e8c6682b70594291828509c214341f48061074a0e7c0ee80c90036003c111815b091a047468285410c8237d4156888b094222cc07882190fd20c6467e826d109915061cf81dd074a059429183e9023a3414319805d19f203242468187083a0e641ab8c8f19fd056e1ec841d00ba016c65f8cd3195a05f40ad83fb1812084c10c8cb9071233220adc05b0446006c0078641055a222c078851702b630246f28c9e82cb0fa414283a3073e07741cc805b0a82059408e8985199d059611189851a62340468a816302ca0abc63e457d891a1a6a2a0c98519110fa60ee839f07460e9404f8093073203242be848d0d36114469c84eb0f4a2eb42a083e88d371e942538d808a832eb402e86250a8215ea2bec05b0a82334a142c39903ba0e7c1d1809f0126016c142844d199d0eae1598dc2850b0e641d5863307460e7c064841d03ba01740c3848d04260a1468d81e59a2a06bc0f243e98c660e642d282130b7615620f2c1e5070a1e021d5c3a507460e7c0ee8399013e024c2268d3883bb03241cc809f0126016c00f800f07d20de4240857d03ba0e8c1d28c4b192612342258f270a461e9408e8c6e83bb01641cc801f001e0de4240847f06f603bc04f809300ba016c59a8b3d07562d342468b490ac60fd42258f27095a228c3208c070a561a6c313855503ba0bc22bec6330732007c00783e906f21204064809f0126016c2be874507461134623848d03251d161cc857d001e007c1f4805906f21204064805b166a123443d8399013e024c02c844d114a10c45a4457d801e0e6400f83e906f6152c2a7863300b20de4240847f08f603bc06484eb013e0274049805b0942127c22586250c521d141788ec90ba622d45a48b41169e15f42ed88be916b107402e805b0746311c63d8c75192a061c7294745819213ac02d8399003e003c1f4837908f6127c31285ff013e12041bd854b0a92153c04e801d05620c6c187822d0ba616ca2bec05d00b22cf42b38b4e87d30e641f4857c8ccb016c02c817d030e2d4a2bec0c9083a19942be8745030e123445a8b47074a324c2918c5d18dd)))) (q (q (ReplayFast.packedGroup 6 0x7c007837d0f622cec1c58383091e122431787730ee21d3400e80c7007e03a40aa8dd70d6219440cd415580ba016435a40e9873215040bc811900ba016467186a11645031e02e8059036a2e2a00ec1c90a8900361d0841107460e6406480bd01be016400e800d018e335458f8633043212ec25e8b7d08de03a41f88cef17060d545a283a319aa18cc06480bd073200fc04740e980b201745bc8093003e003c1bd8087010a14e42a7822f02822ddc01f81af03a61ae435f86bd1b6e1a4c36d81e701d209bc159829b06720bc2063c0ef0126016400f800f1a7e069c67080c706f20dec23f86410a96170c0438b32818f0d0c077805d00b213a432083ff0b822c8c5998b290c6616940c282b907d1003600e83a107460e6407780c900b21504006851b018e055459988b107fe068442f4155882203bc02e80590c66084c0aa83ff0a9616945918b31164215740c38ce282ab18cc208809300ba01643208349034a217c18e815516462c841788b1d007e06bc15440c78a360e642a083a1074603bc0648059003e003c1bc837b095a0a9c5998213018e00fc59042a78126003c45880870342170c42f40c78732007c007837908f60dec1d08411074603bc02e80590426152c2a48641099a0d245c6885f163a2cb45918b2102fe0d540d780c6801b0e642a083a301de024c02c801f001e335458f800d06f6021c042854b1a9100361d1805919aa003401f8b44801b01641d18b1f07e22e0c1aa805d16f20e6466a8633085e02f404784010019023e02c805d16f216942ae82130cc62dda00ec3a3085e032402c807500720a9c047801d09420e2466a8b8307ba0c5402c805d16f20e6400f800f06f61e7c2a78b7707da0d5a1c4c50d0732007c007851b07120dec24b859d110610c4459838b117d125e1d083a300b22f6c43b83dd091a21ea1c4c075085e0c562de8d5a803b11fc20883a3073203bc049805d00b2007c007801d092e34fc0d38ce10696050432088530aa20dec1ec85c500f63a0c3408ddd0c4618cc2d284bb0aba12141718397062a0d540808ba317760e245c9462387420e8c02e805917522f041f68b988aa30e841d1805d00b2152c2a88ba917b62f045cc83dd07d9125e02c83a317060f74311408f81920a9c23f803907460e640778059011e0fbc24b83d90c823384311ccd504322df41d18cd500b201745bc885309ef0fb45a2449787320fbc047801f01920a9c23f803901de02f4007837b0c8214e41d1805d00b233845bc8cd50a9e08645bb8b7d035e08dc0e988490d710fbe00f800f07de16ec1bd408f81920a9c01c841107460e6407780bd013e016400f850d095a125c66a851b10ee061c246862307ae12fc04784f68c470fbc41d449781920a9c256847b08fe00e41d1839901de02f4049805d00b2125c109851b0a920f641f78f5310760d2410c848d034a2efc5d38b97063e08dc1f687888a93007c04f80ef0126003c1bd83d70a96133c63b8640892f032415384ad003e027c23f849707ae0e8c02c80c900ea10bc06f852509962dec0b587d90c8a1f7224bc3a300b201745bc82a708fe00e403a842f073203bc1ec83ef0a4a08645be821316ee0fb43118b3c87db06bc03e83890d0204043b742a7807201d41d1842f073203bc05e801f001e0df41bc8c5b169e0fb45ac8b8f0c66152425c848510760fb406f8f530a4a124c24b84fb0c0e313c153816b0f862cf241dc3d90126016428d8f53069206940a081550f2601ec178868105661a6441d810d030e2dd25c7c39901de0e8c62d801f00ea2d3c007837907da2d641ec84110126016466a851b1ea621dc1a48187034a05046f14b59873212f43198c0f19a92d3e1cc8c5b003e003c1bc842f01262d3c6ad84e9097a069c3198cd4969f007c007837918b6101a35ac21917391a860bc839901de02f4049805d00b2003c35a8dc10336065c1598339067605040a18b9f010a2dac3508dcc8b8f05e420885e30b8d00361cc801f001e0de41ec8411017a01645c18cd506aa34945bb803f035e003438d83ca8cc706bc331487d843221f25a4c4cb02792d1e28f8640968b084c5bb424185f209025a0c1791b892c9e24986068d6b1ad43588699164d072e02e805903962e82428c0ef10a10e1e0bc80bd1bd219c433a86950ec20e1c6ce4b3f87460e9401980bd00ba33ec683821319ee06bc7128671109336dc6eb838503d112ce06480bd073212cc23f884916561d841758d10909300cc6d244b3874a0e8c1cf80c9003634e431984b309d2136c09e8cf502862122259c39f07460e9469c863302f2032405e8399013e007c59f84dd09ce0f5c2598d35090a105c6e24b3f873e0e8c1d28d390c660324049800f010a30cc0a4884990921f5259ec0df00b22dec0b58784967712843d2485187ea027c049800f07ee112c7b185410c810ff600f800f07fa214259cc48d0f492c9e59381089657061c2468108964f0e1c3a448b5846e06bc3c1888d06721a0435e8dfd1eae079c14d82b305e122c6049800f034a069c04180850a420ffc6b4489b87fe0dea446c23700f1222e320834918d921f6106855490bf024c69f81a50a423b4a219c50d0865214623f8378909b136c203480988661f52350c09d05f60cc20aec0930036003c0ae86a101051ede70a8de88e8b147c40444338a2210ca359c14900f5) (q (ReplayFast.packedGroup 6 0x7402d80c901be00cc1d183a519b218cc0208cb1187a023c3dc40c18432332a047c00d00b60e8c02e8cc1074a336406480331bd219c41098db7197606bc76781e90c2e0e142b2862f0cb21dcc06180c10ed10106319805b00ba33042a080ef003e003c1098cbb035e086466580410a960dec2d283d907fe157460581e90d0601f2020c05b00ba330404986410692069442f8141116a302a00ec05b0a2e0e7c1d18cce801b003400e839f0746010407480ff1686146c0478b0881ff0074064811b070d03a600e839f07460e9400680411a7218cc064811b01d101061cc81650081031e3068609097901061cc809f01261144064801d02360e7c0068519070e0102047c0c9003a046c2be40419a06061c20e848d1155007600680c9017a037c1cc8059003a046407f80c7027a055421785230a322e1c5c08bad06a201041ce82a704920adc04741558192037c05e800d003a0464063813d00b60ab428d815502c717dc2f9849e82ab016400680c9003a046406382ad0a3605545e8839b17b90556064800d003a055408c80c7055a148406f80bd027a121407f8163083a061c04986410692069418e8e9305e1058e20e81870192007408c800d0396088c06380df017a04f425080ff073201642dd84f910f1055608c80c7055a14840c9413d81fe0e6402c84b90c1a137c241846102aa0ab428d813d07362f442468163032716f40c9416391320e6c04f809300b2007c007887b07ae2f341ee84c102c62dbc0a98084827b146c04f8059003e006c5ee8bcf030e10742468351113206d443d83d717ae13041ef8b7302c6054c09e41b584460e640c985c10b4a15746f841938c8235541a4885e82ab03fc1cc8059085e148c28c8b8717020e74153824902a9031e07f8399018e12ea07fc39900b218cc07f842f02ca0a9c1ce8b80818f037c1cc809f0126064c25e845f0906139c27281a708960ab200ec00d01920e6400e80c7036a064c25e41b581be024c02c801b001e117c24184e709ca13640d38785027a02145bd419387320164319898501fd031e0da84ba803b003402c87bd0f7218cc25380ff0f4a14642468bd1073a2f8a006c0c9018e18cc00e80c70c6600340648193039a36020c9c2a9018e18cc006839901920594109819302360d64074811b006602f402e851b16760e0c2468d231a2e375c3388de883270e640638165055218cc0068059003e003c155851b17ba12340c984a105750aae0778165042601645ca86330126007c00784bd19c234fc0d3847f0c82086419c81410a962ef43c1837b07fe2cba154c0c70c660e6407782ab062a0aa425e8ce108fe19042a585a4855300341b180c70b02032408d83af0e221ddc02e839902ca01645d286330a362f7424682a90942228c45385690c5d0aa61cc8541001a0d8c06385810192046c1d787110eee0174077816500b22e943198093003e003c1bc8c5b055219042b483490c5e069444a831d01ca204a18ac39901de0aac06386330f72304c24280e90a822cec62d888a8557031c3198581001a0d8c0648399003e003c0e687b918261ed424286130c5e1dcc3bb872b0e220ebc0748b3b1e4e2cfc3d083e71db21ea422c8470839b0e6407780bd01be027c049805d00b2046c5bc8b8507ea214410c8b1f16fa00e40aa844b07b213da0aac05900ba2de45a38519105e061c20e848d1bee0acc15c8c2f16fd031e00683990192037c04f809300ba0164063815502360a9c18a81cd05560d5c5bc8b850ac6230c45c83710896128428c88a3091a20ba1abc39900ba01640b28ba50ac6230c2ca88be8557046c1cc8315039a0a9c05e80590aba0aac1fa83ef170a2f5c20b835506ae128428d889117b90d5e02e8059174a12ec69f848506860e5c5e3870b030a0ae40df810c8557046c1cc8315039a11fc077809300ba016400f801b001e19041ab837b0a56301c2aa8627055630bc178834906320c345bc8b7f010a04ec15c8b7b0f8d0d5e1cc80ef02360c5423f8641039a02f406f805d1d4e157407780930c4a189c25d8c2f06ae0d240d2879305e10d5e02e805916f22e145bf83e70a32061415c8b831dd620ba18ac0ef003e003c1be837918b60c542958c070fca18c425c431580ba016415382a90ac62e940b28b788553224c07280e30fad07363188399095a128c175848d039a2284153859111490a9e02c8bdf02ca2e220e6c09f0126017402c8371180e112c4518bdf0ac62e920aacd8102aa12b425181b596720baa0aacd810c620e6400f800f06fa301c60984a7182103a667587ac818f031c064811919d6031c28680c90232062c1cc80ef06c6016c00f800f0c620bac275848d0f4a128c5d6849f06fa0de462d87a10aaa11542338471189e1ccc37680e90c820fcc1fe84b3167903a60e480c905561f3c1898738818f032408c8399003e003c3d680c70c62129c2568c2b1825031e064801d82323602006c0c9001a04640e683990192003408c84330f5a15040bc83a1074603bc02c83d9018e007459983f107fe2f6c2e38bc101d200fc1068b9881d30d5402c83a3074201745d480c9023210cc20880bd17823b2410687971732375c38f86550871031e01c838c803b18cc064800d023205e420880bd073200741b884b9090a371200ec0c9001a046431987b9073210cc3d68179074210441d18363017a) (ReplayFast.packedGroup 6 0x117c526864d149d117e32486530c9e298a22ac4551326191c4ca44558c92194c4d344398c9e194432289ec886700a400b80f6880309ec12a43fd8ee61b94395829f0bde11ca1fcc0e701ca23821fac02d05320fce2348606821f11a40878f1287df1b9c39f43ed87da278432389de87db192c32a8a1e870f0fb432a8657070d0fb61f686490c8e27aa1f6c9f30ca627b20f0c37303c215621ddcaa91546190c55643af875e191c32688d0875f233432288c8874f0e9c323865512f90e9e4d3864b12f50e36322864d134d0e261c186470c9a26a21c3ca4d0c9627aa1c2c3bd0af10e0e4d3864513490e065688b150a222c4a1b6c18b19bd0d662c1881086af015c76d431d830236ca18dcd0b18450c5620f8ede81d301b407440418b7e010203ec03b00f90bee1d28514857718f41c042b7830620f2156c60d10410aae2c289fc8553105c73141cd89b20732153c4e10f290a362c18f228493137443742418b763c3a111c2610481079612f8d4483a7159c0aa41978cee1adc289819683a306843fe41cd826e03220e5c5ed053906de40d81ec836b180c2bd41938a5a16ec2aa416986863d120b3c35107250596055808882bb08c436c41559036196a09ec5910b16165452941258b0616442c789fe81ff27ec4fc89f681df036c26440e980b202946ae40c988c2133a060c337066a0c34184409f80860e9c29d836c811f10a4696408381a6380a020c227049900fe70e8130807303140bf8db0803b012c1dd806a801b016c02c800d0732024c00f800f008200e401f808314d22d4c0b28d3f034e00745b183390696050466e8b5b1ac2084c23f8b550c821e0c2a5889b1635020e02d8399013e024c00f800f073e0e8c1d280ef0106112c00e8cd906f20dec23f8d0881070e6404f809308a20e641cf83a30182023c04140c18126016c27480c1034e32c2060c05b02ca0fcc65640838732027c0498451074a0e8c02d80931962336460582131a7e069c10c8cbb067205043c18cca807f00e4020805b001a03241cc803f00660e8c08f808307b203044c28c0b0f6e1aca060c083073203041fe83f9003903061cc809f012611441cc839f011f03bc6e6801c81070e6408f83a5074600cc02d809f0126017400f800f089600746608cd906f614e42a782191976332c0d78e250ce619fc35d808f03a63a54605403f831600e4020800d0192037c1cc809f0126016c02c801f001e00fc58d81490106112c00e8b6306f2202423f817481070324006805b00b200fc58d8149031600e402080df0732020c404898516c5020e2748174807f0164006805b14d200e402083991a3200745b183fd086637343a34039808200341cc809f012600e41b1839f08a2145a01cc04119c2016c02c800d01920e6404f809301822d4c5af803f16c6112c42883d907ce2c6c5b08039082e0d54359867d0e020f2425f8b8d1bca2d4201fc059001a016c02e8b570192104466e843304262d5401f81af04322d6c0748b1b02ba020c5a8831f02861f52074c4330192052411b87ef10110306670805b01be00cc1d183a51a3233641098cbb196230f471286710ce619fc0608db700b6017466081af03d20e140478c0b02ba328405f8dd6811f05244464041801a03241cc8041011e0e7c07480ef0066147c28c85230a1a016c04f80930c821d141fa8cad19a2302408f817d1cca0e32077c05b01de2aea074c3a5073e00cc28c85230732027402e805b01d203fc08f817702f605f466d8ca3199a330c10982fb067e0cc465e82b31d9d03fe02d805d003632b46538cb51966214431982190426060c0c48c031952329464c8cab05f604ec0a088b481d30e941cf80330a32148c02d839900ba03a46568ca7196a32cc4288219083a300c65486890e9219fc35d867100c6084c65281af046e223407081d081d30e7c28c839900b6047c074812501fe3342092c05b10a2303407fc41d0efd03a608f80330a1a05240f2408f80821464291805b00b20034064839914d22d4c5b28665011e2d1c07f80e9163503fe20e805b00b2024c00788511ec605745af83d907d62d441a88b61017e050c26083c91b5a04ba074c05b00b2003402085230a322d94332841d16a614340648039029203a45b38059001a016c02e8b570ac6107407f8ce316a903fe02c800d00b601745ab8563083a08345ad81dd0f02122c243868d1b860a340db85f10d6e19bc0cc833b058103a602c805b04322d6c344867f111a084c5aa408f8a46146402d805916ca199402e8b5707320fd43f981688083016c02c800d01920e6402e801f001e00740208b6316ae10441d08cdd0c6608645ad80e918b6152c250837b07fe17141098b1b16aa00e411b81af0fee1e2404787e881d3016c006805900822d8c1cc801d01de150466e8633019201745ab84110126006c32080e91ad20c7c188831b034a04ec3e782f116a62d4425082b3028605dc6e1838b0fa503a6006804107320074077854100b601645b183a119ba18cc064821916b601745ab821316aa06bc320803f0822007c0078083163608dc3fb8789011e1fa479384a107b20df403e853901871a0435e81d28107024c02d8059001e0574043808316a20fc40b380bf16c22d4c1aa81771b61023e1c583830c2a1e040f4862f0d861dc43bc865d0e6a19b4061812502fa1242020c399001a))) (q (q (ReplayFast.packedGroup 6 0x223e31c863702dd188e2dd86228e07158c07941d3883e074a1a9c03706a60f7c3818066898f08d41ef84c6911b05ec348453d86ce14f2445c88b1a3e159c69d488b8ac6157c69048159d4e174a061c8bd0ff2073c40a403b807608dc061807c8dbb066435b86dc9107191448748498c8a212243dc6450c9a24ea067c0cf01e121e618c81708387070c116487788521b42032c179023a0192439cc41166921be167811690db38a413748638846113242fc0270275214e1aa84170721214648b8647122521263268914907f30d408e8b36907b015c016836f0d7120ee1718116905f10440d785630f011b3e0d882310d9d20960258d569043034c089481b808e03da409c0ad035520262b08def0d961d642cb40f38cd203cc1c847d78b761f5a2f2c3d11ded15462f28550898f131c404895e90231b14033480f80ae38440f148098c9a2572400c40f086d1ae602b81e2898f0bbc4a984c712b2129c40444c7900224fc35c895705ce23944a480e50c42131c4b046b9901e12b44ad44c7850e0bbc4728953020a1ae4263480f85de195c4a9480190020bb44af42b1861e0ac2404c65712b52006174865112a51fde21483d6851f183c14747f380ae1e4a3f7c06f016a371a3f6c271086e1fa639386e0813f0f6c04f47e58162016473947e180e2097c05147dd882e0d541c747d9830e3a822aac5bf0b4214b40ed85548faf14b42d940c989b203223eac1c90439065623a864f032a31fa175c11b023e32ca0cac47505d611d42788c8280cb06546fd80648e97139c6b942eb85d6363a23ac4750e951eb608d811917111a1e01a8dd71c71168e14386b9058511d602e805b0036003c23a87d50b4612bc3d6888f05da203c07b80e51875168e3ea82e70d0e209223ac4750b46003443686878952227408287ac8b471eb434385a30fab003443646878d0e0bb4407468785361a1c00684af10d91a1e407801b001e223c07b80e505d6024c02d805918962cd41d28563083a0bbc0d58c3702fa1a1a3e9c05d00b6189c32e860305b91f3e1888f008f8f16fc7814041862201020f0c4dd03c110160658112865705ec1954403880a18ec20147c38ace106c6ed81ea8d8f1b1c33b8de100c51ef608e8901074606fc3b08009000239b213fc27f04ee028a3dcc04700d51ede05a8e068f6b17f42ff80dc8bd30c4c037807101323aec2f440a5814a021a280c4dd0a011ec632588588aeb15d430347a98632068477345018a02028a232c46108ca361a3d2c17502e203347a3454b80aa03da299c2951b0d133e2a584cf14790a3e14785328f430e2c51c477b8dda1dec317446386de118c241479380e61e4a3cfc327064a251a0f0c13503c11e6e12b825d0b651e5e12b822c8f2b00f4751479386b600b21b0c36107ad1dfe30084d28e2300cc03243f38c520fca331c0511ba9166e16586068ab7109422544cf89e228920afc15f1321131e193866281a306bc6cf40cf819e034430343cf8b7e1902181c6110e21078623684ce803f0c7c29685bf044e16cc00f81e1026e0c1c1348eba83c3156c29685bf044e16cc2db842b07ae0d6c0ed855882bf263c22d84c6803f16fc0af801f0c161e14113852d0b7e16dc2d9842b0efe0c0c2ff8073063e020427481e10fda0f3c12982971a9e301c2cd854f08a2102a0afc60b09ba208a00fc2270a5a16fc2db85b3085601cc30583d7003e089c18f85bf0efe1e2418380a304ee09440af86408f130cbc05147858b7e138c6b4430380e60c7c6b58303026e0cbc051801f0ab60f5a3bfc31f00fe09fc12847798ef2195432589148ef323ec32388fe8afb00842be477791fa1954489476f895a0e223b4c6110c2e27323a3c5850b1e267a3a2c58714b91cee27a845b1ae915f600880f70af91ce632589da849313ec124473592e2073c4d24729940a191c50047118c3618744dc466b88b619aa385c0970a151b9e37387018c96195452146e793d2191c4f34445888a10fc05146bf876e08722a8c5510a7d1af619a826904ca15e2335c6210cd5131626286e288bf117c05146bb850e132235ccdb9053d1ad614380e5053d1ace094816e8d43014c74f46938dca1a7a341c4e7026e3dd2340c28708b235fa33ec16f02e219be02680f688af115c39444c58e761312333c65900a205ca332c1fb0af5132607284c88cc70a1c160465d8c4e15ea32dc7730c5d19660b78173014e021a1bcc01500560de2321c04b0439188e2d085528be300343cd45ed801a20022f4c06f00320a622e3c6110c2e184c4e44299860a0c1c0388297852e0a64016457d80de01b40b9456982de05cc05381aa88df0034439445f833a0d321c3c38708de0bbc22f446f870e15a4177846e8ad3191c32282ef1495156e30585c1107d15462f487e089df2034791448789de121a2a5c4f509de28a22a4c4f5144d150614380e11afa0532297c52f03ae1552290c0e508e5147e1b58f188a2f038c47a45158be617d42bb45138eae1c3227cc2870c3e199a1b9c55b0aaa0dcc78444f7801a218a272c80d054913267b989208977013c04544b3850e0a7211cc1cf00ee08e224bc30d05260cb4182449181ce0dac23c40f9825203e2247c36b1ae1122e3128576891318942bf4401862e1002243c4f1144511fe23d86470c8a287223dca1f0c9a2882238c45f08de191c3228a4a88df) (ReplayFast.packedGroup 6 0x84037818d100612a4089880b112e0b9c08287fa831b0bbc1d2806d004201bc0c68847095212bc089884f1096225c246892b05ce20720c6c09900da008c0c68be900620b9c77a855d0ac607dc62f42bd8022008407887c505de1f341738787004204443e48287053e1b8c37782bd064e1f7a15ec05f00e6160415f8403023a0af46228873082e0552201c07300da2fa47b68c68857f187c2b182be87bf0e944354307812201c40378141031a03840d28c4d18c20bd463241b58136201c25684a30a050316465864711a5006604280188187081c2bd40198032030c06288bd036a170446241b5842e03142c081b5119601b403883070422092a183c82d00da01c43fc830710821e2c42c832304da34a4108831a860f0a4418382f0836b0264038806f0182081c0da437b81321e2c19841b58bfe06d217dcbeb0a762fd20d3c50909ae134a062c6310b020bbc04d8099012201b4010801100e201bc10b821105da081c125806b1d4e205425884af077e0ee4409881b02d61f440d380c5118d069e039806d080601c42c0888b034e3d2c63a8c8117f2131c64440c385ce030a0d3c8810b06221a061c581117a232c2c188c50c4e07cc7534019818600640d382e7127d069e17388c4818700640618563118e158c32388c0818b192c42a40c38132026c2e98099004607dc0398ba3082e01b4591806f16d601c45cd8bab0abe16d42dc85bf0b7a180c3fa88850182030c03b831d173d030e0378b6b004203140888b5680330264038806f0032030c2ff86270181030e00c809900e201bc2c08ea7018615dc301837a8187160475383df05f6069c07d801901360264039801100e2008c75c85bf09a2181416a849f0d7a030c19b44d1813201c426840c385220bbc06181e3115212345cb44d180de0dea1efc01900e601bc2c083df09aa17f43008605128e15ea1efc01907be160404d809900e601c40378e7b0a1218ec3128eb90af215dc301894687bf0264039807100de160426b84d30bfa1804302857b06f707cc06041a78aba026c039806d004a00440d3837b16362d8417d84bf100e134428483df16be0a9c1bf43df86aa105c1ce83df19360e42268c807097e01cc5b08355082e01b458d8025002201bc2428467072e3bdc383837f0e2a15345af42fb8136009400885070a161eec25084a50a320df417d887486f700642c08499013601cc010806f022a142428582d709ae1dfc32e41a7834e006401081110b02189c16b8ea6834f1574039806d004a0044037858116a22c6c5b28b61098210740c18355034e0f2438b87191bba1aac1c8865f07320e7459a8b5f09020df20d3cb6500e62d840378b51098201b458d802500220f641ef8b5f034e0dec26888ae834f01cc5b0806d1636009400883d907be2d7c1bd84af06fd00662ae807300da0094008806f0f620b9c766801919e61d8c5a88b1b16ca2d84260841d06aa377c5b181a707920f641ef8b5f07620dea0d3c71b0d2100661738ecd12a6026c012809100e601b4008807100de1eec4038019034e2c945d888611cf6142426d84a908960dfc4ab8bb290c301c40398bb100da2c94012801109620df428c8861175d069e3dd88070aba01cc0368025002201bc17a8b1d16e2069c258837d0a322dbc430c40305f621820d3c06f00e62dc41aa84170f76026c0488e7b0a12137424281a7072e2da4387888c80331eec403809b004a00640488073002201bc4ac8e7b0a1218fc26d84a90532112c1bf82fb106925664038073004a0044038806f0962135c1be84d30a32181417d830b10691eee04d8d790a0d1d8e1738ecd12a61574036802100e201bc3b18b3116ea2ed417a87bb0e0e379c3538f351e822e5c0a081471ac62d2a3ddc07317b20d5420b809b01220094008839107320e741d08bd117ba0df425684508ec706142ae8073004a004420e848d0ec625641cb839506a20e645e6837d100e12b425187ba92b3107433447638aba1d8c6ee841d030a36724a9c55d00e601bc5e28b6d12b22d744a98bc892b301cc5e2806d165200940088959096212b41be851905f62f0c201886187be21824acc073178a01b4594809b004a0244008806f1cf6141c28484db100e12a4225837f178e255e17d83dd10c1254e24684c11ec11ec646989490f610c1e038806f060d2526038806f05c61e2c183c30d060d0c3e42c865511950a46038806f061e0a42268c07300de134404d8091004a004426b880709b6113c1bf83c2928f0264038806f059a030249fc8bd0b83160c46543738b820dca2a9c5c10aa509fe18f827e810b01c40398ea88083089c188804104a602a4042492595020e8c589486390c62622452c6090c1a183c4d288a5143923ee32688fa9203182430684b891ff19144d347478e8e265c2c4899891fb15fc2d2486386d6260222fc1af03d909fe13f845e87d70fac055886291eb193447848e58c1211c21f8c3f106fd234630586090c1a22fa466c5891215230e49780e5124922fe50a8a1d0b06286a45cc111004e07da458c60b0c1a22c4459c5890b1e2842458c60b0c1a229e50985851431229607289129147013404548a182fe05dc5a9489d8bc209ca3c1c33b0f05226e31d863d02e102964368e24808b01140524899809e3c7a44ac65708750d7e11b8dfd0db60d7a449c4e70905224603882630f6d)) (q (ReplayFast.packedGroup 6 0x88208ac485091a04521f9c1870306131a087c265150a009c06c810f0c0e0fcc31281f6821f009c132857303ee3aac087475d882635423aac5ad034e142a3a0c55d0ba51cb602c80af01451c861d1851917f104ee179814102751c7e0bd87488e3336545f747179b4607aa1aec35d1e6d1bfe02e8a851c4a018c5f5802f037200dc016835d17e91b761688be48d0b0e442b18684813f01640568d590a362fd47688bf906a210441cd809f07822ff400c865f085a028c131826717de1db45f6409f9ab22fd428d80ad1da22fe47a78beb013e0b9235ec0d31c3510d61d082e584362ff200ec1af0822025c216842b17f62fdc1728be902fa14443c087490ac61c7c5fe8435073600745fa4435882210d400e8f4a85cb104427982e50e1a37746cd8d9d03ce061c0c182b3098f131c5f242e586aa0b941c8856317f90026279803500ce19c43828db700122fb40d7856f03ce2ffc159842d08562fec5fb8f5b0fba061c0c1848517ca3cb45f3400989e62fc401a80670cf61c9c3388705081a00242ae854d17fe10b42158bfb17ee1f74242848d17ca22e441082d717ce392c5f9456b84622fba004c40d1c8e2fdc2158bff0bb6002421d4513815a3bc458c84f31ca1045608a8be4896b10742b58bfa85cb0d5420b87dd07220b945ff856704162fb2172c48505ca12d42898be4896b1214056848d17f635641e0851b1cfa140c25a84e71e2d144e0568821022e209c5f382b304d2098c1338bf317de2fb40d98d9e85cb12142168bfb091a2f941e081130026359a04fc35109e6104400c865f042e14ec5f885e10a26158c5f682670d7a10ac5fb82e50e42027a35ec0ad00b2028a289c51307211a161018bec8cbf35645fa835117fe0c542ea8bf1041e18c232ec5e1087519262b181e889e70e8c1cd8b191ab22fd21a7c23104e100261d1841f0eb6391c1ca800917ee13cc1a78bfa8c63157c5fa82fb073a3cc4289c5130b2d187634887810e36002c1e6460382fa05e45fd8be5084a146424c8508842b012405882150bff0e640354215842a2ff42eb841f0ace17fc3ae85c88bff159c20f8ddd1bfa0e442f4c00b1ba5170618a8bfd0ade16d610a8b188adf0e8c0e9456b882e10445fb8bf900e61f9228bc3e717e90d3e20885170eba1c4c6ee871f072239c4005835107b20d3c5fa45178bb610442e4434f885201cc2ed841110ee132c5f3818102ee05fc5f98be917ca0d3c5f685670b923ac40f4434f80b60c545fe8265014602b428b8b1880130d545fb835117ea0024002834f062a2ff42ed84110d221a343478e410e4e1bfc35586d307b210ec28685c90ace2fb42b58bfb10ee023c25f8be706ae04c45f582f31e662fbc3a081e48ad7176c3b28be91ab238f458c4315862a3cbc2ed855f074210442b587230eba10ec32485ca8ad7176c2af83a10eaa19442cc43158dae1c4c18a454d8746074c5f681fb17e2145c5fe855f0746176c2088beb006a019c33c867b0eae1c9c2cc864f0875145e1d181d317da176c20881ff17d600d403386790cf61b7c393889504e50636134818c89f30444069811717ce13560c184d189322fea263cee317cd12a62b38351083e0e5a239cd8305ed100e19d817b0db90be617c831f08a50fe62b7856a87e30c7c03f817486471e7c4a7832312a10f7e5598235150d0dee0c88906864f0c9c1bd891b01ca24621bdc0e101c62502193c8e711aa039c471410b823a042a192cb17061f159c576430780ae0dfa175c0510c1618341ad83f085cb0f6c40042bd8ac6157c57742918d0a10da10fc52309790766004838e83230fe428b8926831b180c2d580c0818b02c43dc40999e220c6407a402588b2038c23940198032193400c8645119d006601282ed003101b62ff86030aed006600c802505c20a4403681d9061d01b6766882d10820264048807300da01c4037878b0ff20dec42c832311960a0c1368cf11a5230c46978cc7043e105c1aa80310071009600c80c505de063417382bd05ca064401283130e59064601081110122004403780f1034a0bac3c383a50f3a12c425787af0fa2064462642eb80be0bac08d811f19310b9615e802105ce04440c682ef01320244008806f06620c9407881a5064e0c1c1728c9d182e046c3c3430780220084078881710861efc18387de864f01cc036806f17ce315c62a8c4d006205ec1d284171c790c9604c82ef05ce0cc415e802102220634036801100de00940b580f70946192c4218831115a1efc191810519390af601082e702220634177805f00da00440378325004a1cb40b5831301be0af407b43258f321ffc0488021002201bc07881a50f9a0384175c83f18990b96192832710310636177806d00420044037818d004a1cb40b5831301be03dc17384a3057a192c41888170f7e22b4421828b0646383c15fc621020a3da215ec7ff0f322074419885d0512383c6dc861d06520b042518105109d00961778024836b116c27c4025804a004404881ab0bd2129c25684b1074a1e7441a880310ca30a4434418d85de02440d2809b013202440c687d1036a128c41341b5900e12bc0da82bd074a1e7215ec0730236047c1758caf09820f7a0c6c011004203c4039806d057a307c1d2818d0f1e1e7425484af09621e9c3d187af1e421ccc37682bf05ca195c3cc42bf8f961e420c6c3a500da) (ReplayFast.packedGroup 6 0x2fdc1aa83cd097e1c2a125c0d317ca006c010840d0822028c5fc80b11de22c641428be881af08945ff806d17da034c5f2817f017609a41318bf317de0ae417a80d7035204c420e8411097e2fec5fc85191c09089620f806d17da159c0698be502fe1a3c3488d9b0e1e08941258bf10ab6374c58c800b00060e5c0828dba8497034c5f2806d17da107c0bf868f1b36159c1068def17d5089620f80d317ca05fc036820b97da159c6e1406d825201b410580d317ca05fc1128bff0412081c5fe8b190abe38ca112c0d317ca05fc094806d04161a340df80bb004e099c0fb82b30449082e069801b0042009c206841f083a2ffc5fd826703ee028c14a80dd08da0426234870a80db04a40698109041201b2084c24b17f2082c13280d317ca05fc05d801b004215c421387b717fa028c5f487a3016219c458c8695023a0422125c1f304022fc410580d317ca05fc20884d50d1e2ffc36f857117fa178413983391c69082e105820917f906a60698be502fe02ec6fb848d17f61a3c37e86890d4e3afc17a8e8b02820cac19c81a917d1082e09480d317ca006c010858100da099c105840d0822028c5fc8ef10f4602dc0588be90ce22fc458c86950efa0474159820e8417157410542258fb22fec21681068417034c5f2817f040e38cc58c406d8f6a01b42bb860101b904361808bee81fb019c00181e681af39bc35440d58572079a069c0fd01ae2ffc1338bed021a098c5f781b304ba2fc40f4856317fa09a45f98d950566034c5f382f501aa0c2c1098beb049608c419186ce821b03f406b8bff04ce2fb40698be704d22fcc1318bef05ea06cc24e40d784161b0c07e80d717e209645f682570219082e0698be701fa035c5f8825b17e6095c5f782f504b22fb40d9822481af0b6c5f680d317ce03f41328bf304be2fbc17a80d7012a02ec20f868f063a1b7c0a0820b06720cec0d28be884171b3c105871285b70b6c5fd84210755156e2b38ce317d6170410a8bf88757035c6ce8ddd0d1e366c2b38dd31b86002c1598397090a045a16dc41f01ae159c2d5410d9b322fba06bc0fd014202540698be701ae006c010818302ee06045fd8be917e63574024826517fe2c645f681d30ade0e641cf872117f22fd42ad849907ce3bdc28540fd85b62ffc010801b0756028c07e8bf3021a2fb40698be70176159c20f856d17d205dc346868f0b56370c33487810d561d0c5fd82b300160e5c2e684f51d2204c22b6c0491de213cc0e98b1885b70eac2e98a8501a6035406b80fd17e60b6c5fb855d0ad90b6e2d485ad05b6181a2b6c02100360eac05180fd17e604345f680d317ce02ec20b856d17f616ac0bb8be900923bc42798155163116ae6e182b31d3115b60c18dc30d1a0acc355879c85b70b6c06043ab881a04345f680d317ce0eac0c1817717f62fa4216842500922ffc5fc8b190ace13cc0aa43ab881a04345f680d317ce004c3478d9d0d22366c6ee871b034e2ffc1d5842317f2159c2f4840d012e0e443ad856c8757034c5f3840d021a2fb4348871b034e0eaa2b6c5ff16310eae5fb8bff081a1a4438d8d9d1bba1a3c3a183ab09822fec2128bf90ace0d542e4839108620f2a1d5c40d1cc5069e206842d08562fec1d58bf681fb034c5f3818101fa069c206842d08561a445fd8bf70e360eae2608e62834f03f40698be7030204345f680d701aa2a141d5855d0ada2fbc0d385ad17f62fdc20e84c10c3915b60d982f51bb2127636182259bce08920d3c5ab0b5a181c31281a7093a142a1d5c5d301fb2ffc0698be7030204345f6841f1b3a37741d584850ace03f21d5c41f022e04345f6856701a62f9c0c083aa821b0b4408644d5883e027c58c854d07460814330855f17f9043606b80d5004e07dc0698be7040e2c64542857317fe107c2ae81170c4a181c2b68bfd074a13543304109965604245fd84850a12146c28c82010171041e3ec8107021a2fec24285090a362fa408e87a7840e2c623d1cbf91de202c45f48b19023a0e94034479f806a369a15bc2b717ed15d60868d650fb910d61d18435163115ce2b985748eab1d54236850a8f3b3a4415b4799831213e41678bf28ebb05f43ae471397d607fc5fe468584ba381a32fc6cb1b6e1c3c33888ef0721080e5fe820317d518c61cd8eb48b970f9c226456183fe2faa287c20917d913c626f848285f70ef471f42c58dbe09ca107cb1917e60cec0fd8beb006a02941188bef1a8215742d68ef517ed082e2eb8272836f0e942b181b68407104401a83ad00ce19ec39386710e261c141018bff0baa157c21d82c51c8e2fdc2148bfb09e2172a101c411006a0eb4033867b0e4e10b45fd85dd0a1d07b65fa83510c61027e101820b17e20c545fe4049840e2fb410d8bfd0ac635645fa839d06a2027c5fd841d07221c346cd8dd917de012410881ed17d501266ac8bff041e2fd410d8bfd17da01241ce82fa8093086c5fe80491abe197c5fc420f97ea086c5fe8bed0ac2175c5f8820f17d637bc365870f013e2fec210839d06a21a1217dcbeb05f620220f6c26300e202b402c889117f200740514007830a0ae46ce8df71bfa001c0f6434f8bb609941308bed17de17045f58dd91ada0d3a0cdc76303351e465f282d717e51e3e6d180668f0f3aac5ff477f97fe1db61a08e348ec70474263c11117c9088611880a51c46))))) (q (q (q (ReplayFast.packedGroup 6 0x36e05a842705f5035e0038e1b02222fec159841d02fa3682052c0a50145034e10c8bfc814b021415384ad0b49027e0038eb280db16fc12a403f9c362fea010c0b70d09006e5f48b190036008404f825d1ce90086039806c8037006c08e808d000e01745f6875f050a105c00682b317e62fdc0348e350cee0ce401083370d6e3ce45f382f30336143401f409f97d22c645f8809f17da034c5f980a50a320acc5f4833b1632006c046840d150a142428380d7090a18a425f84671e722f9c08586970d3a1a9c37e86df02623a2c1798bef0eea070a052cbf306762c6408e820f03f62ff45f58571014a35042b540d397d22c6404f8bed0a32034c06bc08f00d9034e2068509090a006c08e80071e722f9c01f82f30ec20cdc0df82d505b219dc37f409f8036047404680070ebe0a141598bf31c6a0cdc19c82f3013e3ce45f3803f0a1a066c75586b70aba1b1a01fc08d081a14247028485097e00fc3b0409f800e0084036c41717ed008604787a91691006e133826917da0a145f9400780da2f9c003841d082e10445fd8bf717f21464047400781a62f9405d801b0042035c5fd80db000e041c5ff842d0146027c5fc8ef101622fa458c811d1681027e06d809f17da034c5f2810f17d205e43de8108821f027c5f684f3020e2ffc06b8bfb00922c640aa855d01a62f9406d868b030a3aac5f94107813e2fb42b380d717f6001c06d80d317ca006c010815b02f22fa40248eed163215bc5fc400781b6027c5f680d317ca041c0878bff0ace001c5f9825b04c22fc45f7834f1bb22fe4365870f083612a45fb8d4b17e9043e06d809f17da034c5f280bb021d041e06d809f17da034c5f280bb020e2ffc087c26917e6061472a410780da2f9c06b8bfb09962fdc25f80db013e2fb42b38f6081b7034c5f28485013e2fb406b8bfb0036008406d817917d201240ee8b1917fe041c7768bf909e6074a083c0a11ebd036e04f8bed01b60acc09c8bf301ae2fec083809f17da01b45f380271c5e1e045f781af06023ca47958beb047a08bc19c8d9317e1041e2ae85670f0d036e06b8bfb01b6041c5ff842d0e82043a09cc0d317ca027c5f682b91b3a19d46fe810f0ac60e2c5fe8c4901fa16d45f5410f813e370c5f64107813e082a06dc09f17da36746fe8dff17fe098c38c409f81ae2fec04f80d317ca09945f981850d221c6c0838d9d0d32028405d80db17d2399c3b087a6820f01b45f384bf09960aa45fb40db80922c6404f825904ce2ffc04a80d717f601b45f38e7d0a9a04d46a68bf8813f035c5fd806d17ce036c06c80d317ca02ec00d8021004e2a14083809f17fe15cc21681f701460acc6fb8179030a2fa45f9810f0e16142409c81a30665027e083818d01a62f9404f8b190f7a2fa404f8b19003600842a681f9040a080c72f4107831a034c5f281a70206041c26a8bfe820f034c5f281a70206041406b8bfb017610b434681bf020d069e0c6806d17ce036c06c80d317ca02ec0138a85034e2c640248be902f2027c5ff857303ee0acc6e041a781a62f94242818d01ae2fec0368be70176009c0d38179030a2fa45f9851b03ba2ffc28281391b5e15320eec42d1ebd069e6e086911b760acc387800503ee15743ad418d81ae2fec0368be701a62f94014801b00422fe4776842517d2028c0bc80b1163204740c684850a32140c25f84cb17ee0d5434487491b761c543388037006a0f243d18bf517d60f641ab8bfc831b034c5f280bb1b89035e06b8bed01a62f940c3820703f6063458c8e3b17d50636104820717fa0e9458c40d781a62f940c3848d01ae042658c81dd05c903762b3815a81af034c5f28187091a056c2b3856317fe2ff40698be5030e12340368be701b202ec6e28df7023a0acc15c8be90c662fcc1a182f104d20cc410982b080db034c5f2817f00da2fb412b818d0aba035c5fd848d083a056a06bc1a717e6008412b8bf101ae006c12580a3044a2ffc0368bed01a604a45f280290026037420b8411096a2fdc7788b1917d21d7c159829481bb069c5f9802104ae2fc406b801b0496028c0698be502fe04a405d802900261a2435382b705660cdc17982970262037425f8108856f01b45f680d317ca05fc12b83e90319069e12b8bf100da2fb40698be50572069a12bc22517fe01b45f680d317ca05fc05d801b0042097412580a30e5a02cc05b8b1917d22fe408e84111b820acc15c876d17e5092e1128bff01a62f940bf840d085610b4213869117ee2fec5fc870f049506361128bff01a62f940bf82db0d221c3c0c6842b085a109c5fb8bfb17f2092e1aa848d086a0e3a0c6cbf101a62f940368bed04960ae45f982b301ae04a401480130036008412b80d317ca2a1409487b5044a2ffc5f880d704960acc0368bed05722fcc0c68bfb02fe0b6c34486a701760cdc2d682f3056d0636010801b0052004c0138e35031a0cdc19f829707ea1d5418442db81a62f940368bed04960ae45f982b317e2035c1128bff025200a4009801b0042105c5fb82958b5a095e19b82970181092e5f880d700da2fb40698be500360084125840d082212d40518ef116321d7c5f4424b97e2069c5f9822517fe034c5f2817f017637dc24681a99d562fea0d3c0d7044a2ffc0368bed01a62f940bf801b0042092c3448e5703521c54242848d17de2fec0d380a30b5a) (q (ReplayFast.packedGroup 6 0x2400e8b19023a2fa477883a30261016e02d80f30ce236dc382808d17da027c242800709322fec20e838f0016041c0f3405b81e619c40468bed013e121400e8b1907462fe402d849900ba2fea079c007022202345f6809f090a0acc268801d1632002420e80a502fa2fa477884f301a603f40028ed50d95029600e8b1902b6016c5fc83a30d1502360038e7680bb10743828009003a2c641ca83a31de206343a44059806e0ea4033403f82f22fa2004c0070012023401f4009800e029415984c700b202940858bf3003a2c6402e8bed00122fe402d8155030e05e45fd8be90e4233a206ec2b3000e040426340a580b200245fc801d163201745f6805b01e602945ff8155073e2fd45fe80dd00921f0c5fb84230211012600384850206012206ec05d17da00245fc805b003a2c640f58db70ce21b2c387805902aa0e640038063000a180c1cb8be9090a044c5f281871aa62fea02cc007007f00fc759805880b7159c0874059807e016c06e8417083a2fdc02c8bfa81bb00245fc805d17da056c06e810f8ac602945ff405980122fe4212801d1632372402c8399073e1c8428b844a80b300245fc805d17da007458c81d317fe0294131856317de37643658db70e1e19c472c8392807f2f9402e8bed003a2c6401f8bff0ace107c06e87811b861d2400181051b5500fe5f2800917f201745f6801d163202942138563074a05547248e4317ee2fec00d851d0b5a2fbc6ec8db70ce2382c5fa83b107ce112a004c05900ba2fb400e8b190ade00241d1841117fe05542ae803f17de01c413180a300b62f9408781318e92367471e868b0ce237f40018069020a079a087c18502722fca01fc05d17da007458c805908220e8c0aa855d0ade2ffc0048007021e2fcc134813102722f94761806f17ce060c01f4139830e06a2098c05d17da06cc208801d16320e8c00387491b3a1a2c3388dfd090a01a40f381050091043e02e8bed0366104400e8b190746001c0878d9d0d1637f424281e705720122087c411003a2c641d1805d17da001c0c28be50216079c3658db70ce2019c0028113090a3b52085c18517ca0acc27c40d783f62faa02ec05d04be2fbc1338bff00b208245fe85d703f637b45f5405d80ba04e45fc8dc917ee04e45fc805d00b2007458c810b17f61094051801917fa02945ff810f0732035a087c019014a2ffc5fe842500b2007458c84510e42035e06b8560821704e45fc801d1632001c0988399074a2ff40528bff021e0d5420b801d16321a4438d8efb0ce2001c0ff8beb1c4a066c5f4810b0ec5066e291844907b20f2a098c41702722fe402e801d1632066c5fe81311c7a00d42b0410f821e061c263419b803a2c6400c80a3084e2ffc2af819b1c9104e602e8059003a2c641048bfd00320eb405181b7062a2ffc09c842d085607dc5fd8bf70566043c36e848d0aea1f74000870f0cf6034a0dbcbfd0aba103400e8b19075a01642f0831517fe10b42158bfb17ee391c3868ddd0dbe1c8c32e87650a1a2fa40d583391139066e3cc818717c9016602c8bf082130ecc2e540d38746019a02cc05901a502763b18be880b3066c2b1801d1632016402d805d17ca2fb41d2809d036e20a415c8bf3041a2fac01a80670ce204243bf41b780b2007458c83a500ba06dc5f6409d803a2c6402c83a500ba2fb404e81b7856608345f5845f034f00d43c7409d80b2069c04e83410669069e00e8b1900ba2fb402d8be50b02001c5f987d3030a03cc6e784110ec62fe46e88be880b301640cdc20117d9016602c8bff003a2c6420f80f3874a055202cc019003a2c64010825d17f2028c1d6840d085610b45fb8bfb1c8e1c346ee870f1b3619ec77a803517d607e45f6801d1632001c7ac81b700d22fcc1598763066a0d145f4401d803a085c5f8404982262f9200ec01d17f202c410d8bfd003201245f4805901e6066c5ff84270146099c131826917da2fbc5f98dd91bfa1b6c0ae821117d5066e00e8bf904362ff42eb819b076a07b20cdc01d17f207f410a8bec81e702c410d8bfd003201642b1855f17da2ffc1338e06803b00741038bec803b086c5fe80f317ca007408ac4110742158c32e87231bba37f475640f384362ff40248be902f210441d08702813f001c089401d80922fa40038511007d00265f6801d17d600245ff856f062a0b9458c401d881a001c2e08bff085610b45fb8bfb06aa10d400e80f30d1e1d246ce85631b3619c46ee8bfd071e045415980fd0b690076003817d030e2fa45f28049013e2c643ee870d0e1e366c33d810701f90026135842d17f610d420680a1003a2c6401a80091c7a06360be8be882732ffc2168bfb081a06e40e08beb17de04c434786d31e6504c61f9810f830e06243c8410b823a1b72084cdb70e0a374c0058f30820f0acc08840db8a5a156206bc03503a6019c5f6867100ba380479981d317de1f845f640a597fa02941048bed042602c458c8beb01b62fa40038a85077a18cc08381090aba169429680d70226044424a849b0b3504260d7800703d236dc3388e25023a1d8c5f282cf02262fcc242817b02b5041e003841d17f6006c70d8be4814b2ff42878bfd0436084c58c8beb01b62fa421383bd08a214645fd841d014a035e3b38be4814b109c1de8451089a001c542805b0222044c06b82cb092a2fbc1fc82630149) (ReplayFast.packedGroup 6 0x46c6934215835e1922107cd6f1021082e3628e0a840b152452442039b0a18ba0ffc60d1d1d07f629a83d50b7107e604988dd01ce23c20fac93d0c8e24e20f6ca350c8e28e20f5ca6114c6160c52d41e792da25c42c1896a80c700cc08f806283bb161c293853c839701f46e586c0838f10ac1eb419183220dec49880e11315070e2e88ee88383309c3b540e38382230c07180e11311070648288df01ce23ca046c08d122506fe63787ad196906e60948e08836f081c16e41b38c2e18444dd41ad860618844e741ab899e29120d4c4151ce106761d68e5083371044318418d8a5a188a0c4c8b111a1061e018806683071364783417f8b763b120bcc4151cb5056e30d873a82af0c3414c415585161cda09ec0df0d6504ee1b5848f1ede1cba09cc50107a6028a098c5b70b62049613185d282031204080411385c203d2086c097012a15cc2e94109816606aa083c2890545040e272828c81df09940fb40db8b76036a047c1cf0e9a1b940e5853e80df100c710400f81de183431a860f021a040c13481070212003c18c8175019a01bc2168113024a04c4047854b081104c6305860d0c6a183c22284a50202102a092c06f0a121c2c22284cb1099044e0778635021a040c083800f063205d41348109085a0494089808f1d720b8c77e412584d2048638581371b2d044e30686350c1e0334134842d09f6361c1808eb908660f5a077c10d020609a40838109085a03bc19b813705fe142c75586251dc22c9a077c10d020609a40838109001e0cb40778eab0c4e3b841638606821f18b4238410d801e0bbc1d7410b8a1604dc19b400f84d2041c084842d1c6a0ccc1898137026605d42858e050216003c25082e101ed042e75581031c6a10b4134810702120ccc09b850b0c520a4c08586351dc2181c083826902120ccc09b842d0926142a085c269020e042419981371c0a38d4216850b062605d41808133052601bc29882ad0b6e042c222840b00aa1e4c0fa80fd038d042e1b083d7051e10ca084c17110f23142083c4dd09c63812081c269085a357479d806f1d7621e43d984dd1c09040602a843306f903fe04a81a48057009c015837906e60df207ec2af1e8d03ce053808881bb108c1eb40d782e201340b740d380a6013c0b940b981c2048434987ca814b16dc129842b113d027e2678a4e8013002409e809f0b261634528409f827a295c29c813d0e8902762df82270622094a00bc029002e03c2049c09301c603944914093925a03844c3408d927203844d2406d88863552030c2930a650176305887080b714c429685a480930f44763403f882606243a4401d82921e0a00dc3190699002607f82ab024a2802003c5d3085616da000c00100b62f94004801d0822107c20e8bf91de22ffc00d8bfa800301245f6805d00b62f94004801d1632000408e8be9059a3d0a000c05b17ca000401f8001013e19c43828e0100b62f940c38bfb02fe2f9c02e804917da01845f88007013a0b5416c808d17d63ccc5f781c11eaa3ca417c806c811b002477880930122007458c8007150a02345fa83a906a20e3c242854d03ba2ffa04ec0090002027c3388e0100b62f940bf8be700ba01245f6806117e2025400e8b19000e02945f7809d01ad02967aa819d1e5502760d88220800301245f6805b17ca007458c8dbb005e000401b80351b822fd45f582b301e5012602e805b17ca007458c804917d602741a1876717d1027600e8b1900922fac0d78009012a017404e86711b6e079c15980a51c0201845f8822117de016c5f28f2b108a05fc5f340a580922fac0d7809d0ce236dc0f380dd0e9102760248beb003a2c6401a805b17ca0024031811d17d2034c7784049813a02e433880a50d9637f4387801d1632002402d8be5023a2fa47788d9d00920e8c38480d2814b002402d8be5003a2c6404e811d17d23bc405c867101fa079c06e8105014903f600e8b190006034a05cc05d003a2c6402d8be5013a04745f48007150a36dc3a480dd02fe079c6ca8be7035a2fbc7aa8f290446055c1228640813b017402d8be500c22fc405c8339013a19dc33c83430d6e1b7c5f4827302f239fa04ec09f013902e602e805b17ca002404a801d163202740bf817917ce2fa4778809f0ce236dc2b78bff1c6a0acc1998d950219027e004805b17ca05e45f48ef1003a2c642798068813b016c5f2801d16321d246ce8dbb115619c46fe800300d20e2c0f4406180b62f9400480b317d205e405b8bf9003a2c643a48671074601a202ec01d1632016c5f28bf3030a36746fe86990e921ac4338805d17da0ae46e780fd01720184069405d80ba016c5f28bf3030a007458c87490ce202745fa809f005e00d45f580f38372002404a8093003a2c6400381f70aba1e4c5fb81ff1c922ff204fc05d00b62f945f98185003a2c643a48671000e36ec3b18be903f603cc5f5409d803a2c6401b8009003a2c64003805900c63bc404e405d97e6017404f8bec81e7144c004409f8566016c5f28185003a2c643a48d9d0ce21ac434c80b9013e01645fa40b980b62f940c28009003a2c640038bf91de202dc5f48bf10efa0cec1958be7027637e204fc05b17ca061400e80090e9219c40498091000e2a14217820101720b24169808d0a262faa046c1b906b9017602d8be517e6061400e8b191b9e016c5f28bf3030a))) (q (ReplayFast.packedGroup 6 0xa9c50f443b8b1e094c78d843b134d10d60e7855084a70bb4129862d08e211dc27b84c50b1e0b240e4862d0c8a273425986eb0e62124421a847e89ef13142c78512898b131443f405380a63a7c07844c58c8a0e34262810e88370a2420d44c589ee0b240e4862d09f911de32284770b1e24ea23bc4770592072426282870c2e1dec14e44c58c9a24a223bc64d124510861b5847685930b2443f431186c21312164c10f05c60b220eec1dd0cb50b2617683110592108421ac59309690b26164813f0a2e141432684348a2f0c44164850b8b1e10ec2c788fe85930b24210c13f06b90b26188859305910c4609f831109420bb428b864d08421dec2854517862213de32682ed090613da289c2ed11fd13de3b488ff0cb61b9404784f68a1f0bb41c6450b921624d44cc87db13810c4609f82ed05520c420e1c5bb038500ae242802a813318fc04c41c38142070a0eec74d03b9141e3a6864503bb0774047850683bb260c4d181dd12fd141e4b7850712a91426250850a8a0f07744b043118c8a0c4450b45058c9a266227ec47f05360dac2a287510dda13f2281c7b309c60d5c05142a98c9a1da415444838c1a120a280c5bf044e1f1c1998474890716fc24144fd83220a92224c7e702ca03cc4518089028e1122188c937062226721e9c38b05a613e20c9c2690699060e27e83d3030504fe0c9887e80c304fc03044f99b0e0e4c18a438b8342138c18c838a8893137c29284a10e150c560d084e308920c521a4c3490c81064e171819287fb04cc33341938c5a064c23843f588c2224c3d481c5012a0fd20c9c5bb0326182c1d5887e8623039c2f383fd0c5d064e0c980a585da19343b4862d0c8a0e2449d89cd0c5e1dcc37287db109102761888227014901060208051013900ee0d7803a89ef250c48e894b0fb623a227ac3bd03a10aa632282a8832716040c942a98c9a287c154825284831f5c120822d01421b420b6c4db02d9034e069865889e7194c52344ed89be118a272c96500ee282215dc3d10575037622180dc89b31e845024091812201aa249c493141513564b18a0700ee24ba268cc3d18f1133e2558008898f10b429244c5938216244df44b589563c2a0ffc5bd03fd121e51c8917020a273a0dfc1bf090e2d32235cee31d320322176c2e905d90f5609b84dd08d60f5426942ed85da27d2258cbcb074634ca257c8a714390dce2de8ec708de16c20f5c37303d512a622185bd1aa9128e2c18912893b19543258a028937041451a437386e616242c78a548933384c51f4495866615e2184c5a70611124e1b58a1c835712bc238409f899e027c0d584ed1471123e4b5859112e10df646c832911c106fe0df811f023a312a014c02906f9121e3d68b668347068c199444f889e272a241c4df1ad10c76226842705f6026c18e4475800e16ca237c263045911b66c5844c88d3191c507445f946a290427a8a6286bf06bc1af81e8889f191c4e740b5816a113a0fcc65111f5024e0fc809312050b262528f0a81ff03fc16441ad8c2e168a015c6150359008e011802a814b02942d94451806222d2015c015005501062df804087d316741f4405580aa0dfa225c32902a9030e2cf80c3078511260d084e30f52033443c4447850e1cda222ca2d0b0a28ca21dc645139a287c51b86bb122910d64e08a1312161aec516442386c227042c289c686e70dcc2c28a588843185430b89b688370a1c4d54205890e0812205c5eb0a85100e2e281fe87eb02a41f9c337067d0fa629583b4879b193c3228a4c879303d4000406180c20b72027c04f00a605d2166c2cd04390ed61b88552876718b42558470875f18b423f43ab89c635ca1d4c1df03ae00b21cac4d70c810e4e0098086840b081451d438b81ae021c43c437b899a18dc303437980ae190a1b9c64514bd0d86171887e86470c8c707435d8c9a385a1abc4fd07a61332147c28f03990d3e0aa86f10df238221a2c31f010213a40b8433f8342006a19acf0b0e510cce2e785d101450cc603b812b0a810cae306874a864704ac26241a5812e069218ec2950b710c566c38878815f012c057806a86170c2c16380a301563b9a0a2c28105c90036006814484b3003412c424b801a092a0abc00d02ad04e6006813880570034015430b801a20da17dc00d1b910be600687f280430034010427f801a09fa172c00d0df50b86006883c85b700343db42d9801a1fba16ac00d0f250b4e0068788859700342224297801a0a5a164c00d1df10b1e0068f04856f003477642b1801a3572051c00d01450ab60068446805b003401642ab801a350a154c51f0cb50a9e0e780e711761daa151c08b0fce013c06d42a18f3602a41414299839e0d6214ac00d1d11026631e809884570a1c150419580ee08ea006c3af05de00320a3c4d91e2d0036006814704560a542f8846f05ce0bb440f85ed050e065427b84c90cae219c2538474852b08ac0a386550cae11d425888c885271cbc2c185271edd0a3e28d8c52845719440a34195895a128c0ca414790ae191c42d41458c0a092c11583088287050c0a3814518d5050e000814318410a3603b800085170a2c32387ab11950a2e3d588d2836718540d942599a86120a12bca5b0c8e295a129c6450c9a2832125c46d08d600b2122c64b146d089620a85db0875070e29681c30261088e6a085b28443) (q (ReplayFast.packedGroup 6 0x4dc0dc846502e906e60e882f3062a02ac5318137037207f20e0ca3510a2068418c84e3038205bc62981291482117c0f0c66b08dd07060e880ab009a021c53181b98906074405587b3034212e422081b913aa0b4c172801a837312e40e88441146a21440d0831909c603e41c181b905be05bc4e5812906520d3a0dcc1d101561ecc0d080df009a0924043801b04ee09fa0bac357089904de53181d103420c64271844305d212e41c1813702ea21e406f812905c611cc19489ca826f0fec19540f9943a03e4072885081f3287414d81a1063203e44ea82e31c1e07044e586e314821bdc0f081b914c503e650e80f9146a0a6c0d08319026e29043b586a30d021cfc4e5849708be04a46bd4137826e0782124c24905d20e0a124c32101f228d40d0831909c60b8c4e580d710a107860f084e30cf903e627184a1143a0ba41c18403064209244ea81c108e603e4520424985d20e0c17189cb0942287412486811481100e2508a1d080627541248a410ed61ccc37682e305d20e0c3e589ca880707440d0801b016e0ba41c184a1143a0704520827908ce140a1a4c34905e10ffe20180f501021e920fcc1f90eed0e4e31e83ff113605d4066829686130bb41c1430386c2023a14ec4d10611071e14e838282ab16cc0e385b680570c0c0158a3881af055406b86f082d73b8c7438111072605aa06dc0db088b084c0bf4423886a0bb40ff80e5001206ac25143118622163c2228422862312bc1888105145512be2c28589062211160828444894712bc45988be886b10d44888909093f163c1fa41a5995a2e0408d8c6682d305a443740ff81fe054c0d242f185da0bc214cc28705310d5e26b8356880300f42004499806a1e3c62443d783b604fa020c6470081028605083d6857f0a1c15f87ca892b0ef42d2449189ca24ca245ca8108fb0e7c585447786c207fc23b847d07e91226475894501ca258a23ec0e5086911de1b088be81ff054c07f430b861625321e7c317079d06ae25581aa88df0b8c4e5424188de0902185c30b138511b6176838888af115c49043c981c60f22102c8db040911a625883a1074a2f1a00fc1db003d03c602680cd02b203c20ffc74703fd111e79980351c990f4e30983d288773d341fa44399c421c7c36b431f863e0f3a200c41107c20e6c14840478196011c2004435886a233448644358b0a128a214c0cb052d0a46148807a880f0f64164440185da03da034c17d0826367433a806887f32aac32042d58c160b521faca610c8e29721f7c805027a038a199c7e306650f561338d4108e90f4e30f8619139d0f3626587f686fb109405142978902152a0ffc1ff133503a63168361011e0bc2005c41f0ace197c6e9800b00063b941c8400f81d2003a016c9cb005a2702129c53103e6094a010c021098d089e14b8944813b02f43cf404186fa0cd200fc5c30a5a007c11380db013a0124020437d94060bbc39c40918dca1cac14f85ef0a4100460088090837b19144bc832912ed036630381bd01b20be21bcc37d11ad08160ba8171019a206a014c029040a28c20f1c1bb05da078a0e1cea903863d42083c0e70256041c1f78efe8617073c185431d839e3b02185c2ed12ed076634a8705091a10740ec8b2a8053081424c4013802600a2184cc6b170a046c658414398020e8c0a142ff884e174a0fac87b03e90bee013801303c5050e0a18ce50286306462c4131884e04c217bc46914150b562dd83aa85530b5420342a78d5a053a14bc96301ce247a14ac12b05ed0a3e4ec864713a9098647b864711f1063e4b488eb031e247a129c3330afd07fe4d285831341077626c8a6081270644323809281af1b9437c80d68267020418f84e918e204cc0b8415f83c606ec74b413d811e21fa052c439011f0bb4016c10f005a164c78584a50956142a016c08f014a00b418c81fe826703342a5408f8c5a023c238410d819619f2047c0a5005a13a404780810b8a068418c87a50801023e1c6810d0ee6023c37a410d8c8a18bc30b8435129d035e707813d05ed00b6316802d08e1003609b84dd1e1a035c006402d805a120c15440ed9c32020c0b7405b8c4a127c300848b04121222016c253014a00b414082a90f66086410084a1036618bc3b984950a0d00b601680a50f660c64154832b00b6025c0768509021903b6147813707aa1a0c07682970611043625081b30c5e1dcc3728097014a1834016833f065e0c8418c87b30342138c31681d1039a0c2c05580b101be03ac23e80ed10f20a5409482ff0602181c3158133078a16e41fc810d0c9a191410e89cd134e07241154133836618bc3b886ef0ee61cf4322815f011e253c4b3844711d9016e01680a5067e0aa419787b30c5a0b4c1c581330602016c0e8842d085219142dc85310b8e077202dc42705f60c742dc801501da1804298805b01de0de4278402d805a094e25582a8805b02943d9862d005a0a0413c8253014607f40c184b884a71ecc09c81fd89f20e2a016c0a50f660cfc1278253066e0aa404a826104d20e2c1e984cb07ea07f409a85b901da14dc0164253849e11b40e840a590fe0bb43168253014a163c2c982a71e1611c418b822f0b7a0ce41ec850d09c2120c221864101ea024c553827b154209d43f4843c854f0a9c052858f07990a9e0528593096a02942c78645127610ec4d389731486) (ReplayFast.packedGroup 6 0x2a045718035160a148c568801d0211049600a8aff160a0cec0ae826f15ea2a5412f80ab06f904260bd801515fe04340338e3d0cf2107c20b86df162e2c440ae85ad15e903f6304860b092902f60848a79008629ba00eca81006a005457f86370c1618e4306863515a205ec05e841716220bac1ad83e7152a015400e83f8817b2a0404f8dba814b0af4192400b801607ec2f982130bea015c2bd81390bea18d409885b08017002c2c085f50be6199400581710c1218340fd80bd06c20fd40cc80fd0196029205ec6090016182c0fd80bd02e200543068e4502ee0ce41fa819901fa0524065822f14d22ae40928aba817b002c2c085f50be6182405e81fb0af605d453841718b02182c3048171084502f605e85810bea17cc30481fb0af62ba40bac1770ac60fd205ec5810c16182430680bd1c8a05c40fd842302ee0fd40cc8149045e05d20ccc563153905de307860b01d20d720bac339002a18241fa81250ac62b92092c86d1c1502f607d80a586c216042fa85f30bf218240fd857b05ba0fd415e8079884e3a6a005c0a5073218dc31c863502b2084c585803706a201e41fc800b158207ec05e867300cd02f62fa85f30af62bb40e98b17017a2bd4746869b05663a0205ec427024901e6305860d0c1e07ec0a480f515da03f4117814100ce02ec339869b0cfe2bd403c82431529002e0b8800b03f62bb2005c11b0e2219c40ec8b150d2a02f40058edd162e3aac58241718bea17cc332415984262a02052c0410426029209cc60b0c1a0d6c1f3837e825b1c5c03340a38156028a086c05f00e211f2084c037006a2b6a052c48b00e30e741d28a7880db010431b860b0c1a18d45898a8107362c2c1bb80130046012c1544015802a01b44804015802a01c431a85f500e616da030c64d10a1005610c83990c161824306860f00c2080410682170166029400a80f5026e2a6c54e8a67006a019c3388db704290056030821701660294100806d002a0424410810c8213085c100801500c202cc052806d111e0424086ca6914e2182c2fa85f30c1204b200ac061042e02cc052820100da182c2fa85f30c120054564810d02122ac4096c57b0ac60c441fa410d8c6e18e454c816f02362084558401580c202cc03686370c72047408f801502de208454b401580c202cc08e8141042e02941068201073201b431c86090c1a183c2198109156612dc01a8e510a1a19c433986770d4a19fc35b810d019a056414b80f7150e2aec00a80790a761e541a9822f07be2afc55e8ab70a3203740068796821b2ad40a086370be617e431c86090c1a183c33e8171155e009c05d8177025a0664179833905e20acc16e8e8d04b62adc11f822c821318dc31c860d0c1e208408640a580da18dc31c860d0c6a183c5688a810272047c56083f910420292059c60910a2183c30580e911050296065817480c302cc2fa85f30c1218d41a582f11d7a04243cd82c7116e0a0c23a85011be6018204fc6370c7218d43078a8115a2047c08e83f908522b02014c60b0c12027c05280288273047410b8a8080db080403685f50be639a2057c11d03f101b610c826b0c16182430686350c1e02bc1fa819b027200240ff827b0846079c11e82a50dd21d3c36a823b00ea067c2c1831d06c6124c0368470833f04e4057819e847b183c3058609027207fc057819b04f6079c0e7819f8c12182c52b8009094a13ca09cc19b015e18dc30586390c12183431a860f06820d2c5828ad104f60b8c09c8201042e0c2c5768a8110a20ae408f8ac107f2032c7718174833718244fa40af9e9a182c1ae85f50c6a1e6c23a84850b0a08f458b82ff0ba610ac589840d16220d5405787070e2a0f2c1ee8a95047e067a057cb130fba066c1cc8925015e2c2a11ec58504020c3a0cfc5f50c6a0c0c150413d86c204f209cc20d15c50346492804080c316fc3e085f90f9e04e406882010bf21f3c2fa85bf0f3618dc2f986390c1a183c16e80cb0cfa09f403040d18f820acc2fa879b0c1617cc2fc8609058e3b5c206829308ea08f410082dd080a08642528009160a2b8c57680d1158904e62df87c10bf21f3c2fa879b0c6e18e4129819f058e0a4c23a823f02e60804030c5f30bf20b74030813910410a4e2f98219116d094e2df87c10bea1e6c31b85f30c723b9c1f8823f04a611d2020c041052612744ee429385de0cd213fc8db0f723b9a137c23704dd06d63778287036a04142b282c284ef0a4c6b8425d937228d44b28299145d092603b82a681f318b407c42358b3e151a0c9c25d0325006e00d8949028903e607c838c82af055c0a1837883fb0a741d081be83c317d430588fc839b023c1ae41c78c8e070652181c10c9a29120e0c70105de27a2048c0e5012106e60dc8235046e2bc20dccad504662b5a0cbc639069a39120bac67d01e9052607e82af0d41018e08f814902fa065c031415b893600b209bc0e306c20fba07cc41b038d02de09b89d503a20ba41c180f9039a29042508a3510a20684531815b003602dc0ba415b86420cb44e5828702b61bcc39b4175826e27540e882e9070603e40e684a103421ecc22f8a41146a2144271801b05ca10fc0e088790252078209bc13701f20c2209bc1d103420c6427181370492037c773816f015605d209bc4a103a2068400d80b7026e05d413d838a82eb12ac25082f303a2)))) (q (q (ReplayFast.packedGroup 6 0x2b7c0d38dee800b001400580150c161824307800715f6082458981ff0032018c00681cf0462295c579826d1a820b8c4f7400d802a002c00680050c1618240038209162600241cc80631ca219e436f81fb15f618e430686350c1e007412a824d1a820b3423b8b03154e1b6407a8161159d001e00a800d000a18dc2fc86390c6a183c0fd8209000e08bc0118d4103ca0acc17182cd05a20c140138aff15c62c145608237030a2a5407880ff07f206fc04e4027802a182c304860d0c1e006423b8435004e2ae4550811d01ea054456540278c161824306860f0bc2295c4f8873515b22a6c19d80f502a22b1a011c22f041201cc01180270c161824306860f086a108c54d8d8d009a03dc56380cb023a2aca013c0190c1e182c30481ff0c1a073c52b85e1004e0b4423b80710869009e00a80190c12182c30781ff039e295c2f085d51602099c0fb8027002a182c304860d0c1e108c3378aa08047005457f8ae304622bd2003c20903f6005400286390c6a001c19c82e31a82093400e8aff15c62bd40d886cc800f08240fd8015001a001430586390c12183431a860f000e350416682d10046006400e8477086a095403885e1005227c454d8ad90676044c0b08ac680e300543068aa11572044c0b0811d159500a601a83ad0bc22042011c01500162bfc5718b05158200d40c28179162e16b40688b110732103c71e4007841207ec00a800b000a18e431a824d003a24941048015000a18e431a81fb049a0074003800c803b182c304801903cd001e00a85f50c6a2bfc5718079162e099c003400d83f600141048a8100321824305801514ea002c53e85e114ae183c0ff86390c6a29bc0148735039e095412682eb1a8229ec16682d1081e29dc53481851b210016002807104120054005800d000a157431c86351626249401181fb003901e601a86090c1e176c1c1860b1022019c0e7867b14ae1c9c3278224801b002c03c81ef001a00142ae860b0c1e082428a892500461ae4571803500ce19c43828853162216b42238af480f30014038c2091501008e49283c30081007612a8ae305d600d40338b111cd6391a006c0050016005457f8afb14ea0e8c2cf8040800b07ec0068015000a29d40058afb075a157456b819d0cf21d5c038400d802a001400585dd15f500162ae801d000a17840058581074a01041e180150c1618e431a81fb00c600d47288ef50ce62c3433f835b05d62a4c12a807d0d920f640a088390019001600e855d0016008c1cc80710aba1d4c3ac87050cf6019c72880050eb6018a038c5990b2e183c074406383f62b7a011c3a5008100760058a7d003a0e84020401d83e61574305801d06ba023c722401d8732002c53e85e1002a182c31c86090c6a183c2cc8a570ea61c140fd8a6f00521cd412a82eb10a629ea00cc5f50c6a0d841ea82228027160c24f400d8592160430585f30c1218343078447046e089c0f385af153d002e009800d008201c400680130b02002c00a821d0c1618341bb8609001207c400c82cb0979003600980190016005431c8635003a003421382670046028c12a402994de14ec53c4023803a008c00680630aba099c213800b076202f40098581002a18dc30585f50be617e431c86090c1a18d430785f700f216bc1bd809f0182102406e80b503e600a40b181971c3203b409b82c907922a6c5508a99046e063a06ec01d001a099c00980190559030600c80a2813f29fc77a8b0e80f300740068267084e004c00c800b00f2028c03940798c123622039c01503722a3c54482311519018e13382fe801b008c00e80130032160400580150bea17cc31c86090c1a18d42fb857700c600341268d4105a23c4c15684b6801b002c009801d0b0217cc2fa857700c60054304860b004607ac00c85f90c72183431a860f0bee16cc2d88d4103ca0b3423b82d1060a0eec78982d9086603d425b800d01b9018e2fa863504be16ca011c51911c9007600985810016005410e40138016004c00e839907620ef405e8b0b1502019c3388705004612140b38eb50aba107420f8b151d562c5a011c01d07320ef4540800b076202f403386710e0a004c304860d0046146425b4023877a0ec4585835107322c5420e8391071e15742468ac100f215742fc80a504ca0b5c7718d410181007603180410026002c00a860b0c12183400e85a5059a087407780230219007600e80730a2900760098063003a002c04f84271d3618d413487e30aba007400a86370c1618e4304860d0c1e15c408081091d0e3b0c07680ab07de2a8407e8a9a82030b3c084409f80820054305860d15fe2b8c086837707ee027c1ec87f1152901ce2f9860904120782031c01d150229b4063851914fe08240be860b0c122a042d2855d001629bc00a8a7514e20d7c6718a6508320fac53d401d8c12183410f40138c1218340098a81077a018a009c01d0aba17d42f9801302020e641d883bd0af61454585826706a2394433886790e0a1b7c1c88853083a2c4458a8073056e049456841098c12183425e84b90a32058a080c6090c1a018e25e8523002a18e41a6819a8027002c305860d0c1e2b8c56c83bd00820e7c56d837700260f9c1fb8add1512105c0808ab308522a6c304860d097a386c2918ae100c62b1a080c60b0c1e06141108101153503f654e835f0001007600588e501fa) (q (ReplayFast.packedGroup 6 0x1a7c37286b48017000c6ac80030316017c30585f50be618241df80c30846049c21a40058c1a18dc31c860f000a002c06f8645032205bc35e80068017002c0208003002a18dc31c860d0c6a183c46d8211040a101c00c8aa100022a6c10d83f90b2a072a005c0050006183430783bf0782191400580f51036032c003400b802a18d431b860b0c72183c5508aa707f217840144007800600542f985f9001e06dc0cb4005800618dc31c86090c1a18d40028007018e0efc1e084b702c60844103804715362a7454c8aa9154e0fe40be882e800f001406380070c6e18e40a080050c1a000c00a860b0bea17cc30483bf07720f0425b8163018603b4211834d160a2bfc5688381067601bc32389ec800f000c00383bf0032001c0028003002a18dc31c86090c1a18d430783c1096e058c07d800b15422a645548aa707f2144408a85e106c211540d689bc8017182c304860d0c1e04da003c0c7000b183400180150c6e18e431a860f0a4a02c41df87b90422086c10388db04fe209412a82c9080e10242d68073064e2a8455283f915362a74000853b0075000e001800b004600343048007000a178c567811f00c1001600380030016008c00e800d000a009c109802d0bbe2c4a016c6370c1618e430686350c1e17842ed8ad107f22bb458b80f51e8e05242be87a5019601fc5608285023a01a458282b11629009e00380030016008c00e800d000a178c00a86370c721824306860f15d62b3c5538adf01ea00d424c814105660bc40cb833901da019455f400780460074006800500161824306860f004e2bac0038aa701ea00bc0a0816115be11445494007805a00340058005004e2bac011801d0c161824306860f0066108c0338b130ce219e410986a50dbe2b7c00384990566187c17883ef06720d0c0a0826f16062a4c15a8153158602fc0c086871c7a04bc29483c7083a1174261402d801600140138aeb0046007402085f50c1218342ae8235000e00bc553802d096d00be305860d0c1e03d40a4814102c208bc01e8a92805b182c304860d0c1e00cc09682b305e206841f74027801a178c001c0270c12183c1c180150046007400680050c1618e4306802f00620ce4171834d04e600b419086db050e19d46fe8e5100ce000c019803703d208ac30f86e30dde0b047138ac715322b3421980f5029204cc1834031801a001400e8023004e00bc3048e4505661264018833d06c227c2018c6370c1618e4306860f158e084c5688361114a2a642198149045e0ffc1058307159900be5648031005e019c33c86df1c422b9c3048e45059e02bc55a4031867200bc03382c50cf100be305860d0c1e00bc0198037006200d454e8ae915162b4c07b80f501e205241a287ea804f008c00e800d000a182c304860f03360ce41718343005a0134117803f04e61b6c33a818700ce00cc013403f8c16183c13986db0cea37f4728818700ce000c019803f15362a8c17d82b902222a5a026c6370c7218d413a86db0cea37f4728818700ce000c0198027041e00fc54d821303320fe201fc60d0c1e03d47438161150e035454840278c1a183c5458027153900f60188f3f030d008e0268a67007e008c53c800b14fa0074306860f086603d40a0803d14fe015c541841500aa0f641ed83e114f629943fb83cd0cde058425f8a6b0176032c4508db480af00740058a7d001a008c53c803f009a299c306860f01ea00f453f8141008217d42f980c3082210047558a6514ee058421c8a6c80ab0134533803f001a0014538800b14fa0074305860d0fda10dc11787230e4a05246fe86df14de09cc62483390566391201ec14108261d74536816114ca0f8401e8290809b1824307803f070618344528645122a039450f402981d22962011c00b14fa003401185e1009a2a02011c00d0046015c0148a6500aa002c53e801d0c16183413886e10e4e01640ea806307b20f743f582f914f5018e31c80150c6a00a400e800b14fa00340118a6500ae015413886e10e4e016412887ed0352103c54185ad14f50166304860f0c161834407897107b2193c21e40558c1608bc11981e314e5013600e83b7008100a601181590052002c53e82eb14f600340028a71003a178413886db1bba158c429403f801600342f18a7c80530bac01180570c1618d4307822f02bd008e002801d0082005435f401d801a001400580150c1618243068399004629f4538802914f200fc10e8a6f0b4a06bc2ae81e906be1b2c532870f05d629ec2088355003900fe011800b14fa0e840ac40298016008c1cd8a7c8047002c1d18023073e2c1a013c16101e9008e00583a307320e9458982130c1618240058b130b4a15740028aeb001a183456f8def06be1b2c549870f05d62c341aa8417003b12e42428396801b002c00a8afb14ea003405940198c1a183c07a400d801a19cc33f86750ce2005431b863900322a8408f811b15962ae400e8023014e05a457b803f15fa3a6473e851b05c615a2011c015154218dc30586390c1218343078173026d007600a80830d7a2bdc2088f5915f9006600a860b0c1a183c21980f50282006454780310f2a01ec57c83d900a90066306860f01ea0054337816101962b2c08e8ab8801b0054305860d0c1e016457c83a31ca2061c0338ad7151e00cc5508149086603d40408054800f00140058a7d15d6) (ReplayFast.packedGroup 6 0x198c40a8385031a108a007c0df0342138c18c80030f52010417682e3001e0d3400d82ef042e0864054842509fe12e41e1801d0389003e17680df0342138c18c816f00061ea40208ee305de027402680450a320a7400784a5002a039423f401587060034038400f81be068427182ef013a000c3d4804d0a320d0402084b9008a0bb406f831902de003c197810b012e07141e185a10b3e029c21d847f01ca01cc1c1808104ed003e022832105da362c19b800f010e0994027821d0b0216842cf80a708760054293813b08fd010602084ad013a0bb40d08056808312841718117008212b406f809d09560bb4028805709e2137c29285fd0c0212b404e87a90632000c195816f11b60fec44c80ab089a1194213807b037e15dc2ab800880f70864104833f0afe0c043eb85a480a3010406f84ad013a137c29282ed0046198c04a4041894220ec06f84ad013a1464255805100f60a7406080410349030608f811900822d7a03dc4ab01be01442788601095a027428c82ed0422236c3d4807b0436155c06080a7023202dc669804119b103062ab80a7016e341c0208d04812b1ea402b405181be128417684df01821ea418c816f00a2000c26f832b003a091c043833f012a048202bc05700f50306256809d0182038425681f481830bb43b740578c8e017c0708056805b191c02f802d06b102fe01e880d0639009e05a802706e6217c00240bd8022012a020c39b008102ee1cf8040816f1644020400589a6001205ac3d1000902ce27d80048163135c00240af88ce001204dc0030715008604d8020815b06ac02085810b220ed4053406f878a0f92030c47b00de0ca4030406386ce0102021c289050e018a007c00f0085029e0078256805b003c0164015801e0052052c00f089d028e00781e68143003c05b409f801e135204ec00f10a10266007815a8057003c0154091801e1242047c00f0791023600782f68117003c0ee4085801e0a3a041c00f0e690206007886280ff003c249407d801e121a03dc00f011901e60078a3480e7003c4c64071801e2602037c00f136901b6007897480d7003c5314069801e283a033c00f1471019600789d480c7003c4d64061801e274a02fc00f1351016600789ca80af003c49e4039801e1aec227402983da003e007887e80231184002400f802200a4171800e80530ecc008c01107ae015a008c10f0c8a00441d780570a1e18b42dd864d13ea00a401882e301ce135c4e68681000900a6316864d13ea0b5449d40118c9a015c4eb897306c200a40ef81c9075e143c2dd81c3078a21fc16a893b01ce041c00280110072283404580990519015e09e835c80ab1384018404d863213a401b404b899a0012024c0c90009011e1b28040808728244e889b301ae260201fc4f5043a099415640338b8a1384019403d839e0a9201dc9e30c8e2792001c0030f0900e60018394806f000c742403580060eaa019c0031ad100c60018822805f000c320402d93520a244ec402380060f3a00bc1cf0205005612e898c8023000c296808502da012415d82fd0376092c2f2400f801e0844014400f8006004401482ed004618b4296810f03be003c06784a1090218ac2ce817e801f000c3168023005200b408784df05da004400b887f03b616ec41181c303be0f1425d852d010a072402084a1036600541b1854f001e11840c1846b005e1f5c01880d9099618ac01981a30a4a10bc0df859501f21ba438e864507c62832019c8f504c219141018595122900c625080c90a323d7c32281fd02862382017c0030976208c02081bb03ca16b47a884530af202541a4862b089a07f406c815708d1003e2dd852d001d005e00b84ec802b09640a381bb02a9004601185bb005a00a4176802f00620c64019854f0a5e0dd41b7808509ce0b84075801501a604d400840338046111401440318c5a0bc2017c00309ce0c7a016c02306e2036a014c13f0045009e26d80048047073443f401d80060eac0d08392800b001437340198b16010200ac31303ae139c155846304b233b41fe83a8802314b42dd81551ea202840e1400f82aa09041148f50801b10c4020400b86d20102002c1c70009001e1b5840b084100161778a410c8a0702001c00f000a14540018609040e029421d4005800608440068003078200541df80070c1618242fa83b90be6030c2118aff000a22942f18b12800f003c008860f0006183440d80cd001a011c10383bf0772001c5858ae316262bb45608ac5008606bc1a884110071001e2fa80050be6000c00683bf0772030c00780110c1e183407a80470c122144305818903fe006425b81630016001a00cc5f5000a17cc001800d077e0ee4061800f0022183c305860903fe0624306804701ea214400c800b8016024434f4019800e1ff2008c003040e003400286370bea17cc31c86090c6a0fe41df83b9018606641fa400f8436000a006c00d0082001400180150c6e182c31c86090c1a18d4307821111b6081412a80e300320f2454d8aa1046e086c24783f8801b0014001805f002a182c31c86090c1a18d430780ad042237ac035801111b6012c10d8255001a1224039826306660b6c004806c801b18d400a863904aa18dc305860907f22a6c5508aa5000214ec11b896a800b00140c586450c1a000c02f860b0c1e0d840748a17121e26744e280e5024e))) (q (q (ReplayFast.packedGroup 5 0xbb42dd82a30062137c0474005801e1f2c374871d0dc60b8c0468d8903ea021403b83310a8202c40598129005e01ac033803908fe12ac008800d00de0012013c2d5000f0bb41778389006a0c8417682ef014e004c171809d001e02346c481cf007a1ba4375874f0e62001c23f84ab00c6222405b806b00b212840134035806a0bb417780a700260024007833f0f1a062c1c4808d1b1207d4124803c806b0bbc053801305c60024176800f007e00d402081bd00bd010600e86e90dd602346c481f5010a1b54357807704720bd40a6403585de0bb400482e3002600fc3c580a7001e0e2400e80350dd21bac0468d8903ea02143a786d50d5e1cc403b8239039e04ac0a78007032a02cc020818b08fe112460e8053063501066c481f5011a01dc04e8d8b01120ac40008e8700a6301461285d9013100fe007833f0642362c04d8129071200d623980848027013417782e3014a0bb4177801305c613ac00785bd00aa0e2400e86e30dee003c0fa8085064604ac22c845b1c1211fc25080668057116423f40138b7a004a013c64707120afc03c401385c602cc01984eb05da0bbc00780550712029404e801d0dc6009c0178012804f0274015807d00ce115c23f81ab0022009c298808a805f1bbc22580218c8e01e200ec043053d006e6c480770119005e02384788027191c03240098012080410c834106962524009863b002d006629283850899005e0a280210af1004e00b82ef068e0b8c13d8013050202741768035005e022426f800b011e024401c809e802f0d044a482190012189445b81448027138413c82ef0516004c165834b0a49004e00482ef051605142168201043215e2004c0090b7614b443e400b85de11b2004c2ef087609ec13582ed014e00241c4827b05da0bbc007800b00261ba401e8d8880271d3c79186470105002626780a70876003c0048017014607fc00981cf007a02fc03f86e906c61b5411d80750951005e0078389014e36240e784ef0079002e036801700d5002605380090032002c23f4019814e0e244448d88801f0104176800f01250056057804a801f037c3d4800309c606840078525015600d400a83fb094a129c022844d0142027421382e302d6016c21d8019037e0b542d2401585c6037c3d484e30342003c2928003006a0fec44c80450082005427181a10a4a1ecc1a082ef007e12e200ac4e301be000c3d4804503420c640b78f2d001e149444c866300820d3417782010432027425c81bf002a17ec2ab80a70036007408c8b810a762dda00ecb550a762d7a00dc0df023e046c0d2853b1949005627181a1001e1494220809d01be06fc13c87a90006) (ReplayFast.packedGroup 4 0x1bbc02184c90e6e01840da80b50179000617182ef001a02941778003001205940058007001e1f2c37586af011a006c0a782ed05de0274004800f0f961ba438e842f000e00142a0808f00020f9409484a109563abc02480c509822cc408e8c0c801b0bbc1768389000a004c17184a105de02740048007001a062c052809d017201f408280208027000c00482ef013a0014003800d01e60bb400d808e801b0b8c176852509be02c41c4800d0fb60292008c01d001b11fc37587310049002600282ef01420b540538003009a002419f81d105c61ecc176800f001a0cbc15680b70c8e017c036806900c62222006c0a1014e0cfc0e883190342138c6c5824f07e611340c9826509ea0efc00c87d5005a10ea003c2ef03e9000e00382ef000607d2003c48305de001c019808c800f0b8c17782ed0712003c00386e30021001e177809d00120bb41c48317001e004437580070e6202c402e80a7001a11fc2f784c9002e129401440118f960292003c6f7062e1bac3578007010a007c053802b001b1bac398842108fd001e14a836d0295001617782ed07120bbc009808d05de0b8c00280a5001e120c01180b10f961bac398847f08b2005c2108555014d001617782ed07120bbc0098027011a07d41778007004e02741718013014a00146c4807705de)) (q (ReplayFast.packedGroup 3 0x192c006c007002200040064011800e195400089cc800f0a1c0038009000a13240084007801200143e586eb0e622484003865504890026004838680230044003c007070d003e323800e8007000c3bc400185ce0002008c0030075003e00189ae801b000c4d8400b80060e9a004c4ad0001001e2538000800b0fb4001c2ef000311c44fa82ed05de0e2400082e309c200dc1868009000e000c1778005013a003c00e80430dd21b8c375874f0dde19b4052800d001610ec29880290992041439b806103560fa405381231b120214194806b015a02ec415400b801600a2006c00f09c200dc18684a1002202d400a400b87a6) (ReplayFast.packedGroup 1 0x305da0024005800101ca0012000c00105da002a000c001001a0044003800e8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24982 : (runProg 6 (evenMask 217) (s24982,get4 s24982 0) p24982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h5 h8 h23 h35 h64 h76 h79 h84 h92 h99 h108 h117 h120 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5705 u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1971,Z6901,Z1971,Z1971⟩,(R u121 Z2961 121)⟩,⟨⟨Z293,Z4532,Z293,Z293⟩,⟨(R u84 Z1225 84),Z6022,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2177 108),Z7113,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3375⟩,⟨⟨Z499,(R Z4862 u76 76),Z499,Z499⟩,⟨Z1487,Z6530,Z1487,Z1487⟩,⟨Z2438,Z7463,Z2438,Z2438⟩,Z3620⟩,⟨⟨(R u7 Z719 7),Z5371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z6785,Z1764,Z1764⟩,Z2666,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5788 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u7 Z1997 7),Z6941,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),Z4598,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6126,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2269 108),Z7183,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3434⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4946,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z7622,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3690⟩,⟨⟨Z800,Z5410,Z800,Z800⟩,⟨(R u35 Z1824 35),Z6810,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u84 Z2708 84),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z5835 u120 120),Z1107,Z1107⟩,⟨Z2061,Z7044,Z2061,Z2061⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z395 1),(R Z4700 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),Z6226,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z7222,Z2310,Z2310⟩,Z3498⟩,⟨⟨Z652,Z5198,Z652,Z652⟩,⟨(R u92 Z1637 92),Z6737,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R Z2584 u58 58),Z3754⟩,⟨⟨(R u65 Z849 65),(R Z5496 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1864 108),Z6837,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 Z2815 126),Z4056⟩⟩,⟨⟨⟨Z156,Z4472,Z156,Z156⟩,⟨(R u71 Z1169 71),(R Z5868 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z7070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨Z452,(R (R Z4750 u76 76) u127 127),Z452,Z452⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6390,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2388 126),Z7296,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3551⟩,⟨⟨Z689,(R Z5267 u127 127),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2620,Z3824⟩,⟨⟨Z909,(R Z5616 u127 127),Z909,Z909⟩,⟨Z1937,Z6877,Z1937,Z1937⟩,Z2897,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4278,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5723,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1975,Z6909,Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z297,Z4546,Z297,Z297⟩,⟨(R u57 Z1242 57),Z6046,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u35 Z2204 35),Z7147,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3384⟩,⟨⟨(R Z515 u3 3),(R Z4889 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1498 u125 125),Z6618,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7486,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3645⟩,⟨⟨(R u7 Z725 7),Z5380,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 Z1771 35),Z6791,(R u35 Z1771 35),(R u35 Z1771 35)⟩,Z2671,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z5800,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),Z6971,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),Z4616,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1317 92),Z6158,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2276 108),Z7191,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3445⟩,⟨⟨Z599,(R Z4963 u120 120),Z599,Z599⟩,⟨Z1566,Z6722,Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z7634,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5417 u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1831,Z6816,Z1831,Z1831⟩,(R u117 Z2757 117),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R Z5842 u127 127),Z1119,Z1119⟩,⟨(R Z2077 u120 120),Z7050,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u1 Z402 1),(R Z4722 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1369 92),Z6298,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2334,Z7240,Z2334,Z2334⟩,Z3505⟩,⟨⟨Z663,Z5211,Z663,Z663⟩,⟨(R u92 Z1644 92),Z6743,(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2589,Z3763⟩,⟨⟨Z864,(R Z5502 u127 127),Z864,Z864⟩,⟨(R Z1893 u5 5),Z6853,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2848 u23 23) u53 53),Z4064⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4480,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1175 71),Z5962,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z7076,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨Z465,(R (R Z4781 u76 76) u120 120),Z465,Z465⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6418,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u126 Z2394 126),Z7309,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3568⟩,⟨⟨Z695,Z5296,Z695,Z695⟩,⟨Z1726,Z6764,Z1726,Z1726⟩,(R u35 Z2633 35),Z3835⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5631 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1953,Z6886,Z1953,Z1953⟩,(R u57 Z2941 57),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4294,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5774,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6918,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z318 71),Z4566,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),Z6066,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u44 44),Z7164,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3390⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4895 u76 76) u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1535 126),Z6666,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,Z7510,Z2463,Z2463⟩,Z3656⟩,⟨⟨Z774,(R Z5396 u127 127),Z774,Z774⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6798,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,Z2678,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4368 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5806 u127 127),Z1077,Z1077⟩,⟨Z2042,Z6983,Z2042,Z2042⟩,(R u108 (R u92 Z3107 92) 108)⟩,⟨⟨(R u71 Z367 71),Z4654,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1339,Z6174,Z1339,Z1339⟩,⟨(R u108 Z2285 108),Z7197,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3469⟩,⟨⟨(R Z625 u5 5),(R Z5020 u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1600 u79 79),Z6728,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7707,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3713⟩,⟨⟨(R u1 Z817 1),(R Z5442 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1855 108),Z6823,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R u117 Z2766 117) u125 125),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R Z5854 u120 120),Z1126,Z1126⟩,⟨(R Z2081 u120 120),Z7056,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u65 Z422 65),(R Z4730 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1375 92),Z6342,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2345 u125 125),Z7269,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩,⟨⟨Z679,(R Z5234 u127 127),Z679,Z679⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6748,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,Z2605,Z3783⟩,⟨⟨(R Z885 u20 20),Z5540,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1905 117),Z6860,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2864 117),Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5978,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7083,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R Z487 u76 76),(R (R Z4796 u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z6450,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2407,Z7344,Z2407,Z2407⟩,Z3574⟩,⟨⟨Z702,(R Z5310 u120 120),Z702,Z702⟩,⟨Z1755,Z6773,Z1755,Z1755⟩,Z2646,Z3858⟩,⟨⟨(R u84 Z950 84),(R Z5650 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z6890,Z1957,Z1957⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4316,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5780 u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1992 7),Z6927,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z325 71),Z4590,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z6110,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2222 108),Z7173,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3425⟩,⟨⟨Z547,Z4921,Z547,Z547⟩,⟨(R u126 Z1542 126),Z6713,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2485 108),Z7567,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3666⟩,⟨⟨(R Z782 u8 8),(R Z5405 u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1818,Z6804,Z1818,Z1818⟩,(R Z2691 u20 20),(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4388,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5816 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2054 u8 8),Z7039,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u126 Z3206 126)⟩,⟨⟨Z386,Z4674,Z386,Z386⟩,⟨Z1358,Z6190,Z1358,Z1358⟩,⟨(R u108 (R Z2292 u76 76) 108),Z7207,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3488⟩,⟨⟨Z644,(R Z5054 u120 120),Z644,Z644⟩,⟨Z1606,Z6733,Z1606,Z1606⟩,⟨Z2560,Z7810,Z2560,Z2560⟩,Z3722⟩,⟨⟨(R u65 Z840 65),Z5479,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),Z6831,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u117 Z2771 117) u125 125),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4464,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5861 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7063,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨(R u65 Z430 65),(R Z4737 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z6366,Z1385,Z1385⟩,⟨(R u126 Z2380 126),Z7285,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨Z683,Z5259,Z683,Z683⟩,⟨(R u35 (R u1 Z1675 1) 35),Z6752,(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,Z2611,Z3800⟩,⟨⟨(R u84 Z901 84),(R Z5586 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,(R u64 Z2887 64),Z4114⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4514,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1213 84),Z5998,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7095,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R Z492 u76 76),(R (R Z4825 u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1475,Z6502,Z1475,Z1475⟩,⟨Z2426,Z7415,Z2426,Z2426⟩,Z3591⟩,⟨⟨(R u7 Z710 7),Z5338,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z6780,Z1760,Z1760⟩,(R Z2662 u99 99),Z3863⟩,⟨⟨(R u84 Z997 84),(R Z5695 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1965,Z6896,Z1965,Z1965⟩,(R u121 Z2953 121),Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4268,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),(R (R Z5706 u120 120) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1972,Z6902,Z1972,Z1972⟩,(R u121 Z2962 121)⟩,⟨⟨Z294,Z4534,Z294,Z294⟩,⟨(R Z1232 u120 120),Z6026,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2187,Z7119,Z2187,Z2187⟩,Z3378⟩,⟨⟨Z500,(R (R Z4865 u76 76) u120 120),Z500,Z500⟩,⟨(R Z1495 u125 125),Z6582,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2449 u79 79),Z7465,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5372 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 Z1767 35),Z6787,(R u35 Z1767 35),(R u35 Z1767 35)⟩,Z2667,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),Z5790,(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R u71 Z2007 71),Z6950,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4602,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6134,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z7185,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3437⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4949 u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1554,Z6718,Z1554,Z1554⟩,⟨(R u108 Z2498 108),Z7624,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3691⟩,⟨⟨Z804,(R Z5411 u127 127),Z804,Z804⟩,⟨(R u35 Z1825 35),Z6812,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u84 Z2712 84),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4420 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5836 u120 120) u127 127),Z1108,Z1108⟩,⟨Z2067,Z7045,Z2067,Z2067⟩,Z3231⟩,⟨⟨(R u1 Z396 1),Z4702,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),Z6274,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7224,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z653,(R Z5205 u120 120),Z653,Z653⟩,⟨(R u92 Z1638 92),Z6739,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R (R Z2585 u54 54) u58 58),Z3756⟩,⟨⟨(R u65 Z854 65),Z5497,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u99 99),Z6848,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u126 Z2816 126),Z4058⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4474,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z5872 u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7071,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨Z453,(R Z4768 u76 76),Z453,Z453⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6394,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2390 126),Z7298,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨Z690,Z5275,Z690,Z690⟩,⟨Z1712,Z6759,Z1712,Z1712⟩,(R u35 Z2623 35),Z3825⟩,⟨⟨Z915,(R Z5622 u120 120),Z915,Z915⟩,⟨(R (R Z1945 u46 46) u54 54),Z6881,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 Z2898 64),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4280,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1006 84),(R Z5750 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1976,Z6912,Z1976,Z1976⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z298,(R Z4550 u127 127),Z298,Z298⟩,⟨(R u57 Z1248 57),Z6050,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u35 Z2206 35),Z7149,(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z3385⟩,⟨⟨(R Z518 u3 3),(R (R Z4891 u76 76) u120 120),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1499 u125 125),Z6622,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7489,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3647⟩,⟨⟨Z758,(R Z5381 u127 127),Z758,Z758⟩,⟨(R u35 Z1773 35),Z6793,(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2672,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4358 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5802,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),Z6973,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z364 71),(R Z4618 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1325 92),Z6162,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u108 Z2279 108),Z7193,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3446⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨(R Z1574 u23 23),Z6723,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2535 121),Z7637,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5428 u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1834,Z6817,Z1834,Z1834⟩,(R u117 Z2758 117),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R Z5850 u120 120),Z1123,Z1123⟩,⟨Z2078,Z7051,Z2078,Z2078⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u65 Z415 65),(R Z4724 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1370 92),Z6306,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2336,Z7243,Z2336,Z2336⟩,Z3506⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5219 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u92 Z1649 92),Z6745,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2598,Z3775⟩,⟨⟨Z869,(R Z5506 u120 120),Z869,Z869⟩,⟨(R (R Z1894 u5 5) u53 53),Z6854,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R Z2850 u23 23),Z4068⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4484,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7077,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3331⟩,⟨⟨Z473,(R Z4782 u76 76),Z473,Z473⟩,⟨(R u92 Z1433 92),Z6430,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2401,Z7320,Z2401,Z2401⟩,Z3569⟩,⟨⟨Z699,Z5301,Z699,Z699⟩,⟨Z1729,Z6766,Z1729,Z1729⟩,Z2640,Z3837⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5635 u120 120),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1954,Z6887,Z1954,Z1954⟩,(R u57 Z2945 57),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5776 u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),Z6082,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2216 108),Z7165,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3417⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4901 u76 76) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 Z1536 126),Z6682,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2464 64),Z7513,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3661⟩,⟨⟨Z777,(R Z5400 u120 120),Z777,Z777⟩,⟨(R u35 (R Z1789 u3 3) 35),Z6800,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,Z2680,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5808 u120 120),Z1079,Z1079⟩,⟨Z2047,Z7011,Z2047,Z2047⟩,(R u108 (R u92 Z3117 92) 108)⟩,⟨⟨(R u71 Z368 71),(R Z4662 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z6178,Z1341,Z1341⟩,⟨(R u108 Z2289 108),Z7199,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3470⟩,⟨⟨Z631,Z5027,Z631,Z631⟩,⟨(R (R Z1603 u79 79) u127 127),Z6729,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z7789,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R u1 Z823 1),Z5462,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,Z6824,Z1856,Z1856⟩,(R (R u117 Z2767 117) u125 125),(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5855,Z1127,Z1127⟩,⟨(R Z2082 u120 120),Z7057,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u65 Z424 65),(R Z4732 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1376 92),Z6350,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2346 u125 125),Z7270,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3524⟩,⟨⟨Z680,Z5236,Z680,Z680⟩,⟨(R u1 Z1666 1),Z6749,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2607,Z3793⟩,⟨⟨(R Z887 u20 20),Z5549,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1911 117),Z6861,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z2876 u120 120) u127 127),Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4506,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5982,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7084,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R Z488 u76 76),(R Z4797 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z6474,Z1447,Z1447⟩,⟨Z2408,Z7367,Z2408,Z2408⟩,Z3578⟩,⟨⟨Z703,(R (R Z5311 u120 120) u127 127),Z703,Z703⟩,⟨Z1757,Z6774,Z1757,Z1757⟩,Z2652,Z3859⟩,⟨⟨(R u84 Z952 84),(R (R Z5651 u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1961,Z6892,Z1961,Z1961⟩,(R u121 Z2949 121),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5781,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1993 7),Z6934,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z326 71),Z4592,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,Z6114,Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z7176,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3427⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u126 Z1544 126),Z6714,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2487 108),Z7607,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3670⟩,⟨⟨(R Z783 u8 8),Z5406,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u35 Z1819 35),Z6806,(R u35 Z1819 35),(R u35 Z1819 35)⟩,Z2695,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5817,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2055 u8 8),Z7040,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨Z1361,Z6202,Z1361,Z1361⟩,⟨(R u108 (R Z2293 u76 76) 108),Z7210,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3489⟩,⟨⟨(R Z646 u79 79),(R (R Z5055 u120 120) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1614,Z6734,Z1614,Z1614⟩,⟨Z2576,Z7842,Z2576,Z2576⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5480 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,Z6833,Z1860,Z1860⟩,(R u126 (R u117 Z2803 117) 126),(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5862 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7065,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨(R u65 Z431 65),(R Z4745 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z6370,Z1386,Z1386⟩,⟨(R u126 Z2382 126),Z7290,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z684,Z5261,Z684,Z684⟩,⟨(R u65 Z1692 65),Z6753,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2612,Z3818⟩,⟨⟨(R u84 Z903 84),(R Z5595 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,Z6872,Z1925,Z1925⟩,Z2888,Z4116⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4518,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1219 84),Z6006,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2164 108),Z7102,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3359⟩,⟨⟨Z493,(R (R Z4835 u76 76) u120 120),Z493,Z493⟩,⟨Z1476,Z6514,Z1476,Z1476⟩,⟨Z2428,Z7418,Z2428,Z2428⟩,Z3609⟩,⟨⟨(R u7 Z713 7),(R Z5349 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z6781,Z1761,Z1761⟩,(R Z2663 u99 99),Z3864⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z5696,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1966,Z6898,Z1966,Z1966⟩,(R u121 Z2955 121),Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4274,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1003 84),(R Z5707 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1973,Z6903,Z1973,Z1973⟩,(R u121 Z2963 121)⟩,⟨⟨Z295,Z4536,Z295,Z295⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨Z2189,Z7123,Z2189,Z2189⟩,Z3380⟩,⟨⟨Z503,(R Z4866 u76 76),Z503,Z503⟩,⟨(R Z1496 u125 125),Z6594,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7466,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3642⟩,⟨⟨(R u7 Z722 7),Z5376,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u35 Z1768 35),Z6788,(R u35 Z1768 35),(R u35 Z1768 35)⟩,Z2668,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4342,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u53 53),Z5794,(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,⟨(R u71 Z2012 71),Z6958,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R Z4610 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6138,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2273 108),Z7188,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3441⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4950,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1557,Z6719,Z1557,Z1557⟩,⟨(R Z2504 u128 128),Z7630,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3694⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5415 u120 120),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u35 Z1828 35),Z6813,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R Z2713 u120 120),(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R Z5837 u127 127),Z1109,Z1109⟩,⟨Z2071,Z7047,Z2071,Z2071⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u1 Z398 1),Z4704,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),Z6286,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7227,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨Z654,Z5206,Z654,Z654⟩,⟨Z1640,Z6740,Z1640,Z1640⟩,(R (R Z2586 u54 54) u58 58),Z3757⟩,⟨⟨(R u65 Z856 65),(R Z5498 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6850,Z1871,Z1871⟩,(R u126 Z2818 126),Z4060⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4476,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u71 Z1172 71),Z5954,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7073,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨Z456,(R Z4773 u76 76),Z456,Z456⟩,⟨(R u92 Z1427 92),Z6406,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 Z2391 126),Z7302,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨Z691,Z5283,Z691,Z691⟩,⟨Z1723,Z6761,Z1723,Z1723⟩,(R u35 Z2629 35),Z3830⟩,⟨⟨Z932,(R Z5624 u127 127),Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),Z6884,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57),Z4214⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4284,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5751 u120 120) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1977,Z6914,Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z315 7),Z4554,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1250 57),Z6054,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u35 Z2207 35),Z7158,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3386⟩,⟨⟨(R Z519 u3 3),(R Z4892 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u126 Z1530 126),Z6654,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z7503,Z2454,Z2454⟩,Z3649⟩,⟨⟨Z770,Z5388,Z770,Z770⟩,⟨(R u35 Z1779 35),Z6794,(R u35 Z1779 35),(R u35 Z1779 35)⟩,Z2674,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5804 u120 120),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z6976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨(R u71 Z365 71),(R Z4620 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 Z1326 92),Z6166,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2280 108),Z7194,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3454⟩,⟨⟨(R Z620 u5 5),(R Z5018 u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1580,Z6725,Z1580,Z1580⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7641,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3710⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨Z1837,Z6818,Z1837,Z1837⟩,(R u117 Z2761 117),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z5851 u120 120) u127 127),Z1124,Z1124⟩,⟨(R Z2079 u120 120),Z7053,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4726 u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1372 92),Z6318,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2342 u125 125),Z7262,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5220,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1656 u128 128),Z6746,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2599,Z3776⟩,⟨⟨Z881,(R (R Z5507 u120 120) u127 127),Z881,Z881⟩,⟨(R (R Z1897 u5 5) u53 53),Z6857,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R (R Z2851 u23 23) u53 53),Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4486,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,Z5970,Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z7079,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨Z484,(R (R Z4783 u76 76) u127 127),Z484,Z484⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6442,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2402,Z7332,Z2402,Z2402⟩,Z3570⟩,⟨⟨Z700,Z5305,Z700,Z700⟩,⟨Z1735,Z6770,Z1735,Z1735⟩,Z2643,Z3841⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5637 u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1955,Z6888,Z1955,Z1955⟩,(R u57 Z2946 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1012 84),Z5777,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1987 7),Z6921,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z6094,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),Z7166,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3422⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4902 u76 76) u120 120) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1539 126),Z6702,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7541,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3663⟩,⟨⟨(R Z779 u8 8),(R Z5402 u127 127),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6801,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,Z2683,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5814 u120 120),Z1082,Z1082⟩,⟨(R Z2052 u8 8),Z7037,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z369 71),Z4666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,Z6182,Z1352,Z1352⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7200,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3471⟩,⟨⟨Z632,(R Z5044 u120 120),Z632,Z632⟩,⟨(R (R Z1604 u79 79) u127 127),Z6731,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7803,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3716⟩,⟨⟨(R u1 Z825 1),Z5471,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1857,Z6826,Z1857,Z1857⟩,(R (R u117 Z2769 117) u125 125),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5856 u127 127),Z1128,Z1128⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u65 Z427 65),(R Z4734 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z6354,Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z7280,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨Z681,(R Z5257 u127 127),Z681,Z681⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6750,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2608,Z3795⟩,⟨⟨(R u84 Z891 84),(R Z5584 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1914 117),Z6862,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2884,Z4094⟩⟩,⟨⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R (R Z1208 u8 8) u20 20),Z5986,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7090,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3353⟩,⟨⟨(R Z489 u76 76),(R (R Z4798 u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,Z6486,Z1461,Z1461⟩,⟨Z2413,Z7372,Z2413,Z2413⟩,Z3579⟩,⟨⟨Z704,(R Z5312 u127 127),Z704,Z704⟩,⟨Z1758,Z6776,Z1758,Z1758⟩,Z2657,Z3861⟩,⟨⟨Z958,(R Z5652 u127 127),Z958,Z958⟩,⟨Z1962,Z6893,Z1962,Z1962⟩,(R u121 Z2951 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R Z5786 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6937,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6118,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2234,Z7179,Z2234,Z2234⟩,Z3428⟩,⟨⟨Z551,(R Z4934 u120 120),Z551,Z551⟩,⟨(R u126 Z1545 126),Z6715,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2489,Z7609,Z2489,Z2489⟩,Z3675⟩,⟨⟨Z798,(R Z5407 u127 127),Z798,Z798⟩,⟨(R u35 Z1821 35),Z6807,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u84 Z2696 84),(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z5821,Z1103,Z1103⟩,⟨(R Z2056 u8 8),Z7041,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),Z6210,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7212,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3491⟩,⟨⟨(R Z647 u79 79),(R Z5056 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u64 Z1626 64),Z6735,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7846,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u65 Z845 65),(R Z5491 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1861 108),Z6834,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5866 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z7068,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319⟩,⟨⟨Z436,(R (R Z4748 u76 76) u120 120),Z436,Z436⟩,⟨Z1393,Z6378,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z7293,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3548⟩,⟨⟨Z686,(R Z5265 u120 120),Z686,Z686⟩,⟨(R u65 Z1694 65),Z6755,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3821⟩,⟨⟨(R u84 Z905 84),(R Z5597 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,Z6875,Z1928,Z1928⟩,(R u64 Z2895 64),(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4526,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1220 84),Z6010,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2166 108),Z7107,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3372⟩,⟨⟨Z496,(R Z4836 u76 76),Z496,Z496⟩,⟨Z1481,Z6522,Z1481,Z1481⟩,⟨Z2429,Z7436,Z2429,Z2429⟩,Z3611⟩,⟨⟨(R u7 Z714 7),(R Z5351 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z6782,Z1762,Z1762⟩,(R Z2664 u99 99),Z3866⟩,⟨⟨(R u84 Z999 84),(R Z5699 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1968,Z6899,Z1968,Z1968⟩,(R u121 Z2956 121),Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4276,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5715,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1974,Z6905,Z1974,Z1974⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z296,(R Z4544 u120 120),Z296,Z296⟩,⟨(R u57 Z1239 57),Z6034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u35 Z2200 35),Z7140,(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3382⟩,⟨⟨(R Z514 u3 3),(R (R Z4867 u76 76) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1497 u125 125),Z6610,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7481,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R Z5379 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 Z1770 35),Z6790,(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2669,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4344,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z5796,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z6959,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1315 92),Z6150,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u108 Z2274 108),Z7189,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3443⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4951 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1560,Z6720,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z7631,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5416 u120 120) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1830,Z6815,Z1830,Z1830⟩,(R u117 Z2755 117),(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,Z5841,Z1118,Z1118⟩,⟨Z2074,Z7048,Z2074,Z2074⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u1 Z401 1),(R Z4708 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 Z1368 92),Z6294,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7239,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z657,Z5208,Z657,Z657⟩,⟨(R u92 Z1643 92),Z6742,(R u92 Z1643 92),(R u92 Z1643 92)⟩,Z2587,Z3760⟩,⟨⟨Z859,(R Z5500 u120 120),Z859,Z859⟩,⟨Z1882,Z6851,Z1882,Z1882⟩,Z2830,Z4062⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4478,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1174 71),Z5958,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z7074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3327⟩,⟨⟨Z459,(R Z4774 u76 76),Z459,Z459⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6414,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2393 126),Z7308,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3566⟩,⟨⟨Z692,(R Z5284 u127 127),Z692,Z692⟩,⟨Z1724,Z6762,Z1724,Z1724⟩,(R u35 Z2632 35),Z3833⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5629 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1951,Z6885,Z1951,Z1951⟩,(R u57 Z2940 57),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4286,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),(R Z5752 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),Z6917,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),Z4562,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23)⟩,⟨(R u121 Z1265 121),Z6058,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u35 Z2209 35),Z7160,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3388⟩,⟨⟨Z535,(R (R Z4893 u76 76) u127 127),Z535,Z535⟩,⟨(R u126 Z1533 126),Z6662,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u64 Z2462 64),Z7506,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3651⟩,⟨⟨Z771,(R Z5389 u127 127),Z771,Z771⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6795,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,Z2677,(R Z3988 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4366 u127 127),Z35,Z35⟩,⟨Z1076,Z5805,Z1076,Z1076⟩,⟨Z2030,Z6980,Z2030,Z2030⟩,(R (R (R Z3095 u28 28) u44 44) u58 58)⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1328 92),Z6170,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2282 108),Z7196,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3456⟩,⟨⟨(R Z621 u5 5),Z5019,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1581,Z6726,Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z7699,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5440 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u44 44),Z6821,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u117 Z2764 117),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z5852 u127 127),Z1125,Z1125⟩,⟨(R Z2080 u120 120),Z7054,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4728 u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1373 92),Z6330,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2344 u125 125),Z7267,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5221 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z6747,Z1659,Z1659⟩,Z2602,Z3780⟩,⟨⟨Z882,(R Z5508 u127 127),Z882,Z882⟩,⟨(R u117 Z1903 117),Z6858,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2863 117),Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4490,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5974,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2136,Z7080,Z2136,Z2136⟩,Z3339⟩,⟨⟨Z485,(R Z4793 u76 76),Z485,Z485⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6446,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2404,Z7334,Z2404,Z2404⟩,Z3572⟩,⟨⟨Z701,(R Z5306 u127 127),Z701,Z701⟩,⟨Z1746,Z6771,Z1746,Z1746⟩,Z2644,Z3854⟩,⟨⟨(R u84 Z947 84),Z5641,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1956,Z6889,Z1956,Z1956⟩,(R u57 Z2947 57),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4312 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5778 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6923,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),Z4584,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6102,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2221 108),Z7170,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3424⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4903 u76 76) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1541 126),Z6710,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2481 108),Z7558,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3665⟩,⟨⟨(R Z780 u8 8),Z5403,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6803,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,(R Z2689 u20 20),(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5815 u120 120) u127 127),Z1088,Z1088⟩,⟨(R Z2053 u8 8),Z7038,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,Z6186,Z1355,Z1355⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7203,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3472⟩,⟨⟨Z635,(R Z5046 u127 127),Z635,Z635⟩,⟨(R (R Z1605 u79 79) u127 127),Z6732,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7809,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3718⟩,⟨⟨(R u1 Z827 1),Z5475,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1858 108),Z6827,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4458 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R Z5860 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7062,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u65 Z428 65),(R Z4736 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6358,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z7284,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z682,Z5258,Z682,Z682⟩,⟨(R u35 (R u1 Z1674 1) 35),Z6751,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,Z2610,Z3799⟩,⟨⟨(R u84 Z894 84),(R (R Z5585 u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1919,Z6869,Z1919,Z1919⟩,Z2885,Z4102⟩⟩,⟨⟨⟨Z267,(R Z4510 u127 127),Z267,Z267⟩,⟨Z1210,Z5994,Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),Z7092,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3355⟩,⟨⟨(R Z490 u76 76),(R (R Z4823 u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6498,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,Z7406,Z2423,Z2423⟩,Z3589⟩,⟨⟨(R u7 Z707 7),Z5325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,Z6779,Z1759,Z1759⟩,(R Z2660 u99 99),Z3862⟩,⟨⟨Z969,Z5693,Z969,Z969⟩,⟨Z1963,Z6895,Z1963,Z1963⟩,(R u121 Z2952 121),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,(R (R Z5787 u120 120) u127 127),Z1028,Z1028⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6940,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),Z4596,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6122,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),Z7180,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3433⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u126 Z1546 126),Z6716,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2491 108),Z7621,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3689⟩,⟨⟨Z799,(R Z5409 u120 120),Z799,Z799⟩,⟨(R u35 Z1822 35),Z6809,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u84 Z2702 84),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4412 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5827 u127 127),Z1105,Z1105⟩,⟨Z2058,Z7042,Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z392 1),(R Z4698 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z6214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z7219,Z2295,Z2295⟩,Z3493⟩,⟨⟨(R Z651 u79 79),Z5197,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u92 Z1633 92),Z6736,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7852,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u65 Z847 65),Z5494,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),Z6836,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R u71 Z1167 71),(R (R Z5867 u120 120) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z7069,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨Z440,(R Z4749 u76 76),Z440,Z440⟩,⟨(R u92 Z1421 92),Z6382,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 Z2386 126),Z7295,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨Z687,Z5266,Z687,Z687⟩,⟨(R u65 Z1695 65),Z6756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u35 Z2619 35),Z3823⟩,⟨⟨(R u84 Z906 84),(R Z5614 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z6876,Z1931,Z1931⟩,(R u64 Z2896 64),(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z287,Z4530,Z287,Z287⟩,⟨Z1222,Z6018,Z1222,Z1222⟩,⟨(R u108 Z2173 108),Z7109,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3373⟩,⟨⟨Z497,(R (R Z4837 u76 76) u127 127),Z497,Z497⟩,⟨Z1485,Z6526,Z1485,Z1485⟩,⟨Z2432,Z7462,Z2432,Z2432⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5362 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z6784,Z1763,Z1763⟩,(R Z2665 u99 99),Z3868⟩,⟨⟨(R u84 Z1000 84),Z5700,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1969,Z6900,Z1969,Z1969⟩,(R u121 Z2957 121),Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24982 ok24982)
