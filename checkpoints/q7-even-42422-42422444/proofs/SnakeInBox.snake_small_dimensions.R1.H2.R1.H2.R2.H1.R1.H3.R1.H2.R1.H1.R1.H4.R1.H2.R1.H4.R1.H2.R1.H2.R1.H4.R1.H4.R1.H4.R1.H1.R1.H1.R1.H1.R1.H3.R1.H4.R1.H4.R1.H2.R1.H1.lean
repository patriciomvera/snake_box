import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s39677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 7969786164642314584102) (lf 57349)) (node (lf 15100813457) (lf 1144046255204073483) (lf 15100813457) (lf 15100813457)) (node (lf 14430101703) (lf 128657222615126) (lf 14430101703) (lf 14430101703)) (node (lf 6913024067) (lf 1103490773108179006) (lf 6913024067) (lf 6913024067))) (node (node (lf 1122437) (lf 3391829) (lf 7969885257028256448574) (lf 1122437)) (node (lf 1333091880732491784) (lf 1117018059967332392) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724033677) (lf 8634112170965712289876) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962027) (lf 7453250292487068925960) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 3473785) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 954863182198259764) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9372063014101892137072) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 828759097855049740) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416360585) (lf 14630838362) (lf 12416360585) (lf 12416360585)) (node (lf 12752142490) (lf 1117021358502264884) (lf 12752142490) (lf 12752142490)) (node (lf 16711950553) (lf 1103472078994309146) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563509310) (lf 720660609083113498) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335429) (lf 3522861) (lf 7969903258232626429990) (lf 1335429)) (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 139653010145376) (lf 14027366537) (lf 14027366537)) (node (lf 195719848542244) (lf 1103500669920936016) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 3162463) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 1080958476085526572) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 7674701293364533772296) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 100059182333963) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011216) (lf 15704342580) (lf 131953275011216) (lf 131953275011216)) (node (lf 9003002018649834406036) (lf 1103500665089097736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 1302683) (lf 16107233392) (lf 1302683) (lf 1302683)) (node (lf 140200551833775) (lf 9150503894947532996662) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305051) (lf 134700912590880) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 7969732118148251156512) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 101166881685552) (lf 2483101701)) (node (lf 125905692565637) (lf 15704342568) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 7896161338824648720460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400238163494748198) (lf 5534689829625983565832) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 9371972930014716657754) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332299202606) (lf 5682263784414951669772) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295408787) (lf 94561490010123) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680279) (lf 1080980466318344244) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 134699570413580) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 7969930269934786052116) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 963886877818667092) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161633475) (lf 8855464076158700388406) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701855) (lf 134702523793446) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260685) (lf 7010528450110397169700) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 972885284000301124) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 1053958868151468072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040039) (lf 8781325793804024987656) (lf 2040039) (lf 2040039))) (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8412697176895033917484) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 9150666047623862812768) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 6124994649384040972300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615985488019) (lf 12214919222) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 1117012562409111604) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297302) (lf 1103512760522489876) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 7305703369191469744150) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 1144031961552699403) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 131955086458956) (lf 15369674949) (lf 15369674949)) (node (lf 1585320401457315872) (lf 1103486374122078256) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277079) (lf 7674701308757696561188) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 891813892429758502) (lf 548869)) (node (lf 2885984291) (lf 963864884028997672) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 123159932829786) (lf 14027382981) (lf 14027382981)) (node (lf 15772459235) (lf 1103492972534120516) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 3359063) (lf 7674755370644922777670) (lf 221195)) (node (lf 10994736874783047434250) (lf 1080992560946429992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132620) (lf 8855491114249139077204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458493610) (lf 828759097586614280) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 62125695639569) (lf 1026920777309929524) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1103466580228128776) (lf 1744981) (lf 1744981)) (node (lf 16174948529) (lf 891813890684928012) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563942537) (lf 15033171979) (lf 14563942537) (lf 14563942537)) (node (lf 434221) (lf 1144050653250650164) (lf 434221) (lf 434221)) (node (lf 1794139) (lf 1103486372645683226) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 7453232287984164061210) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335431) (lf 3309873) (lf 972868785286086694) (lf 1335431)) (node (lf 29139809902627) (lf 136347495333928) (lf 29139809902627) (lf 29139809902627)) (node (lf 1777873) (lf 136354743648356) (lf 1777873) (lf 1777873)) (node (lf 15369789605) (lf 1103512765085892696) (lf 15369789605) (lf 15369789605))) (node (node (lf 13758472325) (lf 3318163) (lf 13758472325) (lf 13758472325)) (node (lf 24741897609229) (lf 8043600165833586163756) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 9150611998930776129622) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 7969885227341442498568) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013756563) (lf 1138728) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 954875276826345524) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 1103464381473275916) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795))) (node (node (lf 1794203) (lf 17046683655) (lf 1794203) (lf 1794203)) (node (lf 4765294659) (lf 9150539923744552026166) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 1103478676735262756) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7969903263730184568880) (lf 4630618117)) (node (lf 125355399856260) (lf 954875276826345512) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 8265105227498765598796) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8265060173910305767468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 9150666044325327929434) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 6272559594774731063308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 11543863340) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 1008923970718318644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 972895731106496662) (lf 1103472078591655956) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 8781623037976501747732) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017686156) (lf 1117009264881107028) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042021443) (lf 9150639002936354357302) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364418639) (lf 1103492970520854566) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 7010555471708161441828) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3375437) (lf 972886383511928902) (lf 319495)) (node (lf 127005875364007) (lf 1008923970718318632) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104516) (lf 8486466160781729382484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040049) (lf 6493992579054663139336) (lf 2040049) (lf 2040049))) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 7231817308207136849932) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10134659209) (lf 981884783653765174) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 1053965465221333044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1103475377260806166) (lf 15101272279) (lf 15101272279)) (node (lf 25233924184) (lf 936849887629803542) (lf 25233924184) (lf 25233924184))) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 119860995244116) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 1103496269726875696) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 891802892481642532) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 101166210596902) (lf 548875)) (node (lf 87650737709102135901454371) (lf 1080958476085461032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564335815) (lf 131956025983066) (lf 14564335815) (lf 14564335815)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 3227993) (lf 8781623065464292442182) (lf 1269899)) (node (lf 11611234467) (lf 819749693805723692) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 9372062998708729348180) (lf 5436465227) (lf 5436465227)) (node (lf 15906726117) (lf 7969786148149640167432) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1116992771199516724) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1531272257522516036) (lf 1103475376321282056) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974899) (lf 101164465766412) (lf 974899) (lf 974899))) (node (node (lf 972865490509791368) (lf 15301959780) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1432213954964602910) (lf 119858981978166) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1558297154224209946) (lf 1103475377931894816) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3424565) (lf 936849888971980842) (lf 1597579)) (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882010476680) (lf 136354877866086) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 3440993) (lf 139275) (lf 139275)) (node (lf 3288702989) (lf 116559775957036) (lf 3288702989) (lf 3288702989)) (node (lf 1071971074416656582) (lf 9150639020528540401750) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856897071) (lf 7969903241739952013320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122323) (lf 125351036780555) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1053954470104891444) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1103475376589717516) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 972878684514615316) (lf 2040053) (lf 2040053))) (node (node (lf 10805797005) (lf 1026932871938015243) (lf 10805797005) (lf 10805797005)) (node (lf 6644359235) (lf 9150548930943806783542) (lf 6644359235) (lf 6644359235)) (node (lf 1810645) (lf 1103490771363348516) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 972865486751203360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 972874282844225584) (lf 10000343173)) (node (lf 30239724216359) (lf 1035940071326973992) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 9150566957436944203852) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 3441003) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 8634031084182186917932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 8855464099248444571744) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735727) (lf 7231790286609372577804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044238822162438) (lf 1080958476085461003) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 1080981565829988404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 134702523645972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130775) (lf 6125057705276382412822) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128799) (lf 981902375571374166) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 9372062982216054931510) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 105785658228184424664121374) (lf 1103512761730449446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 7969786163542802956324) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3490125) (lf 972888582535184458) (lf 1368199)) (node (lf 1035927981531652230) (lf 1144031961552699432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 9371909876321398472788) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098570) (lf 738665111987978248) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 3473779) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 9371954890327439704108) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 9371999957110039068772) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713616) (lf 693631314737446924) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12416458903) (lf 14228185172) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 1053967664244621364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777879) (lf 1103489670912180246) (lf 1777879) (lf 1777879)) (node (lf 2007277) (lf 7674701301061115166742) (lf 2007277) (lf 2007277))) (node (node (lf 1297089471455674384) (lf 1053965467167572064) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027664488512300269574) (lf 128657088397396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123709823778976) (lf 134703329247300) (lf 123709823778976) (lf 123709823778976)) (node (lf 3178785) (lf 8781587017975575740452) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8781532975879558823974) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 426024) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 126458870415456) (lf 14564253833) (lf 14564253833)) (node (lf 8634112179769926238370) (lf 1103512763877933126) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772016811) (lf 981879282806980652) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 9371927891819419615318) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 936849886690279432) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570224147) (lf 1105931) (lf 5570224147) (lf 5570224147)) (node (lf 131953275027628) (lf 14630469684) (lf 131953275027628) (lf 131953275027628)) (node (lf 1531272257522401300) (lf 1103489669972656136) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1666396739890462770) (lf 972854491634925580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 972878685320413320) (lf 15704342535) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819292319) (lf 131953610063926) (lf 12819292319) (lf 12819292319)) (node (lf 120960977617050) (lf 1103489671583268896) (lf 120960977617050) (lf 120960977617050)) (node (lf 3252619) (lf 101165405290522) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 936842187290312746) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 14630469672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 139653681234026) (lf 58829979639883) (lf 58829979639883)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 3391845) (lf 385035) (lf 385035)) (node (lf 130304007577771) (lf 125355869110316) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395921) (lf 9372062999808240975958) (lf 53331750395921) (lf 53331750395921)) (node (lf 61030076833871) (lf 972852292611670024) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1243039680132456466) (lf 136348502523944) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 3557187605) (lf 981901273039798324) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 1103490769752735756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 7674737328758622568468) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328845) (lf 1144026463994478603) (lf 14832328845) (lf 14832328845)) (node (lf 15235326147) (lf 9150566945342316298294) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001999) (lf 134701181026340) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 1071961177267748926) (lf 13221601413)) (node (lf 56628540203047) (lf 963886874261880872) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456714) (lf 9371972922318135263308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16711999717) (lf 7305586267904576503816) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433735) (lf 3244399) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 8412679162496524402732) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 7969660049559096819724) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429642899) (lf 1138740) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 1026940568519524404) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1103492969312894996) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 6494001593950499291158) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375596059) (lf 1053959967663112203) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 123158993305676) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 1103500667370799146) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 936849888569327652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3260753) (lf 118759604600920) (lf 1188959098322862084)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 9150593983432754987092) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164155175485482) (lf 7674593206973476683784) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 9150638997438796218412) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9150666050922397696102) (lf 14295916739) (lf 14295916739)) (node (lf 202317723467824) (lf 828753600296828940) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14564139159) (lf 14362402902) (lf 14564139159) (lf 14564139159)) (node (lf 12819259547) (lf 1080990361923141684) (lf 12819259547) (lf 12819259547)) (node (lf 15101272277) (lf 1103500666028621846) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 8781587010278994346006) (lf 2089087) (lf 2089087))) (node (node (lf 15100813471) (lf 1144037459110920203) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 134704671424600) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 7674611237864660615206) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 8781442903887011250214) (lf 90117)) (node (lf 15100813457) (lf 1144050653854679160) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 131955757547606) (lf 15503909063) (lf 15503909063)) (node (lf 6913024035) (lf 1103496270666399806) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187977) (lf 3424597) (lf 891817186132803646) (lf 1187977)) (node (lf 1400875) (lf 1144039658134208552) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8855473099850629562452) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411765419) (lf 7674611221371986198536) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688745) (lf 963870381587218484) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 7453277316283856453644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563844233) (lf 14630469643) (lf 14563844233) (lf 14563844233)) (node (lf 12752076954) (lf 1144042956669141044) (lf 12752076954) (lf 12752076954)) (node (lf 1843417) (lf 1103473178505953306) (lf 1843417) (lf 1843417)) (node (lf 1720444884026638398) (lf 7453223280784909303834) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597573) (lf 3178801) (lf 7969930279830390702118) (lf 1597573)) (node (lf 15235113123) (lf 125351036878888) (lf 15235113123) (lf 15235113123)) (node (lf 1777861) (lf 126459138850916) (lf 1777861) (lf 1777861)) (node (lf 1603336999258325028) (lf 134704133816400) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13758505101) (lf 3211615) (lf 13758505101) (lf 13758505101)) (node (lf 3288703019) (lf 1116987273641361452) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 7453367386077380771848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 327687) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 16107044916) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 134699301978120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 16107044875) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 7896161326730020814902) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853205) (lf 1103512761327796256) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 738678306127511584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 1071957878195994672) (lf 4630585349)) (node (lf 94569074278532) (lf 16107044904) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 8265096220299510841420) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911075) (lf 6124985639985762959368) (lf 16040911075) (lf 16040911075))) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 139649520484396) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 8855473103149164445786) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110621361574202983892762670) (lf 5903624713299868942348) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220741) (lf 11543085063) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 1117009263874179124) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1103512759985618956) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 936830092662407188) (lf 8523800663) (lf 8523800663))) (node (node (lf 120957017735316) (lf 1008922873824018516) (lf 120957017735316) (lf 120957017735316)) (node (lf 15235375299) (lf 8855473083357955145782) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451415) (lf 1103486373450989606) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 7453250307880231714852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3195211) (lf 107764488323140) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1080980466318344232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 9372062994310682837068) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081637) (lf 6125039683181291503624) (lf 16712081637) (lf 16712081637))) (node (node (lf 7600842271574581133446) (lf 3408241) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 9372026976508780085344) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 6272568601973985820684) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145171) (lf 12214255627) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1144034160575987764) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956297300) (lf 1103469879702585366) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 206716307161176) (lf 7674638250666331865110) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829783) (lf 1008926169741606923) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 136353133035596) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457250336) (lf 1103489672657010736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 7969849213937586257956) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 909828290939273254) (lf 155655)) (node (lf 2886000675) (lf 981879282806915112) (lf 2886000675) (lf 2886000675)) (node (lf 14564253893) (lf 125358956118106) (lf 14564253893) (lf 14564253893)) (node (lf 15369789635) (lf 1103496271069052996) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3424599) (lf 909835982688829510) (lf 352267)) (node (lf 96218878664867) (lf 1117021358502264872) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854107422429315212) (lf 9371999948313946046548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1062978719843958954) (lf 7305703361494888349704) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 1035927976698888244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 1103469878763061256) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919390896) (lf 909828289194442764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14564139169) (lf 15301640199) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1103500666297057306) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114775742) (lf 7453250302382673575962) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1597575) (lf 3326257) (lf 8781623047872106397734) (lf 1597575)) (node (lf 55528357404707) (lf 139646432870440) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335753) (lf 139653278580836) (lf 14564335753) (lf 14564335753)) (node (lf 15906676901) (lf 5460866824533992112136) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3342687) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251149) (lf 8264961094718503436332) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 9371972927815693402198) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 891787499318853640) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 112155286634503) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 981896874993221684) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 1103469879031496716) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7674611227969055965204) (lf 1859763) (lf 1859763))) (node (node (lf 14698143899) (lf 17046757502) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 9371900852629469298742) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 891813892027105312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7969930285327948841008) (lf 4630683653)) (node (lf 1026915284114751620) (lf 963882476215304232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 8412679180088710447180) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 9150503889449974857772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 9372063002007264231514) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090799) (lf 6493920523659648335884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 918828887084204043) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 1026938369496236084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270019068054) (lf 1103473178103300116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 828747003898052630) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9371999931821271629878) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364418591) (lf 1103496269055787046) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3391821) (lf 108863999950918) (lf 581639)) (node (lf 819750800901554310) (lf 1026938369496236072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920104460) (lf 8634040113371674230868) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136355549855972) (lf 828752500516749320) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9371981942711529554020) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 7305604284502109274124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416376981) (lf 13691314252) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 1117015860944044084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 1103478675795738646) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130745) (lf 972878684648833046) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095703) (lf 1144034161180262490) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709622460577) (lf 1103500667773452336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 8781541981979301953572) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 1071957877524906022) (lf 286739)) (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 1712327) (lf 136354072559706) (lf 1712327) (lf 1712327)) (node (lf 15504007331) (lf 1103496271203270726) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 3277145) (lf 1071965570348073030) (lf 1400971)) (node (lf 129204227498147) (lf 11543150636) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8412697199984778100822) (lf 5436465223) (lf 5436465223)) (node (lf 15906726093) (lf 792708307516522504) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 13690830900) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522515988) (lf 1103478674856214536) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811091) (lf 7969903243938975268876) (lf 811091) (lf 811091))) (node (node (lf 972878685320429716) (lf 15436144742) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732696719070564040734) (lf 123157516910646) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558295504352788506) (lf 1103478676466827296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 882806692369694746) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3473717) (lf 101166479032362) (lf 1335443)) (node (lf 55528894308389) (lf 13690830888) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 139653412798566) (lf 1663051) (lf 1663051)) (node (lf 61029808365639) (lf 7231754255613330292744) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 117659287601196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 9371999949413457674326) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 7969930263337716285448) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801122309) (lf 126453166161960) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466531) (lf 1117004865827602484) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 1103478675124649996) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 7674701299961603538964) (lf 2007269) (lf 2007269))) (node (node (lf 14832378011) (lf 1053954470104891403) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 9371909859828724056118) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 1103492970386636836) (lf 1810637) (lf 1810637)) (node (lf 3227913) (lf 6494001601647080685604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 891817192172601406) (lf 11074084997)) (node (lf 56628003282983) (lf 1053954470104891432) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 8412724216084984234060) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143297191) (lf 6272568599774962565128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 3457387) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 9150612004428334268512) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485287) (lf 7305577262904345001996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10256777044239291965446) (lf 425991) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 1117010363385823284) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1103486372243030036) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 6493992586751244533782) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612447) (lf 1008923973335646294) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 116561923440716) (lf 13758931139) (lf 13758931139)) (node (lf 105785658228184424395685918) (lf 1103478677137915946) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 792723700679311396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3178833) (lf 111063023206474) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1008926169741606952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 9150566961834990714964) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630363545429098538) (lf 6494001586253917896712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957257) (lf 3506547) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 8855464070661142249516) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 9150666049822886068324) (lf 5839151123) (lf 5839151123)) (node (lf 202317723713584) (lf 8781343810401557757964) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14563942551) (lf 14227767307) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 1080989262411497524) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1103490770423824406) (lf 16711885015) (lf 16711885015)) (node (lf 2007261) (lf 7969849206241004863510) (lf 2007261) (lf 2007261))) (node (node (lf 1297089471455674384) (lf 1117015861950873696) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736546106338197510) (lf 131955623329876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709555343520) (lf 134703463465030) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211553) (lf 972867685774458916) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 7674737338654227218470) (lf 1106053)) (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 1630345) (lf 128657893703776) (lf 1630345) (lf 1630345)) (node (lf 1876069) (lf 1103496271471706186) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15771984035) (lf 1008900880973856812) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 972878683709308936) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 136348502523915) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 15033172020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530389) (lf 1103490769484300296) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023669) (lf 7674521155976508391444) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 15704580202) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 136351656640566) (lf 17114325175) (lf 17114325175)) (node (lf 120960977551514) (lf 1103490771094913056) (lf 120960977551514) (lf 120960977551514)) (node (lf 3260675) (lf 7674701303260138422298) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3408183) (lf 891813893100847152) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 15033172008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607107) (lf 136355548954736) (lf 58829979607107) (lf 58829979607107)) (node (lf 65427854647335) (lf 7969624018563054534664) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647179) (lf 3424613) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 8412724223781565628506) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 8781623031379431981064) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1243039680132456452) (lf 139646432772103) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 3557072917) (lf 1008922871206674484) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 1103492968776024076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 891794096388620308) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 963886874261880839) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 1103512761596231716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 7969741127546529169444) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 891820490707484740) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 981901273039798312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 8634112166567665778764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1892581) (lf 7674521149379438624776) (lf 1892581) (lf 1892581))) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8634040091381441675308) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 9371981940512506298464) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 666609716973174796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282224791) (lf 131950724382772) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 1035947767908483124) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1103496267847827476) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 828753600967917590) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 1117010364392734806) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 125358016593996) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 134701583679530) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 972878685588357156) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740061023700435124228) (lf 3293521) (lf 1071975470918910040) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 1035951066443415592) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 8634103163766457532500) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407546245347) (lf 7969741112153366380552) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9731940489) (lf 3408249) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9371999926323713490988) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9372063008604333998182) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 7674593209172499939340) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805747849) (lf 14362001419) (lf 10805747849) (lf 10805747849)) (node (lf 12819194011) (lf 1117019159478976564) (lf 12819194011) (lf 12819194011)) (node (lf 16711885013) (lf 134700241502230) (lf 16711885013) (lf 16711885013)) (node (lf 69826438225983) (lf 972859989193064470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100813471) (lf 1080989262411497483) (lf 15100813471) (lf 15100813471)) (node (lf 13893165251) (lf 123159664394326) (lf 13893165251) (lf 13893165251)) (node (lf 7181475939) (lf 16443179102) (lf 7181475939) (lf 7181475939)) (node (lf 3359011) (lf 828759099599880230) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 855785095410728998) (lf 155653)) (node (lf 1335331) (lf 11543085096) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 136353804124246) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181459491) (lf 1103500668712976446) (lf 7181459491) (lf 7181459491))) (node (node (lf 1138699) (lf 3473749) (lf 7969930293024530235454) (lf 1138699)) (node (lf 10994466657705893576714) (lf 1053968763756265512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 9150621005030519259220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458690250) (lf 765686709752250376) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 981884780365135924) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 16175177937) (lf 7674638245168773726220) (lf 16175177937) (lf 16175177937))) (node (node (lf 14564139157) (lf 14630871130) (lf 14564139157) (lf 14564139157)) (node (lf 11946770586) (lf 1117024657037197364) (lf 11946770586) (lf 11946770586)) (node (lf 16711950553) (lf 1103475377529241626) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 7674584209669826576410) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1138823) (lf 3211569) (lf 936839988267057190) (lf 1138823)) (node (lf 8338730055520019054755) (lf 126450682724392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 128658162139236) (lf 14564237449) (lf 14564237449)) (node (lf 1603336999258325028) (lf 1103512764549021776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552868493) (lf 3244383) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 1144008871808237612) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8486529212276024311894) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1105960) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 16643981364) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1103512759717183496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 7969732111551181389844) (lf 2023635) (lf 2023635))) (node (node (lf 1269907) (lf 16644104312) (lf 1269907) (lf 1269907)) (node (lf 1144019320927797406) (lf 8265096208204882935862) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853197) (lf 1103473179177041956) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 828753601639006240) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 7674701315354766327856) (lf 1409392645)) (node (lf 125355869642914) (lf 16643981352) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206509478091) (lf 8412670172889455689804) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504007367) (lf 6272559592575707807752) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 3408231) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 7896125292435443646508) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 9150621008329054142554) (lf 14027448525) (lf 14027448525)) (node (lf 132507192090855) (lf 6051198665889813790732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1745045) (lf 11543830572) (lf 1745045) (lf 1745045)) (node (lf 34638307581975) (lf 1144030862041055284) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1103464382010146836) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 8781587009179482718228) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017735308) (lf 1008922871206674443) (lf 120957017735308) (lf 120957017735308)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909938719) (lf 1103489671985922086) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326221) (lf 7674611236765148987428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73735) (lf 3244363) (lf 909835988728627270) (lf 73735)) (node (lf 100617059360931) (lf 1117009263874179112) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974501) (lf 7674566185375712411656) (lf 1974501) (lf 1974501))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 9372063005305799114848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8855513644349823500462) (lf 6125012663782550487052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7896026205551422750854) (lf 12214951990) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 1026943867054456884) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384981) (lf 1103472078725873686) (lf 14564384981) (lf 14564384981)) (node (lf 25233924214) (lf 792716004097916950) (lf 25233924214) (lf 25233924214))) (node (node (lf 12819112095) (lf 1026940568519524363) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 139651667968076) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401054597152) (lf 1103490772168654896) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 936849888703545382) (lf 155659)) (node (lf 3422871587) (lf 1008900880973791272) (lf 3422871587) (lf 3422871587)) (node (lf 1630405) (lf 126458467762266) (lf 1630405) (lf 1630405)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3490135) (lf 8781560015069509140550) (lf 614411)) (node (lf 11745468587) (lf 1144046255204073512) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 9150666041026793046100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071985919098699946) (lf 7453277314084833198088) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1053942375476805684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 14564139145) (lf 15301927012) (lf 14564139145) (lf 14564139145)) (node (lf 69823216672815) (lf 116560447045686) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275530) (lf 1103472079396962336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17114710206) (lf 7674611231267590848538) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7453277332776530870314) (lf 1204363)) (node (lf 55528894275619) (lf 12214255656) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712265) (lf 128658296356966) (lf 1712265) (lf 1712265)) (node (lf 15369543845) (lf 5534653800828964536328) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758734477) (lf 3375457) (lf 13758734477) (lf 13758734477)) (node (lf 3288703013) (lf 9150404810258172526636) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 9371981935014948159574) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 8781541966586139164680) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 112155286634507) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 1008918473160097844) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 1103472078054785036) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 7674638249566820237332) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 17046683659) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 1843421) (lf 1103486373316771876) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 101165807943712) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 936845485825196080) (lf 4630814725)) (node (lf 125355869642884) (lf 981896874993221672) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416439491) (lf 9150548943038434689100) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911015) (lf 666607517949919240) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 7896161321232462676012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948559) (lf 8486529217773582450784) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735783) (lf 828743704692031500) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256632915856606773254) (lf 1026915279751708683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 1035945568885194804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 1103475377126588436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 720658410059857942) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846491) (lf 1144030862645379156) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 9150666024534118629430) (lf 55531042021381) (lf 55531042021381)) (node (lf 105785658228184424664186958) (lf 1103500667102363686) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260687) (lf 7305703376888051138596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122439) (lf 3440973) (lf 1071965575314260038) (lf 1122439)) (node (lf 1035923583015338118) (lf 1053959967663112232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 8855401042256591503444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8634085127377715462188) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 8855491123045232099428) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 13690830859) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1144037459110920244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 134702523662358) (lf 15101272279) (lf 15101272279)) (node (lf 16711884985) (lf 101165136855062) (lf 16711884985) (lf 16711884985))) (node (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 125358553464916) (lf 1630279) (lf 1630279)) (node (lf 123709823844560) (lf 134701986332720) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277083) (lf 7969930278730879074340) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 7674701309857208188966) (lf 548883)) (node (lf 11476967587) (lf 1144008871808172072) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 139652607492186) (lf 14027382921) (lf 14027382921)) (node (lf 15772442819) (lf 1103500669249847366) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 3342681) (lf 936859779476357194) (lf 1663115)) (node (lf 15772000427) (lf 954857684640104492) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 8486484176279750525014) (lf 6376005711) (lf 6376005711)) (node (lf 15906726061) (lf 8781442887394336833544) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 14227767348) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544182333624451366932) (lf 134702523547656) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811059) (lf 909804096851623948) (lf 811059) (lf 811059))) (node (node (lf 972878684649324680) (lf 15435874315) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732696719070564040734) (lf 125356540198966) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410684874907) (lf 134702523744288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3506485) (lf 7969903260431649685546) (lf 1597587)) (node (lf 55528894341157) (lf 14227767336) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 131957099724906) (lf 50032947060803) (lf 50032947060803)) (node (lf 56631493189671) (lf 7305541231908302716936) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574767) (lf 936823495592640520) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243022085866012676) (lf 128649974317063) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1466515) (lf 1144026463994478644) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 134702523580428) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 7453367392674450538516) (lf 2007253) (lf 2007253))) (node (node (lf 10403094669) (lf 1080976068271767563) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 8486484158687564480566) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 1103496268921569316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 972881985465417790) (lf 10000375941)) (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 9150593979034708475980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 6493929528659879837704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 3506539) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8043744281021662281772) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 9371972933313251541088) (lf 14027432081) (lf 14027432081)) (node (lf 131407411994831) (lf 7453151215494289850380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279781031942) (lf 1105972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 1144031961552699444) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1103489670777962516) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7674584207470803320854) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595991) (lf 1008923973604081750) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 117661435084876) (lf 14295802051) (lf 14295802051)) (node (lf 1843297) (lf 134702523826218) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 855785095276511268) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3211601) (lf 972891881070067792) (lf 1122313)) (node (lf 26940786663461) (lf 1080983764853276712) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 8412724220483030745172) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545428901930) (lf 828753600028393480) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 9372026978707803340900) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792661942320) (lf 6272631652368769122316) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416376969) (lf 14228217940) (lf 12416376969) (lf 12416376969)) (node (lf 16644513974) (lf 1117018059967332404) (lf 16644513974) (lf 16644513974)) (node (lf 15101272277) (lf 1103492969447112726) (lf 15101272277) (lf 15101272277)) (node (lf 1941725) (lf 7969930271034297679894) (lf 1941725) (lf 1941725))) (node (node (lf 1297089471455674384) (lf 1117015862219309152) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736550504384708614) (lf 136353669906516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013430876934635680) (lf 134703731900490) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 8781623046772594769956) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 8781541983078813581350) (lf 1138821)) (node (lf 12013854883) (lf 117653515960360) (lf 12013854883) (lf 12013854883)) (node (lf 14564335813) (lf 131956428636256) (lf 14564335813) (lf 14564335813)) (node (lf 55531981545509) (lf 1103500669518282826) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 1035922479140732972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 101164197330952) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 94560953106443) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 15301640244) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 1103492968507588616) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 675621314274443284) (lf 2007267) (lf 2007267))) (node (node (lf 1270031589404983306) (lf 15704342539) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 990912328639266970) (lf 1103496268653133856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3285391) (lf 936833391197290522) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3424567) (lf 936849889374634032) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 15301640232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99739700883462732043010058) (lf 139654083887216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012121219142) (lf 630578720930889736) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385031) (lf 3457381) (lf 385031) (lf 385031)) (node (lf 130303739125925) (lf 128654404042796) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 8486511200076538052698) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110620845065368920025317422) (lf 1071931485487611912) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220755) (lf 94561490010119) (lf 1220755) (lf 1220755)) (node (lf 1387137825643986964) (lf 1026937269984591924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 1103496267310956556) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832377997) (lf 963886877550231636) (lf 14832377997) (lf 14832377997)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 1103475378334548006) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 747687704405524516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 909834889216999492) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 9150621000632472748108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081639) (lf 7969669054559328321544) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 9371909854331165917228) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 9150639026026098540640) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452495) (lf 8781316788803793485836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429708439) (lf 136348502523956) (lf 14429708439) (lf 14429708439)) (node (lf 135802102669463) (lf 1053962166686400564) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977364) (lf 1103500665894404116) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 7674593214670058078230) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 1117010364661170262) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 126457528238156) (lf 15369609413) (lf 15369609413)) (node (lf 53332287299617) (lf 1103512761998884906) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 101166076379172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972292462395396) (lf 3342673) (lf 130854232637534) (lf 1188972292462395396)) (node (lf 1333091880732508196) (lf 1053965465221333032) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245323) (lf 747672311242735624) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715085) (lf 3424633) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 9150666019036560490540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 9150666053121420951658) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 828755799320117260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416458901) (lf 14362435670) (lf 12416458901) (lf 12416458901)) (node (lf 12013887643) (lf 1144040757645852724) (lf 12013887643) (lf 12013887643)) (node (lf 1777877) (lf 1103512760656707606) (lf 1777877) (lf 1777877)) (node (lf 1720444884563640414) (lf 8781623039076013375510) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1319057) (lf 1117018060974129252) (lf 1319057) (lf 1319057)) (node (lf 14430036163) (lf 125358687682646) (lf 14430036163) (lf 14430036163)) (node (lf 6778806307) (lf 134706147819630) (lf 6778806307) (lf 6778806307)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 882806693175001126) (lf 286725)) (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 139652339056726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3490133) (lf 972881979425620030) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1080990361923141672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 9371981933915436531796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458690218) (lf 8781415865796572561416) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 1008906378532012084) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 1103464381204840456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057660081) (lf 882806691430170636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458889) (lf 15033491552) (lf 12416458889) (lf 12416458889)) (node (lf 104465551409306) (lf 1144046255204073524) (lf 104465551409306) (lf 104465551409306)) (node (lf 2040025) (lf 134702523695130) (lf 2040025) (lf 2040025)) (node (lf 17114775790) (lf 828753601236353050) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1204359) (lf 3244337) (lf 8781587019075087368230) (lf 1204359)) (node (lf 1351717) (lf 131948911951912) (lf 1351717) (lf 1351717)) (node (lf 1613961) (lf 131956697071716) (lf 1613961) (lf 1613961)) (node (lf 195719848296484) (lf 134704670687320) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11610988677) (lf 3277151) (lf 11610988677) (lf 11610988677)) (node (lf 3020251173) (lf 100067101294636) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 8634103164865969160278) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 7674737322161552801800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 327691) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 17046683700) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 16643981323) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 1810651) (lf 1103475378200330276) (lf 1810651) (lf 1810651)) (node (lf 3482023) (lf 7674593220167616217120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 891809489551409200) (lf 2483134469)) (node (lf 1026915284114751620) (lf 17046683688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007335) (lf 6493920521460625080328) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187979) (lf 3424615) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 8043699245025388494892) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 9371981937213971415130) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 6124985642184786214924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408773) (lf 11543085067) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 981902372551442484) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068102) (lf 1103469879568367636) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 972858889681436692) (lf 7986798679) (lf 7986798679))) (node (node (lf 120956615032972) (lf 1008922874092453972) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 8855491097756464660534) (lf 1613893) (lf 1613893)) (node (lf 69825364451359) (lf 1103490771497566246) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 828759099465662500) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3342667) (lf 936857586492899398) (lf 188423)) (node (lf 127005875298467) (lf 1144030862041055272) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 8412679184486756958292) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040037) (lf 6125057697579801018376) (lf 2040037) (lf 2040037))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9371927868729675431980) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8634112179761805312100) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 6272586616372495335436) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805764245) (lf 981884783385329718) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 1035951066443415604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 1103473178237517846) (lf 14564384981) (lf 14564384981)) (node (lf 206716307161176) (lf 855785094336987158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671579287) (lf 1053962166686400523) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 117661971955796) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 1103492971191943216) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3408169) (lf 972878685722574886) (lf 286731)) (node (lf 6644097059) (lf 1035922479140667432) (lf 6644097059) (lf 6644097059)) (node (lf 13356277897) (lf 128657491050586) (lf 13356277897) (lf 13356277897)) (node (lf 15772475619) (lf 134703328510020) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 3178841) (lf 972886377472131142) (lf 1155211)) (node (lf 129204361732267) (lf 1144050653250650152) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 7674638242969750470664) (lf 16175177963) (lf 16175177963))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 1080963973643681844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1103473177297993736) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 972878683977744396) (lf 974931) (lf 974931))) (node (node (lf 828750302433935496) (lf 15301640203) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1432179319744348190) (lf 117659958689846) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558297154224275482) (lf 1103473178908606496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243271870) (lf 765696605356900378) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335435) (lf 3391797) (lf 891813892698193962) (lf 1335435)) (node (lf 29140078370853) (lf 963870381587218472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777801) (lf 131956831289446) (lf 1777801) (lf 1777801)) (node (lf 9003074083391570215076) (lf 6124949611188743929864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8855491115348650704982) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897103) (lf 7674755336560062316552) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1220629) (lf 116553870016519) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1035940071326974004) (lf 12282388643) (lf 12282388643)) (node (lf 65426915254343) (lf 1103473177566429196) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805797013) (lf 981896874993221643) (lf 10805797013) (lf 10805797013)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 14832804045) (lf 1103489671851704356) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 7674701306558673305632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8781587024572645507120) (lf 9463472261)) (node (lf 56627600613411) (lf 1008918473160097832) (lf 56627600613411) (lf 56627600613411)) (node (lf 129206509461699) (lf 9371909871923351961676) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577781927) (lf 8781316786604770230280) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 8043735273822407524396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 8634103170363527299168) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 7010429357724455305228) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777031044682629126) (lf 1053936877918584843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 1053959967663112244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270018969750) (lf 1103478675661520916) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 8781370837496880168982) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 1144030862041055243) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 9372026953419035902006) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 105784551419033653416149022) (lf 134701315244070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3457357) (lf 936859785516154954) (lf 1237127)) (node (lf 1035927981061849222) (lf 1117010363385823272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920055308) (lf 9150548947436481200212) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 9150639028225121796196) (lf 5704933395) (lf 5704933395)) (node (lf 62129856716849) (lf 7674539165976971395084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805764233) (lf 14227767303) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 1035953265466703924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1103486372377247766) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 1071957876451164182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 158331889238032) (lf 1026943867054456839) (lf 158331889238032) (lf 158331889238032)) (node (lf 56630687948871) (lf 126458065109076) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709823844512) (lf 1103512762401538096) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326235) (lf 936838888755429412) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 7674728331454972461094) (lf 548899)) (node (lf 12013838499) (lf 100059182432296) (lf 12013838499) (lf 12013838499)) (node (lf 1777863) (lf 125359358771296) (lf 1777863) (lf 1777863)) (node (lf 15772442787) (lf 134703462727750) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3359067) (lf 1071971067906211920) (lf 1155085)) (node (lf 11745452195) (lf 963864884029063212) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 9150566962934502342742) (lf 7449747535) (lf 7449747535)) (node (lf 16175177957) (lf 891813890416492552) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 9060024331) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 14362001460) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531270608053633044) (lf 1103486371437723656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 679987) (lf 936825694615896076) (lf 679987) (lf 679987))) (node (node (lf 972878685320429704) (lf 15436177510) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819292335) (lf 128655075131446) (lf 12819292335) (lf 12819292335)) (node (lf 120960977617098) (lf 1103486373048336416) (lf 120960977617098) (lf 120960977617098)) (node (lf 3227907) (lf 936849887898239002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3522869) (lf 909820589526040618) (lf 1597603)) (node (lf 55528357404677) (lf 14362001448) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979623499) (lf 136355146301546) (lf 58829979623499) (lf 58829979623499)) (node (lf 65428391780423) (lf 7453115184498247565320) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647185) (lf 3375461) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 9372026971011221946454) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324327) (lf 8781587002582412951560) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1243039678052057092) (lf 128652189450280) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3557187621) (lf 963886874261880884) (lf 3557187621) (lf 3557187621)) (node (lf 65426780905495) (lf 1103489670241091596) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 1117004866834595916) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 8855419040162426601526) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 1103500666968145956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 104465953439806) (lf 11074117765)) (node (lf 56628540137507) (lf 1144026463994478632) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634004080183119200394) (lf 9371954907919625748556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175128805) (lf 828744803935240200) (lf 16175128805) (lf 16175128805))) (node (node (lf 1302663) (lf 3162479) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 8265105209906579554348) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 8855473106447699329120) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 7674512144379207122956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12282159251) (lf 425995) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 1008926169741606964) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 1103490770289606676) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 738672808569372694) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112411) (lf 1026938371845161046) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 119860458373196) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018385) (lf 1103496269324222506) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 891813892295540772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 1071971072872398928) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1117012562409111592) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 8855446078252865290324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 7305658325498614562824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 9371972904725949218860) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9150639029324633423974) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792661942320) (lf 7453223273088327909388) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14563860617) (lf 14362001415) (lf 14563860617) (lf 14563860617)) (node (lf 12819259563) (lf 1144039658134208564) (lf 12819259563) (lf 12819259563)) (node (lf 136904298930389) (lf 1103496267982045206) (lf 136904298930389) (lf 136904298930389)) (node (lf 16376496348) (lf 936831192174034966) (lf 16376496348) (lf 16376496348))) (node (node (lf 1319071) (lf 1144037459715145824) (lf 1319071) (lf 1319071)) (node (lf 12027736550504854511622) (lf 139652204838996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 134704134553680) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 7674755353052736733222) (lf 1204357)) (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 1712325) (lf 136354475212896) (lf 1712325) (lf 1712325)) (node (lf 195719848542276) (lf 1103512764146368586) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9887797121270329483274) (lf 3490139) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1417261) (lf 1053936877918650412) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 1071957875511640072) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 9328558120) (lf 12013707411) (lf 12013707411)) (node (lf 131953275027600) (lf 15435874356) (lf 131953275027600) (lf 131953275027600)) (node (lf 9003002018649834406084) (lf 1103496267042521096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007251) (lf 6125039689778361270292) (lf 2007251) (lf 2007251))) (node (node (lf 10404368998033136959498) (lf 15704612970) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325151) (lf 8265060179407863906358) (lf 17114325151) (lf 17114325151)) (node (lf 120410617757850) (lf 1103500666699710496) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 7674584212968361459744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 972878686393663536) (lf 1409359877)) (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 139654620758136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400242012121219110) (lf 8781280757807751200776) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540220432) (lf 9150593986731289870426) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361578709332567638062) (lf 5534689831825006821388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295408787) (lf 94567060111404) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 1053958868151468084) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1103500665357533196) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 909808494898135060) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832279693) (lf 963886874261880843) (lf 14832279693) (lf 14832279693)) (node (lf 15235342531) (lf 9371954895824997842998) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701903) (lf 1103478676869480486) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 6494019616045590200356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 936856486981271620) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1035944469373550632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 1974503) (lf 675614717204676616) (lf 1974503) (lf 1974503))) (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8265123224305089069100) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 9371999954911015813216) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 5682272791614206427148) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 12214255623) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 1080983764853276724) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248486510676) (lf 134700107284500) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577650871) (lf 828759098526138390) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858207) (lf 1144031962157006934) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 128656551526476) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457315920) (lf 134702523875376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 1071957877390688292) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188972292932182022) (lf 3375445) (lf 7674728344649111994430) (lf 1188972292932182022)) (node (lf 1333088032240467976) (lf 1117015860944044072) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871693) (lf 9371972926716181774420) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962059) (lf 6494019600652427411464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 3449251) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 12214255668) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 9372063010803357253738) (lf 14430134467) (lf 14430134467)) (node (lf 16175194321) (lf 7453250294686092181516) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942549) (lf 14630469639) (lf 14563942549) (lf 14563942549)) (node (lf 12752142506) (lf 1080992560946430004) (lf 12752142506) (lf 12752142506)) (node (lf 16711885013) (lf 1103469879971020826) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563640382) (lf 6272613645666841002010) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1843361) (lf 1080992560946429963) (lf 1843361) (lf 1843361)) (node (lf 15503777987) (lf 126458199326806) (lf 15503777987) (lf 15503777987)) (node (lf 7181492323) (lf 1103489673596534846) (lf 7181492323) (lf 7181492323)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d28d7c10d094e038a401c80301391f7e17791ae8fb3236c3ec47cb80ca031403287cb11ee1f7c8e5814ca3eb1bbc25f51f38c9a09b28f8c8550f5d47be032808d0f4647528f6c7e910ad47ae2c185eca3d323b44625161a2c20312897c2dd225d479e08687c690c7241c43147c781260ba40714459812a116203dc065018a1f1c48287af00f6001c8e251e5862a038a860c0652181458e0629163029d216606287c70f96241447b87af10b2430603c800907e12a3607f91e288bb025422e4a89a182130a543ca8715121adc54651e380e20bac07151e183ae02248f051cf80ca473a405c3451015478608b83452301477e067831ea3bb1bb425f51db807a02728ecc37102e20da28ebc7b3103147562488065075a0fca8e9c06507e5474643984bea39f002403c47d18fa203128e6c065029d472e19f826aa17f176c85f51c98f6621da3ccc0650f31471e3e380c4a38b093412e48ed921223b438c51c38e120c7a8e0c06504ee010403b51bfa2b201fa8dec0ef04f20b5c40551bb8bb6130a8b6c0cb01ba1dec360913f8dda0c7a405c06522da22a4405825b0026001c89f516d80ca1edc3f1916ca2c34584130484591b621128dcc70906354516062914503e946de14f8316a36b45943f5514d803203148a68794903b22a440e485191ee21428d9c215059946c638090c490bf212442f51af8e020c7a401c803018946b602b82bb2357085412147c98f92031285fc0c5098642fc3e351a981fe0c5a8d3d18303dd46961099156a3470194073809900f246863d987bea33f045c0a6519d89e216d42c7519b8b6a3352893c071224d46662758510850b022c1425197a2ca1fd240dc8db1035465643e88490f891f0e40e88a90f85464e07f82c1062d1e7e3cf887c902323a4408512b818a44ac03c47a98f52221a893c2eb224d438687085e0a323243c44cc9091131463e2f090e10ecd23f647f88fc8f9f1f3c062488d911a22d448a4881921222028c6c7430b761e02485c90d1216444a3eac7d5120e1ec28c5c4a901c546261439187818a453440b4815920a20528c2c20b0c72098a403c8f7100d460e3fa87b391ee1eca8c0c067018a458c0aa47bd920e1ef2411c823061945ce31091358e3244d445b4805811601a41059173050e20148bfc907102d45868b08806a2bf01a48b948038f8e24143dd4051809e01440e347a390be1e7e06287a30fa11e4e401880b0f261e7c3d7885d22bd45f63e580c48f3303143e387cb0f261e643d7885922bf457c03d517b875245e606283f30f9645de47b8858a2eb202c454885ca2e7082c12e5171875a14d41fc516f822e1e728b6c077000a0532412c907104945ae04a9169894a038a8b3d16301891e763ce80c4a2cb23dc3ef51638fbe458647b87ca8f3b1e743e648298f3e20a28afc00907e51f6e48287daa2bb019c02080ef22b701dc8acc0c5225744ac3d7515785ee01c41a9826aa2ab236c3f650d78466326a3f0d0d706151e763ce87e1029944ee89d8802a2a707540a651518cb609228a7c90510051fa648387e890ab241442a514d920e1f228a5c7f103e1452607a914783de03148a2d12b0fe1450e0658316a2831f8446d8808a27f053403b913d8fb644ee48287aea2731fcc89bc9070fa944d648688eaa2671e7c4055131921e233e48488ce849b202c062879f0f9d09161228021049944be105825aa25b0c2c411c0c5104644ae48287c6a25301c417b9127842609aa473c07105ee084c13647a78f4e239a892c7390f5a1dfa891c023006e090a890c4b30909428e39c90a2a23f1ce43b2483f8e6a0f6c2d7851e8f571eac41f511d843a087c397511b8a26446644387670f531ea448147ad8f5a242a88bc0a30919445639d8762a2271ce43c0511191f620be484882e8f5b1eb447c8766a21f1ce43b3510da19e00e2885c8830a2544263a287809073243441c51078bbe220448488aea20b07f4880510383da44060a281c2a1ff13c42c745678e6a13d42b385b1028a148287ec4eb0a2543ee1928255069123be4778718910723fc44150f98e9a1e2243fc87f112f243444b50f7912e243447c50f582120c5a3d2c7a5107a0d2a879c719113623fc4774889921a2222878c38107060ccc14e483191fe20c237dc6fb0eed43be2d980a304020712876c22305ea0a72875c2f1053943a634985a508961212873c77d0de24396485890d11c1438e3b185df21c323f447f88b0a1bf13a428850dd842e08541c250db87020e14049821505e60a722a7c3bb0a9d436604a84ab0776117286bc803120a208a420c9051081000600480050002124c29883f1029e435642d90d391b61f82868c0d501b600e2867c21704321cba7a3c1210a0d3cee2d584889e3b3d1c78e85311e7543362db85e29143241445050cb8b561232864c6a10eed431e398874d0edd4316084831ea18712f4860c855217f241443950bd85de1ba22a7c095095611522a4c54f0e4a152285dc5e90eed42e604a83b508e2129422a50b78d421c7c85ac5b30eed42ce3b28621216323ec45cc909117142be38f90ad8d4242ae2d58776a15310dc2c950a7824204ac0e150a58996137c07150a38eca1dfc47c8ca1921a242a63bd0a318ee155c65050a38ab2156c63650a18e7e1d9a84fc4f909f600e284ec21b05e209ca84dc5b509e2163284cc25504f9) (ReplayFast.packedGroup 6 0x1482981c6e50cfa1dda980c2950d0d4bfe14a837ea5fb21bc44e52fb842a0a7297cc08d010e4bc297bc08d01164ba297ac6770ec64bce47e88d0a5e312dc23552efa33a4bb644d92eb91fa1d9a974c5fb0ced4b9e2758592a5cb01a442e9177226645f4007825ca5c7023c07e80e2a5c3007c12152df8b4a16728f4d1e90c7d495e0f792570131432e22c845d076a432a96ec05b04914b6e07980e701e23c1296cc3f325af47c403b52d580ce14d447a90d502a94b4e022806701d2026447887db0f754b4616c838ea59f1ccc12452cd8c1e1a12965c2d925931f3c963c847071d4b162d681c8a587010c1f992c1a3e201e295fc2ef0e0612a437252bd89fa165a95dc6a109154ae62c185f2a56f026492b81f0a43b074490e52b583b60d140a652b38c5a0fac21185a30a414ac6076804908ce027292ac69124a94abe3d78076a433010403b50958c2e4862844d095092a127c8445095a12a124c84552ad8b5e1cd43bb52ab811e071a1dfc5b10eed0ef61df83bd0e5d461e04582df230d4aa689d825ca54f0bb48e152a5808201f2951c27700f9488e1629222a543235c44d858ca53f1b3c3c3529d85da43d294dc4eb0b194a6686e8248a52f434c94ac7b500f14a4e10391c12276096a8e1c10d23854a4692687f4a51f125445a528d80de07ac071522785ba489a945c7570f154a2601e8467250f01e4942d1a101354a0e3dc887d09854a0624b912aa4ff00f403c527d800a01e293dc6930d1549e623384bea2971f6c8a5520785de481a93bc42f032547fe03791fe8e0f1c1c3bb527585c245f2939c285249a2062938c04100f149be34c8776a4db0e94935c32d070949a63f487f303dd499e34d82cea4cb1a6485a52638c1e1a2a930c56509ea20fa92fc5dd097949761d483f0a4b71b2407152598d2a0b3a08dc11b02c9495e3de87f2a4ab182434552538fae1efa928c68f0d15493e8e484bca49b1ecc03c524b88ce026a924c5dd03e1491e3258406a48b053c921d14104c54906869879a8e0b1c143bb523f8fee07c291ec7310eed465e2ec852d03e2465c0a7523b8a6a05528e8c8b523a148e617d86e8a46f143c09b5235a1ba090a919c14f236a067a918c8a90d7d1f663ec879aa45f0ecc20352278416489a916c5290c62101a3f6c19d0fda0a22915c2c70eed48a689987b700fd489e40a8288a44b0ea41f95223890602ba905c695059547d60228098a3df21cc25e51e18f5e01e28edc09923461efa8e9c7b300fd47363d7807ea38f040424080ae91e700f447951c5837a1dda1dcc3b9076e1cba8dec1d9116946ee03b913d22a546be3ab8786a3471ecc03b436f9166177a1b3c3670e4e0dba8c2d17507e51f2e03887caa2db128c8b64803810e200a8b8c069238945860349160a2bb03e48fa490d893247ba3c9c06b0f2524260e7915c920f03cc25e4905892a46ea47fc2e323c123de035918491eb126c8b848f3810e468a478c1cf241523be03991ae91d3073c8e648df839e46f246ec49323a5236e04391da900b0b74402407780ca01da03ec06500f901e6032807880ff019403f419d8112067212dc06904b50276043809c850f022c143419f8112067a1fac06b07e90fce03583f28133021c04c443f811a10fa1f8c06b07e10fe603583f887ef01ac1fb425f80d2097a131c06904c50976034825c84c301a4130415580ce05520a7c067029d0546033815082a7019c0a9414d80ce053221ec08d0879026e043809a813f021c04f4469896e11a2144c08b05111106046844091af23fc47748c791fe231a445c8ff111520f647f883c917723fc45d486b921221aa3cbc8f70f2d224647b88908fff23dc3ff47d791ee1f5a45ac905238d1e46482879090c3241446b484b920a218241bc84b106d208642588209027212c40948b3916a22ca44fc8b5113d221e45a888690e322d443848d391d2234a464c8e9119121be474886e917b23a445e47a1921a1e82108c90d0421233648688cc9187243446148499092237a455c84911552256424889490fb212443e48539092214a454c8a911b920064548800914f236c453489391b6224a3fbc8db0fed1e564838794909f241c42747fd920e1ff238cc8f50e3123ae47987188ff723c438c47a191d61c62108c7fb042100663d080188f371e6c00c47978f2e00623cac79500311e463c88018a43b03bc032921ca25f01a48975153822e019c8a951058b624412910c1cd243543b604990eca1d7024c8754455812a1152057c08f015d09ae038826a88af025422b445b812a116a139c07104e509be038826e84db01c4136427180e209c214ec0930539148639a852082cb01bc0b2462f8e6618ba293c7350a4d148e39a85228a3f1cd428f45258e6a14923b7c7310edd4276038909ca43f1fd40f7521da34e01da90dc089022a067290cc6150071209616c80f50615205e4128816a42f1a84242519f83ae01a41a2919e880f01cc203521589fa1672909c6950599206e363878c8fdb206c3f648479152211a908c5bb15a9219e4248866a41f134c24247e7920a1f9a906c08701d60abc0238098a417044c0a65209806a0faa903c7010635481611990b2a407084c900c2f923e701c48f951ff83c6038a8fec03707d547ee1098248a3f3055c09651f7880615328c3d18705111f3617a86ea818b1f3406251cb8b06)) (q (ReplayFast.packedGroup 6 0x32400d80290cce19a4124831f1ced275e06c80c9003600a433386690cc2092418f94ab0ed6255400d8029049201cc03789d70a9a139c4b0898d13263edc7a8c325296d275e06480d9063e01c40378f511eb23ecc29889d69ea301c4037827b12f214c47a84ffd87524b0a733c66700da01c400d80290492399c7dbc9550466263273bc07300e201b473b8fb704f63ff2a5ec669063d275e11989d6a97719844c9825512c152e613a82771d2152de2fc936d0e9244d2427c84f079d397e039806f00da3ae472f85311d5552d63c0836f86de2452a59c5a70352070aa58c2b5062d52be2d38776a95b01c4037839b065a0dc2a55c07100da39d47fd827b1f6952a613c82771f8d43063da885b21814b460e892d0a94f0b5c8b847938f260972a52c7290e5a0892a51c32d07015286103949f85ca0972a4ec3f301860972a4dc4bd2347468c43b549990a22192a4bc60f0d19525632893e6a92711f4a48c3b508a9523e3ac8788a91b4474135548ba16a02baa44c58b033d1f0e16a87c2a90f075408b8154a90b019c0ee87cea9070f0c39754818192031c1da805d007151fe16e8262a57b169422192bca8fb12b433f83c308ad51de1cd9476a8f71364a3cc201257151de39b878aa8eb234c44e547380e209b401780e2a8e323ec45c861e8d9b1b34a37c7550f0d51b63af872ea8d71c5419e54698bf6187a888d469117a188438687150eca444419e54699066240419e87110ec9519e0f2939ea8cb16dca3287130e1e19c4898877ca8cb16dc9bb9456a8c7238c37c54618eea07140e18055015d517e225848aa8bb21c445f545b8ebe151aa2cc6a9269b17ec9a68670a8af16dc2c654558bf622dc4668670a8a71a9c2ff8670a8a31a8405682cca89f0f5c1f28038a413007c904544d8af24d0a931c0950126498aa25c2ff0de551261138620a88f22ec47254458afe1dba954d2a900ed510e04a80910b4e166aa20cca10efd50fe1e5943d91d650ee4438510a87310dc84d54378b661222a1ac68b0d1a1a3c37454338d4a1dfaa18c5710a9550762d0941ca85f023c00e8093005e0924167542d811e024c16682c90d3e5032a15c73f216550a63ba82cca84f023c04885b1028a071aa12c73f0ec947de3ad91f6a8471b0445487cea84308d4859541f8bf61882a0ec0950122166aa0dc4370ce1506621b858ca82f10dc33b46438c861cbaa0ad2cf059d504e34d82cca823034c063831ea81f0b3ca06c01d005e09223d2c7a51221502e2db858ea81300f4a03c0792342236aa02c08f0122500e2d6940183fe07129ffc7a90a254ff63a8876ea7f7235c48853f98d8e1c2a9fbc7510ae61dba9fac2f1043609b29f9d13d02994fc617593e6a7df016405753ed8442088c39753eba13615642da8899115e17829f4c08b05aa1f3a9f3c21304d94f9608684e4a7c718e41fb53e1822e458a9efc45708ba16949ad53dd811a126c45a53db85c6077c8be53d984ee081c11c53d78bae174a9eac0ff056e02ba9e9c7410efd4f4608493cf83ca038a9e6c7090631242e48588f8a79717ec85953c989d6163a9e3c627278b42c43b253af80de4eba9e1c4fd262d4f062fd8624a77f4e7c071809107094ef623184611da14eee9798672a7731bcc9dbc7a712014b0696083f0a76b46442c753b38d1a1a4c22a53b1912a1ee29d7c0730a914eb608580fd1dad4eae24992d707ed4ea62c5843c8f870a943e153a79092207a3e1c0990f860a129d2c1d5022e06729c9c03d2725493692687bea74703c403c53a1841619bc1445237809648da9cfc09305e6038a8dac11723694e7686c854f27371a4c34353998fae04da9cbc50f0ab91f5628787d500f14e5608981171d811f563ea81368907120c057869b09c94a0e9418078a72701e49c8c7b10f7a02629c7c03f00f1458e0339162a36b07540ce91b5029d475e8eb8284a71b0a949c5c20b05094e2602f862d04914e1e02f80388c2318449c2c75d0e5d205e16a830b102e0a129c1c2d504120a8414353818dde0c429bfc54126fb079c0918164a2cf073c8b38152a6f719cc9bcc38b05060dfa9bbc89f122a227446986a90ce21c343be432181fe02ba18cc321019a0c629bac32d06fd4dce2d980ad03914dc62c185eea6df1ab4379536d8bf218829b5c4e90aaa144a9b4c63f26cf230c45b536189d24d828b9c5f922e54d962aa85bb231a4d8e2f088b312294d862aa918d0a26220c488535f8b0a4d762d685eea6b713f42cc53598d521dfa9abc5ad247920fe27b883ea6ab0bcc1d253538d1e1dda9a8c10109c94d3e34f8776a69b187c9a5c8bb11a14d2634a8776a68f21bc23653458b6e17829a1c5a309ee14829a0c8fb221d4cfe44088b90c3e1c4c288533d89ee149299dc7330eed4c3e056930ea67306a40e353378ebe0daa991d3230ce94cd61f08526a66713742fa533191a619da997c75f02be0daa996c29507094cae2a985ec8ceb1aa433a53298c121a12993c7210eed4c962d2844b0b2d4c8e4668868a64322bc2ef531f8b6e1642885d10b11354c761ee848ca63723ec3b353198b4e4c5e0d48598a62b0f1c30f53138c1a182c01c53118ab6144c288812f078e4c3e0e4848d261b07b425985e4a6171c942cb51e586264792984c71b0eed138e36886cf01c6080427185f0a60f1b440714201840207e40715305828a) (q (ReplayFast.packedGroup 6 0x389aa44c3751bf151c6079949aa567017c95952b781d24ada8cbc1d3232d461e0eb9186a8cb03cca92545f895a545a8a5c0ef22951e8e24f87a2a82b1dc4a0a53e38e8253a2860c0f321811f0e07587c2a70303e49c053db80d24f6a9ecc0ef03e14f5e24a93d6a75703cc9d552d583ba4b521cac2df0729457624b915c921b03cc48653d18d2a5422727c0471c9d4f0e03494f4a6bf1aa4a32532983b25222944c5a528bd120e0808482a49707fc9af522380824f628dcc4a127c546c6076924aa1db0bb49e84fc3821a46e2789c0ed25113c0e16f8284920b03dc48248f785c223da47ac06b11e93bde2d38fc29deb168ca8d4ef3843a550a772c05f2a413a06248951893f70114a7949b18b6652ea4a8c2ef2361253e2d393c29263040491148f180ce23c246dc0e711b524b63489328923b191ca3842bd8d0243b215cc69b0d1e1a6411182b9019e02bcab3802308b50ae634d868f0d32088cab38458844724c4ab480ae8177255c4d880bb0d1e1a544a840bb9362255c0468087129e3a041118f15123a2544043808b011a3bfc49680b1000602ec05c829f0d3e0af415c89fb1dee3c0c97b8233061a2354413882b10e21ecc43e846b00ee130c71b85d7085e3c4a48ece810446021c046869b0d2e255c48e82451ded247634b869b1239088e4ab89b12ac6254434b89571362558c740892d08be1dd4043808b1dea022404390eb262e038425684ab053a00dc111845b035216647728ef31dd61c94ab0531788b2115c1e093169deb091448e8ef4aad300840119037853a038422b50358eea1e1c3c6872506f616623c9c6390f253a064ab89b12ad2253c740955c93cb0224046808b112e233497b867713ca40b638985929f8706a42cd4e81925a1dd43b880b1000602ec05c808d010e022c14f869f0d3648ac16282bf13f640dc7e1902d25ee08cc46a830d10e2209c415846b0f6621f403b84c31d02175c2179034aad3255c4d8892d08be55a40678459014224c4ab35569925a117cab180af0042008c22d845701c20a74ab3c7752acb06a44a6c5990e5a0e1248ec91d046608bc4a655638d36268a4a7c389129d24c606680cf053a00dc22b491d926208d448e55618c7219544ca49ff828a14924a7c9ff0d36253aaafc4b70bbd26c64ab89b10d2a55761c48946936326c44ce49d9811a276484d89e6aab71c9c1bf49b1871226c434f8946aab32344aabc8fd0ec926c6496808d010e022c4d8867711aa21c497c846d08d612cc4c795571311546e0d4951aaaaf0f2c3ba85ed0aea25ca4d8c5fb131d252e109826a925b24b434f869d129524b649689b10d420e244a64951871225424a5c389129524b61c495570d2a1a844d992f70bf6234445d95531259555e4a58693129e4bdc2fd88d11176554c48e5555865a0da2aa9c2330c4155462bb876eaa9f22ec31052eda5da426a2b2c5650a3d55363868676aa9715c42a4554984624db2aa3c2eb04e15516019801f0491216642c800300224b02aa1c34f04dd5506109826eaa7f115492a53b3a7661a1aa9ec6f9276e1da2a9dc0f10f2554e61d483f4aa6f046c0cc55358542209296cc4ad05ea1a0c3724793a5b21e4aa3fc20b28fd54ce1e593c0aa6316a4290552f8e8e1cf43a18cfaaa5b043408485f2aa57041418f5529870a0ad486d5515807a5452a93c627288e1bcaa92c5dd0985548e10382e304b5548615a951f8c5a547610a8246aa3713dc2cc55038e72540aa8cc3ab08c210f2a8bc68327bd43ae10d90eaaa2b039c8ed514b83aa452c8a955138d2618542248684aa230c5c34d831eaa1f16b4a6a550daa1a2fac2ab8c1eaa1b15542ac8bf4aa1707ac1d246e3842609ca370c6e101c21b8aa84c295059520f6356877f122220f446383490e2a18fa9b4c5f926da1ab49b454718e461c74394911d229b0bac13649d38112045c0ea914c8f470224035852b03b21e8c92e49c38e7617e4a388764937b274c4e185591379274e2ad855713a55336a668764a93f18e4a4f55078b660722a82c69d0e6642aaa81c7ad0ef9529e10394a6aa0344cc12e54ff848618ba968c7e3108e4b42a7ec285103a4fa292bc0e924ad53ee86a83f888f311e43bb54f983ba53de29a814ea9eb022c1058794a9e703a404d54f18ebe0dc2937c5ab24dd53be0378190a9db1ca429248df868a237a727c2af0139390e48087688f3f390c31c8e4e89831e7c26054eb840e096aa74c6ad0c79539e3d48768a9cb1cb4a71c7270aa1538639e8766a9bf1ea428854dd82fa17baa6dc20b22e1457e16e915ea52709dc94954d99216447aa6bc75d06e9535634d8776a94f09d4a5354d381b2032418f4eaf9d5e119471c54d18352528aa56c7592959083e13b8fd8841b083c10687a0a99f1d8ca66c7a111f1532e42d917721a645f4006814e84ff20cc408827ea9931ca4391854ca98f0b8c40554c58c5a4b72a61c7db0299530639c877ca97f112c34254bb8d4202b424654b7a1c21da29f0c1d527c152ae2d18776a4a7494c09b52d9802e001c96c52c383da063a7acc45f07d53a462fc861e93af161c4eb892501b20324038806d003600a433382491eb239ec7378275297a3a427acc0d9019201c400d802904923d647dd827b297a40027acc0d9019209dc13c94bd1fa1275e49289d71ccf1d4c1b9876e93af52ec73389d701b2) (ReplayFast.packedGroup 6 0xa3414184332a9e55bc5b492f50cea4ba4613556f9822302c60a85fb0cea234445d95531471553e14682830866567c6098b690cee17ec6145315864a0cf2583cb0717e12c361ee89b0960f2c3414680ad0b66442c04a8433181e4c54aa78c1b03fe071458392b8aa9f57c461c5315981e13ac58680ad266257ac59e8c1aa62316cc04a81c5160e17ca885c02b2bf92dce2758b3c93e3561c14680ad0b66436414184332be6553c4f88b7322164c44ab78bed015a16cc14185fb0cee234446a88d31176227c489959117d6135c98a89b0ab2316dca2b931f21365304273819b17ce1adc0e381c517de1d6c0b38550aadf1ce4056843316d255bcaf892e92ac316cca1285532a32135c2f655198cbe3332a12c4eb2c014c465fb843316d24bd633b85fb1855442e2d9923d17ea10cc5b492e90b6648f46144c9f82be552a5b9d5f316e630545f487390b660a0c2198c9f09ae26c42f683c70aa6546264fc28308663024605855b0bf64bd25b9c5b3247a304a4f8d5870b6602b4aa78291181e2fc42d990d92b5213ac2d980ad08662c345b987392be258044f880950aa6155c2698c9f136215241da83df2bbd2dce0568cdf167b156cafb8768961b16cc91e8c36960f129426c95ee960b57cc14682830866442c5828b0726222dcc4678b6911c62cf45a08b0d16892dce33b85fb16ee19d45b9531196b22d7c5b18b7f8cea2c3446688e096d313ac05685b3012a10cc46888d51106227c973819b038e04bc28b83c71362129422e802b16fd2c3635494590de20f1c25989b0960f02b42d9843316ba2cfc5c1923d17022da439c940103365642582d10b21b20a0c219959f161a4cc4afc8b052bd62c1c59e8b432a2e2c02583c0ad2ac213ac5838b092bf62d92583c5b30bf619dc46888d511fa220c4599311284a2c1aab0c4eb015a16cc5ba85fb0cee234446a8883113e4b9c0cd81c7038a04bc0b385130a2e154c1e38549136252ec2688b6a960b2d645b08b052a2f17ec39f9560a6630a3405685b3012a12b422e802b076a26c45bf837b2a2d2dfe0e2810b169f07dc0714b0da216567c0568b5d167e2e042758b4f2bf22c3439f87652bee57b25a7cb5d09d62dfc05685b321b210cc35284ad25b211743aa83c1076a2d3c4d884b30de257fc471510b851a02b42d990d90506553c8858b150b664cc4ad4c4d72b5226c2998c5b3247a02b4219960509d62e2499887392be22d942fd867711a2235444188d7113e0c8c973858d0336170c0e381c507022d2409781e50a260e942a995e0a66316cc5bb8b6d0bf619dc46888d5110657d25c4cb7517124cc45b556058b6648f42198b5916c22d5c5b185fb0ab61ce497a55cf83ca0e02885cb5d22162cfaaa7d54f2b4656741bd95cf2c0707f40e256018ece23ecaffc8811132144c973812f0336071aafec0db08b92da65ae8b69167d57ee2ad95f7214157e61cd948eabef16cc47d8903110257d64599310abe716cc99d55f189d616ccad8889b1132220c4579310a61f227c48a877ca21716cc219923d16d2135c8f54b6997022e0c2d98b692b4e156cad8910b078e226409788af261d57be0d080e2abdb2da4af5d0ab0e361e1aaf4c5ab247953362ff873b2999579e44388beabcb1d5432a55bf967256fc59f55e3ab8255aeab58910abc3057c2a455df82b200e2ab7c7410d6e19e4ae488d3071655baae4c4eb0bfe1d0433c88d111aa235c44f83232b924b9aaeec8fd221d43ce84d83250bfe43caaedc7170a2521fe84d887f26d557662d595d789a247aa5a7c5530aae151c5a755d591f61d92885d5b109d6156c88555bfab7e2d12aacc6750e725562998d3312b61574e47d8768a5e74bcca2955d189661bc2ae7c45d00564e7aae6c3c70a2d572e1c595c983360e02ae3c19b0716235c1918380ab8b233cae1c8e30de157063a086ad0ef956fe5a0935f167556f62fd9552ab7708cc9b655b9a6da1bcc13a863e991302040304c8199023222adbc7510adf15bc2a355b5821a0c7aad9cc350d5a30b2640c6ad1901335e35486b719ad320e35486b71905567e398874d0f0e12b422e83c10786567aacdc76309d6566aad8c4eb28ad56be58c8b1516362c94593958f89d6515c39c958eab5b140439755ab8e9a4a7aad4c4230bd9546639c9518ab4b13acad292e6ab4f2d745b48b81170613ac2ad94572b4b21fc28855a3a6124a7a64ec5c31939568699f88faab3f1d3439783770f1556761cf954eab3743dca2b53eb981630a49f58bfcab3303e48e855978b6e5362acac375031d564e0118248ab234b9cac7d0f70ec9563644b92e6a66317ec998889cab1712b4385547b85e651ec9cf55898eaa19aa88cd1190a3154dea9b8196ab0f16940d490b70b31321e3538c869217242c3b346798bfe1adc33c55858d52540aac1c5bb220e4daaac0c2150c5d55fe06c8038aafb1344abdc5810bd955e62cc95778e3e1ddaabac6a9224955ce02f848c8f5b1eb48c6557191a655be489877eaadb0904317556b91fa447aab1c6ad27a55586aac8676aa9f4c243c5516780ce459a979d2f32229550eaa788d0aa431ce49e3551b85d20c7aa8cd31b1102233c28887130ced545e3c6878b0eaa4b62a74c41329d154263a6878aa9eb0f7c246549ba936175c2ee8da0a9e70bd437354e98caa19aaa5dc55b0aaa2d4aa4dcd9f0bb6)))) (q (q (ReplayFast.packedGroup 6 0x2344aab8b7e8cf34a7c3ab871b0e4e56ac06780e1062e1ddc124867910ff06e415b83848cf319e40f682cf06f607040978c1717fa21fc6054679a7d6305a2e3d3170b8e1dd434c867908b212948f546798cd24c5c2e386990d2e1a6c219867915f62d745768b712b4e0f2c5984679a62e171c34d869908b212b422d80e11712037c3b88037053a0f0c1e090d90cf255e41d2837f0e4e09ac32a45c78cd2171c98b8b2b0c092cb6306958095db2cb41c48aec96bb2b8c1c48b5c95f72e0c1c48afa965b563c1c48af88b8f4c5c2e38433181e306c61c958f186d171e3348b2d0b8e2d9e39989e58b5a1dda2e3d317165a2cac2e389e496571294b1749e593ca16ac2f849e5a1e211622f8c5f121e2442c04a845d2196008c07e948b03621c841c2838103f251ea302c1ff2571171e59693172b622cacad4843308b2116c25283a70b8e304c2758c2917c64cacab045c796ce4cac2758739221e4bac47d88f9113622044f2858d25ce144c2e3813302620ce40ce88ed22aa18142fd898b0f352d9e5b3932b8aa62d662d685ec965756c459693172b5210cc22c84a50b5a17b42a98b2b16ea2d8459984eb2ac12cae59584eb221e23ec44088990a2614442c692e7022a012c2e3819d0fd61f5c09a4b2b96b217ec2d6932b165556c659695b12b5316acad455b1987e197c5f28c2b2bbe30ca33cc4330cf2304caf78c1e8cf310ccad895f118120e2439c8aeb0cf223ec88f46798bfe13ac44c88cf11da4b9cb168678abeb0a0c1c255f1ab1e4c82ad8cb19163656c42db958f113e2dec48a95ecabdf56c42db889f122a30c4af6c6b70e821df2596c66516592b961c48ae4ab930c94a6755af87964cfaacdc4eb0bf61ce4ad885b71136227444f88d711a6245419192e926f2444aab0c3cb279758144428510965b2cb498b93caa8b70e2456053cb88662e24ad7932107122adcac78ac0a6430e2455a4b89964e2dce1c48ac293e327c4a284b2da62e2dcc59693212796307c98b843313e202b416782271852304c5c495b0a797516c39c9317086627c405682cf044e4f2c39c8cbb2ac213ac35b90a3299a0e2c191837ea8b71ce498b843313e202b416795f1044e4f2c6055321a1b210cc22c845b01c20f049908c1f1852304cad8889b11762f8cafa9532a6434c8460484eb182e2f64b1885530aae2fecaa5960b2bde542c32f82832b923062990c7390ab6566c5b3cc0b0bf657b45eb4b2d96e64c5c2198b2d13e22d9c0568b7516c22dac16795b1044e2e2644d88bb27820f1c26989b096cf1ce498b843313e202b4167822716ce57c49e58b6496cf4f2c5ac4b2da1b210cc22c845b01c20f045968b7516662d845b584eb171258c414185532bde52ea596d63316ca2cb45ab84eb2c62154c2ab8b492a96516c990950b0cbe0a0cae48b66ac671ce42ad96330bf6566c595d5ed165558ce2ad87392b362d625b9d3172c6630fc98b80ad18422dcc60a5633886630fc6108c2b0ab630545f284eb2c630f2c2888885117a21bc469953308da4ba4113809705060b3ab17c4d708b157a687895e908b158b6141962ca9ff53fc878845cac5b066cb12c3230709559e769954f8a6a3b6a98bd54f0d32589481ac7752ace4c5c2569034ac570a0c9745625aa9e1a6434d9624ac5308cc50a56278b761df2b12c7750442559a0d5c1ab073e1664392878aac47230c47c56218bf2587e39d90b2ac3b0c943a487a0ac371cec58556198b4a110c0d495650b321ca439690db070218bc179847d053a0714051802928cd585e2ca872eac2b2b04b09c3891649584657c960f87122e02b01c3891571028e0519602ac1b43acaaa560b8ebe057c2a556098eb6100c2a356078e9a1e1ab02c8bd28d1580639d8764aacb169cab254838782520aafdc5570ab6326aa7fc037004653fa878c0e1019e57ea81bc5ff0d6e19c2111c8bb0c3d088681b9569044643ac04a93170352071407080df089a43442cc81c721e20884392816702fa0db41d255ff87122ac2afec389157957ee18b958aa06f00cc01a9036a9ff0f0c1da94feabeb08cc5225115964a2c6c58e8b13163e156c1e595a1222957ce25285ecabdf516c990d3210a8e0e94aad55ddabba2442af6c3cb0c3e42c488755eb8e7a301aac5c4a52b1557864e18c2cabbf0f2c4e1559f87361d643c5559199a6155465455878796437aabcc32d0c2155be1dd84ab08ad55663968380aa9f169ca8bc1a92af1538e3938384a663556c3c55321a64207a40f594e307094c861bf83830e4e079c2a8531183c207941c152f5865a0e641bf50f78eae1cba879c5c30b19334606f83a4999b43dc2c94c938b76324a5e0c8d1117651a25bfcc131862307c6028b9b09d643ca5b4c89926412c1e2758b05815a2cf24f8d587050610cc4f88b07160a2da45bf8bf32ab22fda5bfcb69160a2c1c1418433266257e4af98bed2a2e2e325b4cb05160e0a341418bc12be602b4885843316fe2da49748ccd0cea30aa666c43325d216cc61e92f50e7250942a981ff26212dfe6088c1516fe302a5e0cb05160e0a4414680ad0b6643641418433266257e4af595f32a9e13ac5b492e91782514c33b85f70e1a50942ad8ccd04d657925e0ccd12bf62f02aa7d54f11a223f4604855b0ed1553e9748c0aa5eb3344af88cf4960b16cc582923d17e92c16af98b07160a) (q (ReplayFast.packedGroup 6 0x4482b3fc6a52c0d59f606f84e4acf70c1451a567989fe0ff41e253b7a76e1be2b3bc3050de559d627f872eace7129422c566f8d525862adfc43325cd2cfe21983c709092ce689b885696532ca459c8b3f086e56faad3c0e90f7a47d2ab4c89b110646629bdd66d26ab01640e352f386a60dfa975c38526aa0e025b9c39b21d50a5e3338296929b1a9c66d460d860a28ea28ac8e311c2233c650877d0f061c349bd4297a5d62c94b1b8b732b464bacb3795a7162a156c0d4860d0b4e16644a694430b36139c28190352ad24bcc14b812f078e1452b37d2eb16354d6e35487450ef94baea2d8b730352169cad1963726b64cecaf095ff0ab60e245578abf156612dc39e876725d623ec45888810bca577c9b555a796e606a42d395a70b354bceb3681c700ae01643174b7396e62c645b98b252b462dcc58d963716422c5458984370cca156c59192f30cb62c7aae5c19b2b951f663ec813496e72dcca2d554d82be590a5b9d3212b4659bcaf0855b16e655341c4855b09d657f455383250e7e1d9c47d88ed0cb617fc55d484d8f2221341e8554d871213acad895a903360a0cafe8aaf086e42a444d889d25d6234caa6562585065892b38c7270f1159beb1b95feacdb070c0e380fd015d53c60af94f0acd713ac8545385896e58ca303c7330c0e4e125b9cb7307125784afe8aaf156a10dcac7540b89d6502a9ddd3bb0ec959a6aff8b14accf1cfc39d8ba68caf195c5a15665860a5862a73c33306fd20f63a2883c8a2b539c28a460d8e561834a10402581220094b2b5663ac9e0dfab30c091005e5082907c2b9241d19e639c873f0e762f1214bc67901b20a5cb2951058b62051488293ef038d2da68ce85b516d1597e22c965d895a581a5b1c73f0e7a2c0a5aacb4716c616d45aa4b478b7616dc5a355ef886e57bab2dcb51231a2e1ab1cc4b72c7159660f281c2acaf0e041c180932c9d595604880930705594eb2780392ca30694a10560d87361d64b21837f02e25832b27c333066a00e2955c091255559360fe81c901f60642b25c7672c931cfc39e8b8eac8f0384067831aac8b0bd43c45643865a0e6c3ac943b06e10af61bf82bd0e5d59061da8456ac7f1aa4a60563d87122bf2b1dc43726bd56062d89580ac7316d45b4909aa2df019c8b7563787c258c2b1ac5ff0d6e4dec9e956338d521bc2b18c5b1028a15f4293562f8b762fe2b16c4e70a3d555eaab88e4ac334ee488f560b8d5a1bc2b02c5b126771a5c99d55f18b761564a8155ef89e2170c9bb858cabd3170c3be55e187122adaa7fc19b0b2543ce27890f2a1d71d4c196837f21d653faac0c57f2b01028e05180e2abbf04bcae5c1ed038556c6196839b070156ae14195a9865a0e6c1bf55a78b4e5594110869d2c31568e399869d216956761da845aab03051429355798d3248f2649c5b7192553fe1b99554a8f708d41198a0c8c271d74309872ea62f08d41198a12a55b170c2db8ca293ff4c5c956845b076a0f0415c85b113fd50ee875837ea5db1ca439292eca84b16bc05483e7091950861c2838105e60a729f5c233141d4cae1c48abaa55b0ae434c92aca5db099c32a4c9b8b86326a8f5c72b06fd28ae1188a2aa22f42c43b151158eb61cba889c22f14f1442e196839706fd2dfe2be8520965b017c02d852493e316dc44d8911263e0d2eae5911285730ae41a58bf091d71adc81b913127a50d2e334834a8e331cc419687530e5d19e6596829c8caf0e2456945f189e22b321a5c2b9262e17c432b86cd2b3e2fd45f78b8d0bfe0c9438c89f10cf20d2a38cc2b92b3e2e3419286cd17de17fc39f931717da0d2c33c942115610d2e39f8be908661164256929f0f1a1d5c1c58be709e223ac38c87a1113e1eac47c858d069614b43b1465785724c5c5bf8b2b17d22fdc5f585b70866195c2e38bee96ff0ae42f88b7f17ee2fd439c90f18bf6481451a50cb878e2e0e9e2946896ff0ae45f64b318ab24bb22f8c2b91629171e81b91312bd90ae633285c7262e0ae439895ab24ca116215cc5c70be219e415c887fabfa2c822f8c2b90b8e1b3461b8c2517be0f2caf042b98b8e0ae443f85f116571ccc34b89e490ff4c5cad584590d3219e4af445f1a62e0ae459585c710fe1a642d586790be122fea1d88be90ff4c5c15c8b2b0b8e116422d80e1019e00dc0118b31015e0a7443f4ae589d2325a43fd29f0e6e1c9c2198b8316fe1dd42f683850aa6066c572887e97074a7c393843316fe1dd42f683850aa6066c58e8b1917062c4a5bfc5ad2b452cc62e3931708b24a7c38d950f057127c634b94fe8573199415c46d1846a08cc502456f878215ba15cd3170b8e0ae433c8699221602544f8845d006e0ed459886d1053a4cc41cf80e309b62dc62d991169663171c15c86990f0e1c6c85a49f18b8e0ae433c869921e119e634c9317221602542d989f12b3a568c8f242b98b8e567c36693170866116422d80e1253e56ac01b87270e6e1d5c88a86790eea1a6c15c829d070a066c5988b7f15ca156c2ab838915ad2b961c48b7111f61d8c5658ae517070f2cad24b7191324b9c55a4b3190fe57ecac8487f87122bd4a128ae08cf34c5c2e386cd08b256ac256878d222a116c01b80230866562c43f867895db06e4167487fab3e4a7c3ab87370e361c9cad580cf01c21b3418b8777049221fc167828325d2) (ReplayFast.packedGroup 6 0x8ac14b8ab9052e08ac1c48b1c845708ac67142a7a32a12f2115c22b129e59a4b5282a70fb224f240bc0f9102d24f63ab893d0ab655341e4493d8ab62a6454f84eb127a550c548493d8bf61cfc85088fb11da0c8c1bf828316d11f662ad839b06560f2655e8ab5154e17ec27584388657156c54c8a9f128224f454884eb0bf61cfc85088fb110223b48cc851306520cac1e483cd0fb10a9eb3496a5045653f41c4855b0eae2c841539543ab520a0c5b495d2854f2c842ad875715fe1cfc3b196a311f60a9c5b454fd871259a4b52839b15fe1cfc590855b2d4608c450c542ba8b62d82890c19b2791436e4428aae9c8722f472150b1846a17eca154fe3aa86238c45c88cf283e0a9c7334fa187122c525e0cbc11ccd3c96858876896d3233c73389d38d4a1e3a21dc2d529f910e639f95c8855b0a0c35286728457338cb4b96692d4a156c05182970456567cb53855b15262c845b18b1716322cc42198437162616cc93286990e420ab40cd90db06ea28641188daa855b16d45b491212ad108ae2ad822b065a0e6c3ac96432c1a50ec0bc835902d605d41228319046e1b447dd8e6f1f423c947f18fd1007e09e490e423795262c8458b8a190e7a08c4b51422b8ab608ac1c48ab3157a1cf4b4c833b2d4508ae2ad8a9312a62c845918b63162e2c6427485b516625a8c3b1843908760a9c11b822b055a23ec48088f91132233c3d388890b1e399c37c853b0d5612ec4e95697acd25a940d495b10ab65a5cb53c38915662af4553873d09d217ecae45697835256c45908b63162e17ec27487632ac223ec58988ed06465a5ab52c0a32c295a5e0d49696ad471d8c858d0b1283d537e1e594dead33156c3b388fb11024dac28984eb17f15a16b4293c0ad13579ca99565395d20e245b25441a8822382a1dc32d28765552b28c74309e2170c9da8780abc300ccb2855078152541a671d5e11635335e3a681c7038a05f40bf876e8147028caf09652929b335c4a68ce2acb71aa4ab8565381462c6a934d221039a03dc9345629864a1d2c46b55df95ee0e245bb5363a6c61e02adbcaa5071228aa552d62915494d962aa9586968f48441c48b46a1d74d94aef93608a2b399c89887828147028cb44447f87122c8458b85fb086e1d0c278909b1136227444f88d711a62454191867726f24632051c2972b4a16ccabc84472b6e0a5c2d9957921d6028c23f85672d16145455e8a9315621aa427596530cc2091436886e11fbd594e2fd83730da22a9ca0f8745064a44d228ad6530b6e1aa41c4954311c21454650832d26b62bfab29c3891641550e2fd86f305460ab4aa18e66ac5f0e2459350eba1d6066c2d9957908fe56dcb178447888e2c8ab17d62f2cb62acc55a96531579596eb17958107122c5c59096538e864674354930eab030e2458c50ebac0611fc39890eb065a1d4c23d93eca1d7028c23f95b721d616ccabc958107160e04191962f07122a9c5598abf156a2af43a29698ab03028c23f95b721d616ccabc9580a42316dc9085581888e57f4b1785fb0d521e0c4878911119e399c141838506460e245538ab3156a1d1427888d6a1d716ccabc873116aa594c196875321d64fb41c5958116420f1ca3488b71942596c3548782aca72d542d995792ca60e2c1c083232d2a2c645908aff16462c5cb4cc5fb26b613c49fd565396aa16ccabc965316415a563a187451605594e2fd8b1915fe2c8c58b874522121aa4278890f119e23b4b128e66ac5f16dcb1755b781462e22ab8d5711ccf17ec339447f814611fc0d493190e5a08861c285a7035208842cd447f8b0e399c05185a7247a11fc96fc72d263111fe2d381a925d607dc2cd847f0389111e1c48abe878b511c37c40a3ad122dcc14b83c50b0e11ec12280a32b6e1984b4d82712bfe0e245598555048a2ae45538abb140a1b4412a8fba8147161c330874d0ede11ec39890b50b66111c05143c5ad122dcc14b83c50b0e11ec330824525be56deb4d85870cc21d343b780910b662dcc138969901b6131420096952a1256dc0b5817502e20dec27f94a5039210c402c9652ad33198439890b50d325a6296fd69b04e24b7c58a56a18bfe1d24353969f84aa18fa96fc24515fe2a4c58f8a19162e2c7412a82310aaa3eea1e2c7312d1242d42d9874d0b0e1dbc330844708f6028e96f80a30e6242d434c83c501a60354b4c43c58e6242d434c83c52d3b5a64b4dc39d2a110f1619a83332cba0f141e983df21a10f1626280db0e561cb42d984870152593c1fd83c4ad331b94b0340a38b665984a10838507024fb401482f3073e5a5405152df82d605c40e1447b87b658c2223c5b3129e110cb4b872d25be111c23a847b08fe101c218818703895a5e2d984432cc250841c2838100520bcc1cf80a28887110c2cd569588021522b49d2e72d2351d4338568f806e141ab46c5172bce51a2ab4d5692791580e14b95a5ac062c72442c43707964664ad288850336234cb158384ad131cc414b86690cc21a8c3bb85b10b4e5a24b45d32116315a26b34887f2d125a1c21b960307960e24a348abf157622dc4669452ad132c4c50c8b1d15262c7c59183cb060a08c43539526ad0f2abc1c48b12a7db50841c2803327d95a1644b88b6ad070ef420353ed806e141c9f65681abce189a37bc3050ded4d1e9a3889ca5df1cf49775121878e))) (q (ReplayFast.packedGroup 6 0x6ac4a280a2835706ac2bc80a2902f0a0c40b494583fe251254fc2af2a2925169ae80a2910b5a148544817886619da2f8c0cd01960e921e4c0490f8508862fd8670840310dc62641ab90fe59a40d5832d0646080496f83c92b0213ac1c485fb15fe1cfca6741ab90fe17c40d596690442028c2d688852bae205a442c2010be206acb3482212b022214b4380a30b5a2e2439c87670712428447d4817a1b62ad2110ca9f044111fe17683a4835717c4100966910fe567c0d5847f07930f24549447fab3e205c0d59661128a221405183891626255423f4945963242c45c8447fa4ca1c6c23f45f1888e2b442f8894504012a469bc8e66928b2b34b3484eb10fe25145498ac30e72443cb51833b27fd2516ae4962e8be3111c1008ad115a621fc40b8a9115262ad44a283c9110a1d642f8968695233f8c1c486a528de2a42569cb1517e22ac411a8f2495a308040d481ab07020e2c223887f2aea2e22566cc15181e30443549125221e0e2c47d954306fd2b2e27584e917f12af635493b9221d15ae2c19332840308042b59614952b16b4351c56d0caf07fc2f7456b952a028c2d6923d0d4607fc2c287210e0a17d2100c201157a15acb088201157a15ac4a78657285622145f1465784022af432b856b814616b42b5923d0d461cc438284d8958b1aa41418bc089c722e4ae1420184022af42718657044250ac5f188852c2108860d48220899f133c2fa4abd952a585254fc699153e028a554c7430e8a2ec254fc5ad2a2d2a661c48a10952b028c4a0c5ad2af924fe3a185c309e24ed43be4817873e06841c045f1814659842d696432b520e6cb06948f05ea50ec22181790be9141e2d6957a89b307fc2fa420184021364271850715a62be44428aca8a0f0804271960f28b6136410084e31686221459944e3814616b491e86690d45136610081ab285606ac5b9850707122b8c5548acf15aa2b1c2fd83250e96131e274943e88ff16b42718786840311fc100874d28b5080623f84d90402516a15ec4d1239508061c48945014616b4abc873116e65984af081ab27da131c39785f703420af41ce83890be22afc4a082010c322af410288168be313ac2f84817954e2aec55983250e9658a435391e911a223943788e670de6095440b44d988fe06ac990447f88fe1c6c3a6875524ca2e045518b7b09b22e1223fc507164a06ac05195e12cc216b4398957927da066c0d084c7057a1cbc1ce85f715322a7c54a893f154213ac1008a9d0d4e4f2c23f96929533028c39896612bc206ac9f684c7057a0e742d6957912aa2a64591447f878e10cc23f4a99acc20804548cb2109b22c7a100c0a30342110c3c392b90dba0802505c4eb09e231ba4a0c3b9078611fa283c1ab16310af615e878889b31a9c7f144c783421c94283802b07720f0423f8487873a59141bf447f8b5a110c24381b12571110e26c84c701c506ae05196610b5a06a41c0942103563bdca8b839d005240d4877844301c50caea3a90a88457156463340a3ac06338c05195fd1642028e0518567045508de24b82e1018908ae11b92df2d4a0cb4115832b08fe156caff447f87922ac2195c389045708dc96f96a5065a08ac1958a94845708dc96f822b2d4a0c8cac093410bf62e2439c85b72b0a2c8c58a84eb2b3650f421b83c712822c4a051cac52d4a17ec11b832d01464c841c495dd0ab22aca051c0a3158a5a9411b832d08fe2a6454b8559152111fe0518ac52d4a08dc1968b312b01028e0518ac52d4a17ec11b832d26420e2456695dc814708ac56296a50bf608dc19683230146282c5aa8b1517125614591832b2b0211fc58985b316c65604275920f28792b1696f82369457100c64f4a07aa1a2fea4a0c5b312810d2e2e1834a911b0f1cb164237846e338a3d6c88d0a7508deb5282372d2e15642ad87ad07122b6c2b38ad08f5b5a94b4b855b046e1eb42fd8a2b0e7248141c48ac50ace281a562c5b70ab216245669631028a11ec1e3910507aa2b1422d819b086e2da419d8f3e94575a94b4b8559046e28ac1c496998ace2acab4bd6972bfa08dab4bc2372d4a5a5c2fd8739240a28161c48a04ad2f28ac2b382370f5a5a942fd83892bba2e24ad8819b25de2acaaeecab309e210e455355c98d523f8aab4c4eb069723ec47c889919420d2c2c755438506233c7334237ad4a08dcaa185672a9b156458b5543ad4a08dc9a0c55b162908de59082370ace1eb4b5293411455242e39c890aa68316dcac28b151646221458985b32682428658a84eb1102483c2884237846e5a92548c5b1152e2a442da90a125de240c0cd88b322061782598cb63162e2cc421b847b1625390e7218620a9fb0b6407c912ca1d757748c64a0b8ab252ec59b47ad8f5a253cb4547adad4a43acaa187390f5a3bd4a7e8ae30bf6282a3d6d54321d64c84b5281a907020e2c1c487ad159b15642ad8acc8f5b1ce43d68ab2aa8755348754a0ba40a282aa7ec38921d753f4aa18b1903520e041c585a7162e43ac58a554d94563bd49905543945653f677a8b18a5df156497753c18e7a1cfc5d64b69a78210dc45b88970b212bee1e39630954b10dc4f84a2bad4a08ac5b48afb0ab628ac5528f249457156c1c48a2b1e49483e1e3894096d308ac5fb49418d32483a49ec3250e8a235a3ecc5b72816464488442978d524d6c89886728457) (q (ReplayFast.packedGroup 6 0x83486f918d0752490495a46bb91be01bc036819103da27cc4ef898700e601b42ac94e111f6240c44088b30bc227449a186bb1399237e0a288df13be04bc4c38c9f139a4dac443890313be53844f9c9d71405237e097898700e201bc00d8029028a25e42dd8e5f13ae27cc8148f7b20f205f47d880ef2592580c17188df252641447f98243053e0b044798f18a59316ec4859361139127aeaeb90108973275c4c384b913d6156c39289bd0ace25c24dec553260a26f24f5c4b90e4a4b242a9930513e512e625c89eaab2b1c9498c52c9aafe276a4f5c9d7134912e625c87252632261c039806f130216d4b0846bba1be27ac2f244b9930e1cdc39180630ece23ec47c890311323284459962d2b2a0cfc3ae87591232264c4d595ed2b82242ca81899b13421a9417386bb0d1e1a14219909b1302112c4b585df0bc212e40e892c889e7044c279853aab2b58b44c387370e4a56545bf8970ab2b1d843b388fb110201bc036936b231e04bcaca562d80e601bcb08d54b12f156560f69594a0b3416431c9052ac1f12841039184ac1b10cc34253058b624c12b01c07100de40a41a28f7aabff1a0c22b55fda9aa028a5bfc5b1028a2dfa08cc1190226144aaf0c4e90a71577631c9502abaf01bc1a28f6c93d70f1c259843093a3261c4f585bb0b6e2742ae4c7010dd1463e2ad918eab8716dcab45557aaae1bcaadcce750c723a5aad6c32d25fd566e45c88cf26da5616733822705060b2aabfc07300de552a73bc2ff044e09d473b557d8bf2243c48889131172231c3d395b8a9db1a7ca76862eaaf74c0414a91eaaaf31ab439d94530bfe19ccb059619093618fc1059578a6031a54980557981f210eaab5c0432255550e3b0952f8c3619aa4f9c529137a27242aa89f2aa2f194c66c53698e824da2860c49321814e0616d9380872b075c1ca531d8d1e4c725b1c0ad16c5393e0758e4ea5131a4c94451f581d247d20d3c5a7034d51b63a9837328d945b6173916c8f3b019c3ce52cb83a24b2aa65c0672995461631c9185293d54360e791caa583010c03c480990121ed403b800704b923a686090d311d2005400292c0a7c302249f054cf93ca028aa54c8b90c4d51d63aa86df0f114ede9db8764a8db16143b7545b8216462aa1fc5792a614c1e3679306a87b16dc884543b819a033c3734b8186622e02012c09101260344069926d00493c96b278039027a06942808f24815f03ec057542b81a655faa10c7e90f614ffe275851698a3593c2d8909f18a200e2662d2ad198a32fa99dc5b326754fb601c81a52cad4f2e3af9674a77306948fcc13d23f129d6a978a74a76b2cec8cc8b56a683079497553338d964b7c38553218d961a1a98ec6c50d0d3f563bd8fd49ef30244049838480c3050c0304ad3812a3de20d3c1a715a54b8627e946ca577038495d52df85d20bbc343514381ba450a95dc0cf062d46c602491b0a0931c04343502180664b8264bceb9205209e48284201992e08046584eb1a0423ac413c9048a41f225c98f4f79876a00e27a7cf790bb63d3a8e5c113029d471e07781eea20b19bc14350ef87821152858d0b106e9436e1b490b182f20dc2850c2f704d942660d881b5033140d617d86ea9fc70dc41ba4f3f8a6a4f82792c15902593a2682a90790ef641ea639c5050b4e2d4c2cc8457034e4342572ca0b15ca31ca0d1c1a30b3139ae31c8ffc98a331440a081a5025a05cc0e149f793ee39aca548fb497031d7cad64331865e0cc2578c059238d2b9e56e921119c52b765788ae70b6a2b724fbc9f717010cc6198803899b30be41364cc58b76325a661d00f1fb609dc74d49f784f609d473a49eb93ee27ac2da89de993f27342aa89de990b1d7c28083310e5d31462d8909f007205042904bb782b606425c2c0ad286d2e067fd94a91d112166035885896f7304c2db8c1e96e7047c090872e95531ce45544b698b664c725a7c1fd169d2d8e2d992ba96a7169c2cb4adb94fe095466c4ad38a0a166253ac73b1959184614a95650cca2dcc39986090d2a0a54343868b095a568c22a83c1076a1844317802b006e29d42a7809508662b6c36d86d315a62da413580a1059a0bfca9593e502121ddc2d886670646089c1ba8b7b0862154c5b181c1025e15c45058b53067a20cc41a8811110e144c5d48a65213232125a9cb3316a62e14b1c8b6a96f7314453b8cbf1772332466284b704aa403256dc6090d2a0a54343868b095a568c22a802b012a2dec32d86e92472033456d838296f71ccc9a44b738e662b4253ac6090d2a0a54343868b095a1ccc22a83c10c22279453a4b41aad65302598c8150fe1184601582950d2a0cb4ad492f50c220dfc1cb9239277e1c04571c0a1059929d633286950c120a543458687095a11541da862f044e0f04015854f0d4a1ccc57180cd01420b3417f93e52a56042459886d30862154c3b488fb120220bc44087a714ea2da437996310aa6089c5a04b6986fe1e143974b4186462d8c0e0812f067a43f45a04b6386f24cc253ac76912021e9c40886f3176e29d484c8cc29663033432d86e895c7182434a82950d0e1a2c256809515c62b4e36d80e3073e2b4a571c7330eee2b6c1c1865b24712b6e0d081b901c60bbc1664ad58e6652ba569c1a107052b4634a89e4959b0ba418d4a9195224d6223ac4750eed2516aec80a28357) (ReplayFast.packedGroup 6 0x51ec8898ae8857b04bc2a980190322057ca868731057a156c60242bd825e154c00c819102be5434287833b0579435e86b8a68857b1dcc0e4809717f60af43998bfd0aa61dcc2fa84b317aa11be237945d0c4d5c561608244ae2709e43c95711867e0dd2b87c7330e6219aaa86d50d2d7f1cd45f3550d8aa604bc00c819102be49063988375033126ee07780788033006428789bb084e10b46f88e0b02ea35c4a8681cf1b3745943fa92489377109c6cc40198aa61c6c38f8019112a366c6ca81751375366eb8780192e1a17746cd8175085a37da6cdc8950aa61c6c38f89bb8836153244ac7330e6a29646338233166d0066b878019137636ac0ba8d652a1a1f9444a842d0aba17746da49bb8e66014c1248205085a106c21389bb02ea37c46fb8df30bba124c2ae925d137f215444749bb8aa61c6c39a871f0a9a26ec4df8c650bba382c7098d7700960ea408992412d7d00663998d951b1a05d421680531ac6367412480670226081410a8d910116106c6cd84271b32012c4f483a900315c3e2a98773085a17d2b86c7330e6a31d452e823316755c2e8f889d6ae130cecb10570787da151a89ad1350c3d540642e820705ae5402b82c2e505ae37bab81c2072e030b5c12e56fd8aa6526cb7e8d9cadff175427256fd8bb2177471156fb88fa0faab7cc5f92c395bde2068d18adeb076c8e556f3881a37c2b78c0f325815ba601896e8a6431c743b893209eaf5bbcb75871b0e3e3d5c07156ef8e361c7c0f1854aaddb1c847bc56eb8e361c7c03780730a995ba63b987330e6a1dc400e809509120faab73c77309be5b9610185f4adc714c42968e16adc31a54b6fc60f0d0d5a7e3a4969ea77717fc35393baadbb183c3698686adb7028416843bf8e6a0efab6cd33f26355b5e1488384adab0bdc1a9948c97032e0401c4ff1878a189a7f5c44b1ded3d360ea81cd03b23d3272cc06500ce01ac72c4fe79fe23fac24b8fe69fe3124c2508ff083e7176c0f956d381e603bc7d456d180ca03c416a80c4ad9f084c96e54ab8e6a52aab66c5b729815b2e39e85b521c51eb63a187ad0f0152661d5843f29320f42057c04f015d5b2602e851ea83313c4a0c56c78d5219cab0bd61707094c76307931cad8b1c0496c4121823a04842cc45258b6214922b2c4f50ac95b0e356874121cd5b0636292cca8b7024c17a945a8f2712843c956bf8a625432b5ec0e700ed5aee3c586e0ad7316bc29351858752082c2509184ad6f2a04514823514252dd6117823116e95a9602096a4ad6b09c4136835b22395ace01e8098ad63045c0a756afa19e4b72b56c117033d5aae10d91f2ad530b648a256a78c8e1cbab52c27b00ed5a5e1d6849907e55a1e0938164ac831294b205685811602247735675840e0972429c8530f89599634a9356a49303dc9245661aa8a0592b22c21b05e209aab21c1052c730bac18f560389560eec20355f3a5ca0fccaeec011002e45c2aebc2ef23be42f2ae2c4a3092e177a46fc69111bd561625186c2aaf3019c034834caab31a6c165553b869a4b2403392408d6716842cc45bf8d6616fc3be54fd85f209c2a79d5f30b2d4fee0af81968497017c8fe824aa6a3124425f50eb8ab243aa964c349069a076c0a75287a7f61e02921c5a7247948ee2e7819f0fd2228a8cfc6f1288e187a8c6d58b0d921a128b4c49503be53f2884c8c91225423e0ef838d211d4336280854ca1631aa439c85ff223e428c5a0966511f624040ef88cf11921e9c31e806b2af1423e07c8495225941462fd88bd11a656143105029ab8a19c27f9c05f15a53fa623b93509f630b5ca9d4f7b91722204313833b0a2d1e963a287a522113d5e25385469e3b0a6414680a29e330784048810b22d1006642f80189cbf01948ad4c9fa23a09ba415c0f9061a12fc43e882a940700fc08a80ef033e508403c49fd9de6101cb41803706b609ba4f9c1dd0a5a472a4f5c49f24b927a6249853124b9277e04982f101c5275e24c83ad07e127462329286939b17644e4c1d327b11f5601f87d4936f077491d495d8a1e0f3a48dc68329e5237e30486868bc71b1c34344b981e201da21ad4ad12c1083625c820d0bc625e421a89871356154ca7088f919421d84038918d07160dd419690b0915b03bc478803f252d10d62a9843512c2261ca7088f9194226ac03885bb13d6463221ac07100de10d235dc60f2601178e1068587134910d6196836c841b237c4c3807300e201bc35d84350e72178c88788f9194225e42dd918d211e40a47bd8f1d2c060b8c29995dd0226076c0a6820d2485178e21a89870ab225e221ac9870d76237c039806f00da22b44bc85bb0aaa275c72f8f1d139225740c8934303da27a421a838b1236178c4578899233a066c4db95590a4526de2f188af10d60f1c1ed89b708de24e61c488f2923725742aa89c900e601bc036801b005212cc21883e113fa24e412482331fd214c47ab4435807e246c039806d00c64634b28890f122a045445c88991166426c86684b301e610c403c83c707b60f843d789b713fa10d430f85fd0f2122b635d88df115a275c4ed48ad930e01cc038806f00da018c2dd874313ae397c84790291ef63c7448d803f0a66044c0c881ed139a27249a189e90bc222bc45688991942083484d919d231a0eb4920919e939b14cc3a185bb0bc222bc45688811942))))) (q (q (q (ReplayFast.packedGroup 6 0xa7ca328db51c16464c15a805f1a7a50547accf5928115196926829f28ca5c7cb8e88f31a6d5c7615a94150e661cd414f805f07d6117cb8e94091a555c76399805f0492084c15a8731053e23cc6988d2f2e3a21dc4038d350e0210341ba8d431a720cfc47b571d8dda5c72b8fc8f31a59519692687330e6a0b046d7805928ca5bee1da96faa8cb49341608daf1b1a1bb46d9971f00f2001401f8d49036a36040e694650fde067c2c58db8a8cb1244a32571f89221ee4a32c87d28ca108c6db524d8e120c4c14f8043249a5c7c03c87b9058236d4376887d120a36e2b8fc29f06261c2492680430dda5c6c69e80790f7221f4b8ec9051a814d462309350ae370a7c479524d808636346ce91931a56493495857199a8a47d469451fd8e661cd401091fca81f1ccc18a869b23ca1f1c047940eae2f1c246ce571585fe1bb43808d871afa125ca32571181e603bc6ce818b1bed52263989488a50703cc941570d9b563544b7ad24100315afeb7a92411aca14c46d852418e621cd492096bf0aaa15645a156bfa4821cc4b5f970ca4831ccc39892412e1a155c669823314fd490639987310e6a15542ac9240adeb1ccc00c828b1a92356c6a3960f8bba435a652c71b0e3e15343998dab1be237f46fc8d6d1be637041d485310c72583c5a6823319495bce298852b1af55b8e6b98e151aae5b8c00c56ef8e12347ab75c73106ea3452b74c1851a295afe2ab8b6aad23465425f55cfa7ea4fc41675415806e008ca0a556da2c6532ca86c01507e153a61c281e906fd525e0fd85f2a8f707ec2f754598e561a041c25435844e4f42a17ca190da228f288ac4f52229504e2d681ff0ad5275634d942e938f034c063808f01260c7c16649c19382155c2ad89d4938327042ac89c6a7c312dc2f2526b89d2155c2895267811e024c9335239886e5a442c6520985be1e728f6c69524c5445e04a8093292d3d5e0478093282531b6049809124d531a606a80d3012a024ca1a48f591ea47b49944c6789fa167a13fc27f0679319627884372c5223443384b65a22e51a254dc2b705da0e140f480e293b71a8485a4489891a12241e3843328b126f6049809524a90fa634f83e92ad924e6399934e923b0df43974895a7ea247434344878e665c52134c3cb28d10546256923880330544a3d8553025e1dcc399871b0ee21c7c09d8019032a2d94213842d0836143c6fb854d112a31946d5848d015a09120a8d47b0aa61cc438f96eb137a276a00cc13b0032154c097871b0e3e054413496ef0a9a10047ab428b8e621cd41454151a8f61cc439a815124120a2e54d8b3682a304ec2a9871b0e3e054413484010a9909a6b5f8731180a51ec2ad8bfa82a30064390815105160784ae741518032061c09d8413083e05443ee87e521a644dc42f87b504d2044c24392371a31121e01f8079016e03c46f2925d1bc509a66838d6b007e4e8a0a8c41f241200640c3813b0e3a1cc439a877102a2319c6838d6b14b2270413c8b4f1ace0dd417b82f905e209a4343948f1afa31a463586b718e10a2e9048019030e04eca3d871b0e421cc439a828b007e426403c87af0fb631b42068c67127231bc97193e113e65bd4a6c848718e14f8639a8a59081a1dcc3b88d771ad6319413c84851ace1944b014c6d807e426403c87b910fa1ebc3ed885502761ccc3988c6d02a235cc24983f70c6219ac37684c30bae35ea0a8c73102260542636c13b1c2635dc08994f91c4524e609d947b0ee61dc42468c6718ca24e469e4c678e62143c0988d7102a35c440a84c658e661cc439a8c6f18ce22546328c41096e31b4b10865f18d10a2e3b987350ee2344c68f80f927c2340c1458d19091a143c2338c408517347ca3d80190e661dc4b7494e921ae34345a7824500be092414582cca7c3347c09d8d0700324b8c169950d081a346c24993e103623422a86cd1f28f61cd468c850f18ca53a62eb8d22a41304ec2a9871b0e3e152a8eed3f506fd426607980f11bd13d5e3b9810925561c6c390873121da478c7f14d879aee1c246b54a8d9b6a1c246d4425f840e09dc12f413b803205c40b78d150e662a340af8d87083e37c42878895027636ac07380f1048a34d41608dde9b0f1cd4546815f003205c40b78d15007e37dc07980790f5e1ee442a887d1b0e143c5f34d879bee5bccb8f8df30dda124ca8684c2951b00640b8816f1a2a00fc0f187330e6a2a340b295451b5622542878df12de6107c9048df31bee117c24980f300f21ebc3dc885510fa4774b8f4a8dadda00640b8816f1a2a00fcb8c8a8d1bee03cc09d97172e392a3600c817102de3454b8c81fd03c6154c399871d0e361cc47ab80e12e3604ec07380f11a6a377c38482ef151a53a209dc01902e205bc68a803f0aa61f5403c81150f62361c89b9099027624e469a5719803205c40b78d15007e143cb8c971dae3637dc07980790f5e1ee442a887d2e3e1bb4b8e571f8e661cc433596f30c6237cc24983f6ae3b130c24a8dfaae37107c6f8571982e237c4b8b841f1bed5c5e0b8950d8bae37eaa3dc1ff003151762098df2a48331f41198a6496cb06542138df0803300642a982bd8ee617ba00cc2bd2a1a154c097801903221cc4920815f153752ec5a44a2194422d941188a9aa483154c09780192481444e3988374857b154c097801903321cc415e837495d3) (ReplayFast.packedGroup 6 0x36dc8bf8d3b84123c0a652c1810e620dd41ac80190a521c245dbc7730bea02045cf841b2d7d130625784c0973f1ccc8fd44c1aa2e194c01b8406857308dc15c8d0f098237346e0818102ea352c6b380190a62106c6e344c1831a370215cc2370572130415e84d982f2345215ec06f046e5bac0ad940f091e07b414f86ed1a420af42668d1f01ee17742618d1510ea05ac3de8d0523ea5bd468182c11a19130615c816902ea35440f682b902d205dc15e8175062637e40f687732dea36ac8c981c885730a7c15c8b9f098213640c68d6d25a6060c0c68d5089b3063469a44c1973e130415c829f0dda2edc3848ca509b234ec69c8d7325a6355a69dc0f7099e21dc43a91650f7a5c6469bc1cf0a62054a652c1811a6a35b46f98df7039e177400092b6976f1c6c3909489103e06041b64b9f89820ae411b871b0e420a7c37696eb1a0e346c681836d039e03a49698d05030a348429881530fca21f4b7784cf89265492260c2b900d208dc14f86ed099e106c6838d03039e021c07492d31a0a061469087091a3e17743808d2505ca125c26084672ded207e69f8d7925a6357226ccd3d1ab64b4c6bb44cf83da08dc3b9871b0e421a6c14f836d2dd634d46b692d31aa2060c6fc856b082a103c6fb848d1be217742338b9e85730b0415b81ed046e1c2438082b9103e13642678d0c903f1c0416082370e361c841b696eb0cbe10bc213841b194913660f682b9056e1c045db8709058208dc26c84cf884e106c26744d983da1dcc6838d111a3e207c04580f7092e06148b391cf1a41133e5db81ed0ee61c6c38f856b099e207c217854d2d7e136240fcd071a22347c68281cf011603dc24b81130f3913660348dd91c2a38846bc808b11ee124c07b81cf0499133e0c0818508610ae63808709058208dc3b9871b0e3e349432f841b085e109c2b5854d1c5232940c096be846f1cc415c84d9056e34dc1ba833f099e0d4c1aa881f01de1c24380823725262ede16e82e51bb908de07780651b7a359c5db8dcb1ba2022c0e790d3046d2ede6b388f122a6352c0da8d82903f34dc3988375099e0d4c69d833f09b20adc15c8d911b1e0b7494980f32e2d133e69d8d370e62133c0bc8bb71ac606146a381131b2e076c40f8375067e1c243808d9d2e22368c24b8e6a976f207c0458d37099e05e415c804100ca0bfc0778bb71ade074416f87011b0e4a046be4bb781de0ae440f82091a6e133c0c284d9053e073c5db8d5305be022c03287090e02356c6b084970f9245f48bf87b3050e4b043378d55225635625dbc0ef05721cc469b8375067e010494b88f0903f1cc469b8375099e05e40c28d3b067e136415b82b9008235a46a68d9111e203bc94b44cf9a761cc469b8375067e136415b82b900ea133c5db8191036a207c6c28d691bb236448a585dd0e12375a40fc4d900ea1cc469b8d3b05720adc1ba84cf176e06440da833f053e082440f8d971ac636046bf481f89b201d43988d371a760ae415b8375099e2edc0c881b5067e207c6b78d891c0a452c2ee87091c05207e15c820909b201d43988d371a7606440da8375067e0a7c40f8d791b1636066c09152903f0ae4104829f20923c0c40f887d2e2941260e887311a6e34ec1ba833f05721dcc82493d90fea45940a98709239f17d4920504983a20ae410487311a6e0dd419f829f0baa49046c08152976f0cfc0b583591a8e35346a98d4b01de0b7c94944cf9a761cc469b8375067e136415b82b900ea1dcc0978191176e01bc1ac940f2092133cb7a50499b3e37646e680ef05ba4a4a735c08b241136063ee917f1e0534ee69d84d89a6f136469b8d3b856e1c840d883849a6f365407782b909b20adc6ea80650e121c046fb8dfd092e34dc3d792709a6f0b8404588b503a637ea26cc2b9008239ac25980f300f21ebc3ed971b1a6a1cc41ba8d37067e349c26c818b02f234ac4788d2889b334dc69387731a7e006426c92409a6f1cc41ba833f0ee606140b5817d1a7e34a42fa8d2b2482073c0a94a8d8a62006215cd1fd01e62a346c082b5282a1a6c37682b91a76412469b92c10f7221f425f84951a81412634d8a8d1b020ad4a0a91fd057234ec07987330dda017c12482131a5e1c046a18497081a12fc69c88770c7245dc3d98f59a39e237269dc7330e6a117c69d8e0980be0faa69dc45f01e601943768d3708c24b0469d87af0f7221f438088551a62022c38e86871a8655bc24b82e11a8234e426188b5075216f41f842b9a3fa2a346c082b5282a1c7439a869b053e3d649e1846308ce382482482b8a78703cca044f5981e61ccc39a805f1eb149360739408a3fb2a34735d71b0e1234f26c0ca8d2e3634b2546cd81151a519416082b70d361bb40568701081a36bc6d3871d0d0e36ecab784971b660eacb904d818e022a341608db10926519415b8da7249a0c4c3768dbb1cd644ac6d9866f075a360422f971d097d36068fe865f036206ec1368d811a92369401f811500f24f0c3d8512b80b21ccc39a96fa9cd70b0415b8da71b760b8434d871d0d0e2a346d8849309665194045808f249a36bc021912b00e239ac6d2572188c24d44337971d90ea218c21f512b9b7244ac6d690ed13fe12c2895c06503be44aa546c2c105fe2a32a32c2c105fe03cc546524d8626493407780e71b1a464c695524da49a1c2439987350626)) (q (ReplayFast.packedGroup 6 0x521e1319141290d56663779598aceb09dcb3a5723821a519476b5721a27601dab8dc10d1dae51940828e2b021a3b5c0848ec32e363b1c06697231da65c84136572382123b0c0828e2b021a3b5c072954f11d15c8607281051c56043476b81091d865c6c763821d043e00dc0e78065019e349c203853d0a523b649388edb0bba1ebc3d987db114259040a985d31d9e0cfc3bc85f0ae37022c16e827728ca24226bec2d51af95c662948535256d4f0e0ee81d31d7e3b0c0b793c31c5542fe24a90beae2f104c76b57159d9a46947625713812a3b542168ed708364fa476955c98c625722b88c06d020a038ab86cec302b60cfc032807501ca06641ac83551d8e3b3c17181d1116a4a4c04580031d8a3b2494182b50dda0c62b7dcedb2df614acb308ed8adf73b6c42a815b01ca0fc400880091d9a01e41ac83550f663b1c9ed8eceaddf043476b81091d86039476893bd25821ee443e84bd0bb63b6ab5fc1d105b222d2b20c08b05be45f20add6412cc2056cb55c1711d9959860bc8ecc84c344ec13051e785ae0b7476591e71d915906a328ed7082a54969548ed282b7057c2478d2703320d741a8815b1dae124c24b8ed31dba536e325968282b7057c0ad806f1db2536c06380cd021a041c7658e2b03320d641b98ec704f2291451b8559214a28eaa6dc15b00de0cfc6c08e2b03320d6476394db2a2f104c76954db816e030c247849909423b5476e809501c60bd41778ec91d96082c13c922904b5519624a8edaa8c309dca0ccecd06b23b1a9c3c3b9270d50560ed8ecd06b23afa9f4cedb084e4ef407b84910bb612f49f48876a81f0b4c16a82d705b63b2476396ab1db94fa68bb89d70a6a14ac75f81771db14f0e0358ecb01f209ec02080770f5e21548a793c31d8e0b5c1038d9704b63b7419f84ad1db63b549ee89d703ba07642948ebf26fa3b029e1cecb01f209ec02080770f7221f43db88290f5e21549e1863127d23b742568edb1daa275c29a852b1d7e50260b98ed8a7d33b2c13d80f905b61bbc9fa830d05423b229e1c48f01f2475476a84ad1dba1bbc33bc67709854e9e08193ad1c5609ec969c04124114ade0b28ebea553127c76d5281a4ba108476852798ef64f5a904c0f300ed23666ec8ec7042603e4430887311b245dc45484a100d6130c33b863127ea4f9c76482f727d23b3c0ed8ebf04de47f61ac8ecc8cef128446e83f70cee16f476d51fb92963b128e8c2e1050e4e9c35e51cfad063b4a8d1c3531d99464e1bd9161a2a63b028a5c08b29b541267648fc986f63b027e0c08b011a3b2476a84a5273d3efe1309161229e000c9574fa3830e3b32735c2791c56380e6ec8ddd885a3b5a6ecc639094203e43778d971c563b340c681871db23b0c267887722ee0fdc6d1c52b1db5368676c8d9d831a3b326cbc0f905ca5c4a238c4712c813646001800f2551202e4058ebe9b17349c3bb46bf9b123b3233bc00900220b6c37780f9092601ac3e891d110fa212433b86bd0d7e18c431c8ec71b163b6a6c7d3f51d91362e07c86ef09860b6c2eb89050ef63b647618ecf03120bdc71593e71cbe09ec7624677875a0ea41d8801701f2124c035846d10d2233433b82a3087536266c18d8783a63b6a6c2c0ef1b0705c47614d8182ea3b326bfc639075212841fc4d7d85420a12321c6490c8535be05081c89ad31a64a304d67a53e038a6b0c5dd0bae3e8a29fcc170ab62fb229ec53f0a7a1cba6acc5f90c81355e5fb8c210ab630fa560cab1156e156c5604d538a8a1cba0d1c5a70345353627892389a772fa45e9941917cd12162d98484994b4ef479b456b8ad63cf42328ed68ad7119c2308ed485730ae47df82d91f810ae616a82df1f9108de07991a326a104ee11b813b0572342c2b5817d031605c46828d211a0e00642968d228ad708dc68a82b9857204ec2b58187031a05d46a38d9f1ac600642968da08ad704ec6ca856b031237e22b5c2b91aa204ec6ca801902de35b42968dfa857b36dc6b28db1151a352215cc13b030205ec6ca413b846e1cc437682b9067e0dd4b75813b02d2060c6b69489039e1c246fb92490ff221f44828dfa82771c2439882b9067e0dd46a8829f057a34d48fa87c10fee08dcb7581ed0ee61ccc3768df70ad635b40bb94890bea04ecb8692490a52072cb30456ba3ea1f1443e87c10fee03a43988375039e4924a448419084a37cc6f8849324f10af639882b9067e0dd46a882372dd607b43b982c11b5615acb7a842f29110ae60f68237053e0ae46a682bd2dd6341c652818f1a0a0d4c96988f11a2e340c3ee82b7058245fc6888d3b1a1932966a68237057a341c3848d1f1aa6329415c4d53839e03dc0da8d0922a645943fa81f10bb6348a15ec42f0579353615e823702ee136240fcd192256347215ec70903da1dcc2fa881f057a0ae46a681691bf202045cf970c9a9b07b440f82b90e42064c65282b7036a0e12652c69b176f197cae742bd83da0af40cb481f857207b411b87730e661c6c398871f0d360dd41ac8353103e341c69081911a2e5b3c6868bb72b9e1c242fa8d1f0ca249042ee854d21ae0a2a5dbc29f056e34440da82091b02342240fc70903020ae4398837506b2207c6a281cf1aba07b46ad8bb70a52366c0a9481f83021cc415c837506a60d640f6829f194a35e440f8e0511e20adc16087dd1bb2) (q (ReplayFast.packedGroup 6 0x2240e581eb1d9e0b8c8be87b322ee18e403c800907e5174e0688ec70e063afc0f58ecf05c6072c0f38ec101121fcc76b81e31d8603dc76d8069217e1bb424980c5114e45f48bb85db01be03746cd85d29b3b1fcc76b84930e063afc0f38ec10112072c0688ec700d2078c76180f703d63b3c17180c5114e45f48bb8edb01be037485f86ed085e3b6429593d71b370fdc8dc87790c621ba476e4703aa9e1c0a47fcecf1d824e5417183452e911c0e3f98ed711fe3b0c24980f711d238ac3818da091ff1fcc76b849301a23b1c7d181e103ca38ac7608edb1d9e03cc29a88fe8e071fcc76b849301a23b1c29887031d863e8c0f081e51c563b0476780f311fd1c0e3f98ed70396366c0688ec71a6e1c0c6ce545f9b0238aa3f9c7f324b310b471547f38fe63b3c0f281eb03d23b0c75f93951db603bc20f84131da23b4c021929729f11fce06e87f328bd27a624f95168fe7496475f81e31d8603bc76d80d11d8e072c13c87f303ea1764404c4291db11fce92c8ebf03c63b0c07781e71d82022476d80d11d8e0b8c03481cb0fe61fc43fb917f116a202486a849f0c623b744f48ed2a4b303447638345039649640a98edb0a5a14d476c84111da549660688ec701ba1f8c899925904f2517e8e18ecaa4b30344763834503960374a639523225e03c47628ec91d96458615a8fc29e07034476380690396456c0448ec103ce07a478150d589463b6a781c80b1d9d36761a28ece93d302dc06180d11d8e072c06f849b1daa0eecb01880b03ce4f7ca2f866d1d92082c144490981ea03c43e5cec31f4638aa381c1cb03d607a475f939529ee3b6a1c3c0f12d4905860f581e922c23afa068c38701a238ac8fe90d481a303441c381e31d8603bc0328edb03d63b3c4f481cb0196037403b87af0f6e1ecc40a882902c209acb22820504263b2476295352c823c0c76584a3092a0a7c18d8edd0e063b5a0b0d1fd070d03461c380dd01ae0344693804100863b14768821304da09ac3ae836102c24e1a1c3c9e91d7e0e1c76e8d9d1c56496448487caa8c3468c76752818ca209b292ccebf13d2072c71587cb01de4964a30815322db434c3da807e870f5d541c38d9d9b3a4a021c3c3871d7e07b492c81908f973b0c0f28ecf1db6078476080dd070e09b413597550c620cfc76e915309460b9c3f187cb115203c48b643879d8607940f0821d04360e1a92cce2b13d203bca4b8edd2eaa084c10d8ec51d92010403b87af0f6e1f6c41495671d9e54d492c5567839607a4ab39395029d525e715974b292e0104ba18ec4a92f27a448480ef0396525c03b800d27e5525e03289e9039603bc48491bb22b63b0417381e91d9d518676c852d1db54a0620d8fa31db23afc86a833f1d8627a476985311a6e1f9442f8edb0a92127c2ec9281292e29a286ac9e92c8a0374135821d08363b4c86a8ebf1d9a063476c85311f463b0c76d954b0bb229a48b3c42d0be543560f581e7070d27a64f48ebf1b02459a4f4d0d513d2459a86ad16708360374138864d1da6459cb228ec90116072c76e84a105c23e8c761842f085a3b6476b853101ee55b24f4c9e90c6219343288edd1da6109c768833f1f463b0c6ee84a1075203dcba383f31d9e216c0f490d3272a26dc76d49e981ba09c419f8fa31d8610bc213841b085a3b647688ed31dae34dc86a89e8a2cf072c06e8e2b2eae4f9c9fa82711d8a5d3c764833f04f6518476e808b05c23b2c75f8ecd06a6470c8b38ed71d86519407981e1272a1e72babce2b00ca072c06580dd0c621934328864f1dba3b4c25097571d7e07ac0f381e31d9e3b0476d8ec305ce1dec04480ef1ffa1f243e78ed122fe22a436086ed2eb209acb2282051d923c0c14f830506363b2abacc0d701a2349c133946106c205849c38ec4aeaf193476e86511da61284bac97571db55d6671580cb01ba09ac1098ec504f63b2c766831f0cba0dd2babced30a6a18c40e5833f02a61f9442f9736aeab03748f95753a1aa054aba8d5391da15d3e762827b24b34964765574d8a5627ac2e988a710b55d2e25084971da6104476b516da2da3b2ab9bc53507ed0e561ca8ec892130cfcb228ec905c2022c06e826b04263b1413881cb1d9a242420d818d1da63b6425085312ada03dc6ee49099c5624242509736a2cf38ac0778ecf039603740329167067e252cb2282711d8a3b24328864d1da63b7425096410f6649c28b3ce2b01de3b3c06f8d272e863b1413d8ecb1d9a496476e82e72e8e3b4c32893f513fa3b24294808b1db6128c8b3525981be032c06e87010c9a481c37293f524b15d1e0e582e70942553cba3574981121e72ba3d4cb22ce022cba2c0111d920fe431893f4ae8738ac07780dd042652549f38ed30c62193476e84a11ffa4e247685741ad4a3b12b9fd64501163b22b9ec2b506351f2e08b8089039603743e5573b867e09aa957c8b5000e4abab9cc0f31cbd5cde3288ed2ae6b553c75f57339b3a38aaab3c64d0a5200dcab39731895e101ab8dc2e11dba0b54765864d2e355cbe0f58164ae5b0b641738ecb1dba043425491e2ae575914764572985d64fc413894611d895c9e08491feae4b12441d5843e9b47124c43b91771b464972a7dd4fb02a5491631882f11d92019cb2091770ca20fdc769401383b6019c1a2924522fa4604403801304c54916006800f2489) (ReplayFast.packedGroup 6 0x518400b83a9293e3b447358ecb08f219b489f86bc88f3044401a8033053a067c2c4845b0d4211e2a30c48f07e550860918ec1011202f424784411d8e01a406291550222219a9efc111095a219e4338edaa73b117422b85a50b31354eb98939d1aa547ce013802d01a203943e580e309523b5a8e0c123071604941c04441a3fa00cc13540bd817a0b4c019844104d5219e9948ed4888302f42208edd05ce5182220c0bd05a600cc8f940bd816a0b4c0888035003e009c016803301a23b1c17282e305ae0b7476e8ecf1d963b2405e97111c56593c1bd8ec108820a74a9491e51d8a1b9476d87ef0a0a117476a91c128424ca23f7cd270c85110676d8ec705ba3b241728edd0d063b5433682e31d9e0dec76082d71d96034401682d3017a5c44715802721da3b0c06181110b164ca43f587ef0f66219c22091e7801226ea05ecec705ca3b742568ed5095e3b4c1d68edb004e479c76b82dd1d920b5c76582e31d9e030c05e80b9022200d400f802d2c9e0dec760858b26521fac3f7886708823a043368ed12a523b1410387970082109c71551e785ca3b7406884a923cd4e8e3c286810e5d4e76256867f27bd4e562eb84950f9621f445584bd08be153c2c492b50b9d4bb671585d7092a1f2c2068ed125824ad43d787b9114221f42e789070b12117c2a752b583ba074c75f96ab1d853d6603284950f9655aa29ed2b51a4e3b6c10e821f0a7a3b642eb8edd04363b24170808b092e1f2c206841b1da238ac0328f59273a13f488e85451d7e0774ab54f59892e12cc76a856b1eb219bc1d5971ca56b00dc20396032e62123c76a8edd1db64ad4763821b1d9219bc20b841b081a3b647158ed1277a175c1d5971d120d4ad676d848f256942fe0e990bea56b105c20d840d1db238ac76893bd0bae0eac021890728e221d413b88631d8a10fc10a866f1d91493e1028631249e0cfc1338ec708360b941318e2b229e1ebc2098ed70f961c0a927c03301a2100c0b24613865e4bb4309518b85ca14d431c9486a30b125c250849d1dae3b4c76a809511dd210e1779307063d0e4e3bc8ec3039e0cfc07280c71d960be40688075021e3b341a98ecf2e5a0e4c421864d0f664f9cba0517b83b61ecc03387cb2c823b243d7800d116a0b8c763864d27e9363e0ed80670f9645b48ba87af0f6621543ed8153029a14a4006801522c23b742608ed309262374b2086311b1d45d63e58078a2db076c03387cb000600240028041029a3b143f2916527e2217c31888dd1da6194c76e9161892e0b9c8be4fc380d23b2404587af116a3b346c1cecf03b63afc0e88d829b471ebc42a92a70826107c7678ed31da20b8c1d48da31d92082c7e182ef1dba128431c83f29f87368c76487af102a3f0c14f82849b470ba48b0484584f212e23d1c5db03a63b4c24987a3085e3b64ba68da30d5a24123d1c5db03a63b4c1d484930f960fcc8bb8877120a10bc76c974d0d6a1dec42287a31d9e022c824510586f63b227acc7cb09663b542b5849109793c0e177918a9b3b0ea4250863107e6217c3dc804313763b0c6ce8ec7100a39ac7654d9d80860ea4250863107e6217c3dc8a8927463b2a6bfd6411d912a2617591c2900b18c47d18e2b1d8e0b9440282771d9a3b1495393cd056a3b3c764820b02e2107c75f8ed1068a14c413191751afd201635287091d8e18c486293cd05d20a7cb708ec9100a46143378ed108e23b5247fc4a111fe077c0ee81d31d9e3afc76182ed1b3a18c45444d9d85da12846ce8a8982121f2c18f81730dda3b6429585d715120fda6cec6391d8e0d8caa348ff8f96128403582e10116031445a87d121a61ebc42f88ff1b3a18e476393f12a8e3b1419f804100ee5ca475f85352a1a26da6cec08b05c2128403587cb0fa2217c45a87af1eb123fe03587cb0fa2217c45a87af0c623d62422c7cb00d63e8c2138ec31da2074c8bd47f385c244121cad6391d8d072e9fa8ec682c3532c1f840d18fe63b5ca3287f31dae1f2c4228ec301a23b3c0f581e91d7e4e5476d8161232e3b620b0c8ff2e6503463f98ed70f96058447f8e2b072a211476180d11d8e01a40e582e3018a1fdc0f98eda872b1fcc76b87cb072a3b4c0688ec7011202e476081e703d23afc7678edb002614b420c8ed891ff1fcc76b87cb01a23b1c47f80890006003476081e703d23afc7679297256923fe4228ec30fe63b5c3e583951da6034476388ff1dba192c2068ed11b3a0b7416b8ec91d965b1476d92c10ad6176c9274d9d872a3b4c2068ed10fe63b5c3e580d11d8e01a40e5956a9b371ecc96048ff8fe63b5c3e583951da60344763806903960b948be87b30e074b0438148458fe63b5c3e580d11d8e072c0f181e103ca23fc75f47cb81e603dc3e54161872a3b4c0b085d3883638aa0b0c5d301a23b1c171825904a63b3c8b681608ba70e5476985d30e07103476845d381a23b1c03481cb00864b0478187af04aa1f6c45a8089001a3b040a681e71d7d0e563f98ed701a23b1c03481cb01be037424987031d7e07ac0f381e31d9e3b0476d8ec305c602242ed80f722fa031445a9177108a21cc6ce8e2b217e12f437685d30a563b646cd8edd292e18c4374877908463b44021856b1cbe4b6412a8394a92f0fcc1d484231da1366e3f98ed71b3a38ac0688ec700d21c0c75f81e31d8603dc24981e71d82)))) (q (q (ReplayFast.packedGroup 6 0x34417791f306ca038c0868ed709263cfc76d436582b23b740938ebf03aa022403d8ed300ce02f424784ad0fa23b5476d885f075a14d41f8415982b23b1c0938ebf03aa01ec76980bd0c7212841b2864f1d96242470183911c560d142e98ece8c9f0d9403d8ed302b23b1c0938ebf05d20bb47648ecf04160d148c58eda86cb01ec76981591d8e18e40938ebf0222009c01680d106ca03943e580e31dae129476d88f51da90d9603d8ed30942056476381271d7e07540448067017a1f3c89983651d9639ac701949f255e38aa1b2c1271d7e05647638391068a3b3c03d8ed30942075405e808900ce1f4442f87cf11521f243f483650c72044401a80d1074a1de436086c3033e1bb433685892a5638ac18f95b5019e3b5c22e91d51da90e4603d83911da50d9603d8ed3094205647638639024e3afc0ea8089017a044419f879d062301ec76981271d7e0444013802d01a203943e580e31dae129476d92d51da90566019831102b224248a68eca82b30c44327803302b20d92327c07b2a49191e8d1826a86230c443e589091dae2a2476543118c8e1934188807b1da63b741c8c4a106cb049c75f808903aa044405e879c862301ec7698edd0942049c75f81d50112019c05e8111006a00cc19f81f51d96242413596450f9203843f4819f0b124ecc22e886682ab129c76b407b824e3afc30c81271d7e05541c88ec7068a3b3c20d8e2b06ca0c44318833f00ce02f401a801f004e00b40688d270ba6193c76588ef1dae0e943e587790eaa593c03d82771d8a1914325872f1dba04ac76080890f9e22a4361866d2a5101ee01681271d7e05541a28ecf017a0c443188365083638ac2e980d10c9e3b2c4778ed70f96452c764837b1d82022403d464f883638ac1b283110c6202f448482791b2201ea2e9c2ed05e63b2c764890904f2452a1c8c65106210d9618884131dae125c3258edc86235c5c76d87cb024e3afc0ee84950ba600d418884070a52049c75f80bd0222053c1b291628623049c75f80bd0222123c25584a71db63b5476b81dd011a1f2c8b184a71dae1f2c0938ebf00ce123c76d81dd017a12ac76a808d116a1ebc2968ed90816106476892c11c5505560aa8edb024e3afc24781dd094e3b5c3e58111017a12ac76a808d0f39001e03c800704c505561c890d30f6a106c715864f1d8e055476589090e05055601980d102aa0bac188464f883638ac1c890d30f6a1f8c89980bd0c9e1c0c76580b702a9190e32180768c9f09e44228643800e096a1c8c1271d7e0e4430cc1dd1db50e460938ebf022205320aac1271d7e019c05e8111006a0e4417582ed05d23b1c7678ec903b6022c0aa917d0f965c5a220d14128fd0e460938ebf017a0444013802d01a2038cb8880e5021238ac76181cf029a1e741b2d0d300064a52188d1851dba194c13641f585d600ccb9d4155a2ca201c0aa922d28fd056619f826e824f02f408880351a4e048c09281271d8202240ac836508823b7417782f91d963b1c48480690c8607d47698edb1aa618620fac15908823b741778ecb05f23b1c327806902463b0417d8ecf05ea3b24105890906ca022405e81111d9a05d4715817100fe3b0c3d787b50f6e205442087e7116a1fdc4148311072207d4144819f09324d7a327c27928bd190e2208edd024e04943f744418c8605642208ecb05d63b1c03481231d820d9404480bd21aa1f246c08ecd1b0a38aa321c1231d8205642208ecb05d23b241758ec704160d9407080bd022200d48bf87e90512067c336866f0b12117476a444188823b1c0198125024e349c766835904de193cb534441888209e473586291c5511064848edb094611047158e030c53106c769444186ca01a40918ec1011202f48df436582460a7614e8ec082b3048c7608159053b076476d415982b23b4c0918ec1011202f4206841308363b6c7688ed71eb238aa0acc3651dba0a74016802701a2056407180e508823b1c0918ec1017a18e425086291d860734af9462981ca3e8c3c98e2a86cb048c09381251a4e190c1b294590e5d0d9631480d123823b3c1b283a48c8718a40ac91c11d9e049c0928d270c8640d2314c02d004e03440ac80e301ca470476784411d8e01a40918ec10112049c09280bd022200d469387850e5e3b6c0ec867f0c333b5424d86be853b00b4013815923823b3c2208ec702463b0404480bd053a3b4c206841308363b4476b8e2b04f23b2c8768ec3039a3d6476d429d805a009c068815901c603948e08ecf08823b1c03481231d82022405e8111006a0a7476e86391cd61284765971121da04347158ec31dae073476680c50f9e24341aa915511523b542f8819f0ef21624361866d08b90a7601684411d8e056401380d101c647047678127024a349c32188051d920a7437486eb0e021bfc3418ecb1dae3b5413c8e2b1f464fa4761429d824a049c321803500661e149d1872f053a1b9430c83150d3618a4168480582460494afa467f8cfe4e7223cc3551d990566091812502b211e41c246bf818a4554994415988823b1c0918ec1024e1f2c8f98ed71dba129c2528ed31db6167c76a86390b161afc71580f101de3b2c76181731db214ac402815919291afe3e58ddc88f31afc24780cf08823b1c03481231d82022405e8d27018a1f3c8be9155226622a48bb93df1dba50842558ed30c72) (q (ReplayFast.packedGroup 6 0x3b7476b87a3176e3b1a3d1c6291c560b9438182771d8a0ad433fc67f1d911c0e3148e2b0f961e4a371d645224e0b3a361c0e12a22362a0aac1551d8e1f7c76e86391da6055476387df1dba0b94209840d1dae3b4436180d100e61f1c76486291c56010c76b87cb02aa3b1c24b86e3012a038c1768fc300f11b8e76b84970f9618a47158ed50ad60eac337843f1b362192361c4ab1db63b5404686bf881a3b443148e2b256a3d62329c277040e0104904823b10021eda0aac2eb02aa470c76b41558c624fd476480d10ca63b74175947302aa3b4c3148e2b0cff23fc76d465385d651cc06a80710e02481c42195cf0d2a1b820aac2eb0c5238ac238815484bf097c327c0412e41191e88e826c8c5318a43238ecb281e360475f842d1dae3e8c76187cb1b42124c0e785310c860044ab646479f463b0cb8986470c9e3b72323c42d1dae3e8c76180d10836191c76993e91da9193e2138ed1085a3b5c7d18ec308361e8c76d4647895a0bbcb884643839e14c40b0424d89264892016ced31d8e0b5c03587cb091e004c0688dd91dba12b476a8edb011a0eb401687cf116a45f489987af22ee0fc4b8c852b067e3b643219732805b074c0ee8ec31d7e3e8c1268e2b005a275a2e9c2ff1db6081403587cb091e084c10d8ec51d920a849e1843a88e311c4257853d8a7a4a02238c39301a251ca220c7cb05ee0bc417c8ecf1d923b740ed808b22c10e4eaa3810d1dae09ce766833f06b20d4c75f8d8f1d9d07d606693e71d8a1edc41487af102a09cc76783931d7e0d640b881f503a23b0a1c9c7af102a09cc76780cd27ce3b143db88290fb6033c69381db03ea0cfc1ad834f02a614a429891ce83eb039406681f5213a519476493ad2a6a3b0a139c0cd27ce3b141a98273213a08146be8ec88723010407289bb00ee3b0c13d81091d950d9613c890923a50c463dc96030a524e5476d41cb89420b6c48481cb1d92022c1888ec71cd61e4a188ced9234a550476783591d7e14c40ed956c83970b6c48481cb27ea39ac76342a38c1218ba144cec903a259020e5c793039501ee1b2864b1da618c403d81071c560a2476584a90dfe3b3418882a31d8e09e47d889e91db50d9603d82891d9612a437f8ecd0622033476186e90ef210a476c8413083e3b4c7688edb13d2074c2ec974c8547033432682710dd20d641c98ebe80f712a4068839110123b341448ecb06ca10b471582d700d20c447618909095203442a9807f0f6e20a420f8ed100860a8c90e8ecf29de038c03d8091039a3b0203dc4a901a2038c7e0807b22b50a8e17d82f51d9e3b24151882486cb12a406883651d8e09e492c4311895203447d1810b1c560c4413c83919d8e0d9617c864d28e50c4608589090dfe12a41b284411d921ebc40a83911d8e0be418844419f460fe603f8e2a8723453c8af912f0c6205c475f83451d9e0bec372866d244d0d967d18e2b02161bfc25480d101260bd4a2d91ff00e63afc769818b1db214c403f91f113ae3b5496c86830c6211c4ba8431181a201c432689df27ce1b947648ec50cda4e0a144c2890c9a3b1c2168e2b0c62107c768804312a24a9c7618ecf13760b8c3d78da3229e59d4762428985de043437f84a901a24afca398ec712a24a9c7618ecf063607441718695085a107c7158ed101de010c03c8da31d8a0b3c13b87c700de202a126c52b281107d6032909d0dc63b24762808b05be01048ad41ad85d6191a095c8150d4a034417b81ad1d9219bc0958ed30ca2525476293831d9609b4017853d11de3b5a0d6c7db2c8a0cfc1b191931d7d056634a82d0825712741d68855025618c41f9412b8cde0bdc40a826d040a0a22094c1df1db5049e0e993dc817b0434781407b812a3b5424c9516802701ec76992a9002500b642f87b900fd009e045824d28fd004e76d803300263b1c01682f72e76004c763802d05ee049c75f81dd00f63b4c29a80271d8202f408881292302022c8824129806604aa016c0131d8e00cc767802d0252242476582eb02570c44318826c82533b3c095807b1da604440938ebf005a26dc3f2885f22ca004c76381dd0a6a009c760812900ce02f401991812c82004476483f905e218c40d682731dba0dac99b87590ef62782095c07b1da604440938ebf005a26dc3f2885f22ca004c76381dd0a6a019c05e812b23025904ba2412b804e3b040958d2712123b2c17596b50c620c42016c0131d8e07d47658909067e049c75f81dd00f63b4c29a803304de4914135401380f63b4c1b28edd0c72049c75f8535004e3b0405e802d011602c4764801306f63b3a016c02d1d9601ec76983651dba18e40ac807b1da6049c75f811105d20bb47648ecf068a11044db4159824e3afc0ac87cb06223b5c1a292a71d9d0d960168ecb024e3afc0ee807b1da614d405e811105de47cc8b181ad804e3b0401a81ac805b049c75f81dd00f63b4c29a80bd022224240168e2b1f463b0c8b1808b1d92009c760807b1da6049c75f811106f63b3c1a292d1136d00b648481271d7e077403d8ed30a6a009c76080bd006a09e401686391dba05640d6c08b011a3b2476a84ad0d0606b422e4159824e3afc05e81dd00f63b4c29a811122c500b697295dd07f1009e03d8ed3024e3afc05e8089004e3b2c4848edb093e3cfa013c1591dba049c75f808900f63b4c05e8027005a) (ReplayFast.packedGroup 6 0x3943148e2b05c64a4c76281091d8607440328ffd1da23b943f48ec88543004c06891fd02c90a26b30801301a205940ad833f005a039406786291c56349c1448ed7275a043476181991d960d641aa835d06a23b1c767968304f20b5c0e886311f7d0a2600980d102ca00b406786291a4e0a8476e82891d9604240cc835d06a2536a186c5590ab62f9a150c2a105123b2a150c6291c563b6400980d102ca00b407280cf0192031c69381091d8606642ee835d06a25c34b4183bd0f5e493c01c803b00f10a2631484b3005a0bfc0aad6ab021d00b601692b51db504ae7638279121201fa016c2891dae091c0168ed300e605540958ec705ae18a47158279121203441508ec901260c347688043053a397c3db808d10523b5425580e305ea4e0476e430d805a0bc62068ed28543091c0aa812b1d8e0b5c3148e2b12120194045917d0c5238ac0aa812b06ca3b1a14ec04324110a260169516848f3b6c24a84a300f63b5a094c63900f500b60168ed7025201ee03d8edc825318a4715815502563b1c16b827912121e4a016c3ed02aa04ac76382d70c5238ac13c890901a2365c01684931dba04a4764809305ea038c0378ebf0c32245c0e5412982563b1c3148e2b02aa09e46cb8edd07da00b40948ecf05f6091c30c8ebf251a024414e424782563b1c04584930c5238ac0aa82d704f224240e5c065237d04a60958ec70116124c3148e2b02aa0b5c13c890900ca04a48df412b82560be476e815503963b5c1788ec901160bdc76782d301a624243148e2b05423b1418682470a7a3b4a123c497121218a471582470c625504144821300e218a471580130076010c01c8ed107ae0922123c6ef08e2091a186c15502560b4c1788ec903963b5c045853d1da60c34220453d8d7e3b6a220ced10c5238ac0aa8ecd121204ac16982f91dba0bc476482a11d8a072c76b849700ca0fb41d484310a7a55041ac8ebf088245dcaa783f08a7b18a471580650c6223740bc917708823afa0e5c12b05e23b2417c8edd05a6055448486291c560a84762853d1d9a104c214841f1da63b647688d9d039514f61788ec901160bdc76782f91dba0b4c48486291c56104c20f8ed31da2128402181291cbd0a86020827b054208241cad1d700ed0c363148e2b04f63b1410993888513505472f412b80e2055448486291c56019406882891dae45ac76a808d061a3b4c0958499075a09ec03d8ec51d9a3b749f391a512960d6416d86311d9e3afc0ed9178861b0a24b8b412b9db6126404682891dae055448486291c5601ec76e82db02561e6472f863100824f9c762412b8c5238ac0ef8ecf02564732144c1550c5238ac1448ed309260e54318864d1dba0b6c3778471048e09ec7628ecd11b246943608ecf0ef63b6a123c9090c5238ac904803b0012010c02088dd1da23b1442e862d042620a4123829f061911c637784930c5238ac48487af0f72215443e8676872b0a24769815501a209b42e994728513194429e865101a212bca3941558c5238ac7658289072a3b5c0aa8ec705d619442384155872a3b5c765828900e6034433f8155092e124476e8ed505de025407141559d9605543ef8edc82ab3b2c0aa86451d920b741ca8ed70f9618a471580650d7a022c8be880728fe0cfc3e888ab0cfe3b341448073002603443618ed5012a038c1768ecf068a3afc0b281790a523b6493c8eda8d87191476482dd072a3b5c3e586291c56019435e808b0f9e20749d046bd8cfe1914764820b1d9a3b2c144807302aa03440608d8305da038c3ef831f062e025476e86ed053e3b5433791d08cff1914764820b05ba18a47158ecd072a3b5c3e58ecb0512055403280e1091e12ac2578edb1daa3b7433f8d8903ba3afa33fc66f01161f443e78849103a1af43f986ed053e0c6a322c6291c56191413b8ec50f463b2a322c3951dae1f2c765828900e605540688ecd0c8a1f1c33f848f095612bc7628edb1daa3b74103808d29420b94899870322e1191676683951dae1f2c765828900e605543148e2b00ca0344764808b05ba457c40391330d861914071848f0f9e3b6c381cd89290a3afa322cec9012a24cc3228ed48d873b2404587cb0c5238ac03282ef05da3b747678d8322c11916322864b0d1a3b7433789368cff0e5476b8ecb051201cc3148e2b01a21f1c3f18ee509561bb47688ed5046f010c11b43959d96104c144c67f0e120e54769867f0e12107c76883a900f63b7425081550c5238ac03283f322ee4a9c361831f1d9e3b0c17480ef05111b0e769867f00f63b742508155254e3b347678429083e05c476c8ed11d7e14c41d4834503b653ea33fc6c31da605543148e2b01a23b5c3e584930cfe3b548ea917710ee2004764809323c63b1c3f786ed0e0212fc76e93bd05ca1c0c77282771d89200633f8ed51da63b5c36180d110023b1c17594730cbe0c7a400c1550c5238ac8ea885722fe082c16e890d0fbe3b3476e8d830fe60bb48db467f9da63b5c24986291c561f2c361815500ca004c068809523c63b1c33f87ef1d920c7c3ef8ecd05da3b747678d832c8245dc40383f711ee14a419f8345256d1fbe06894d30f8d1fa6b20880728fd1f8e174973c8cff1b0c068809523c63b1c76987011dba3b5c3148e2b05ca1c0c13b8ec50cfe1e8e17494b08d873b4c07086c30eea4aec3ef91c3063e))) (q (ReplayFast.packedGroup 6 0x30221aec6a105a10d6e36e86df0e7e51dc4b4896727824a2c20185690a9207ac94690a506a3080c95c434b87362eb2178c73b0e7e0bc2188c5690a910bc6acf8bb4854332542dd8cbc851333643434273886e4ddc2c8426b8bf2467a12dc6a70de109661ed96b884a31a7c317424789e20d2a0fac1172465072e1e3843316c506b62ab958682b71a54b7082cb0d4a512a0aac695052a1a2a0a6c44b24f504a634986a10145043e3508b8481a312540ef88b481870bec9e7407b81fe015ca45402d81ee4a3a009c05915a5002637086e9095a1a2a002c013067e034476381291d7e00140168009224e3b14b8d972a801318a4004800500f600b2009c62900120014016801300f73b2c08782db00f5004e0688ec7000a04a475f802d01863b3c0098ec92e363b1410981ac8027030c76780d11d8e004c0948ebf0c5238ac01680e504360dec76091bb0076010476282b50485030e016810d1dae0344763801302523afc3148e2b000a030c05f80e505ce45b476e80770f5e45eca6140d19d9a04a475f86291c56002401680e501a23b14020800505c63b3c16e8ec9002604ac19f91bb1f9104ae1ba876d0321034600282d71d960b7476482e501a23b72009c0050c5238ac0098ec705ae0b9416e82771d963b747648ec501a31c0415a831880270014061802d018e18a471580d100263b3c16c972d1d963b5c13981f480270014061812a801300140168109281e3b2a002c2470026002476380050257468c0948ebf005a039406686291c5609c48948ec504f63b2c08681090ca23b5c7618ed32e6a23a2002c00502561ebc40a81291d7e0754760801300123b1c0aa81cb1d960dec7649715041235f2002c01300123b1c0aa81291d7e00b407286291c5601948ad800500821e74762833f02b5002600981291d7e055430c8009029a00b20e5c1291d7e00b40848ec3039e05360728629039638aa004c01302523afc01680e50c5238ac03282791d9604340848ed71d86073c0aa88b522fa1ebc8bb92c1029a3b4400480050f3a095446e82f082ab022c0449048829b00b4072862900f238aa009c1291d7e00b407286291c56019476781db02aa3b2c0098ec7068a4a4c0a68ec48027055476580131d9e07d63148e2b224e3b14020802d02523afc0868ed703b6039403296451d9259043d9917482ab004c3148e2b02aa09ec13c81f51d8a084c7634155805a03943148e2b02523afc76781db02aa531c7634155802618a4715815500823b140adc213005a0334135415582523afc76781db0c5238ac032802d01ca456c0098ecf02523afc01680cd0116000c0078ec902aa3b1410a81f502b61ebc8a7825112963b1a128c34504b507d601680cd0c5238ac13c826b1d8d056e01680e50c5201dc7154155802604a475f8ecf0c5238ac13d81551d8e0d144904155ae7e004e76781551d8e004c0068003067e04a475f81db005a03943148e2b27e601e2009c33f02523afc0ed802d01ca03343148e2b00ca22d48be87af22ee07d40ad80131d963b4414e827b1d8a52549f38ed30c6209320fac02d01ca18a471580651dae4eb40868ec325963b2a009c1291d7e076c3148e2b00ca00b407288b50f5e032406380131a4e12cc0ad8ecb021e3b341a7835b03ea4e9c76241f584264e1a0adc62904e638aa0aac33f02523afc76781db005a03943148e2b00ca531c94982791d8a3b2c0a6c14d116a1e743d7927c829b00b40948ebf01ca18a4715808b001a3b240a68ee521a63b443da92c08253056c0af812902b600b43148e2b02aa3b1c1c9875b03e90556016812902123b0c0ad82891da63b6c0e9810d1dae12542a08ed90bba18a4715952d02aa03940328259080629ec5dd899504a222d212cc02d02520424761810d1dae056c1448ed30a823b642ee952d1db6055429480e50c5238ac03292ed1daa049c129825914610a260aa8855005a04a40848ec3021a3b5c0ad852901ca18a471584932372275c1fb8edd1daa18c4b628ec905ba361c42c41f582aa2154016812902b614a406686291c56349c1c98631291a150c769972307ed05560ad802d0c5238ac09481551d8e0e4c3ad87af01ca032406380131a4e0e449608ec51da2449c1098361270d05563d7802d0252043476b815b0a5203943148e2b025609dc7628ecd25823b447728ec9081a0b7476984931b122162095c02d01ca18a41fc412982b604a47698edb0a823b643148e2b1d9607d47638279005a03941b2887702563b5c24a85d7097a130c20693bd0dde3b4476a8edd053a192c188412baa2e04a676581f51d8e0b5c3148e2b04f2056c294812b0f5e21548a781550252097400b83f482ab18a40aa802c825718a47158ecb025607d60ad802d019a349c0af81f51da6150c2a2948c83eb056c0af8ecb005a039406686291c5607d43d796a523f507d60ad815f1d9614a401680e5019a18a471588551d9a05e44a58ed91d8a09ecb5281f50c620fdc250864d1db9056e00980d102ca50640ad8ecb05123b4c00980d102ca00b407286291c5609e403f96fb0f5d056e00980d102ca056c23c8ece82b700b40848ec305123b4c00980d102ca056c19f80e5019e03343148e2b00ca07441508ec705c64a4c76283510c6218e476e87012b920d7476896ef25823b543d992d91afd0d76316866b08460dcc8634351805a) (q (ReplayFast.packedGroup 6 0x2464039807100da196c4c689250de61bc418484b308620f1c9e394a71cf709ec73d40d780e201b449280d72c323aec13c902a81af1de406c80d700e601c403786a90ef6266c30786550eba0e948408f729213449c8868581134a1ce43b388f9194244a22c0c6ed0ef2036c06c807300de19842c089930dd24ebc3a086ad12f242447be8535121144a63b0910d00e601c45a095c12c7e1a944c9899b0c1e535c32a51278aa64ebc89389789213199c4c689091249449e2a9806f00da492c4d2855712e207fc0a28190a21b58b488689a0a22b1de4294820ca21b443447d8779117214a44aa820d09ba160c039806d0862199432f83c7124a26343118992a21b19a488f89a4a2130a6c1c24f0180ba4d525b6c695264e4cb25abc5b10a4d147639a8b730a3a33ea1c8c39b07212ba623188da94432ba45104b5596aa2db45ab4d9d9b3a3c3407c8f009b3b03ac076903c82c3077429a97531b390046ab6801102c13ebe0e781db1f5d3bb6043808d1dd94416044916e824f176c093510189420fda7c0cf8104264fd4aa090a126e9439622f8456a1c31d7c2a694c90e5a2e0286ac49108c612f48ca809ca10f15d42d48526a1070ea486a4b81a7962e02823c5310a5a411a840d0830a6a14b48405083a10614c484350d580d612848bc50b58a1e1af2824d0a123b940d62788be89f03014c7c04fe98e5e3f26282850300713f0e83d86ef207d3e0610991509e9b052c0e78f4d03ba3e02534c5570ab629a27e0c4970dde130a18ec109063938ae3048e2b10493efe28e8f4691b31e2c2f788d90bd93e8e1b9875328890ab61cd95a9055a1e227acc73b27753cfe0aa84ad26013c0e02b82489dcb0bfca1a4c7798ee338465a855519193b7610582dd050d3b6e34a861705261a1a76cc0771afe00fc0024ed7852a484a76ac4ad2bfd3b4e04491bc9da314b467b4127892203dc09391ee8c4717e4119862296db2db42e18b489937326c66a4ecf892e5662766d64f25d53b2e2508ffc9093022c16a917c908721244214ec9874251d212cc57d04b120fe2be883e9d8f1d042db87809d8b4b7cada4ec3896e1be2760c55b21f93afe113825087bb0f74151419386ea064a751c4ad08a939ae04782c89c571b5c9664e03863e0b221b5cca127a50b8e395836a85bf0b8c16f8ff69bbb1c9c2a64dd9885a1c2a092c1252e5d368e2fd913499972aa43a58bd0828f3314665413f827e051c01c4cf9839a33e246cc10b11b123c63f488f09b430b5c9c64a03839a280a322c0430c89367624f9736899f03dc2674d9b8e86589a6cbc735222936460e791c69b1f022cb684d8b8b4253ca6c4c68f2319007e019801e96d31a745b441ab8c3606aa6c3c4612e490d4626f83509b0b124c92e42f18baa0bc26c1c0f12da53606073927e9aff00f4b5e4d7d8b065b9a6b4c4a51fd1246e256891a93d714ac4f545e38d1e178a00ec031003929d63b08a749aa71d5c94f4c738d1e5b022b7c0872d0900961dd856e803f007c639401d803a0092693c68f266529d639c8a749a0319b44ff4cff848a092410a942899f7016c8864cf981d207c267bc1d52d6101ee160807a99b316ac2fa4cbd854a5aca64ac2f50d064bea5dbc1df0ef6508a5dac42d084e26c25d6c2f704e12e161e5855b2db12a263cc82d094f705142be93349463177c2c684b3086612124f4d5a10ed1277e27495f6937f0bfc25986f8936f16eca5a49698d360efa478c9db014521362d891008f2f17e4301884c84af073c1d4804b0fea1fc48bb91650f2e22d412688f104ae180c358863e92cf4384a7045658b6215924a5c6ad103924de1728262926713a439e855b0ece463c47d88f91206220444488b324d6437c29d84f30bbe012c0e7813501ee1f5c90f4921865a0dfc9fa94f0922f1d04484c6ad2afa570208dd6870236148247fc3d50a3d23de2bc930491eb1dfc87286f491df17e43f186f08caf16b42c1865691d317e4b4f48d98952030a454c3cb2b0e579c30f4867aaee165a0fdc1fb257121661d0948e9093212467c86b719f9212635486ad19ed210e67d8d010d4e33fa420c37b0d19138e35484e328d12096345868505ea1ba240ed4410de1202e356826a9013022c8c448058d5a558c884863e90035914338c27105ee0dfa323c29b04490dae1b5836d05ee191a195c437065619c23f7c5f906951fa634990b485471a4415147e391ca231cb4f47df87da15323e6c493097d0f3e02483cf10a6026a3e5c5f70e1a50cc34347a386e64fda3ccc24504921a6c8d94793a12a49423adc4e90e7a446a381c49311d11bf60e781f08d971bf43bb46c38c9a53f2360c7550dba1e1a35fcea508c63a8a060c6a91ccd02de2ae888f112221543fa83f1018202dc0f846bd893e176429583f1137e157233fc8570f620fc405b80788cef153c21884a508a919164e69183137518a69249139246d186608a87d48ba7126c9d44549838a01540e1454580b6015c0e34543a5ae275a2a0c3cb2d1914f62f984a70a9111e63e6903506fd11c66628ce488831a4ca5f414d8c2e0532202c69b1ad10fe634a8295059d0f6e25b86f087870f0c22d4393917220bca35862087231b1c3c443658d8a1aea1adc6cb24b50d2e1e5861e85e30d6c178873d0e7e1cdc8d7834b0f110d8627f84050a990bc6178835b8e723052178c2f106b6) (ReplayFast.packedGroup 6 0x4d8c097814b2585326e64d8cbaa2b713f40d151518e6a13dc397514d83220d540cc514b899a13840714c758b2e1dcc397436d831605cc1b6422b845631d28a1ca590ab229721d0c3a101c516be1cb839901c50f9e2d783e70a42147c1ec813e87cf16bc27c8ddd027e0f9c293514185963c0c166513f8276450a89ed6c90a413c1e39c85b721c53b2694681968d831b047648f06a273080c0614f078b0651ec7198f068d67168435946df8b5a160c5ac947b1c651b7636f86dd01c544be1c587ca9f873f0c83a5129825e14924c3c5b3130d449e05685b3038925ae2d9896a8dab1b5436b80e2a23713c49505115859a433c78140d992d21cd42d880d892cf15644b3506fad761e22733c8b7119a399a783d6e501c53abe27896f891b323643c342ad8eb20ab271bd06f1c6e118c2308f069c6f41742338f0a896b12d4757846108ce38da837cf0d20de119482f510d87365422876c1450b6207fc2bc81c90bea2bc45ab49bf937e26c2874c74d11b2581a870c2930d15437e0f58550a1930b2c16790a581fe0c7a28ec1e92cb1006e00d851ca13f006c8704fe980363fa27e4c01b1f91236600d88d89703006c5c04cfb803633ea09fc01b027d3b3600d8ecc8f27006c3c95095803651e21adc01b06b5424600d916a8027006c0094ff380363fca05ec01b0179030e00d80c29acf006c6b34a9b80362a6a840c01b262540ae00d96629fa7006c9834fbd80364fb2792c01b1e492d3e00d8b4e98a3006c6284ad380362b4a221c01b08850cc600d83309f6f006cb274f7d8036595a7b9c01b289d3d4600d94668f8f006c3e34f4f80364e7a78cc01b277d39de00d90ec9ce3006c8f24e5180364b8a071c01b01c538ce00d90a48073006c01c4ddd8036427a64bc6c726021c8c3c34b5388c2438a4d5c8c52d3d269646788c4934306a4ad8499b8da657e24c9c6bf2601259e2da8966931b43243f48944930f006c056937313622d8c78c81c693031c4c1a548bf866e23b2387c3cb170a1c3438788bf0c3d25e6ad7931a92e308cc7a8496b815a2d8c0e3843329fd258635080ad059d255618b80ff0389249621b934c923312dc8374909879610dcb3f934c911300ccb47483fab5e574a41ec29523d605523d4c72d16a509ae1e5826a8f2f1684363868f26121e1a35fc01b21291ace00d941d11b21e1a300c6d30d7517261ce86db0f11160600d956526320a447e4457586a6591229cc01b0d2a3b5c14a81550d121caca7480bc89e70424a8d44b58d7e38ca220d069201e18e483d44358e5a37721b3c5592d950d7613a8d0e84af1a8422b420d84aa20f206cd3530145035e2d1933c8193124c1f840b38b121152039c69f077d01c62da955e80df02b41ae406d816601e2031d13d19ed00ae3d4926a805301cc7eb401b80c600ac06c80c900e201b400d802900de26943338925063e09244fb406f81ae264c03189a100560364064807100de01b400d80290ec2249418f866b2c0227dc48088f904862324650820d12c20d9ca56838b2ac626aa106c06313425a84308899a81b71cfcaab40d780c60364064801b0052196c492831f049200ac038806d13ed01ce31c8fde805700ac4d080638cbe264c33489a50cca24944c68fb72c4100ae492802b0dda0364064831f00e62694abf897901ae261c2ac806300e201b464b40d7aafe25e403989a501b21bb4064831f005601c403680d712e2155c2c18c9681af035c4d58073134a55fc4bc873d0eca24043d385a90aea17b425986f10d4a1e1c392844080c715f44c389a512f21cf43b2855911f2222448088c911f6220448c806312e213a488d918f21be438c29d853909e6073c07b84b504ae07ba039c02b01b21bb4064831f0cce01c4036801b005209247db8fd31ce209e47de402b8056269449280730cce2632039c073132617e401589a501ae26acb0386a512aa554c45b88c32d3e10d2039c02b0cc22692015c0d7135600ac4c980731336036c352946e80e701cc038860f02331b4caf240db8056264c32d898d124a01cc03785fb2c2201c4037806d0e7a42ccaab827b04ea39dc29a8e508057035c4d5873b0eca23ec44081190d4a1a9c4cd820d130e46bc3c389790e4a16042c186a501ae26ac3c3878d0e4a46bc4bc80db005657644b5844112e2561c4c688df125a0dec35984548b03154c2ab8971088316a4a6e943e841b08342a98559275e25e2106c1190d4e266c35884a30d4a1cec039806f2a9625e42da85bd130208342208729264908363b2890311662464031896b27c212dc8a493b6823301cc03796110232156410641198c62046439d876512021e9c47d88810b02083610689868b031bb406c80db0dca0f6c2da896b13024c9427b897121be0f1cae890e882331cec3b289010f4e232447d8881123201cc03780632a9625e4106898707b616d42ac896b130220fc4b8926b21be012c2c0818b023210a47a74119a1be14d408c863d0c021e5a2c0c07300de1722106c07300de552c4bc873b0eca24043d388fb110201b42c186f1096610c42f683c70b5225c42ab90de81af035c10691150ae225e2106c779275e083206bc0d712f215a49d740d78b06449c8868581134a1bb43bc80db01b201cc037890901ae18c435686e90b93424429a8f7c81af17242e5873913263dcc35280d69ee7264c3b389010f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c39f876511f6233c45c8439129e14fc40bc5fb17061ae640b941e8a7f1a8460b8b07181510e62b386b917d9064e0c98a9500e106b69e282690d71064e051819300e2159c39f853f0eca2b5432d88f90872156c58d81ad183110e648088c9087114fe39f853f0eca17ec47d88b90d72156c1a58bd88d7343c458a41938326028a28cc69f295506b62ff961d09d630220c9c071035a2b5439f87631202232421c85190326302427586b883271cfc3b18901119210e40c98b1317ae0c9427594cd0cb62f72235d2671ce25b6c07141938e7e1d8c48188b31202232447d886b053e1d842b8865b06ea3cc43328193064a0cec0998fdb0c5a418428694cd185e30349f084b72abe10dc0e9925708d5146647d8881105e04bc09e81430a3243f41e38ad51632261498a90811d7d2b5634f8ad48873159c21c41ad814601c45b2873f0ec6240c45989010f4e2e1460b898f13162fb45ed8b1d1882309c1ed93e1096e4edcae281ac98830c944c8873f0ec623ec4408c41025e470460584eb299a197c6114c41a1fa253c6054b858e7e1d8c47d88b917092d962b380709693310c2ac8c40967b1a7c5b34b0589d22c1259dc55303fe4d72586cb49166e156459d4acb828a47320c9c1931645223621b846c8bcb2b2c81a45798bf6187c44687a083272864b508b1e80e301c439f876511f622040c985e50af11aae11389be8bcb16b40ff87610b0646e4399812f24d62c5c1c49175156515e62bc873322ea59a22bcc5ad14f5064e03885ad03fe1cfc3b288fb117222642bc85e50d56070c9be87610b06064a355c73f0eca23ec4678881117204bc8de926b0bf651a4a0f83cb17aa205c87145e580e21cfc3b288fb117222642bc8bed0e7e1d9447d88b9283e22048b48b148af316b40ff88f7028a15e4a2684e70392070c5ab819b078e51a460590a917b612045ac41ad8d5603d42f24071835a48cc0388beb17f613a435ccb1b064a533432d8c1880e306b4038873f24660c343b1890311661ae40518b0d261a4dca038c1ad24661ae439f830d0ec6028c59e807112fa2c5c19291c115965334499c65b17fd01c6274865b12660c9403894cd17b924ce4ac89330b6a470458c40718cb61cfc3b1890311660c94a6689970cca4704617807118192cf647d889917ce25d48e08be90b6a34ea35cc73f061a1d8c48088c911f622040978143027a028c21c936b223225f458b83c721023afc8b644398cca2fcc51a865b2d422fba0d6d233035a1cfc186876311f6233c45c8beb182e25e42fd9469283e2f641e382270d7106b639f9233035a0c34051876311f6233c5b280ad0d422fb45fe84e9167906b690e9233061a1cfc3b188fb1132474c0d6899117fa2f6c8e0922c835b1cfc3b188fb110222e42fd941f035a0cec21c924517ce25d427891c117d14876097873f24660c343b188fb110222e48de921d283d49163b188fb110225e49358bd4a4671cfc91995d4a4774c6c919d631078e3bd445c889928d211ecb1b8bdb182e2ff4916d4391815451e1c48b16a1c72c5c1c48ab2924b0f2c4924b6396c62bfa2f2c5e521c6074c8a35227860a2aca912c06f09e62582910d54729fa1c2a0a0c1490282420290fc255163d2e16a3483c70bf61cfc2b2921f240a2c6c5898b851629487e51a897914651b46368942f04622a4a90ed169035b2c5c58981ad162945a6119833b146a49ac51b49bf937e01ba55ec6a9157a55d4b1f91690de146de2d691b6a41358d46174b65ad4617ec5b28817844e0f1c40b52078142038a35cc81703550fbe2ff86b907de18f28fecddd052252924e8c0e713a146de3ab91b6a3f71d5c46c4581a8861602387c55b0e1d26362d9898c9f8303e47e04ccb8e7a332a65ec0e71979478e07b91e283e703dc0f9470381de1c0a8f9c5a726713efe1db8fbe863b0bb418e401f806a007a776c0891dd904961af81249d9f0b6c7674a9b811e2a6a4e8c04913a147be0ec923aa3d703d4b5f402d83a600b28f2c49f2e99097e13b825ea3c7124c92f41f383a607ca8ebc2791f6100963a88024a057595481551d3835656925b1c389154d205e4b0881716c507860f08e50a3a30ee402e83eaa39f0e7c1ce8f18a06b40d45f351cd8b0607fc2d691b8940b281450c51c7a6562c7a4b5c3c712d547062d39339014e16028dfd0fd268a4884a0551bd97fa49ac5f651bb8d52366a8dcc19326fa070a190c2c1064146de2b488d8a31b0a441124ba58eaa1aca5d1cba3231a2e925d1c55b0ab22e8a5a4c55b0aae2d228d1c5712c11467e3548cea993747c4b4b48ff8afa14842be88ff027d326687e926b1931324e6498c9aa32b016c0e0519383d61e2a8c7d4e7228146362ab8baea31739c415a94e8993b27fc2cd415d88060574aa5422babf608aa5ddc73f2c350a8615085b719392e9e5dd855b174d2eae5df855b17552ede2518bb6a313016c01c518589662d628c1d7310f0d460646f92550db211528bdc05700b607228bccb4f039145d634f89e4a2e30cb4b1a516f8012237a8b6c76711f6220441795db0679283e1c48a0e86370374065831aa2d703842035143819a03842724a6994d2450a642c7330c123212624c55b0aae3122144d3f505110c361868bfb0aae2faa8b1c5b519b52bc62d48735028a07fc2bc8b570bea535457881c88f5b13a42dd87ad26c2) (ReplayFast.packedGroup 6 0x24841a885ae990b029c0a18c8883932d9c2d68a990e664d3c642412d8b5a07fc09690a704a242040a181c8a14f1a7c19683e51ee64204864918c825b0cb40d2813d02ae429c09650d581da4352642c32d190907260e181c9034a029c8404c8597121da4634c8f9194223ec467887f2c6a471a531c32d0c121ccc6428c690c120a8c4de8691065a45bc10d8a62a3a71a94b0651cd8eb247061cd906e865f321430489bd0e660cbc73751bd87362482197c32f1ee529f61488fbd14fa182c12842e38e520b8a8dcc4270c5d467e2118250a30302bc0cc5149853629f2531c26516c929265248a6298a30a0c7ac4a99805618443b0837511be45245024a7d87ca0f5c7de41198c12460408c4a7394fa12dc5294a5d85363142524c8fb110229248ba8a5d233229ca506c8fb110229248cf8a99071245d4506519f91f622049da9175144d05062d88251028253b25b3c69116cd466e7db96d6a2eb24043d388fb10d645d2633c9ff18cd461632d8a24949329248cc8a4ca2eb11a41ed843322e943269fa826521914606325854f125945d6352892ca2df191c7b95169a7ea4bca8adc6090d221994211842706322c149fa828904ca45ba8a4c2a30cca109c18c89f69c07032cb3e4225844a1cba069c093011e031c0698e02844b08946ee43a3937a1b621d0c3a3074144668a195b4a1ef11140714e679cce507a878cbe3186e10dc60946d98db61b64071432180ae0c82235c69b08d5437e2ff86a7086e40a2855ca3d146628ec3878a34a06b1a3c9fc4fdb8d4e10dc25b9028934b10dc4d24fbb8bf247a24d2d453134a5a827bdc4e90aaa55824d5c5fb2b3626aa7afce330be93afe75f8c549e6b3cd45d44f3bab2231f279acbb10aaa2ef2798ca6914fe29bc2aa8a649d7f15546264c7998f20f2c62a4e7b88863cea737c4fd21ed122ea41848a9887310c63048d98b06236269dd181076a4952442c3cb110933461f180d6998f1a1c344861508a9331622786d90d093306603855717ed32962fc863e974f1cec39f8ba6991f1a4c8554c8babda1adcacd890e86230ff41884c8786fe53a41d2467b8c2e1afc33d8093160d320ea218fc90b31114e0d485a70a06114c2ce4c8181c2334233cc679190632024fac2a52a291a0606680cf0dd119ee37086bf0d0219ec0698ca48cf3323c6438c8a85430a8433c494d929a337a4eec3bb07f620922a8c3fd0aa1272e8cd8cc0938327044e589f50aaa2772656c7270e5a437a2a0c4eb0a81252e3a0894a98d331a45c04ca58c2a2c1c86886e898b71a9c8cf4c4387963232150c2a1198e16d465646798542336a238c6790ecd051e6628471028e16d465c4bc38cf21d922a8cbc30aa13106231863918b52f0e0b68546970b15ac6528f3491bf591436188de942b5ce472f80e71e19284e5098a0d141257c450a4b6580121a1a59fcb07217a002430a90d0960f1a1c34480950d7d2c1658294b91cde09e47e84b05a00239ec7dd42a99f6a3be41548ff69597415c7b6834520212a56233924c937f5154a0f499f807e00f4002499994aa10dc53b47e385de1b9235ccf6f1ed21bbc7af45ab8fc60f6a2b6d6230ec910e645c88cf28d22cfc110407197b20f2c5f5402b805601c45cb41ad8d521adc5e14071835a01c40158b3d16c506b601580710d7206b45ca8b6308721ce4b24856d0b562e720d6d405172a26648db8b8b173a1ce40d64999933223ecb24876493332e5445c8b8b04d22e3235cc0710ec2159c56540718d722664038869d0056028c5c9899f171a253c5838b90933f2e4c34e8b8f160a2e3235cc9990056267c35c499988f601c235cc07100561da447d88cf11722e5405185fb0d7251a2038c999005601c44cfcb930ab62e32038c02b172600ac0388769120622cc48087a712be258c5c585b90cca2e624ccd63700e300ac5c58b9517261c3c5c68567171e59242ac923a805700ac038887e92d716842f741938e26145a015c0710e7e25ac61a802b0ace2fc40c981ff13324dcc590812f0eca0c9447d8901105e22043d3894f067a303c11384eb2b9a26fa4ccc071032616b4015899f0ada47ec61c896b186a1cfc4cc876512021e9c32d8c2d230a582a4ccc0710056159c5f88bdf184a0f2c038873f16421d9447d88b9130326047bd419380e225ac61a802b0ace2fc460d855b0e7e1d8c47d89010f4e26644ce8903116616e45ef86a1015a57dc38981930a7e30920c9c8b9267e064c31045b9896e0f6c9f0955f0df2571416d81d3229100ae038873f180216e460d81ff152a4dcc09781450eca00ac5f84a9580e230042dc8c1b167a01c45ef8c010b72306c39f8761184a2b2c5f889df8aae25e22dcc07112d630d44ce89990e7e15643b1890112061e9c45985b917be1a8405689df08f62fc22dcd3e1096e557c1ed81d30df216e416d914892d7504c0388a950ace2fc434d899f0e7e306c2ad876311f622e44b58bdf015a4cecafb8c250e2613ac607915b257a39c4a24806e952b01c460094130d3601c439f8c1b0ab21d8c4b58bdf015a25a44ef8bf092d701c460d896917e21c3c3328c248d5743f48cc812f12d516ae2d586a121565bb48fd46a38126023c16744398eca23ec46788b9102d064e1e386aa80e3064c03884390b661a8a21cc439014514fe2d989388873064c2d98939032601c42d986a300e2)) (q (ReplayFast.packedGroup 6 0xacad58f58a43b2efc4905215984e28f41828ab89d7f3afc623521180d6023424c917ca4130b5c13a94eaa3f3119c8efc7c510fa1efc4289177075209343e683d10c621bb4a9746d18da250bc58e822f1571324e174952a95e31cd42d88c9315e257f28e9c2331481324e39a85b126a511d623a8c9319554736332824495cf2d541c48ae6a38313a48b951b9a65a1cac0aa46b3a6161aca111c5fb2152088c44d519f835252bc390838489c70f2c271518d856a0912861c46721860932867c8fb11f222646508e2aa08f03ac4244491892211844834f658fb6215429a849f2a1a53e24e5c04300f25bc40778fa69113222486744759926272a239c47308e93d868238f650a563d828bcc1e52a11456e06e915aa2df0ef48c1515b81960c7a8a4c5311cb5441e51b90f7a44e300a85fc0e123bd429eb229547059142069a08380a053520c22a45239bba148a7fac2ed21f13efe5d694fd21f13ef63a9876e9e1f01940358e969d8b128c250906a9cd712a4374451b8a363efc21846eb8d061baa6b0c06904160b744044cf1a4ee063a1f4c72907d23772668c5b7220e43f2402c741100932662da923898931d4caa84a31878e28c2473c8e727ce0be487c428984260a225d5c6ad19e12cfe96f8b3e95af169c0d4838515ae48520e5c4e3039640a254ec96100de0f1c17495b5136128469f58a9c87232eac1c88a10975708c411a8a26829316c40a48f010a4911162228484974705241f1852496ff05246684b71960e47025b5cb6b29762d0a5a4cc6307963242583c32d07364bfa56ecd611fdd25566248b489037570c58c47058e7257aa368c61b0da1191e583868b095a030a26dc4ff0071135e14894e6899358c477a8b7f07aa1ca449044498e4227921efc0dd01be1baa1e9c0931cd5057601585b302ba0f4c0568ed7027653521e9c02b02ba0f4c26484db07be007422443df87be4992224c4db09ae16cc37f87050e3a11240fb8fbc87bf206c39091ce87a70574a0983d287b31a4ca1283d915bd0f4e015815d12aa00741ef869317460f4a1efc60f263a1b1463984491e3a11145a743d38c36091400e802b07be0f4c7928adf1f6e2eb432343df80563fac3b0837521ee23e41ef8dfb1319255634985b3206a4994984881b0e3a4a742f185c906f62552224c5b316e10f6634983d9089212121efcb5507120f7c56e4ba78b6602a4ab94ba38b6602a4a7a415d82ba13440ae8ba303fe33625d1c58302b92d1e0d283848da7112401c44d5815a1a4c2d9922512c201bc9b981c5051e0a4cada811d063e50dca40848c82bb11ec01584d517461d9447d88b902ba02b434983f91dae089c3138621078e17dc76289b089ab05743b08375015a0a7c22f90bf176a3c3c9268e9a82bb057423d914882bb11ec0158feb2a8600ac307869324c61da447d88810b66338cb34933f078e135484081f702ba06844ee8ff50386429c09786a50da632645a38b4097471a4c39c873f174e2e8c5558baaa293338c2ad966896e33fd44ee90a687a711241e986152cf127a61e389e889ab13545b85105882e19524eec1a5027a070a1ffc3ff13b943de88f87690eca1cfc5d550c9977e33ea85fc423085226c269fcd2111e634fa853d51327360a6c01c50818daa3ef27fac1432a0d0f7e90883de9f7b1a4c9cd86851e3a43da5dfc0372b252ece48188b312021e9c47d886b25f216e256fcadf1f792eae5df8bab0ab249845d94fb1852a53549908721190d3d2614a8c8695bf0a6c8154ad7886658aa555c60f0da65b7420196452bc90f7e5758aab15ae3abc56f40ab81560f7c9444e2bad9a474ca2b4d4d852a1aec36b8c8686d74db41b588b69a771a9435d4ccb8866515a662c3e30a4d2dbe12a8b6e9913170c6a64c858e7a277a28bc3cb0a2d320e35688e898d316242a74bb78aae299a323c6170c8d2cae2d38c8287df1d1c1f74a6384f2298a524c69114912ca630a8cc495f714a466547ad8e861eb2550d2ab22f12a6e1738bb6953303dc85f4a7d83aa4412531c4931f6129260708e2a936f1d0c4db407b890e01ea506c0ff153526066908deb04f636da490c1551e7e115229ec29502b50cc645c83308a0308cca54445195f651a21f2c7350b624d221c8c23315410cc61e58980865f0f2c31342518302149a0b1c45113fd05063b0866a825b196c197812d07c2509c0a0412d865e2a64128832f153231b41988553025a1994853830d0ebe058c280854a86630cbc54c8c6d06620e6cad48a7d07ca3212198c32f15320cc41284351986a482461e425184a21ca4636832d190a4ee4840433195320cbc6368665214e06941e38611025a2b54370832d0ed223ec440813d23f2139c3948511233e19e45948ff506763d22197c32f07c20a8c1a8432f825a0cbc15180a2865f04b40518a99072204b4198832f1a7626f41cd9148865f0cbc186433195320e443ac873307ca0f5c4de83310c121cbc27386650632108c34891b9078e04b43b488fb110214f469d93f50a222c14524453d8722268454c4391825a028c33283e5072204b454c8a6306190e46348812d0cca0f1c54c87330ed2456ca578a0c86a304b405141c98eb20e42030c0a700c104b60968a9916ce2cac8e6412d8392501454c8b2b025907265b381c91532154c1a88a750eca0cb46348b8886a307fc00e815f0a7a) (q (ReplayFast.packedGroup 6 0x402c231926121aa0c04a384017820639d401e81091ff6049c158900d092a039400b84bd28e221d44fb87bd11b60a7c1529258802f04247fd81031cea0ac48068495019e117c2338649200e3fdc1da949108ae19b400b84791031005e15282d5076a01ac1439383040a005c7da8ff30a0a174c82381d903ba3e1c0918f5a8ba745dc1f885352566102e0b38f5a813f021c03582b1201a125407281d3013e00b48be887308f212f473a84670557109c803409f824e0ac48068495055639d40828ffb05b20b548028ff7081621d443187bd013e402c1d684630ba647d204fc2b1201a039406686830c92393c7da92fb053e027a324c45f08ce3b541da900688170ac480680e51b8212f4261845f08c61bb4324900a8557049c158900d092a039401e84790f7e21dc25e845f08c6119c8059007076a3b547fb82ab0131049e158900d092a039480981271ff6041473a840b2016118c4fd84bc8817404c0938ffb020a39d40848fa500d60ac4806840b0d6a24144fdc47910ed1ad60938ffb02123e940e981051cea0ac4806849501ca033c35886b52186401c23c8877114a12f42e8845f0b12524223cc7b31b01102e73a8fa5010e0ac4806802d0f5e3602093c08700d60ac480682db0dde3f0454c88771f4a02963d9810324890166090900900d64044158900d01fe03f47fd8fa5014a402c046805920260b6c3778a9880b3402c1d680fd1f4a03fc7fd80fb1cea01ac158900d20221a940938059200d049e24a804309221184a38887710ea049c13d885110c60b541e88e671b0d016680583ad01fa3e940e980ff1ff601ac158900d092a039402c8ff7109245dc1f8852b0846403a02cc05901fa3e9407f80fb0562403420584790576547a23cce7513ee4b4c7da440b83a6039491f87b4814b03f47d281d301fe3fec03582b1201a125407280a50f5e1ee43d9885510fa212420584bd1f823fdc1d3845f1daa404a052c0fd1f4a074c07f8ffb00d60ac4806849501ca370405284bd09863f0422f86ed202619247fb884908f245dc20546499daa4b64324948288f303f47d280fb23ce39d2205c2b1201a03fc7fd8fc12026125407284bd08be51f426186ed01fa3e940e980fb1cea033c0658dc107e2237429485350c623d6c96c86811fee1de46c788a70ba2162487784550e5e00d43ac8164814b03f47d280fb1cea0ac480680e510ee45dc92f80ff1ff603ec73a82b1201a033c6e082d905b60b5480290131fee1a0c0528457074e520c46e87850c6211e2052c0ff1ff60b547fb82db202603ec73a82b1014a4032090c2b1201a404424a926b1d02402c1dd81211df203ec07f8e751ff60b6c16a8e6f20263fdc43b8ed50f660296052847d192a401c4fb829c824340449358e8120160ac4806849502421efc3e287b310fa39bc7fd810524890486808926b1d02402c1dd80c7081639d408281031ff63e9416d82d520263fdc76a868308be436472789fb0b4a3ed47938121042a4622205ce8120160ac4806849524ea3fec084840aa4eb0eec16d82d51cde404c7fb88771daa1ecc22f8d7f0602236a205c2b1201a12540728fa51b021ed43dc87f710fa12f42339007081627348074e818562403424a927510ee21d43d988631d023fec07f8105248a3be2740c2b1201a0b6416a90051fee498c740858b23e949d6158900d01ca12f42309262a4d70ac48069011092a122477c80fb01fe03f473a8ffb24d639bc805840d0922401a935ce751f4a0ac480680e524bd39be158900d01ca12f422f8e6ea4bf019443b88730f6600b400180789cdf153c158900d01ca37042618fc10dda404c325947d2c0639bc340448985624034808849501ca021c2448f5b00ce077445a87d110e622ac25e845f08ce118c803900b0a9e16242e7852d24b7102c8074489810e0ac48069011092a039406780cd018e496c7d281032e4e39d4032925f1da603447c390051cea00f47fd82b1201a03946c087b10f7a12242339263881a401a930ce75007a01947fd80870562403424a80e508c6435425e82a510e63fdc76980d11f0e0dec802525b810e0ac48069011092a497c92d802ca4bf0ac480680e50f5e21cc25e8467200e103c93f8e74a4b701940418e74a47705dc7ad42b181ca04040838ef91cea00f41588078a41b54747fb4cbd881a4022158c7b10f7a48ec80981071cea040477c803d021a3fec07282b10132483465e829f1f6a496664a8ff68563402c91c82b1201e1ebc42a89d7249f14ac80842b182163e940808ef9021a3fec1588f270822493a8fac37b1f0d0ac63d887bd056247d2928c1d32021493e80487af20223d940b68f5aa49b10a480752459b0239d291dc10d1ff60b6c0838e7500ca040477c803d010e042c7d280e513761ebc80884a303a622d291cc4132011122604e82a506f63fda0e5c5fb015a122425981ca96db1cc44784a9d83522db2374cfeb0145187e310861f044e2a721d1c6e907461b92919d5450d961c1c5d38992910f0a3416641938c4a221c0c9522d8e861aa4af4514581de4512913c7490e822f42825d023209609e4759517b8a5645ea1b7c5bb06de366a8bdc9eb10b6224c2b04c9989e2326262ec08b24e92dd662e8c612b82318a551caa32d6d2bd68bd824295472bd45ba931715452bd65408b7515e9489627885c325410dae35b836a9eb3) (ReplayFast.packedGroup 6 0x152024c04901ce03a40658e7480930004024900f01fe3d6c0c185d51cea3c4c80685eb1f4a1bf423c87f481ff05b4024c0491eb603fc1588f87000217546c087b50fee33e40f940ff80923d6c0d78fa502d20c0473a40638fee49440f84049809214b4808405583fe3e92024c04900c6216c3e080552362026c804900d08be1194805854f0b1203fc7c381d503e903fe0d790111f4a191407f40638002175486987f719ee1bf435a8f8680ab27ac80840019b820004031847300a903466c080e7250901560008063094a005c27280551df210b43848e751ff603444794329961a2daa02ac00100c6129402a406380c60ca40b6c16d201d015602a8483037e10fa194c06302d239d48058001082640241948ef9249e03ea194c2a7200e018c0b48e7503763e94180c64520210abe16980e280c7402c0008f5b0852104c216900f201239d429882a7200e010c4e88ef9037606d47d28f8700c626ea153c41f000105fe42a87db07e200540a74001a0220a9c803817f201e40340008f5b02d239d41808fa5055e14ac65e43018002102a157c9cd0fee430465e4001a01a05fc80782a7200e0abc0008e74855f40341539007081e402418080ca800332f407981dd00023d948f042a782fe403c8069011055e3e941538f5b02d2191473a42a781ee12542eb82a71f0e045c8cb42a7836a0a9c77c42af855e40440bf900f201a059c7ad8ed121a61ed4b78817b1ce905fe093842302da3d6c0bf8fa5201a060c73a849301ee401c02196f107523ff43d787b10f661f6c7898ef9097e1c0c2998537039e019407b8089022e454c3ca83290c0623b48f4883b22c20d22180c0f70bb63d943f886fc85bf101491e42b182d239d2157c1af1f0d07ce0b38fa4823f5bc423083ab109e1ec207fc4151ce903eeb858d8081a30a7c15791cd1f69032e0bd8fa4818f0bbc25691fe817f503486440a581da5a4404d409d82e63d6a02cc467079d005e00b8ef901f639d407f8ffb202202747d282b1201a039405280591fed02960e985db092a48fc6c74059802e3be407d8e7500ca03fc7fd9011013a3e940e982b1201a176c24a80590e561c9c39680e51b8224741bb8f87200a0224b544017a02202747d281d3056240342ed849501ca005c25e923f10f1005e158900d08ce401c00b82b1201a033c22f84632922402a04ed011019e032c0668e5102123be47fd80bf1e4e02943f5809d0ba63e1c0ec921a813b02943df80cb019a033c7288ef9020639d401e80170562403407292b115d20274803900b08be5242052c0cb019a033c72880a51df102fe06580cd019e394477c81031cea00f480880590e4e1cb4158900d018e370408f81af1f0e076405f80d1042e33ec1d382490486186c316829f200e119c958885307a1034606580cd019e394477c8087020639d401e81091ff60ac48069011092a03944fb8fb51afe285415787b105b60b543de90131fee2ba404e8649201502fe0848ffb019603340678e511df2040c73a82b1201a016c02e89f71f6a401c6bf82af013f468495840178b120ac48069011092a03940688ef903e63e9408181091cea3fec00b85d7201e027c0b98f5b05be5ab405f8f8685bf00f403280870fd645543d987c1018a35fc1808098817f04247fd81031cea174c479409f813e402480882b1201a175c807805903b207740ef8f871eb640141af937e802f07cc7d281090206034477c901105be02fc24492612012005c80542df81ca0ac48069011092a034477c81f31f4a040c73a81091ff61744153900700b2173c29482df1eb6049480282d90a09174601e88a51146229c3d987bd10f235fc04c8305098507ce0688ef905624034808849500b203942ed81d303e6401443a8f5b054e401c43282dfa02214d4296925b20110a9e23382a7236107ce80881d3056240342ed80d11df203940f8901103a60ac480685db010e125407287f10ff2228443e85d1120a12f43bc877b0dda118c809943b20161a0c16f8489116a03f6035900881a30ac48069011092a016407280fb01fe03f473a8ffb1f4a01942ed886310ea401416c81f30fe2034495c898890eb074c092852910cb173c45587f903e1218e158900d202203f47d285db01f639d40728f5b0dfa1fd43f887b31eca272c931900890971064804481994063e1a2e9c0590e561c9c3968dc1054a174a35ac1af1f49174e48e8ff68a0b39d401e808700b2039472f89f7042e4e2225fc1b51f0d10fe6e08776887b05a47ad40598562403480880590bae403c04f8127882e402204fc0cb019a033c158900d2022176c7d28e511df2175c807809f08ce048204fc09f2016032c06680cf056240342ed8fa51ca23be404381031cea01940848ffb092a049c14f82af054a3ed47fb8c9525f6404c33682db0dde3b3c8ae85c1246221ea093c0cb019a033c158900d0bb63e947288ef9020639d401e806502123fec2eb900f092a039446d87bf0f8a45dc3d9887d1afe12fc18188030b7a3614090c423200d027e158900d0bb63e940848ffb019603340678e511df2040c73a8495075a118c04f8ae90f7e1eec8bb884b13ae16d421e409f8562403423180e5019a0a7c15782a51f6a3fdc97d866d087e219442587b310e635fc18284be80b30ac48069011092a048480480591df2027c7d28103021239d47fd803d002e)))) (q (q (ReplayFast.packedGroup 6 0x3dc005900b09360004793805520120274803804b075611840f984bd1cea21dc20c885112ba403a04eccbd00ab0054808900d03a6002c80583ad00aa401c211900f0a56032442d87f724910156005900b075a404400a900d0bb603dc24d846103e612f473a8877015e45dc0644015a022074c005900b00023c9c02a90070096027400a842b082239d480480ef00f21ecc9084015a01e002c805808d00aa401c808849b03a6027400a8e7500023c9c28783ab082a1af480440af83ea404204ec09d2022104c804852b2499027605a809d1cea00047938055200e012c005900b2022126c03c87af0f6a2154449925d2012104480785d9272d0276005900b00aa401c1d5901100023c9c20a842b201242d48074055819640440e980011e4e17640b6803f03a9005603280ef22b20122005c0551f4a027480680f72022074c2ed81f1002a401c00587f50f665bc473a884b002a401c3fa87b32de239d48bb901103ea361204ec4290015015600584290016403402a812680c7162422e4055801602740058063002a401c02a8e752de21ebc3ed80a5a9f24042031c0011e4e044c04e40558312002a00bc49329f214d43f2885f24b90056211800b802e0154005840f200d002e02a83bb0956005c0058f87202207640008f27022a005477c900f246e1f4c3ed87e713e6067c7ad858908aa11dc806862900c50156808900f2012005c0008f2700163e1c08a82a70555005e808800b1f0e005477c900f0866005c6e08e7500aa02bc07880ef201a3fec7d284a508ee104c80481bd05621c1cb7f405982de39d2027cfb70709002e8088059201a005477c900f0866000479385d7015e06c47d281d3014a03dc0f887f50fe21fe48b2889110fa27cc7ad81e70246002c803847d120a013c25580fd018d013e04a801701c6013c22b400b81ee175c0e981f10ff221f43fa88910fae1fc404a843300023c9c00b9237120a002c00680c7055e00b2057ce7501e6015202cc0590b2a068c00b909100b2005477c901108ee12948078095086606c40d38fa503a6029422b804f1cea03bc02a404f8cda0b4c02780af00720a7c14782051db63fdc1438b3103dd02962ec80011e4e0e9c1da83bb200e4024287852b016d016600a8ef9202211dc252900f00023c9ca49854f08aa06c48039009074e42d47d240158866005402c9010802b10b400a40599cea039c02ad00f201602540008f271cea00fc032801700aa40342eb849500f24a0c3d787b50f7221543ed8861112621f44f984bd1eb6117c06380a5200e143c4f5855d201214a4ab7854f2c0619b42c493430c62192c02c901301c60b4cac285cb0332271445a40c79142215424a85d7201612ac2569009202614ac88086370d5a03242b086b10eca17341d78ed3199902968078055201a175c73a849500023c9c01f80790f7221f425e845f2922162473a900f201a0004793803f00f21ebc45088550bae1254941840d201214ac06483f70b9e17341d881df100901660008f2703c6079c40c8fa480ab39d420f900f00023c9c01f900700f21ebc42a89eb2471005602a8ffb00b239d400a80a500be18b4479829f054a483202ac059045a0a7c73a8015014a017c0008f27024204547c3809102263d6c005811100aa40340768045002e03446c084630f66402c569821520223fdc24a80ff1f4a031c18e9013200a077c62e40a580b20154052822d91e639d2090c01500aa0004793804500b239d40688d8111e6117c3d8829f226e04dc28480a50c5a092a052c29f012e005c1808acd0551018e0b78fa480b3109c00ad00d200e46c43df87d71e2639d40008f27008a018c80780150a1a016409a884b23621efc42891770f76119c043806b0752361412683d10f221d1c116832722e501660008f27022648ea00ad1b10f7e1f5c076804500b2005409b4063a3621efc3eb80ed0a1e48dc00a805880ab403407680011e4e0114052900f00aa401c28791b100b21efc00a939880ab018c052900f0dda40340008f27008a40442eb849525060152031c0a5201e1bb480680ed00023c9c022900900c63e9480690090926403c37690110bae4a0c2618e7510e63d940b78f5a80c703b42ee84cf00c621e2052c12110961bb480680011e4e0114249835f200e119c052435f884a04868068e751e260482180ce751f6a3fec4fb8a9e81ff176c07f41ef85de3fec07a81ee856300047938115093e14ac8f785892172401c153c9eb167248da0fac52b0a6a48ec8074199881a160c0cc41f3ade24724248419980023c9c0cc8f5b0226401c806900f083639d407987d4833306640b79007201a175400b8e752de21ee443e8491201602541dd84ab2c0647fc325865f2026125c7e089071ff6117c17483192dc2115a0ccc001083606620c1c4132019012602189ba800300042ea80491df206ec0da8fa51f0e0734153900703e6403407b81f10fea1eccb788e7503ea060c80741f58002012477c81f3037616b42a985f483e70a9c80380491df206ec7d281b51f0e073400085d5085a39d402181d581de4a440f8416d884239d202ac40f1ce9012600085d5009239d402a8fa501ff039c6c080630f69032e20e900e80ab07fc0004049819603fc80680010092401c02a8183201e17542079009092610f40e786fd0a6205fc3f840ff80921084803405581d2) (q (ReplayFast.packedGroup 6 0xa7c3b489010f4e05743ac81c9073656a4ad88b230536069424284b307b202a44f49668890b274c37840a98b661a4c242848d0152179a30bc42b0ab60a7c30b85672cd1185eaa6842a8c2b180c1244613a22a0b2a305d1b305a1180e01b86950c2e0a4c2e945fda33600e22f5cb2d0491179e04a86d28ba71a1c751868a8ba339e42ee8e6289af135c05145cf80be014c21844db8802433426d854c8b9b35443bb45cb95522bec65c4595a3f24ac22b6c2131e0515765df8e088ab33ad48128279209914de2ec8adc8a4709c407089fc8a0b5914aa382ca899f1cc43a6916e897f0a441bf42c7858e4712091c12316f1112e84e8ef30ce1064e11983cb067a20cc41a88bd0325029622580a51695112e119844a89230c943a48839118658741a6864109ce052c3ef448984aa0c943a485f90466554c45b88c11072230c4098349069a18fc6ac827d03b60b9c35783090021120e168805319fd11e639392fe88ef0f2cb40851688e7397475c85351d51117673b878a84b32cec18682590055112e1178ad884b30514051855308ba0964225812d0d3e0f84332823f0482271c291445d814611742a98c0112fa2d5c98283c707c637745c182912b521c1222ec5530ab21cf460d90cb16ad112e60b855917f910fe1778ff4887b473c1bf420f841e3a62215c389163510963ba8aec826b06a409a4421a83e2c82075d2db01f203ac71c44198b5a47ea20ad549288e59da207c8c31ab107562f381d4881728d488f88fb11f222e444c8ca10d2a2c54aa9806d0bee1c4c7158be8880b550485342e38e460b8a1ffc09314b90fde2ab875a85c71c74171434f869e45a21eec61507fd0f46307867a879f17e41e59134875f06e476b43ab95b62ef21afc5ff28350a9e0fa82a6864f220444c80d0863b1d345b8430186ea03ea159c39b21f10ac61898886855f0c1452342ab9e5e1db47a042a9869a20e445b42a79d2222e447188b719421ab4ab1880b2b82423c37942a58d5a5862101c2030b062e92101c2030b0625aa101d59f04050a0607393911db1080e1018281054a080ca0e86cf22710a063cb85a105021e1a152c2030f2e16843c582818e4a27fc2cb42038502080ca84866a8407080ca0e85a1054a1e1446c42a583ca0e743c38725283a0a92140c5a10502160c3594281a83a0a043c3878d0e4a0794101839d054b038c2c18d8a8503199439985a1095a4c0c2d089392d361b6c125c02b2c2908b636c899284534b7c85241f591d24d9c74841f383e6126c251908c83e7422c24e909283df182c31741e79faa3f720f1d123235654fa0eac5e916b1072e95d8d88837b179c5ac419fa24611520ccc0450f85060eadb8a8315ee08bc5bb417f954636aa0b6c16d089627fa0b6c5a50d32219a09ac7a9070904a635485b30d42072a093c6d50d75048e5878255144d04861ee812c823f13ac86740ff97062c8207ec38b294503ee12a800081a313ac35540cb8e7615b431f40c9979e2f143538bca818f005454340b5814e0b32057ce9f04f2410a04ed5b91d3d01b62d38a9c800f0c6412286d1088e02bcb0a95a5071202dc7e38375067e19acb1080b50aa601b43138fcb278e549c7f888c1081a109c39e849710263f347348a0507ee03cc13e885d10be0b9489987b9000d01b61c480b700da17f431088c11172204c41088e30df2281413e828104163c4c159406d9f8e0dd419f8da9013a1c3439e8621118222e440988e30de61be4352806d1cd20a0420d808102ea247c063409d9f8e0dd419f8da90eca42ccaab93b7120217ec352809d00da204459091171cd20a0420d808102ea031e50e8613213d02d6721870d0bfa02d49e340b7860a286205acfc70cd63f44a9e955706ea063419f80c6815f1b4422395a52c2a091418c8a05015e02d47e3866b06ea0cfc05b8e431fa254f438685fd031a4f1caab80c780da39a205bcab715821564b4c40b5956e02d42ac8ac10ace43da05ad6211576028c3078ab712861da47218bb30e262abc0ae8feb02522ad4867899b171102be2c196150b5a56943688a052c422a4c888812f238e07fca5992c5156a02dc05a80ae816f0dd40ae9180816b0cb44a486c11586447c1238a2b21ed02be36895a52c2a2a4c4a490ed2cd258848e391110b0609142d683191fa21b0428795211585029650e8231152d02763b288fb11723f1c31390b306ea17f419f806d1cd2063420d81751fa23f342988f5280db18c424b80f31ffa5bc47e687af0ca2453c49b8fb280b31cec91340158d5a1aa4542400b9722303cb508c1080030054931806d201e000479380591cea00fc00a800b2016143c08f818280db105c00a40598836005600a8fa500da05bc73a80011e4e00fc02c809d0016402c80483ad00d600547d2808d1b8203ec4eb867f1df2217c89b81b10f723e1c03e938f022a03c43ca81351ff608a48e28fb500ae24c202cc0151f4a403403680a501e60162052c00b2016027480489d710be1ee400a8fa500da0004793938f00b1027600a8fa500da05cc804924f201d01b680480151f4a3d6c036809d0a620624807409d9eb6002c805900913ae0004793811310b6434c052406d9eb64024005900b00023c9c73a803f013a01b44eb409d9eb6402429a901080db216c42f90d30f7201b48e540558a6201e40bf87ae802b404400a900d0bb6) (ReplayFast.packedGroup 6 0x302cacf804e801730540058c1285531804015400b9632002c51c8be90b0e199c863866118160dcc606823317220c943a491c10911002e58c86610cce1cc437683891472303455a8c0b0b624d24add831d116e230c00542a780323542120c33f04bd02ee17980931ea23b2205cc66b0c5a10c2058c2e906fd02363a6958881172fb45fb891717dd02269b682550551021e1e593472cd5021600182a6804b16cc349853f28a2258409d9232803f3edc8848038801f567c015400d8466290a001c9572aba007c00789a300060234045802511f623e44678ca1010a26b433a899d2b5a0e2c85195630019021601288fb119e226400f800f1346000c0428089011a0cb458395a9134226747ac829113064bdc4ca92e7131e25cc1f48606804b000c0428769223e1d942a989ad0e7a25ec20c85671312156c4b9401f92ae557400189630e7e00ac044808d0eca23ec44c806d13064b9c2c9897309e2159c4bd400f8006003c2d68957003e00ac1c489472692009409d89ad09ba40d2012c0030ef2003c00f802b0b5a3ec200fc957001e16b4042801f0d1e0e244a3934908921c7409d8d891dae4bfc05085ae803f255c0078665131e17540018089011a26741c492f7128e234446a896911fa227c4b9911f25ce1212007c01f004a263c0078956804b089c001812d12ae14fc493822f128d007e4c4801f133a00944c7808711f6226400180850112023405196050a7e25cc09692e7047e09044c18fc92631021e00187690ab609642b38972804b507c9a592f6803f2624001801f131e013c0548947065a072403692ff135a260c1c59596803f255c308955c801f08cc493400d9a762652001c9a70bce000caae895680072db4006808d010e000c0458eff1dda0deca84801e801b003c001800d0112021c2a780b1052a59cc1e1959d08b611644ff80350782037c38c802502ca02e47758ef11dd23bbc00b8ede8173003cb2f844c8163003c001856f034202ec05c80b12cbe116c4ff8025089b2624317861681730de405c965d190102ee043808b06e63bf205cc73108b240a476b87530e9a11fa058c3f90c2255eca3e921c803f000c043808d001e3c544d689830b6e2622007c003010a0224043808b0b4e06a48f9806d1dda07147738291051a2db400f8b4f02861134868400388da02ec05080a7015a0a7c058800f000602e40428089011a022cad886370b02597c7c582bb056e15947c186591f22186c84e8f8904ea08ec3ff88270615159605d846d0b02263c04280a7014218dc0568089011a022cb2f8f8b057e0efc2b24637a65a0a5419a8383073e08b22b2c96d130625cc484899c88db02b42b2869b12d2490c4d6866312da263c044808d010e11b44f18beb25ce0f2c9a3446d930602240468087263e2274437846d079625ca2b2c0ad0b02268c2b28089011a27e44f689b90c6e4be42b388692b1a273a2b2c0bb0b02268c05080a7015a2624042808901161594996869523720a5439583351ad23e341c186471efe176c7c74565811a15944d7935f1365160605385808acb0224046808725e21594434920f13cd19261e881548c5f18dc31789a28c6f02240468087140227b44f092f125fa4672317c08d010e4bc42b28869112e2762314c0a1014e02b403681a1034a0a549e881270c060f4459f4617811a26d44dc89b326be06a44d740bb83721cc405d87768bcf02ec9ab4565811a021c045932325e112164c189ad040626220e6c1cd03a63e62229c72909ee01c627c8920809f01c4027830d08a60574054964b11f612142b28aaf190a2ac22b2c89902ba00ac2b283ff80da0ffc5eb4565913200ac642806d07fe2fa2242c04f08a605745ec8c8517d5013e0ae802b0152013c2648ab6809f16c4229802b0152013c2158ab525de259c0cd910287ff4bbc1ff909a88a701c401580a91566114c0368bf888a701c40ae8bd50b12114c1868be70bca537cb25445380e205740548ab3099200aa215c02b02ba1322027d427009d102e578800687ff066c21991b887b31c3c58d40718ace0f6403883ff18421c3c5fb43ff805602a41ff8beb08162ac21ffc3d90e1e447c47d833116350f66038815d005602a45f28bd9155e159c5e9855b221e047e34a806d17ae16dc08f872b2ad101c60ae802b0c361d841ec856707fe01c44e18c1887ff00ac1ff85670ec2186c1ec842b0056325c387802b2cce2fcc5f784b72c423b949db442b8056057421583ff192e1d8430d83d908a62eec5918b2f0eca588448082270f4e253c14a93d105fe1bcc35290bf198d114e0ae8b8b0ace1d8430d802b07b2057439f876511f622045e98bdd129e2f5cb848ec087ff05740548aaf0ec2186c01583d907fe05740548ac915d6270c1e383cb0aca2faa215c02b01521a54671815d0ec2186c01583d90d2a2abc1ffd1c713861c3c1e385652cd10f66555865f02931a5400340a981520524b17404f96fe114c0d483ff009d05261ec856701520f6414f8ef50b620e245aa94d9071610ac1c0872d065a05240ae81452cd910ae1ec838916363bd40cd8b1725de2c621ecc42b01520e2458d829f164e2c5488f80a307b23fac196881a88570a7c0ae838907b3338cb34870f162502a61c4842b0c2e1da448188b312021e9c14f80a312ae254c0548b130e1e2c5439a85b126a616e459140a992b2))) (q (ReplayFast.packedGroup 6 0xffc39b876711f6226444087570a221b3c8cc45118ef2565400543ff8e6e0c3418085110ece1ad43ac875707fe2c6c0158b13120622ccaaf93e103a624043d388fb110221ac1ed8ec30d4a571416d80f5125a254c58b84330aca4dac97880b72b4d0ffe35a83010e6e0c34288876711f220e447d889911021d6401587570bca144c369838906720ffc36a95791766184455b43ff97b20ffc55746d592be2ecc5c946d397f62f544bb8bb28bcb04b411384e922da14345fd917517a9144618683010eb2013c35a85110bca565460545e58cca565460845118eae1cdc2888665025a2c8c113916d0bca3072288c4eb0eae1cdc3b388fb110222642888c170d9f2f6c5fe85b516a6426a2f2c5e518051ad6180875900561c6c3f445058e461c9c28244c78bf217fc67743018602131a282d2ff0f0a4c02263c74d16490c063a6875518621d643ab84c7060214146518bbd07122bbc29f8c550c223374aca86a70bfe319465f45058a0a1d34b0a45058a0a0c04263874d0eaa30c43ac87570e6e1844aca8ae5186e1a9c2ff86b50d9b0c9446b88ed11a22314a2996a113311ad65d88bb919322e82282d5a3098d0c06263874d060219946464301898e1d343aa8c310eb21d5c39b87270a0a290c5e68cb5064a13a41808cfd0bfe235c47688d1107643ec1c4838b15fa0dfcaca853f05063324a0b8c6086031d343ac8bcd14861d5461888df0601141633284c7898e1d3461444c78d6a1b343a68a650eae29bc192830d0a0a1d343aa8c310bf21cdc26346cd8e9a1d54618875712e2565457246b58e9a1d5461885f9061a1d643ab871b17522ec445488f11741141652a871b13190c363ac87550eae1d3419486b518ee0c346188f350a0a3cec0448f308a0b1d343ab8759061a3cd43aa8c310d9a141411f826f06023cc2282c6cd0d3e1d343ab8759061a3cd43aa8c311e620dd428280fa8d9b1d34b0a830d8eae0c3235ac7570eb21ad4027866504551ad635a87570e9a0aa42aa8c048d6b1d3435a866519a51ad65f5874d0eae328c2748759177a1d54618832912e229fa303c9551d7d17964b392ef24d20d9a193ccbb064e2faa245c3b90915122660a8cdf19b60d7c62b44858d622f0a20ac6c114310c1e588825514510bd617a958b0dd50aa63668bf302b6032c5fa86b112021e9c19f896f2b3e2fdc15496190de2428c5a082d9056703e424a81df0bc90aa6b34808b17de1b345f986a50d521b4a065c489011759a43668bf301961a9c5f8808b0c222fb2065c08b17da032c3338bf4854b03e424a84848197032c5fb815b067e1b345f9896f0d6a428c480838b0f4e0cb41528ab125fe0dfc6288bf0854b578c0ef82a52c160b6418384950bc9032e1548bf50e760aa40658bf4855318c40ad86cd1f42181a065c6cd17e6555c154815b0d9a2fcc5838f5917e1022e0ad833f0d9a2fcc2fc8b1505662fd4358873b2c4248141c489010f4e022c06586f30de203e490482d70fc1022e0458bf7162a1b345f9815b07122ac43538b0717e10ace0458bf702b6105435282b2882b022c5fb815b0d9a2fcc3188a35082a181e18e8ab081171b345f9861b0c621de43678607011628d2367c6cd17e61d0435693d32afa28d2303c6cd17e61ab430386cf0de1181e3668bf30d5a181c37986cf91c622e458a95bb1469181e24a81df02b60cfc4b782d901f2179696384848a671ab43bc85f9067e1ad406595e3054a58848518901241223243d3880727c6582c24980f90c0d103e2db96c2855359ec558415b85522fd4333815a8553056c367802a82b72fb42078bf500560aa45fb853317de183c3668bf3171a1cfc3b289010f4e057458a8389156201b414a8921177e056a299c6cd17e62e3439f8765120223246418a348553103c5fa8bed171a1cfc3b288f9009e25d410191b7162a179419283890f422ac42fc82a917dd103e20784898cc22fba207cbed171a1b345f98b15146a0226192874904aa122411995bb22e6022445b8533081d1b4e35d8bf08d9b28d432e866517d91976366865c8d9f1844b34465d8cba2fbc2fc86692c3e2fd2366c2331629197632e8b1517ea19945f68a3504663e8455886cd17ee447c47d83651172507c5f846c1a43e2bfa35ecb0304aa2d32131d13b04c518ae399862b0eed1ac635e87650e7a1ac458b46bd8d6a1da435882590eca1cf41c48b0715651ad63b2911f0e7a1ac460346b38ec2001a358ca2b237a1d9439d911f145630ca001c00322891abe0018abc8b73000c2dc46ab8006420a34cc00315351a0e00191ea805b000c016467f80065ce233dc003153119d60018ece8ce3000ca9d46478006397a317c003294d185e001879c8c0f000c9ed45e780061e6a2c0c0030f2915be00187d0818b000c062456580061f2227fc0031169121600187ce88db000c411444d800644b2153c2a71bf10abe61e82af15851126a15826c83270f2c11981930e2a1c5c31295e70a2d1066aa0850487d35b7c61843c38ea213fc2a642f193562c8205ec0bd2c0d002e0058c11051f3054005828f0cd2304a174d68926c90a3eb45959f0056325c608400b982a5a2c005828f0c22003a147cc152d16002c17482f118161d9447d88b9051e089cb10941f181e1804606428f85e21d9448087a7280a181436f84b3276e1bc417f86a510b200ac147920a85d3) (q (ReplayFast.packedGroup 6 0x5b3c96e817d0caa182c10a9451095204049b884e4807f1cc439982610cd618c401f8d551a8a010c1ba80031a9e0cfc1ac82411a9500fe398873304c219ac3188429007e35e46b996f3003100fe01f800322260cfc1ac82e51b8a09046f142e5807e000c19f835905ca37341208dea85cb143c39a82a88517098439987311a3634641d484290cd6348431882671a0e05ac68280190a56348a133c733048a000c3b8853100320fd4682885b25ba434c3058cf7036a3422130c2611be2098e02f80030e661cd43b88245177e4b3c1f584810c15098600187330e3a1c6c3988735177e377c68a80430cd6104c21486311be637e413080010caa09e442291d70f5e126442a914f1bea54e48af85291baa3cc42688ed484c3000c6ef80f124063b2c6fe424184f20b5c130884482ff010c0208dae80075bb400140b19a2e3ff46ff402784563cea001c3610ee61ad400182eb004e160c7af402780060d8401387310e661dc400382eb214a1b8c85f80b0827738142ba8df881630bac3b982671541009e00187710276197c38088950145000e39883610e661cd405891c3004e046400182410dda04ec38086cd062e46a45518dbb067e04146c68d0d1b6a34b424b817f007a36dc2ee928284830d8405880270e361dcc46c80030e620a2c399952b0cd60c7c00390a50c62039414f82630cf61b6c1204263804e02c438d8361000654ac13187210736436a131c73502321cc41ba96eb000236ac13b8a448007470c3988733090e091431b829f027654ac3358631000656a4b7540278162470c1b087330e620b9414f813b2a5619ac18f90a50c6203941b486370006342cb758d0f1a46347c68881d3067e01a424a82dd004d000e39885db000637ec6e78ddb04c635022edc7311bee372c6eb8d3d04c70dd410582dd1b020cfc13140038006526c2ed84231a562a546cc4003892a000c4798d2a800701940e9800311e634bc16e8d3086d302c4172813b214a54ac14f83690cf75c7c686436981620b9409d831f1afa039439887330cd618c485290bf2a560a2c38e871b0db6090488283f90dcd0906a448d2104823732172c0b123861cc41b0828b0e660914366831706324aec8d481051afa1bb4380836907160b9436d8aa303061b4c48542e59a1a01946c68da51b7236d46dd82e50cf50da63b9871b0e420da41b8816b154102c639082ed01610d861b082ed05d61c8437586cd027613cc1bf46eb8e361c848ec417b82de106c217817b1ada37cc6fc8531054d1b6e39987310e6a0ca47989241046608ac6544361a1ea04ec862417f8e661cc41228aa302fe34346c6818502f20d8236ac2331e611b4e39a81190e3e4c6457346cf8e661cc40a3804f08e915be42f856e82a74a5c0a9417f8e661cc4122817e85170a2c38f91a28d9b1cc41ba8733048a1b446d546b5a27e456a145c7330e620a2c33546378e664632006c00d164517962f286b70d4e33d22f3cce718b633a22f2cbab19d90a2e14585290e361c7c217841b0a9a05a40ba82a6869f1ee443e890485170d3c145813b0e661cc412283752dd600046d5827714090d3e38d871f02be50c2145c13b069e15c4145434f85d6041418b428b85d604ec138834f05150d866b288ad1a910a2e39093fb253a4cba133c143027a0bac09d96430ee61ccc38d87310e6a1dc414f89c72b6a42945cf95cf04ce00e42f2818502d617d41b08d3f05160ca44798d2d2dfa490486b428b8e66342c6868d1f2482583c14545e59a2a23cc69a45e391a2144e275893c83cf079c7ef4511ab5a14141c583f90f965122282c0a1014e56b419685af265a3cfc0d286be88ab1aa422a4025852a0092263c4eb0b6e28c48cc445591a224445484301a2aa179a0e4c761160e072400341fb8666442208cd59f03f60c0422a8761000e1ccc478959f00560c0422a8761000e26f40969123204204642d381a921ba151401c4119ab3e0c0422a8761000e0dd401588df000204645b191c704aa281222ac02b07ff1d84308830d8c0219aa116c08f0142029c31b81a5034208b2180d59f0056325c0fd804f0cca5692129c2530189092e738869b15c6359a0fdc08d280a16b446c408381064532046c15b04960234348871b13c90236125815b0e36323c125808d0d1e1c8c363868502b607ec1da830083f70234125815b09ba1a3c36387570eaa1c8c342960303f6160c21841fb89ba40d408284dd206a1a3c39185e306022ca40fd87c686031c8c34786c70d0a080c22a85050395092e3ac802b061a056c101874d0eae2b943aa83010e6e1c6c1258b25005630a40158c31098e080c2888325226a0f2cb0a89db07fe317a125c15b0e36144c856824a8a27056c28994131645144e0ad875900561d34101830d0eae2b9439b824b0a2633f46798bcd18860c946d1451382b61c6ca87424b8e9a1d64125451180562e6a186c30d0e9a056c3328b23167a58f2186c30d2a0a056a186c30d02b61d342888b3d15f114463a6815b04060c343ab8ae50eaa30c43ac87370a222c445b08b33134a28a2288c5ff04061b3459e8aac87ff17fc19287fb11a643c4a29430d8e9a584a180d66902b62cf40ad82030e9a1d643aa8757060230c45728b43175231f44b88a648603056c3ac802b0b5a1c6c9a4966882b71d640ad83010eb2013c1ff8c17061a0c043ac804f0d6a) (ReplayFast.packedGroup 6 0xc01f807d235a03ac10a92cf00be00ec3998245053e5c3c3988d1f1a06346495884670f8a477c43e8d1b22ba192c692409f80fa46b401f8215259e017c02d803b0e66091414f970f001a000c3988a43013e03ac06d8d1f1a06346437792b108ce34948ef864b1a35036e06d82811a79036e31886ef01b637147088a630c96381a06dc631053a1ebc3d888550f7a09349588d430c9634e204fc0031bd2344c6998de3013e0a7203ec003018636a40068dbf040e344c020803f213237a439880b114865c3c318873500fa0a7c90c825f0ca61ebc3d88855229e1ff412e94a124465c1406d83250c9629946f293ab049a23743a584e9076244d2061c00d0162290cb878631007e000c3b880c301e6347c68786ef2e063494406807d0c96217c16881019a365a5c126881e81e75c3c00680b11486030c318803f00061dc484c80f31b961bbc6e8807d0c960b446e392190f5e21548ea824d1b9244ac6e240f3ae1e00340588a43018601043189703229e1ebc42240c38c62003401f8d0d1b4a36d453186ef1b62192c6dd40b18162030c68682791b49030e13d835c8163000c6898da904ee36fa03ed70f0c621ccc398807d001a00fc0018a430162344c6d48dbf2132097c90c8aa30e7e1ebcaab914f294102c631886ef016234346d28dbb14c6192c6d840b181f21ccc3988735154604640c190a316820b6424a81df0c5e343c020867e80fb003401f80031a3e372c6f48db5213209e43279702801b1ccc398800d0cd5013600187330ee2084c061400d8e621ccc3288007053e01f4318803f00061ccc38e87310ee21c7c0588d1f0c9a34943778d1501e601342118d0d05a20b2c690800d22565914679868506b247dc12c40f39a3e1bbc16d8d1b01f23464126885d10520c3a058c07d007e1ccc03280b11c26193470c86ef148609ec6f98db1009a15b48d281011c0e34e47008d7308ce076c33a40b18c9a0a7c03e8631007e1ccc079817f01623844021824d10ae217c3de87b925620c5c6a1856d1b7502c62498003007e426403e863101623ff46f840b18e620dd4249835306b202c47fe8d708163124c05886ef05b601940ed86990d56383a0bfc003213238947658e0a81e7000c3b8804d05a20b2c89580f31b6a386c0208c9b062d03ce0798dbb1c3e010418b91f123a903ceb2282db0dde290c13d8db31b5624342ba83591b5a076c6b2407d8c6200fc00187711bd2344c328864d01e637946f7817f048234cc18f82cb2c8a377c2ba83591bc235ac17381db0d56243403e8de28483000c6f480f302fe1ccc3988771012e0b44003417f80061ccc398804d173e15b41228de3007634cc14f859480fb44ac6f3404d80be2e7a01fc429007e1c7438d87210e621dc438f804d094e129425484cb18ea1a142a3878700fa09640a386db1b7101f6120804d0e361c8438f871d094a31d426584a70a8e1dc425486850f0e05fc07887310e6a1ccc01f8db704c6385470e8e291c4e010413d82a10a8619e44218b5508ea5c241fb404d807e1ccc398804d1b6e104c131866a809b090403e803f00060b94209841f009a0d84145836904c21ebc1758da9108a3692175c003062e4a8c6df4261800621548a78261000636a46d28da704f2457a145c3f30f5e21548a782eb000609861458de51b7e378c1d4827704c10a2e13d9703051637144f58dce86c300fc03e82410826107c02683610436455c1b483f30f5e21546f98df113d637ea1f9c0031376364c18b8d8c86d3042c7a8436180061dc4165831f8e661cc4003431784f612e2175cdb11b5e27ac6dc42e58c625c3a120c7310e660904318866a8483104c68d841f1a3200fc6868d210006344c1728d0f048209d4a8042e580fa1cc468a835306e90a2e0018de52e06371a03ec429007e000c209807d1b5234346d88dad1b6e03c4032841f05b236bc6dc816183be127c2b789ea80fb104cb8780030e361c7c131807d1a26345c68d841f1a32058413a8d0f0c9a3494691854703be1dec36d85d523c9058603e841f1a325c3c2098d1b0006344c131863102c2343cb81880d10be09064f58d2282c3346c68b871b0e3e19343c48d251a46151c3bd852b14e101f6209970f0c62000c020807d1bca380413d80f105b201dc3d7914f2e06371c3268e1902c2385a03ec41f00825c3c2098263000601f46ff8de305b209ec0788e0f03be090203ec0410c62000c1d4828b00fa09dc6ef8dbf0c9a37bc25083f310be1ee44dd8d9302fa353c00c852b1bd901f60208631000601f43d78855229e0fcc13084a11b7e19346f7428b8752010431884b30e361cc439a827b01e2290c03b87af10aa453c4f583f307ea128429790e704c2373c3268789176e2a3a131c631000634846f58e15083e010413d80f11c1a01dc1d487af10aa453c1f984a11c5219346e68261840e5272120c49f0c8d05fe00187311bd637b412c814682c3077c2518646809b05fc68c804d1a1900fe1318413007e0a2a080c0030e661dc410983592c8a030e8a08244807f1ccc39884290cd600fc0a586310e660914a06826100061dc408080c304264504b22833f2dc6058412040c382960644085871d0e361c8439886550952030c7f142419c4e2a346af41018e66091400187730e3a1c6c3b88100807f1cc439982610cd6091400187730e3a1c6c3b8803f0203))))) (q (q (q (ReplayFast.packedGroup 6 0x104c6fc8dfb0e361c7c6f985470a562fea058c011016205cc6fc8dfb02ce0a9c295945c816337ec6b68019002202c42a98197032a06ec69a8d810f5e3d94a2e40b1802210a46fc401980221c6c38f8d230162341c0618d210a9614b400c8d05001a1ccc398873509ba134c01383290c0e34540be8d0b0bb22fac651819314d1030e69180b11a0e07740088411083a346c68c8535093e497442d90d323965ba468240b19a2a348c00887730e6a05e40b8816b1a42342c2f78d050bb200645f5852b0a1e346c2048d18802302c4008800d00061dc438586ed0ee61c7c0618065213203446bb8d7b1af2125420b84231ae635c4b7887af0f72215443e8d85120a130c9a887cd1ac616d42dd85bd1aea119c14784ff095a34a42cc82d303c10346061800d0dda0344211817902e637c46fd8df71b2a0d3cb7840d18006030c84c800d00221bb47108df91c4e12540b8816b2936357426191c9271d030e05880111a0e136469040b182961c6c38f94310022003400187710e161a9439980b1044e50341228bbf24060a7c06d80c301e6034408086c700061dc438586c90d8a1c74693871b0e421cc438f9095028e068c63a835b05ea2b8a080c7310e6632a400187730ee21c7c65889bf1cce10cc1418597059a02b410040d182961a94399871b0e421cd408c80d1195644941c592ff06e200aa068c14b0d4a1cd406881010e725a8cb10897917fe1b1463541018e6a046441f8c7081a31cd408c8101224a313c0ae86b118e2000c3b8871f11f62404440889920a232cc99280d11829040638d872107160dc40ae8bd481e71cc40088003001a1bb439987351c46348c6f68e171b9e0b5c249827914c620ac5358a6f14b218ec4bc40c3800600343b8870b0e6602c45df80db048a0a7c90180110d4a1bb439887350186388c6918ded1c2e373c16b849304f2298c41581010c6a03cc4548a6482031ccc39a81190e7a1d8c47d88b91682299c3f78a828187019c0ee85350185036e25792468187003437680031c26379468d8dc70186125416b827908d902c6008800d00061dc438586a50e661cc439a80db020202c432693f509820b2c0bf8aa30232060ca8185351bca09ec68d417f9b7214d46d8410180061dc438586a50dda1dcc39887350cbe03cc0808a65145230c43a385f9115229540bf9035151610e44628ca50c7a0fbc29a8e231bda36e416b8235105505fe398865f00061ccc3b8870b0ee62a3c0bf8e271b72108c551921705ea0b2a0bfc7310b8605b453b410180061dc438586a50cbe03cc39a811914ea1d8c48088c90202297c53385f92a0614d431e410180061cd408c865f14ea1dc438586a501e6277c39a811900061dc438586a50e6218140548a1300de293caf88a5681e71ccc39887351502046454195f10c0a29e206dc00d0cbe1cc400880030e661cd406d8a6b14de287452c811914ea25e4525838900de282206dc003001a019c00887710e1602c49fa84c10596027c21180db1a1a36d46dc8da91b4e36c46d7909903ba125442491771b09036e39980a4813f000c4c04011801a000c3b8870b0ee61c6c39887350e3e154c2f6809f0296152c32f8f310db6036c6d58db91b5202c40ee852d24424fd41a984c1057236d424a80f9002236c206dc5530e361c7c04f814b0a961cd400680030cbe1ccc3b8870b048a2efcb9884310b9e382405687988187000c06d409f8006030c04f80dba13203e468940c38ee6154c2f6800d00061dc438587331aee388c0618d5b003214a42958e130cbe12bc20396f5177e36d2061c16b1bed027e06d8d23013e21e43fb80c281b703cc2eb809f10ee21e43d987f72de249c46c0938f01b62724080817d02d6358a080cd4702e2351206dc7330e6a37c46d58d35048a2efc06d40f39af61dcc2a985ed0aa61c8439887351bf60dd40b8835506b253c4a4d8a068187341c68a81711a16074c924409f8bae125400686ed098501f60ee852d27ad00fe2ab8018801b003401f80032e1e18c403e809f0186344c6e98dbf213248a48af40c3813e01f4b878631001a00fc00187330ee2030c1229141040a040484c80f31b9648a4b8040f3800642643b880030e6609148a08205059a2efc318807f0f5e453cb8080f2820301f43b880030e66030c1229141040a0b3404f8a432e1e18c4006803f1a3e343c37797011a4a2034325885f0201027e03e970f0c62003401f80030e661c74398877101620914166809f02fe347c6878d151a2201a4120824d1a36192c20184171a4a1a1c69086ef04b230ea126c3c71a3e03e41f68493049a10c48bb81790316212468381cf1a1509063998bbf0e6a3464b7b84232256382468d8d211a3a117c1d6969704ce45dc683887702e2478c685417f8ee2000c3998245228208141668bbf04f2372c079cdbd05aa0a7c31887330e621cd40798dc52de21ebc3dc881510aa21f4143824d0cda371c3258403082e37446e686ef22ba3f0412c8c8d19e63dec65a40f38e661cd406d409f80fa1dc40018733001a02c41229141040a0b345df803f0e6a344c6e98dbf2132027c6f180db815a382204fc04305ba1ccc122829f24e501f601f80030e6601f41228215235a0a7c967805f013e37a46898d33152a378a04fc09f00fa0854967805f0e66091414f91ad001a00fc06d82791b9634bc54a8dc481b7) (q (ReplayFast.packedGroup 6 0x42c449942039172080cadd8bfe8407080c5fd8233113222e4a0f838918022acc14a860f0c021a543458c072aa610cc389945701a1080e1018c05046622e4a0f8389180259945594203846622e430d941f071230045598365052a180434a86bb1806301c38286a52146555c1c582ff231d05b65fe823317fe05b4b108c0482db2ffc5fe823306c2002c1b88393118a05b41b482a882db0dc41018c0703262f541ae8c8302da300a1b8c12f03fe52ca1b0cbff17fa0d84154857706e204bca9884e712e23e8c5c7437197fa0d84154823306d32ffc9b688c1106e4c545c7837318910d865ff84eb12e20d76a368b8e8007000c245434f8006148a18fc0030c250b1e00182c6862f000c37d430f8006222205fc003017d0bd6001934885d7000c568422580060892172c00323a10af60019482854f000c4c642a580063fa2151c00317010a760018cfa851f000c3f4428b80064d4a140c0030d95099e001961684c7000cb57426180065b5212fc00313b5097600191c4849b000c64f424180064f2a117c00325c107c60018b7283c7000c93241e1800653520e4c0032239068e00183bc831b000c915417f80060ee20bdc003217505de001872e82e7163cae585e082cf000c478413b89ce163a094c12f26290406001877681e7169400540d180da002a065c1a90015030e001950e809b1ab447a40178a0a3b5a005c04d01a21e8c02686691822030c605800b12fe1de45c887452d160a7c06586a1015a03cc60686ad010a04a41e38c0f1362005c259881d07163b5c85e957a81e7198402640cb809a03443348c110186302c0808c0917ae12dc005856701960f2c40580f282030134068968b0ace032c14f8b910186302c3348c1112fe002c3308941181a2f5c35683cb010903460268667009a492c06840f38cc23032068cc0b001601343348bf91812198451c8c110b76245c60640c38cce0132058c695052a144204fc50507f10136026809f182a304c5788118813f02c404f8c0a8163000c60980b10056013402785ad26a502c6ac0804d0186199460580b118261ac447d88cf11721ce40268af1102e0aa41348bd68187000c058866d18261ac447d88b9009a533c051926f0d2e2b1c570826915e22b3a058c0b116ba000c0588c13009a1a3c4f28665156a02a460540b1800602c402685b126a6303a058c003013e304c358804d2a1e26146058c0f05523024012870f023d027e332804d809a303c0058c111826013401586b111f2328448087a7067e1ce4b37963f26b258cc16c81df12fe0e3c42382a4809b027c0268c0b000e000c609869513ca013a026c04d1816027e308968a809b186c003804d044e304c26a809f07ca046460a8c130a66089c35889010f4e23ec05882330a7a2d6a058ca1f149a0cc452d409f948608cc5af404d8c36001c34a8c130d6223e465088fb117218840e482952b5a44bc60a403f80062792013c4b309c5008e2aa89b68033182434892550ba60ed4227802303c60a8a00bc4c50889004635286ad07d100368568003807e009c2a98017001a000c3b987330e3a1c6c39887710e3e00640c3818100221c2c2fa841b0cd6153432a86db1f020af201fc0270aa600343b9842d02ea05bc2fa804c804f00340138177001a009c0ba8df8804f005c00680030ee2376400b803f1c52000c6f582db1af20034399871d0e361cc43b8841b084e10b470a8e0d1c421bbc07c8b230cd6290c31886550d563e040ed8db7027608bc11982cb15e5005e006801902ea06340c0842d0836109cb718027013e35e47108e0d1c4e044c00b4027803200340c6818102ea106cb71842d0e3e1c6ca1881870ee617bc01387312dfa5bcc651409f801a06340614027803200340c38026807f02c400c40278032003404f803f031a1cd400687330e361cc438f8175030250c46ae86db004e444458640c38302357201fc019001a0634097809f0e6a046435280030e66004401f80c31bd6367c7138e2101f2074c24a949b17d607c43f887f910fa12f41e589ef19aa1a0c89240c38e6a143cb7e8bea807f1cd406196fd17d6034401f8d5481a3109c00640c3801a109c70640b1831a003204fc019001a1dcc0c685ee80330064026c00d084e37c42178df9083637cc2168df70ee61c6c39a87710e3e05ec6ca85dd17d6143c2e681690a9a35b42988bfa803300440068773085e05ec2fa4011885a003600884290022003426984dd0032000c399871b0e621cd438f80c30a8e02c43c5809f004e181c068865f083e3cc436d80f3009a378c6f08de51bde0f2c295877b18e1013603280f104f201346e38dc51b860b640b0404d80064fd402682b91b5e36b40b08db081e7000c6f68db904f2373c9fa804c81a3003437f8010813f004400686ff1c4e030c70a849f016238140ef80031bd60b6400c80f100ca004400686ed1c52197c34c80d10c72010c6e6864727ea013404f40b18e3e1c6c06185470022003426684dd09c202c400c8065000603cc37f87870202389c6f58e151c52128c07882db02ce35e429a81dd0ade49720b3c7730e3e0d549be85990d9d040639a8731138216bc1ba40f38e3e1c6c0618547001a0044058801901a2137400187310e6a107c79886db1bc609e46d791a51b89034620f8e0c8187104c00840b1802200346fd80b11b2a13742148df90bb2) (ReplayFast.packedGroup 6 0xaca062c0c50b5a078407bc04f2b490316015800f018a078c358832d01fe03dc00585a70352327207fc04f185503de47e804f0b6e091c4f8956901ee159c6258437194d03de63d8437188903160f1800f009e335488f88fb119e333c051869b18a604042d3800b086e40dca8c40a9940a02a430880f70152199452180c501fe04640eb893b0ab61da429f8bb314ad03de0548665148603fc2ea847b0ace03dc5398a6d06ce146400541d7818a046453340f78152199452180ff0cb611ec2b382590ed224043d380f7096e096c51f40f7818a295c7ac8a50818b02a407f80c5053e03dc3088665223e290c48088f90f4e328414981d707b60a94b1985d70d5e24ac23d892e854b298423d8a5283af031405486110cca1de40eb42938152031430886650ef22d040ebc65b018d03de05480c50c2202a407b80ff0ab6443c48188b312021e9c3328a4303ae24d42dc8a5283af1ce407f855b221e23e465080c50152199452185bf01ee24043d3829f270a58fcb1993592cde24ac2e084bb05b2113207bc0a90a7e031607f85d5018a03dc374800a81ef031405480ff0b6e03dc23d865b14be1994af18a4281ef03fc05480c50d3a156c88788fb1206220444c88b3098d031607f82930ab6443c47d88f91206220444c8ca111660a9400585b7233246fca05958f1e0e5b349a2890b22aa075c24e846105ce03dc49580c4854b02a408f812c852702a409680ff0526286c08f96050016290c2db95e323090a4e054812d01fe047c332800b148616dc32d95e3141d047e2d381a9016103fe0278a3d147616b449c8a048163151491a40a9947a013e14982a5023e1cb405880a9076a114c02786b109ee002c27a80ff05060574ad4824718710a9602786b111f622e422880b081ff03fc02786b10162047c27b800b01520ed422988fb119e23e427a84e7055a17ec15242ada82e2c8419b815d0e7a1e82149c11f016213d405483b508a609642d8804f0d62240c45988fb113222e427b800b09ce507c3138421078e0e4c097908702ba306c2da8172823f02c4054811f085508a634a82cb04520b3a08fc0b1028a047c14980b10d6223ec45c8525078e51a4152d1d316410a4e35888fb1172189c1e380b1084244a41c940d781ae002a07fc3b501fe047c01586b1065a23ec47e88cf052617ec15282ad17c90a4e1da8bdf023f02a434a83bf016103fe1da80b117c225a405440b18162013e01580a905d6013a058c0ff0162047a07fc3b501621ac415480ff11fa0cb45ef8be105260a9639c845481ff1ac447d88b906961c3407f4293823202c415483b50c362f9441f83a1198103fe35888fb07960cc407f411f865a02a463681190d6223ec44c88b90d2a4cb404f806d03360d74113800b086640b431040b18152030c35888fb1172047c11383b505520cbc35888fb1172507c47c8ca10152186c15289d501622f7a08fd41301520ed493386b111fa0cb404f82a5023e2c6c5908b130e1e0a4c552800a85270cb435888fb119e534456b838b21d62cda08fc7390d62186c15490ab052648142fd811e854b0464154829317c9047e054865d17b2047c5ef42938d6223ec19883d8815702ac15240d3a81a034a0a6c29302990ed612f80a884d3165c00541ab8d6211c2054c61b0ec202a42d681ab06d200aa0d5c3b502322e2439c96690d6223ec45c83b9035621fc4a285fb28d209a4a0f8b130a1622fa1dcc0a90b5a186c3b0836881530ed408c8b892cd2013c0548ce301461ac4196870f2b86002c7f58aae876b186c3b0840a87431d84515866a82bf057c1d043b1979a2f24b1d8ba0875b0b341bd81c08747253424443a18802552a0f9d089093207ca162c2c502010dc62788d9b127e243c0cd8899199646e21b4c28b000d0d86a59800a86bb069414a864902aa1a2405a860f2bad08b611683f8846b0dcc1374203a0c641742c58f9281131614044841f0a0d02de11a80b6811302242098506811351b433082030cd2199c1b0967f140a10c42598089088e0e2437b88e311725694118936d163d02262238a9315762ae40448aa68407080c1ae85ad03190d76b0383a10b0a0dc437f84a906d2080c863874d0f165a6c2f792a70eea182c4e3866725ba137c946835c874316141b886ff0952080c8bc85e902165a6c874940d0cb20e8a1b8c2030cce50341b885852c0e12bc2f9874d22721e2a1b8c58506d210c4101805f0c5a2efc0ff8370871f1e7c724437199b217d42d483ea86d316141b0d0c7030e459a101c585040654b4101843f2979080e2d6820286bb0e8409542038b0a0f4c874416d8b02215a0aec15d0cd20da4600815d162e0dc45c7816d221a301a0b6ca3706c22ff41ae8bd51806080c0b688e3270a2fea1b8cb1706c22ff41b48c01180628dc10188c52d422ffc330815c86d3438c1ae815d0d2a59945fd829500da180c58b836117fa300c871835d17aa28dc8a0820305fe238c76143618cce05721aecb170712097c559416d82ba19840b6415d980a0d745fe815d08f60d8447d86b10056013c26490ec86c30574b1883c708f60d745fe8b1711720e24a348ab3099230020aecc0506ba2ff458b897d0552046460387050712447c55988fb11f222e4467833119422f540ae8817016230021aecc0506ba301cb1b811886bb28dc8a38ab3180a19943088c031802))) (q (ReplayFast.packedGroup 6 0x78408f810302f606f2081c313062a03643328c9703c60a844ea811501c6354c0cf8051055205040ae823305d1009608f81e5002e0c4c18a8c6d01c60e6c1c58025065a31b434d829506b64c7476d932d1e7e027c3449049034a1c8c35f8053094a3fcc255836d0861009633282a1022a02e4028823306d60ab200bc0170d36040c1688187004a0e5c7ab866503ca062c5a7879900be452c38584af0861040e012839703aa0e6c00b835506ae3d5c33282a103ca394428281b1014e0454936818b0522136c0c48b2b028d00961ba80178d36005c17982b12ab202d433282e6802f3d5c0ea81e503fa2d3c1598c81002e075416c8f5703ca07f41598b4f19020094081838b022a03646808ef70016057c0a39073086e08040bb81210162181c3d641898d36197c1478c8b0171009601289ff021d040e0f281d502060acc7ab8b4f19020cb433282a1031205bc06c80810836197c14782e304ba0c0c0d8926d25320a449fa82a30002110401486d506510c0e34d8a8884bb199434d831704ba120a16cc6650d360b6417982b12ab202d4173c1b125310b660f28f5722950ace7ab839d12d2056c6b341d583aa0782156c65f051d0a9677a800a800f001c1d842a1800e30a2008c00700210a6e00383068533001c2e54293800e0eaa147c00718610a2e0038b748513001c8bd4267800e2d2212dc00717e909660038c7884a7001c6214147800e051a123c0071085080600382008487001c5054241800e2dea117c0072c2908ae00392ac8453001c2af41d7800e15820e5c0070ac506ae0038c6e8353001c65a41a7800e328a0cfc007183d06760038c3a82ef001c6234173800e2e820a6c007166505260038c4c8283001c5f1412d800e3182090c00718a9047e0038b248233001c5a14115800e30da086c007173503fe0038a7e817f001c67040b9800e30fa058c00718c502a60038cb88137001c672407b800e2f42038c007192101860038bcc80a3001c522404f800e3232025c0511e020182015c1a7001500662f285e6801f13dc0054007801e006408c85b105160ffc0078019023216c414587612c6e001a00cc00f017e2d9c007828f0096002c0158553001e02fc09087610c2226f433286090d2201c400c829b0532448c81091ab1ee6014c33b892d104a39ac25780b88097003c05f81210c22047a015c071035623ec440802b21fa003c05f86110d220efcb34402b816201c400780bf0c2219940d588fb110201ec34881210c120a2433680a9009e026c8cc8433078e012c92a892d149220948d691ab1cd6123c0299499096a1194230802a816303fc0f6810d001e02fc3088121016216c45f594b70b6e2fda086c0ff001e02fc34881b3020103fe007828f0b12003c05f81210c22006414d8af50b6259a204dc12f0b12003c05f86110cca01ec0908071015246641e3804b090a23ec44c92e72536066c0ec8115033a45541478019013646b40e0409b8c2207ec14780ff00320a643e086910c120a244de825d22462d3c086892d1d6239ac0c58e371b3a026c785410d891e12942558677031615c40008d9d1e1e094c15040ff80a6090a03dc00f017e048430889bd0cca0c6cb2386090d224b7c071810d00f62da408f8071033e209207bd64504de2eb4a7340bf81ee02fc007829501fe04b41898c870e561c04980412d852a1a54a2893d1016a01b430a40ff80e2050205fc071001e0cb463680ff0b5a0a2c096814900da0a5404f8505265a442c76b81a5017d05263b0800f01fe16b41b4412d8ec2003c07f85ad0516052207fc00f01fe1a5434786b281ff003c02780710d6223ec44c80f718da0cb40368295013e1414996800b22164bd476b819b034a02fc73886c91e7e264c3448729174610cc973859118fe03162db8bea817f2d94aeb90bf2b6a0f445d38cc681572aec1828c2e80e3197c055800f0c1e01c406286bb0dae03fc0aa83650cb613546a695450e5a1c9c1998ff3017e261a07fc00f0c1e0d9414a80ff0cb62efc036892081ff08a400740c58c02003a038c32d0cbe01c4055c65b0d6501c6007807101fe003c307875d00e705dc79f8155025a43ba038c00f0d2a01cc307875d02ee139c358865b009e02ac038811904560314096c155052a099a062c903116623e465088fb1132013c00584750b1a10cc63992cd0d4a530466a8c592abe33d2038c60f0eba05dc8a880708157003c039865b08f61a54307875d02ee139c3588903116623ec44c804f023208ac2d980ad000602ac0058475064e3d1c0b940aba3da183c0a680aa80e701cc12f80c481ff183c3ae90af02ed031600780730d26183c32d8d97045e1d740bb84e7018a00fc0279652818b003c349860f00160464358865b009e433caef4073801e183c11782411242003c307822f0eba05dc32d800f0c1e1d840038c73039643ba015cefb04f23c12007c00f0cca0312007c00f01fe031409681a900e614fc56a802b0d620aa4005865b065a091cae181d71835091e01586b1120622cc48087a711f6233c3b083a317ca355c4d485b883af23e465088fb119e570cb1a8c1883530314007802b0d6223e465088fb119e196c1968350825b028c07fc0ff0b5a0314315812c81ff5414062c00f009e30ac39c80c500561ac447c8ca112021e9c19f804f015230944c58c272cde58cc9ac963f0606) (q (ReplayFast.packedGroup 6 0x44003818f019602e41c5802905220afc1bb81c5038e42040f68115086623ac147875d057a115c015814321a100a60c780cb070a005e396800a80230344003c059000e004414a8383002e0672008c16700b202e403082a1022a004400b8969005210dc0a04029823e0e0c14194a30bf64ba408685e3055100460ce800782ce02e402c80610542004408a86a9000e048421b95ef0442069c46885671176220c12c8beb2a664ffc19d811e800f04543548061054217ec2db963b005205242b3817709d6001c14182970a2a03f40b940078b6e1bb41c1838507160c8c19692870e8a001a014d63b0dda13c43a18029121e233c47696252d8d004605c80590d2a0a548dc932d07060044395832d1e7e4c0405982fb033e0eeca85837129ca057202cc07301fe059c03080b903360164039825d023e02fc15081210106159c04d81a704e6245c49f81151a760a3a041c12104b22fac28086270232243c45b8115112e56fc043407380b2066c05c8061054201cc08f8083022a17ec0b381150b6e001c3a28325019e58ec354935b127e243c0a488990ace4f240bb40cf825a10dc950816309d606a42b3804e810701cc05c85b70336020c41e957b08661a9498f889f122a1df43a2810c810701640b38073017206840a081ef08fe0eba039c073019e226445780b900b2227c48a832d0b6e06840f7819d036e06ccb1d955f2b8204542a9828f024e020c97f41ef833a0bd4b1d8114819f01cc02c819b01724c7c0678433022a1a541ae4073817216dc02c819b00e6159c0b381490052464487f407380b2066c05c80610542059c19685b702ee4f2444e889f11a62454145875d03de0454307807283df04b414d80c126f21e0a02cc19b04be050400b80b900c20a840cf8059022a17ec067889b113a234ca0b828306fe047c4b4832d04b6144c08640598b6e005c1b2883d2af656b414784330d4a0164987931e819f10dc98f90f32cd6069c2b38bea80e302c403882670445033614a81030d2a1bc476186a505fe02d44c940618cb60182045c19d0d5202e2030c2ad00c2199430881150a7e0a3c12381410bfe02e4644808b0141031621b808b018a171a030d59f06ea0182050c2a90ace0572030c23f0cca0ab4159869f007e14fc30881150142033c06f90bf05960334147909d00c1033636e946e814308fc34f80a104020b42050c69f047e033433282b3014e028407181a1073e3df41eb81ee84031a7c33282ad0c2214fc100803f022a4f940a08437033a24640cf40cd807e033478e839d059610f41779670847f1a7c01f823f05263c74885837500a2196c086828f04de03ea149c23f0cca0ab434f803f0a7e184408a865b051e09b4acf806186ea014403080fb02e501861ba8001051e0a4c2ff80fb1fb60182159c69f138d0ac6275825a855b063c49c42a38d4e06720f6c0cb031e07b214dc12d0d5202c20c5c18b04d109761508233023d092e007818b0a4109067a5858b1ed908ae25280b2813708ac04d85b50151088e27582228403162422c41fd8b12116a005c599001507b62cd800a83ab167400541bd8b3e002a0d2c5030015063e2d3800a8317168c00541898b42002a0bdc4fd0015058e3a19224809b1d04026416180d605820afc1ed0a6d027e27b809e82b70094837414d8e9243ea0a3c08f0a0904d6012831c824f47b409340eb804a5a7206cc2ff01d5031e0448b6c813f13d428d40938ef2031a046c4b30866043a045c5ff0e820d7c21b84eb11a25a4cae388ea810f055441e860f0716558c147406dad8e4de49ac4029825a02c42dd8d9b23760a2c35286bb02290096334941301b20234117878b002f25a40438c97010e01b40128087263a0a3c00b8611054217e434d82cb06260b3c351825f01860e2c081809f014e1e4c643847f0a9e32b401440878d36009400b82cb059e025c18983150d46097c08a86650542022c0498135001627fc0538147073249b40cd825b028210dc0434147990e11fc3958cad1f6e0eccb3c4135826a321c1bc8c668127022c34d8025002e0b2c18983150d46024c09a8c870e5a0de44ff859e826b16bc0b181348127030c04580250716199408a82a10bf600a41c28017084a0782014c323065a00a405c408b8d36009400b82cb062a1a8c061839f02b63f4c3c34017804a030c00b808b073e0e741cd815b0cca024c34d8103233e0594187824906ea016c029818e812727540ad8d530495022e12f802501860e2c049866501724c7414782a10bf2089c3a0814101160f2c31288b700da328412087808127009434d919f04be089c08a86650542002c049819b04b6050408cc4eb1109024e0128017070a024c053919482070cd45a340938cca0ccc12440298016051c1218299250d00960148025056e0a5408a837b002e199415081c5038216c42d3812f0016024c0a685410231024e028814103260aa2014c37b002e449a012c37b002e449c3328291002e1a6c01282bb0492016c1d640258cbe4fd414782950cca0a84148837b05e6024c14180c307161a6c16880a1004a040c1cc83df06ea000414d8051046627dc20d80288207036434d82d1014e197c1478665054204548a5846b02060c5c0c48b2b13fe12c4200814682071a6c2d3870b00161a948288bc1122609647638266804b0e7c15940178d36079400b802508fe) (ReplayFast.packedGroup 6 0x15644fa90388187000c09780fd00be0dcc0c2816b01a20aa450c80c31eea334457f83452046591408ac0cb0705030e001805f06e60aa407e8555030205f40b581850baa1de43b586610cd2030c00e814302ce03dc08a810d1f4e10c418c86bd01ae0ff479240c38006017c1b9866102d6030c07b84151eb9030e068800301fa017c1b982a90cce19a4330876b0aaa06040be816b030a17540b380f7022a030c08c84150ba104660e880ef234e0122061d017068a030a08ac0030cce1034172843502b90346001805f02d606040c28373210a3dc408a800301fe199c02d8245177e0924a0680d0822b000c02f837301fa286c50b8555236a3e6c3ec80ca821f18b417290b7048904367d38e6504f23ea207fcea100063f8413d8277208a4054330954681fb181458d40dd831217b202fc0030b0e3ef400193f70006161c83a805f26fa3da406e90670a62057206ec0030b0e017c9be841b032e06bc0ca408180f24ec4114405f8006199c02f8fd90da2000c02f8587218e1984334808120624fd400080dd01fa41dc14a86e081fb000c8188587218e291c3348661052a024a06ecfd904ea083c649903c8103000c141858729c61dba02fc0030cce50345df9545048a17f4001858720ea3e5c040805f00ae016c74c905f1e1a3cbc073861881af00dc068cfb7097d033e1228183055e0c647e8406180c223fa061cb09161e202c58540858d5a0212060c087163d02fe3348002817317fc35385aa805316dc0c780288163595434a822d052a0fe4abd93d1070610941408628815b0aa40ae8555147502a632c8002814309c413780dd0066059204ecf6f20fa14b483d409b8ef6410204ace571d2e0274046c53117fd022e1828b98810f198400140838dc20f74b98407b8bb20a22039c667000501c6384911880db1f5c09c4063a2ee2122030c57d09f2377409f8cc480b3003c14e80d680a3003c0c5404f89d21d0c3d0404b8b163e5201acbff0b86458a015c8e311c2233c650806c8053032c0054007895a02ca001c22f0006567c12f8006801b023c90340078006001ca02800d073a1b7a003c003000e047c0128061005200d4065818f001607b401581a5012a17f42a2804a806b0a840a08437033a067c15484eb079611a443688bb110654cc19d8516805301841508007023e159c1528035033e16d40ae400d84be001c001800d005200943c7875505460a3a01ac5fb021a05040ae8325086e1d2c88d402980c20a8400385fb00520a0c33988d11176047cade8050801b00a414180610542001c2fd811f0d4a19cc46a889f001a066c065810d0282319401a400d800600341c04035acd60282014d33100050036393878a800f000c0128061061a0452001c00700060bac08a4003805200341bd838b019606840cd80610542000c23f9451006a013c2b38299028210dc05c86a926b244c4110404f8bf6016201ac00701860672001c66d005200341bc800706f6032c0d080c3003a0e5c01a85670ebe000c038804f09d6021a001c5ad01861a840569451000639ec85f806280e300d42b38061054217ec01480cb0336016603886a9028210dcb49825a806b0574006838b0052032c0cd96510171003601a85670052032c0418007006a159c01480cb033616b40618061054201cc1bf94e70e5a0c8c1968299001a01ec08a85eb00b101ee2fd88d7113642a40a04073800e159c01480cb0336030c03082a105060a5408a85fb001a01cc46a88d3113e244c8548149016248b409640358052032c01a92ff06fe0454146807b010f018415085fb0052032c0d0819b000e0074061825b01160cacb4981410866110c087407b89d60aa201ac02901960ac4003802906fa032c0cd80c3006a226c03d81150d2a0d7421992e7055101ee472889b21520504a2882ff033a022c2c9808d0de900d6030811f065a0a8403d81150bf600d203dc8bb1062001c030811f064600a40d085ad01860a8402c8227067a04bc9b6828f03fe35bc09340598d2a007431483f8806b02e449e810c8053001c2d680c300c20a8401480350706528c1c08283052a0c8c08a85fb00f601cc4688883010e159c0ff80590385021e14c88d7010713c40ae4059825e096c2758517028100d6003805911ee001c01a807b83fe449a01ac00703fe001c2d681c5038604bc01a807b012e001c030802901860a841968147070a045414185fb00e6234446a888310e24ffc446817680e719cca0b829a806b001c2d681c3025e071401a838b0052030c00e80610542099c129807b065a051c1cb8385022a38cc14180c10be601cc46885530ad21d0c44190fd035501ee00385ad038604bc2a4803500b20e2c00e92eb1d9a1c9c19a855100f500d61c58007003a16b40fc839903d614742a4803513ba17f201ac007062200d409780070b5a1524426807b85320184014801d0542090c03d932d13260c8c08f86a501721dfc487882f110223b419e861d27fe096a03dc02904860a6400380c300c20a8408a85fb00f60c8c476890f033a4d6405c407b80c20a8408a85fb0052090c14c800701860e14141811f010619ccab888d1015258a403d408381160452039c2672cb6094a02cc72d000e0e142d69403057e0402014c0070b5a5004003801d0b5a029c008c02b001606942fe400782ce001c0c780cb0202004400b83808023)))) (q (q (ReplayFast.packedGroup 6 0x15c2e780050956476c13c8f2927ea4504909825680c7000c0688f2d002e017c1558213042a3ca4795806900da392c20d8427030e3ce479b8f211e8627ac07a81d3093e018a036c003002e085479582131e52081401b8021002a3cf40688f2d01860a7c333806704f203fc79b83eb08be11f4002899f11b64684b5e40158006039c0688f2d002e030c14f86610cce19a4033843300da392c5df80e90042081410c8213042a3ca479582791486291c07f8f3707d649ec37080151e8903fe13c82d701e2010c1ca40e98006199c00b806d1c96034479680f10866030c14f8249271200ec02b8f37000a15aca03406d8006005c33380530492000c20d8f39093201b48bf80d11e5a005c7c08f2905ae039c061829f0cc219a410282151e560a1c3f9866d0dc23d12036c0d11e5a005c7c08f2905ae017c0c38f2101ea106c79c806b0aca073c03640e78006005c33082ab01d23ca40738e4b0836109c79c8f3701fe215c4f58f4281ff000c00b86670cc203a479480e71c96014c12482151e5608140688f2d05ae030c14f917f050e19b407f8f3d2cba03aa07fc00301a23cb402f80170cc203a479480e71c96061c79080f508363ce42138f3707520b5c155849902ea190c78d40e991ce000a073c0d11e5a03c400b80c3053e017c16b827900fe1ebc3d888150f7a039c9c58f2a81cf000c3338bbf0cc219a43b5876d235a085400282492712236c2e78b8523064b648d740d18006005c061829f0cc2017c334876b282242fc15a82c127e23cac0028f2904160b74068845d087e3c84a9580e91c96267c93940d18006005c06182b50cce19a45df80d11c9654ac02982ed2055034600b80c3058200144cf80e700f2000c3338017177e19a433095d71e8a4fc479480c3056a3cac10582c1000a42fc14f87af0f6220543de8edd0fe6236c33690e51e79005e001866901863c8c33080ff1e5a034400b843f2a56392c13b8f29026a551a00bc0031e5a005c06186610cd2019c0868233168a2df45c385f90df2238c45c87ef0c3e2cd2086c0030cd21984aeb8f45002e030c3338ceb00321a5444a8f2904ee18e4725841b1e71005e00186690186198433380670ef2005caeb82331e8a006434a88951e5209dc725841b1e7218e461140d181fe04340688a46821b000c3348f2d01860a7c21f952b214a392ca8a800481ff03fc08f810d148d047e00180ff1e46030c14f866100be1dac03d8e4b01e2010403b87af0f6e205441481191e524fd47df8f2b06a64e0c336815a823303c416b830a80f7000c02f82ab0836109c79c8f37030e3c8403d8f42822f0dcc00140ff80063c8c33080ff00bd04360018f230cc2017c06880ff84ea3ca407ec3730895034600186691486030c3308a3f0d5a252c7a2838b01621b82061c0030cce09143688f2280db05d478d4067800615ec2d885271e82103479c80670a563d0a033c00308f615ec2d885210e4a1ca4396852707c61984033800500be0dcc0368f2d084e392c3348f410ace142411488930f6a441c1c3818d1e4501b604793d52a8e0c8411240678006019c790857b0b62149c2138e4b01ce00f42068f391e82142402f817100f23c6c3da8531112608a2033c0030af616c429384271c96039c01e8f410a1201e43da8893039617647a1401f8afe000a00bc00300be0dcc00b88b1118e000c57f86691646199c50c8087163a320c58f4017800601b43a880fd0022007c00b82a900ce177c2db817b0ae6152a036c00301fa004400f80170552019cb4a8aff02ba16ec1b784e90bbe22c444595e10a760d0446b86330cc22c7a033c0031432199c334808700ce143c2858f1b163e1d0457f8b230d822c741a086ad1f75019e5918b1f10162c72011cadf09ad005e001801700223ccc03380231436143c33386691446290c40586611449008e0018023002e0044799801f0cce019c2a982a90a1e41fc213840d01fe0f0c122825f1c11008e00180fd002e004479980670cd2199c33082a90046143c5a58bff10162d42033c00300be1db4842401f80be05c400880fd003e16dc1b0401f800619a459186612d862c7a00bc05f002e1de41aa85f12a160bdc64081eb1e9e11fc0a5838b01fa05d400f806d070a1cb419180290f4a019a036c19b019616dc3ec80678ab2285a00fc05f002e1de41aa81eb02ea05e40b8950b05ee11fc07e8a1b209604342ec8558802f000c07e8017003e017c1b9800303360e2c58080cb0e8a16dca1e9651296a243c59b855311321d4409d854a803f000c0cd838b00be0dcc06587d915fd005e1c5801101fa017c00b85b71e863ddc7ce8113236a4e944db855500da1faa00bc0030ef20dcc0c7851d002e4baa008c0fd0baa1de40688067027a050c00e818f03da002c00883c1003e028a033c00301fa16dc061877900be0dcc64085f100ce15d47a786690231019e00180c30ef2017c1b9801d028603f42db80d10be205f40c0816b070a1cb43938fb704c20e9c03381bf05be04641d2847f05a60bec2ac8f771e9a3e748129039212e290c08b820b0d521fb208cc0d10186017c0c0816b071604bc07e915b1eee3e742ac91b526c2286a033cf771d6a3c5c7ce90252072019c01e8117274a082c18040d180061de4061805f06e632042f8818101fa0de41bd81e91e3211fc17b80cb036a16dc75a8f17209a) (q (ReplayFast.packedGroup 6 0x57200bc0bf010e290c51f840f2d8605ec01440158036010401d8011002a017c00b8073010e0aa451e8a3f022e05ac0738a2d1cb6015473c8343068e13ac1e78062802f00ec00180110036010402e80ad1d65004600d80150092004400f85b10082006400b85f4803300ac72d801700323992015c16b00bd006600f8eb31cf2159c284805f0032021cb01802b095e3ad4028809f006a14b42ec8255022e2eba015c5b10ace101c91784f90a3d00667598ea70a62021c1148bff111e09543ed8d36802f05f402f4011802a017c0c08049002a006c039805f002e004405f80f50632504486290a51cca38e40b58e5b039e00647368047053e495a00cc05b177e55141618076802f39e4039805f1d1e09d4736805b25ba2efcaa2940d048a005c2fe8205042a3a940da8e83079238e2008c01b017e42fc04390bd1d6e0c648ad82ff009239e400a807300be045c0b5847f1cb63a84abd83450192006400881ad046600ac5e3404180820052001c089000503d621f800281df198c00140bd817a000a075c4cf0005031e063800281d303ac00140e79f7e000a070cfbd0005036e484800281a3431c00140c3acba000a05bccd70005027eb03800281035424001407fa7fa000a03dd0f9000501d63b5800280df1d4c00140598ea2000a02bc74f000501363b780028093000c02f866101f901060c0805e8037000c00d801500be01241b980030cc2199c334805f0ed605ac0be80571ffe3e9c18c80ef00b2098c026804100f21ec43de80ef00de06fc162406f853e01ba02ccfff06320a7c077805905824e4c77d40598e5a3ffc18c829f01de42fc026804100f21ebc3d888150f7a01d47fc8059041228341fc82850fc60b848134075853e0adc037c0991df50166396837e80af000c330866700ca551cb6786c3175a09c47e78f631b06413c16980411f5e01e43d784ff09464132026cfb92a8e3f3a024c01b002a0164026800304ee1984333866900be1dac03780d300ae048c0be80751fe21be447188b9283e188459085f70d2a07c4024805b177e01de2fe81b702010126590829f04ee3e7c02487af102a3b7414a8fc480eb2dbc584406f863209147e7404d8006016413b86610cce19a400d802b009a243c0378c2f04aa2e6403a88b71182233441b8389067a2afc38b813504be30f45f0917108ee30d41f282a880eb000c330866926da30ba037c0030cce19a4613404d8726309a015c0030cc2199c37c88e3105e0e4c98a833d2b4a1c54191871118462e5409a8c2b009a00ac1c595ad1849016600186610cce19a400d8a4300b201bca318393147901be5128a23078a4db202cc0590ffa1ec49524059840e010402c823b071208f202cc207008201bc02c800300be1db42d885670cd2290c330801b0df2238c47088b9140a0cdc51f815d05ea1d1c2bc8a4080df000c3348a430082006c02c82a90df2238c036c33100c70a9c519405984720a7c502401b800603c400d827900b2010410380770f621edc3fe88290cd2199c5218063016e09e408c406384760a7c90a405d8b0e000a02cc003003609e4078801500be01642ea816b02fa01fc3da87b70fee20a4333805d1eaa1bf47cf40598076006c02c801480bb0b5c02e4059800603c413c805f00fe1edc414817d0b0e0b5c333805900bb091414f830a80b303c413c807f0f6a224c7f68f9f015a14a40af81d680ab000c3a6817b286100ee0a280148037000c07880150076199c02a92dd2d9e091410a829f1ff20b5400d807f0f6e20a4185401b8006199c02f96cf25ba08547fc82d5048a0a7c2b3857b20460864aa28bbf281a16c423d850901e20bfc03280750ed61984131801b00b2063404f901718d23bec2038043203e11942ac848f010217144014055800600ec078801500ba09ec7dc866127ea3f1416a8055006e0f5403140558006198402f876b0af616c4036913d0a3e09340e48055081a0cfc1ac9201023a3d547f38a7d1f0901b6001805f0ace01d404f8373069d017601d80f1002a015c03684f900b901b6001805f02d619843b5857b0b62142428f824d081a3ee4811901b1eba0104298808080bb000c02b86691486198402f876b0af616c42b38075001e027c2f6918301b60d3c5239025204e1ab401a405780060dcc02f40558392112201dc003002a00ec02b805d00aa017c1b9850700da00dc00182ff0cce0fac0378a0480db000c01b805f04f63ee43b58667043e072410d86c307d64e6c85b80a280ab000c00a805700ba00ec07882ff00be015413d8fb90ed61984206920122ae4fd4779826f1fce3f8415c817f067e0d642248f550222076c30b40558006005402b803b00be1db4330840d046a0174078805f1f72408c80d804100ee1ebc3ed816b02fa3d747d38531039e053c02a811109322b4c80f4063800603c403a805f04f63ee47f2876d0ed61984850826d1de6010c218826f1fc203840d1833f06b2101c7aa852903b6054a02bc0030076005402f858702fa015c13d8fed1fca3e7c3228fee80af000c00a866100be05f40b5837301e201fc3da87f701ee3d746c88fa68077000c00a805f007601ccb67858702fa405c7d390230c8a409201dc01500be005e001876b298a199c1318217021d0056001805f0eda199c33080c3053e005c0688f2d002a3cf4031807b1c9603c45df82490076) (ReplayFast.packedGroup 6 0x11471c807d1c7500c60ee811313e611cc0a7402f9ca639540cc8e2c805b4b6c4cf80790f5e1ec440a87bd226e0264002813702263b8477182dd050900060b88000805706040004029830e0002011c0750001007e75991491d4d00760be80008033045c000401380262c4a007d0ed001d005e000801f0b62109c128400f99c6175400f85b12c62051400b800f014600749bd81fb07cd003e00080910baa007c982800f002e13e439485b1022e028c0d0802300320182011cc81074a0dec17d939b01661a3200bc001003e4c1439687290e4a0514b1885b10ace045c00b811b018e028c7bc85c926f6593407186d90102030c42040178002045c0fb9193084e04aa000c05d0001004e25b8b22801712a404f400984be28ca000c00100e60914004842d01c2002c0148a0501ee27da005c00900024f32004c0290002004c05f800900e6008c015800b002d00ae0008245063201fc05291071f8d008e0008a048017170c06e400980be0384039800b000202fc0048a050002005e2238001048a569400083190026245c0558fc704622842005c0bf00020c6403f80230016101c8918a05083627da005c4af01a2320403980010026091436881e680130004122807f00160c642eb8a211fae00bc7e3400181c2002403f800126fa00b41c0400980fe00049be800901a232042f8812501760e12000c009017e03440008c810be2005ca168035032e3d3c0ca81af037604f40a182cd059217f434f8bbe802f456c23f4001800202fc06880290dc211e4026400180fe002405f800122b654dc0ca84f3035e0e0a000c009032e000403f80290056101c0188017169e0a3417e402b8002002406a80df07f600ac0ca81af027a050c2fe402b80fe54da000c009017e005c000802900fe004c015957b006e3a2404a8013008202bc13c809a806f002405f915b217e00f401b404180fe004c049809d02b900f605f915b00fe0424a9b40378f8e0dfc016c727009900ae03f8f6720b2414c04690548013013400480bf01a2456c23f90bf020a1f1caad4009801210b43024009885a017c213841b00fe01045da8009005600b401e8043086601fc00581bd040609042308046805b00a400b8001017e2ed4016807f083610b42138037009205a49be816f0381012603f8009086638dc01580bf0052034402481590dc1012603f800b0d72011e2988bd48087013403f872726fa010c0f583808087034439392ea80831c94026403da6fa06c40da8cf0806f014c213842d083618140398249042a55145df8037285202fc06981b90bf900de026872500e6092410a8217177e01fc0c68037001210cc71b8269006e01fc00983852056066c1c5965117a900de350848c802f00a401b80e1011e09bc5d68016806f03840148404806b07940f58196805b290c5cc8255185d004e01480d1186603445238013005a0bdc070826f043a4772016c02d01a2291c009c00104aa03845ce4009805601ac04380bf01a200d482080132286380c8398009212235a476282db01ca041c0858f111d3a3eb401e80790f5e205427f8683039e073482b8f6d06f60e941b190331b420002009c02b006a410402f80f90926004c01b4009a0fa41cc370867d28fa246c004403781a2002c05f80872082010400082d700d641f483986e112360544336903320ae082c8c38f99006e4df47b68acb03b614c4517808b1011010602082f920f90106043802c8027017c05f8087005600d482080130076000401682f720ad00ee3778639185d004e043805f017e1bbc00580d1007614c40098c2e806f01bcaaa401380be00dc7d686ef017e18e4000801300e6091490a83911fb9004e04393f5005a41cc7b6816f0142055c21882651fe6004c164403b87161a945ff9107196e1adcabd8cae806f02fc377800b0bba307201ac02b001614ac0ae402d81c209c2015c087017e034481d802b00be450c701906b1cd641b476282db006a41946b490911e120394083810b1e1e3a5c7d5803d03a600b201ac0d1017e41ac043803b228639ac83682db1d8a10b420f80371e1e3a5c82d80f1006a17042de8c4e807702fc5ec914301a239ac83682db006f126c216841f1e1e3a5c82d80f108ca3c2401a81d303b23eac0d88f94806b010c016c4ff23c100ae81d80bf0016034407c80350dde41b4043802b0d020004835806905ae12542eb8bd90c1a00ec8328461006e416c7d5842703a600b474b87f127b100ee370866d12360544817905303be358201bc43308c63c240d8804b006d00d600580350bae41aa01bc18f20ca118c2308f0920b64fbc05381bb0362092c0ea83b700e60faa01ac0bf183900be29591068017002c014c0570099002e05f907900162ffc0688c190b7630ca005c0d10052575c370903f005e002c0419068801700a4015800101a20134037800b148e09545ce400b809a057403787250a6a170c7b5937d031e002a017c0d10eea1a4434a867d009a033c88387250b8609a2015c0e10d8500a60148441009a1c9c03788008053038483d80d1004600a485f8c81094e3f0c7448a4301f62f3a014c40d20c2580c83880d1080e01cc209841b177e017c74d8cc3046e1ab4523402384de09c401b916a80373b5c0744019806e00bc0108022802f008406b4015804a291a008c6050076004400a8a47055228ec00b80ad2b06))) (q (ReplayFast.packedGroup 6 0x30ba001c001004a0aa40018007000a003c043800917ba265c60c8233079612dc1c494a91576238c01080cd1859001e00280871845001600c863101ee0004154801700e6004c00a825f17b62e5432b8c17000a095405f8c27096e003c00380110a1e405c005833b1f71002e00080730ab9001e5ed8c170c622e5405f8c27096e01c48a18e03083e104c13880070016003400d4007984e09543188c2b1cd6001c10696c32006406480e838d0612058200bc65700e6004c00a8005172a02fc613825f17b6305c00b86950172309200bc0730026005412f8bdb0c6200145ca8255017e309c60b84b700ba264420c81012046063c038842d134a2c146128bbf045646e40dc8538800b004c007800501de28f200ac01300e65692009c00105520064007801504664db445c88b7003a003c01181310266005400985f906722e740278741002e13b43d0401d801e005411980130006009400c95bb1172238c5b1801d1726007c4b284b7004203345cb4023801e00540098193003b00645b1825f1715005e48788c5000e1df431e863f093e01ac127816d07e1005600b8013801e017400980150bf225c412a84e9003a188c45b815d00b2124200ec97109d213b4277825504661d2419285f9079a143498a827f072620b4032880f1076231413e814d25920d3433888e91ab203c48b281db0422128462e4013801e001c009823312e223a400e850d0726231200ec501118a23a200ac0150009004e05f8008801f021c00e8a19163e003c5498073163a552446088130da20c1413e80190d81003e00082a900322bfc0398b1d010e2c7c20a85f90e92003c1f68641118a22e43f7802e801f28640398b1d005a00945918087163e006457f800f11de1a9404f400f800200b40018b1b0552003c00c802514322c8c0398b1d010e10540738b1f00ba2bfc25985dd0026175c350810101e6008c1e3850f086200ac0148f1e804713ac3a485f903ea3a4489a86a7116e0c8c590889722424cb2007ca1900e62c7401680251646021c58f800f00321054073805d00062c6c4ac900122b602f40119022805b01cc05f8001163a0aa401683cb005f097c589402d963a2c8c0168b27010e2c7c748944726dd00b659380730182000458e8a190552001c0078b2300322bfc47488c511721fbc0f18b12801f003c00c8aff0c360c1454982ff005a23bc35286a716423b6c14a8695228100b61828a9300062c6c376802384be004a007c631001e006457f400f964e2c7c18282ff001e01cc58e400f80020954549800712a60aa404293690796089c58993d10d420bc2004ca19000b006452180050006003c502800900e628f4031800114760aa425b826b004500261138087147e1a9c1168a40800b28140008a47145a1d141548a43001e089c0168a3d001200bc521800f044e291c35286a9000a2902017c77f00da243a004c00105520e2c0588a4100121aa449283cb158a0452016c00101521a7c51f8007020218445208009007e03140c7400f8002003c5238a43002e281414f8923055200240398a3d07960214011c087147d003e5218001000628ec50c80c7146612dc49482a9140a008c51e83310042238c00740238152184449c8a3f1482437c0c74021879611bc06d8097031e032c05b4017803228b2007c0cd1481000600b805d0b6229ec00c8567017e003c0698061004200cc06b972f028a58c40008190800f001c3568019017e2e6200fc0191731007605f8b22800f007435b86ad0d4a0cfc3bc8b21003e001c34a895b2af60a5498081030e561afc7a482ed0169001e07789d5000d007e05f8446803b0074356801f12e200c200fc05d0712007430d833f0d6e1ab43bc86a509ce008c15485670b62057428f83c71d22007c113802f03c21b42011c4e7004601741c4801d0d6e1ab435284e902ba5c1c2fc83250e8200d432088cb0f560d2405f802c806b0954018c0bf148500be61a8005157d00b61c58c352af62afa00fc8b711823abc41b8129049500761c486b70d5a1a9400e80ef186a184455f401d867e1de46138991184a2ae4003c68f2af64c0414a800519021ca4395872323160c7a002d3d12af64c0414a847f0e5653a2000c3e107aa0f8c2d8801d0a4213ec05f800f01a600e414883d508f6007412585b10a4202fc00783e309f60f840698039000e3b6c0fe8205053e000401480190e5a159c2848087000a01ec07580e7083e0e748fe90c5031a00b401880d9003e0e3c0178113006a00dc71786391c6900de0229253013100d674381991c7d007e5ff801f185e1bbc75d8ead0a623982018ce7f1d2a3a347458e731c623a3c3378c40800b0f5400e83e307c2001c20f840d0b62148423d824b017e003c27d80d300723b6c0fe8205053e000401480190ace142404380f7262240ac8fe847f058e07cc016800502ba021c00f84731ec2170c75e8e7d00763aaa003c3e30b62007429084fb07aa02fc1f0800f01a600e4394824b08f6021c00380310dc21a5487040318032021ca7e83d50ace5cc400e824b08f6001c1f185b10a4213ec05f83e1001e034c01c8205053e000401487290a121de4040841f12a20e748fe815505220b1c372848f005a00160028e4d1c7a3a4c0cc8e84800b39642848031000a019c7238e411c8a03b40ee843a806300bc08980310fba1f9489b88ab026e) (q (ReplayFast.packedGroup 1 0x245ee8997186608cc1e594a9238e238c0068c1905d618140138c2c801b1bb425b83db270a0334ad9400b800a02fc0054003800a0094001800b810e) (ReplayFast.packedGroup 0 0x3982a7000e000c00580010dda0aa4002800f010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39677 : (runProg 6 (evenMask 217) (s39677,get4 s39677 0) p39677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h76 h78 h84 h90 h93 h96 h100 h111 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7584,(R u1 Z3 1)⟩,⟨(R u78 Z799 78),Z4727,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1796 100),(R (R Z5621 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2521 57),Z6574,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3708,Z7778,(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5181 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1963,Z5779,Z1963,Z1963⟩,⟨Z2758,Z6823,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),Z3862,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5317 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2125 121),Z5872,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2911 116),(R Z6982 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4438 u32 32) u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5413 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z6238,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7304 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3534,Z7619,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),(R (R Z5637 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6674,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3750,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1077,(R Z5205 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z6851,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4131 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2185,Z6014,Z2185,Z2185⟩,⟨(R u121 Z2953 121),Z7077,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4458 u32 32) u96 96),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1597,Z5462,Z1597,Z1597⟩,⟨(R u126 Z2377 126),(R Z6338 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,Z7407,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R (R Z7694 u28 28) u111 111),(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5123 u32 32) u84 84) u96 96),Z909,Z909⟩,⟨Z1897,Z5708,Z1897,Z1897⟩,⟨(R Z2637 u52 52),Z6731,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3783,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5245 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2054,Z5827,Z2054,Z2054⟩,⟨Z2850,Z6885,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z473 78),(R Z4191 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1353,(R Z5379 u90 90),Z1353,Z1353⟩,⟨Z2224,(R Z6090 u111 111),Z2224,Z2224⟩,⟨(R u57 Z3029 57),Z7163,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4556,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1703 65),Z5496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2411,(R Z6410 u28 28),Z2411,Z2411⟩,⟨Z3376,Z7503,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z87,Z3661,(R Z7744 u28 28),Z87⟩,⟨Z942,(R Z5153 u84 84),Z942,Z942⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6763,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3826,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5286,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2075 100),Z5850,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2872,Z6904,Z2872,Z2872⟩⟩,⟨⟨Z531,(R (R Z4318 u32 32) u96 96),Z531,Z531⟩,⟨Z1381,(R Z5395 u90 90),Z1381,Z1381⟩,⟨(R (R Z2267 u12 12) u36 36),Z6166,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3071,Z7241,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),Z4619,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6498,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3427,Z7534,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R Z7590 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5064 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),(R (R Z5625 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2538 121),Z6606,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,Z7818,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5187 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1974,Z5783,Z1974,Z1974⟩,⟨(R Z2769 u125 125),(R Z6829 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1201,(R Z5321 u90 90),Z1201,Z1201⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨(R u116 Z2923 116),(R Z6994 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4443 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5417 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2295,Z6258,Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),Z7326,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7627 u111 111),(R u65 Z26 65)⟩,⟨Z866,(R (R Z5086 u84 84) u90 90),Z866,Z866⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5641 u32 32) u96 96),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2590 116),Z6698,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u78 Z291 78),Z3756,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1082,Z5214,Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5805,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z6865,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5363 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4465 u32 32) u96 96),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1663 1),Z5471,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z6358,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7719,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5138 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1903,Z5718,Z1903,Z1903⟩,⟨(R u116 Z2644 116),Z6741,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z5261,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z5835,Z2059,Z2059⟩,⟨Z2854,Z6889,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4204 u32 32) u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),(R Z5383 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2237 u111 111),Z6114,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3033 57),Z7169,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4582,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1720,Z5504,Z1720,Z1720⟩,⟨Z2418,Z6426,Z2418,Z2418⟩,⟨Z3384,Z7513,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3671,(R Z7750 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R Z5158 u84 84),Z961,Z961⟩,⟨(R (R Z1945 u46 46) u54 54),Z5756,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6795,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2876,Z6924,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z574 76),Z4340,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,(R Z5399 u90 90),Z1389,Z1389⟩,⟨(R u100 Z2273 100),Z6186,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R (R Z5609 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2495,Z6514,Z2495,Z2495⟩,⟨Z3443,(R Z7549 u111 111),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R (R Z7594 u28 28) u111 111),(R u1 Z14 1)⟩,⟨Z833,(R Z5070 u84 84),Z833,Z833⟩,⟨(R u100 Z1849 100),(R (R Z5629 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3727,Z7829,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5193 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),Z5788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2803 126),Z6835,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨(R Z1207 u32 32),(R Z5325 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5982,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),(R (R Z6998 u28 28) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4448 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5435 u32 32) u96 96),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6302,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7647 u28 28),(R u65 Z30 65)⟩,⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨(R u100 Z1866 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2613,Z6720,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3760,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1090 30),(R (R Z5237 u32 32) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2024 u111 111),Z5812,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2832,Z6870,Z2832,Z2832⟩⟩,⟨⟨Z450,(R Z4167 u84 84),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5369 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4531,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1675 1),Z5479,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6374,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3352,(R Z7483 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7727 u111 111),(R u65 Z63 65)⟩,⟨Z922,(R Z5143 u84 84),Z922,Z922⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨(R u116 Z2649 116),Z6751,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3805,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),Z5273,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2067 100),Z5840,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2860,Z6893,Z2860,Z2860⟩⟩,⟨⟨(R Z517 u12 12),Z4243,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1370,(R Z5387 u90 90),Z1370,Z1370⟩,⟨(R Z2241 u111 111),(R Z6130 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3047 121),Z7202,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4590,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z5508,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2425,Z6446,Z2425,Z2425⟩,⟨Z3390,Z7518,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3677,(R Z7755 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R Z5164 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,Z5760,Z1951,Z1951⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6803 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z3839,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5297,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6929 u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4430 u32 32) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,(R Z5404 u90 90),Z1393,Z1393⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6202,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3204 126),Z7260,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4658,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1787 u36 36),(R (R Z5613 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6538 u28 28),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3469,Z7560,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7611,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),(R (R Z5633 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2556,Z6650,Z2556,Z2556⟩⟩,⟨⟨(R Z268 u14 14),Z3735,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1064 93),(R Z5200 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),Z5795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),(R Z6843 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3923 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5998,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7031 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4453 u32 32) u96 96),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1591 93),(R (R Z5440 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6318,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3322,(R (R Z7359 u28 28) u111 111),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7679 u111 111),(R u65 Z34 65)⟩,⟨Z885,(R (R (R Z5119 u32 32) u84 84) u96 96),Z885,Z885⟩,⟨Z1885,(R (R Z5649 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2632,Z6726,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),Z3776,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1106,(R (R Z5241 u32 32) u96 96),Z1106,Z1106⟩,⟨Z2045,Z5816,Z2045,Z2045⟩,⟨Z2837,(R Z6878 u111 111),Z2837,Z2837⟩⟩,⟨⟨(R (R Z463 u12 12) u14 14),(R Z4182 u84 84),(R (R Z463 u12 12) u14 14),(R (R Z463 u12 12) u14 14)⟩,⟨(R u30 Z1294 30),(R Z5374 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R u57 Z3019 57),Z7153,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4551,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1695 65),Z5486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2406,(R Z6390 u111 111),Z2406,Z2406⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7740 u28 28),(R u65 Z68 65)⟩,⟨Z935,(R Z5148 u84 84),Z935,Z935⟩,⟨Z1921,Z5742,Z1921,Z1921⟩,⟨(R u116 Z2694 116),Z6757,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5279,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z5845,Z2071,Z2071⟩,⟨Z2865,Z6897,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,(R Z5391 u90 90),Z1375,Z1375⟩,⟨Z2248,Z6146,Z2248,Z2248⟩,⟨(R u121 Z3057 121),Z7216,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4607,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R Z5601 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2461,Z6478,Z2461,Z2461⟩,⟨Z3417,(R Z7526 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3692,(R (R Z7763 u28 28) u111 111),(R (R Z163 u12 12) u36 36)⟩,⟨Z976,(R Z5172 u84 84),Z976,Z976⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R Z2745 u61 61),Z6813,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z3858,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5308,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6961 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4434 u32 32) u96 96),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1485 93),(R Z5409 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2281 76),Z6218,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3211,Z7286,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z788 78),Z4671,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1791,(R (R Z5617 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R Z6554 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7573,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7587,(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z4730,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1799 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2522 57),Z6582,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3710,(R Z7779 u111 111),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1023,(R Z5182 u84 84),Z1023,Z1023⟩,⟨Z1966,Z5780,Z1966,Z1966⟩,⟨Z2761,Z6824,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),Z3863,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1189,(R Z5318 u90 90),Z1189,Z1189⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,Z6986,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4439 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5414 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6242,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7314,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3545,Z7623,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5082 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5638 u32 32) u96 96),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6678 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),Z3752,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u30 Z1078 30),(R Z5206 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2821,Z6857,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2186,(R Z6018 u111 111),Z2186,Z2186⟩,⟨(R u121 Z2955 121),Z7090,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4459 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1598,Z5464,Z1598,Z1598⟩,⟨(R u126 Z2380 126),Z6346,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R Z7408 u111 111),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R Z7696 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5124 u32 32) u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,Z5710,Z1899,Z1899⟩,⟨(R u116 Z2640 116),Z6735,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5246 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2055 u36 36),Z5829,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2851,Z6886,Z2851,Z2851⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R Z4201 u32 32) u96 96),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1355,(R Z5380 u90 90),Z1355,Z1355⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨(R u57 Z3030 57),(R Z7164 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4562,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1704 65),Z5500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2413,Z6414,Z2413,Z2413⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R (R Z7745 u28 28) u111 111),Z88⟩,⟨Z943,(R Z5154 u84 84),Z943,Z943⟩,⟨Z1928,Z5752,Z1928,Z1928⟩,⟨(R u116 Z2703 116),Z6780,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3827,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z5851,Z2076,Z2076⟩,⟨Z2873,Z6905,Z2873,Z2873⟩⟩,⟨⟨Z535,(R (R Z4319 u32 32) u96 96),Z535,Z535⟩,⟨Z1384,(R Z5396 u90 90),Z1384,Z1384⟩,⟨(R (R Z2268 u12 12) u36 36),Z6174,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7243,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4623,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R (R Z5606 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6502,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3428,Z7535,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7591 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5065 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1846 100),(R (R Z5626 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2541 121),Z6610,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R Z7820 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R Z5188 u84 84),Z1050,Z1050⟩,⟨Z1975,Z5785,Z1975,Z1975⟩,⟨(R Z2770 u125 125),Z6832,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R Z5322 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2138,Z5970,Z2138,Z2138⟩,⟨(R Z2928 u128 128),(R Z6995 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4445 u32 32) u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1553,(R (R Z5432 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2310,Z6278,Z2310,Z2310⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7337,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,Z7629,(R u65 Z27 65)⟩,⟨Z871,(R (R Z5087 u84 84) u90 90),Z871,Z871⟩,⟨(R u100 Z1862 100),(R (R Z5642 u32 32) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2599 116),Z6713,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z292,Z3757,Z292,Z292⟩,⟨(R u30 Z1084 30),Z5215,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2016 71),Z5806,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,(R Z6866 u111 111),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z431 65),(R Z4145 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R Z5365 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,Z6042,Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7113,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4466 u32 32) u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),Z5472,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z7446 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7723,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z5139 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,Z5719,Z1905,Z1905⟩,⟨(R u116 Z2645 116),Z6743,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3792,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z5266,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2061 100),Z5837,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨Z493,Z4211,Z493,Z493⟩,⟨(R Z1364 u28 28),(R Z5384 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2238 u111 111),Z6118,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3034 57),(R Z7178 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨Z1729,Z5505,Z1729,Z1729⟩,⟨Z2420,Z6430,Z2420,Z2420⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3672,(R (R Z7751 u28 28) u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R Z5159 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5757,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6796 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3833,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,Z6925,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4426 u32 32) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,(R Z5401 u90 90),Z1390,Z1390⟩,⟨Z2274,Z6190,Z2274,Z2274⟩,⟨(R u116 Z3106 116),(R Z7253 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z748 71),Z4646,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R (R Z5610 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2498,Z6518,Z2498,Z2498⟩,⟨Z3445,Z7551,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5630 u32 32) u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2548 121),Z6634,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,(R Z7831 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5790,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2806 126),(R Z6836 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1212,Z1212⟩,⟨(R (R Z2159 u46 46) u58 58),Z5986,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7023,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4450 u32 32) u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1578 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6306,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,(R Z7354 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R (R Z7649 u28 28) u111 111),(R u65 Z31 65)⟩,⟨Z879,(R (R (R Z5116 u32 32) u84 84) u96 96),Z879,Z879⟩,⟨Z1871,(R (R Z5646 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2625,Z6723,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3762,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1099 u54 54),(R (R Z5238 u32 32) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,Z5813,Z2030,Z2030⟩,⟨Z2833,Z6874,Z2833,Z2833⟩⟩,⟨⟨Z460,(R Z4172 u84 84),Z460,Z460⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5371 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2204,Z6058,Z2204,Z2204⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7140,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4539,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),Z5480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6378,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨Z924,(R Z5144 u84 84),Z924,Z924⟩,⟨Z1914,Z5732,Z1914,Z1914⟩,⟨Z2658,Z6752,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u100 Z2068 100),Z5841,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2862,Z6894,Z2862,Z2862⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,(R Z5388 u90 90),Z1372,Z1372⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R u121 Z3048 121),Z7204,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4594,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),(R (R Z5598 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2426,Z6450,Z2426,Z2426⟩,⟨Z3412,(R Z7519 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R (R Z7756 u28 28) u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5165 u84 84),Z969,Z969⟩,⟨Z1952,Z5766,Z1952,Z1952⟩,⟨(R (R Z2741 u54 54) u61 61),Z6807,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z3840,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5300,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z5860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6931,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4431 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1430 76),(R Z5405 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6206,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3205 126),Z7261,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4666,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1788 u36 36),(R (R Z5614 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6542 u28 28),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3470,(R Z7561 u111 111),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7613,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5634 u32 32) u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2560,Z6654,Z2560,Z2560⟩⟩,⟨⟨(R Z269 u14 14),Z3737,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1067 93),(R Z5201 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),(R Z6844 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3967,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2166,Z6002,Z2166,Z2166⟩,⟨(R u121 Z2949 121),Z7048,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,(R (R Z4454 u32 32) u96 96),Z599,Z599⟩,⟨(R u93 Z1592 93),(R (R Z5441 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6322,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3323,Z7365,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R Z7690 u28 28),Z35⟩,⟨Z887,(R (R (R Z5120 u32 32) u84 84) u96 96),Z887,Z887⟩,⟨Z1888,(R (R Z5650 u32 32) u96 96),Z1888,Z1888⟩,⟨Z2633,Z6727,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z310 7),Z3778,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z5242 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2050,Z5817,Z2050,Z2050⟩,⟨Z2842,Z6880,Z2842,Z2842⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R Z4185 u84 84),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u30 Z1305 30),(R Z5375 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨(R u57 Z3020 57),(R Z7155 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4553,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,Z6398,Z2407,Z2407⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7741 u28 28),(R u65 Z69 65)⟩,⟨Z938,(R Z5149 u84 84),Z938,Z938⟩,⟨Z1922,Z5743,Z1922,Z1922⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6759,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5281,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z5846,Z2072,Z2072⟩,⟨Z2866,(R Z6898 u111 111),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z525 76),(R Z4304 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,(R Z5392 u90 90),Z1376,Z1376⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨(R u121 Z3058 121),(R Z7217 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4614,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2463,(R Z6482 u111 111),Z2463,Z2463⟩,⟨Z3422,(R Z7527 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3694,(R Z7765 u28 28),(R Z164 u36 36)⟩,⟨Z982,(R Z5173 u84 84),Z982,Z982⟩,⟨Z1956,Z5775,Z1956,Z1956⟩,⟨Z2746,Z6814,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z361 71),Z3859,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5309,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2905 116),Z6966,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4435 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1487 93),(R Z5410 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u100 Z2282 100),(R Z6222 u111 111),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3231,(R Z7287 u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z791 76),Z4683,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1792 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2512 57),(R (R Z6558 u28 28) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3477,(R Z7578 u28 28),Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z5060 u32 32) u84 84) u96 96),Z811,Z811⟩,⟨Z1805,(R (R Z5623 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u57 Z2525 57),Z6586,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z194,Z3712,Z7787,Z194⟩,⟨(R Z1044 u29 29),(R Z5183 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1971,Z5781,Z1971,Z1971⟩,⟨(R Z2766 u125 125),(R Z6826 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,(R Z5319 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z2916 116),Z6987,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4440 u32 32) u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5415 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z6246,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3255,Z7315,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7624 u111 111),(R u65 Z24 65)⟩,⟨Z859,(R (R Z5083 u84 84) u90 90),Z859,Z859⟩,⟨(R u100 Z1859 100),(R (R Z5639 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6686,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3753,Z289,Z289⟩,⟨Z1079,(R Z5207 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z5802,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨(R u121 Z2956 121),Z7091,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4462 u32 32) u96 96),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1604 u96 96),Z5466,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 Z2382 126),Z6350,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,(R Z7413 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,Z7700,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1900,Z5711,Z1900,Z1900⟩,⟨(R u116 Z2642 116),Z6736,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3786,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,Z5259,Z1118,Z1118⟩,⟨(R u100 Z2057 100),Z5830,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2852,Z6887,Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R (R Z4202 u32 32) u96 96),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1358,(R Z5381 u90 90),Z1358,Z1358⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u57 Z3031 57),Z7166,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4563,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨Z2414,Z6418,Z2414,Z2414⟩,⟨Z3380,Z7507,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R Z7748 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R Z5155 u84 84),Z954,Z954⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6788,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z5852,Z2080,Z2080⟩,⟨Z2874,Z6919,Z2874,Z2874⟩⟩,⟨⟨Z545,(R (R Z4320 u32 32) u96 96),Z545,Z545⟩,⟨Z1386,(R Z5397 u90 90),Z1386,Z1386⟩,⟨(R u100 Z2270 100),Z6178,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7245 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4627,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R (R Z5607 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6506,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3430,Z7541,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7592 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z5066 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5627 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,Z7822,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5191 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1976,Z5786,Z1976,Z1976⟩,⟨(R Z2771 u125 125),Z6833,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,(R Z5323 u90 90),Z1205,Z1205⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4446 u32 32) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1571,(R (R Z5433 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R Z2316 u46 46) u61 61),Z6294,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7338,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7637,(R u65 Z28 65)⟩,⟨Z873,(R (R (R Z5089 u32 32) u84 84) u96 96),Z873,Z873⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5643 u32 32) u96 96),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2602 116),Z6714,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u78 Z293 78),Z3758,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u30 Z1087 30),Z5220,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2019 71),Z5810,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,Z6868,Z2830,Z2830⟩⟩,⟨⟨Z436,(R Z4147 u84 84),Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5366 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2196,Z6046,Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7123,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4467 u32 32) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6366,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3341,(R (R Z7450 u28 28) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7724 u111 111),(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5140 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1908,Z5723,Z1908,Z1908⟩,⟨(R u116 Z2646 116),(R Z6745 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z5268,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2062 100),Z5838,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2856,(R Z6891 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z514 u12 12),Z4231,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5385 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u121 Z3045 121),(R Z7199 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4586,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,Z5506,Z1732,Z1732⟩,⟨Z2422,Z6434,Z2422,Z2422⟩,⟨Z3386,Z7515,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3674,(R Z7753 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R Z5161 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5758,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2719,Z6801,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z3835,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5294,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5857,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4427 u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R Z5402 u90 90),Z1391,Z1391⟩,⟨(R u76 Z2275 76),(R Z6194 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u116 Z3117 116),(R (R Z7254 u28 28) u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1765,(R (R Z5611 u32 32) u96 96),Z1765,Z1765⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6522 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3446,Z7557,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7600,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5072 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),(R (R Z5631 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2550 121),Z6638,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3732,(R Z7834 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5198 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),Z5791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2807 126),Z6838,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1224,Z1224⟩,⟨(R Z2160 u58 58),(R Z5990 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2946 57),(R Z7024 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4451 u32 32) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1579 u29 29),(R (R Z5437 u32 32) u96 96),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2339,(R Z6310 u28 28),Z2339,Z2339⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,Z7674,(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z5117 u32 32) u84 84) u96 96),Z882,Z882⟩,⟨Z1876,(R (R Z5647 u32 32) u96 96),Z1876,Z1876⟩,⟨Z2629,Z6724,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3763,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5239 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2038,Z5814,Z2038,Z2038⟩,⟨Z2834,(R Z6875 u111 111),Z2834,Z2834⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4173 u84 84),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5372 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2207,(R Z6062 u28 28),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7146,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4543,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),Z5483,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,Z6382,Z2402,Z2402⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7737 u28 28),(R u65 Z66 65)⟩,⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨Z1919,Z5736,Z1919,Z1919⟩,⟨Z2665,Z6753,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z3808,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5277,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),Z5842,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2863,Z6895,Z2863,Z2863⟩⟩,⟨⟨Z519,(R (R (R Z4262 u32 32) u90 90) u96 96),Z519,Z519⟩,⟨Z1373,(R Z5389 u90 90),Z1373,Z1373⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R u121 Z3055 121),Z7210,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4596,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2454,(R Z6454 u28 28),Z2454,Z2454⟩,⟨Z3413,(R Z7522 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3690,(R Z7759 u28 28),Z141⟩,⟨Z971,(R Z5169 u84 84),Z971,Z971⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6808 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z3841,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z5861,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6947,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4432 u32 32) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5406 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u100 Z2279 100),Z6210,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3207 126),Z7283,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4668,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1789 u36 36),(R (R Z5615 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2506 u128 128),(R Z6546 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,Z7563,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7617,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z5079 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1855 100),(R (R Z5635 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2570,Z6658,Z2570,Z2570⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨Z1072,(R Z5203 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),(R (R Z6845 u28 28) u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4123 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨(R u121 Z2951 121),(R Z7050 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4455 u32 32) u96 96),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1594 93),(R (R Z5442 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2346 u125 125),Z6330,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3324,(R Z7389 u111 111),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7692 u28 28),(R u1 Z36 1)⟩,⟨Z888,(R (R (R Z5121 u32 32) u84 84) u96 96),Z888,Z888⟩,⟨Z1893,(R (R Z5651 u32 32) u96 96),Z1893,Z1893⟩,⟨(R Z2634 u52 52),(R Z6728 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3780,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1109,(R (R Z5243 u32 32) u96 96),Z1109,Z1109⟩,⟨(R Z2052 u36 36),Z5818,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2848,(R Z6882 u111 111),Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4189 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5376 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2217,Z6082,Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4554,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,Z6402,Z2408,Z2408⟩,⟨Z3373,(R Z7498 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨(R u116 Z2697 116),Z6760,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5284,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2073 100),Z5848,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2868,Z6900,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z526 76),(R Z4306 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1377,(R Z5393 u90 90),Z1377,Z1377⟩,⟨(R (R Z2264 u12 12) u36 36),Z6154,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3059 121),Z7222,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4616,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R (R Z5603 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2472,Z6490,Z2472,Z2472⟩,⟨Z3424,(R (R Z7528 u28 28) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3696,(R (R Z7767 u28 28) u111 111),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5174 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨Z2748,(R Z6815 u111 111),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z362 71),Z3860,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,Z5310,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z5869,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,(R Z6972 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4436 u32 32) u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1490 93),(R Z5411 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6230,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7289,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z4686,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u100 Z1793 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2516 57),(R Z6566 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7589 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R (R Z5624 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R Z7791 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5184 u84 84),Z1046,Z1046⟩,⟨Z1972,Z5782,Z1972,Z1972⟩,⟨(R Z2767 u125 125),Z6828,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z5320 u90 90),Z1198,Z1198⟩,⟨Z2131,Z5962,Z2131,Z2131⟩,⟨Z2920,(R Z6993 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4442 u32 32) u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5416 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6254 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7322 u28 28),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,Z7626,(R u65 Z25 65)⟩,⟨Z864,(R (R Z5085 u84 84) u90 90),Z864,Z864⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5640 u32 32) u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6690 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z290 78),Z3754,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1081 30),(R (R Z5209 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2010 71),Z5803,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,Z6864,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4463 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6354,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,(R Z7715 u111 111),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5126 u32 32) u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨(R u116 Z2643 116),Z6737,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3787,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5260,Z1121,Z1121⟩,⟨Z2058,Z5831,Z2058,Z2058⟩,⟨Z2853,Z6888,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4203 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1361,(R Z5382 u90 90),Z1361,Z1361⟩,⟨(R Z2236 u111 111),Z6110,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3032 57),(R Z7167 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4564,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨Z2417,Z6422,Z2417,Z2417⟩,⟨Z3382,(R Z7512 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R Z7749 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5156 u84 84),Z958,Z958⟩,⟨Z1937,Z5755,Z1937,Z1937⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6793,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5291,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z2875,Z6920,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z573 76),Z4338,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1388,(R Z5398 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2272 76),Z6182,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7248 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4635,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z5608 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2493,Z6510,Z2493,Z2493⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3509,(R Z7593 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z5068 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1848 100),(R (R Z5628 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2544 121),(R Z6618 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R Z7827 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z5192 u84 84),Z1053,Z1053⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R u126 Z2800 126),Z6834,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨(R Z1206 u32 32),(R Z5324 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z6997 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4447 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5434 u32 32) u96 96),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6298,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7340 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7645 u28 28),(R u65 Z29 65)⟩,⟨Z875,(R Z5093 u84 84),Z875,Z875⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5644 u32 32) u96 96),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2611,Z6718,Z2611,Z2611⟩⟩,⟨⟨Z296,Z3759,Z296,Z296⟩,⟨Z1088,(R (R Z5236 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5811,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩⟩,⟨⟨Z440,(R Z4149 u84 84),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5368 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z679 78),Z4523,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2391 126),Z6370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3351,Z7456,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7726,(R u65 Z62 65)⟩,⟨Z921,(R Z5141 u84 84),Z921,Z921⟩,⟨Z1909,Z5724,Z1909,Z1909⟩,⟨(R u116 Z2648 116),Z6747,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),Z5269,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z5839,Z2064,Z2064⟩,⟨Z2859,Z6892,Z2859,Z2859⟩⟩,⟨⟨(R Z515 u12 12),Z4239,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,(R Z5386 u90 90),Z1369,Z1369⟩,⟨(R Z2240 u111 111),Z6126,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3046 121),Z7201,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4587,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),Z5507,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2423,(R Z6438 u111 111),Z2423,Z2423⟩,⟨Z3388,Z7517,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3675,(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R Z5163 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2735,Z6802,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),Z5858,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2888,Z6927,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4429 u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,(R Z5403 u90 90),Z1392,Z1392⟩,⟨(R u100 Z2276 100),Z6198,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3120 u128 128),(R Z7256 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),Z4649,(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1782,(R (R Z5612 u32 32) u96 96),Z1782,Z1782⟩,⟨(R (R Z2503 u111 111) u128 128),Z6530,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3449,(R Z7558 u111 111),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,Z7607,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5073 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5632 u32 32) u96 96),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2551 121),(R Z6642 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3733,(R Z7847 u111 111),Z247⟩,⟨(R u93 Z1060 93),(R Z5199 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z5794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2809 126),(R Z6841 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3903 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5343 u32 32) u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5994,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),(R Z7028 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4452 u32 32) u96 96),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1590 93),(R (R Z5439 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6314,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3321,(R Z7357 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R Z7675 u111 111),(R u65 Z33 65)⟩,⟨Z883,(R (R (R Z5118 u32 32) u84 84) u96 96),Z883,Z883⟩,⟨Z1879,(R (R Z5648 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2630,Z6725,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z306 7),Z3775,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5240 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2044,Z5815,Z2044,Z2044⟩,⟨Z2836,Z6877,Z2836,Z2836⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4176 u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u30 Z1293 30),(R Z5373 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2209,Z6070,Z2209,Z2209⟩,⟨Z3018,Z7147,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z685 78),Z4546,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),Z5485,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,Z6386,Z2404,Z2404⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R (R Z7738 u28 28) u111 111),(R u65 Z67 65)⟩,⟨Z932,(R Z5147 u84 84),Z932,Z932⟩,⟨Z1920,Z5737,Z1920,Z1920⟩,⟨(R u116 Z2693 116),(R Z6754 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3818,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5278,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z5844,Z2070,Z2070⟩,⟨Z2864,Z6896,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1374,(R Z5390 u90 90),Z1374,Z1374⟩,⟨Z2245,Z6142,Z2245,Z2245⟩,⟨(R u121 Z3056 121),(R Z7212 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4598,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),(R (R Z5600 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2459,Z6474,Z2459,Z2459⟩,⟨Z3415,(R Z7524 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,(R Z7762 u28 28),(R Z162 u12 12)⟩,⟨Z973,(R Z5170 u84 84),Z973,Z973⟩,⟨Z1954,Z5771,Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),Z6811,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5302,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5864,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6953,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4433 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1484 93),(R Z5407 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2280,Z6214,Z2280,Z2280⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7284 u111 111),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4670,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R Z1790 u36 36),(R (R Z5616 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,(R Z6550 u28 28),Z2507,Z2507⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7618,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5636 u32 32) u96 96),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6670,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z271 u14 14),Z3739,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1076,(R Z5204 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R Z6847 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4128 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2183,Z6010,Z2183,Z2183⟩,⟨(R u121 Z2952 121),Z7069,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4456 u32 32) u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1595 93),Z5457,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6334,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3326,Z7406,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z7693 u28 28),(R u1 Z37 1)⟩,⟨Z897,(R (R (R Z5122 u32 32) u84 84) u96 96),Z897,Z897⟩,⟨Z1894,(R (R Z5652 u32 32) u96 96),Z1894,Z1894⟩,⟨(R Z2635 u52 52),Z6730,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R Z5244 u32 32) u96 96),Z1112,Z1112⟩,⟨(R Z2053 u36 36),Z5821,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2849,Z6884,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z470 76),(R Z4190 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,(R Z5378 u90 90),Z1341,Z1341⟩,⟨Z2223,Z6086,Z2223,Z2223⟩,⟨(R u57 Z3022 57),(R Z7160 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4555,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1701 65),Z5493,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2409,Z6406,Z2409,Z2409⟩,⟨Z3375,Z7501,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨Z941,(R Z5152 u84 84),Z941,Z941⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6761 u111 111),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5285,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z5849,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2869,Z6901,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4317 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1379,(R Z5394 u90 90),Z1379,Z1379⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6158 u111 111),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3060 121),(R Z7238 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4618,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),(R (R Z5604 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6494 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3425,(R Z7530 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3707,Z7771,(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5176 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1960,Z5778,Z1960,Z1960⟩,⟨Z2757,Z6818,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z3861,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5871,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2910 116),Z6976,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4437 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5412 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u76 Z2284 76),Z6234,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7295,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z4711,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u100 Z1794 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2518 57),Z6570,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39677 ok39677)
