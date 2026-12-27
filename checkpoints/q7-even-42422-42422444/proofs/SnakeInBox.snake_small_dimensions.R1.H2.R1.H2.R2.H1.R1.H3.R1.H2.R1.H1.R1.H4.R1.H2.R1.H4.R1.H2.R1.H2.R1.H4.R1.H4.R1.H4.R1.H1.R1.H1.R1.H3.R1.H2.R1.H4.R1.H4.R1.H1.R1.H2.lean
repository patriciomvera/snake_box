import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s35416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 116553870311435) (lf 6375596055) (lf 6375596055)) (node (lf 1581245) (lf 1008906378532192310) (lf 1581245) (lf 1581245)) (node (lf 69825498701855) (lf 828747003226963980) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (node (lf 12148056197) (lf 1117019160485757030) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 8634031099575349706824) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 891813891221798932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 810733698323546123) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123812) (lf 9371954881531346681884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291233317385855918090) (lf 1117012562409111638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 10805764233) (lf 1053941275965161483) (lf 10805764233) (lf 10805764233)) (node (lf 103915996881045) (lf 9150638997438796218412) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 8191075019440519381000) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 8191291225207982391364) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 116557292945492) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 8634085132875273601078) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144036915530023070) (lf 7674593209172499939340) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282290339) (lf 8043555121041219354652) (lf 12282290339) (lf 12282290339)) (node (lf 954873085387358340) (lf 9150639012831959007304) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960523) (lf 7010483406417541988374) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570224147) (lf 1053928081825431563) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 7379517379178834346028) (lf 11879702699) (lf 11879702699)) (node (lf 5436448837) (lf 9371981937213971415130) (lf 5436448837) (lf 5436448837)) (node (lf 8523800679) (lf 1071957877524906022) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 100061329932299) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015777091751) (lf 900818886621462580) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 855785093397463048) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 123154362794070) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819292319) (lf 1035933474257207360) (lf 12819292319) (lf 12819292319)) (node (lf 15101304993) (lf 7674701295563557027852) (lf 15101304993) (lf 15101304993))) (node (node (lf 385031) (lf 3506547) (lf 385031) (lf 385031)) (node (lf 12416491657) (lf 8633895967397272535068) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 1008926169741606988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324327) (lf 7231844337501482516506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182836931262867980292) (lf 954857688062918700) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 7822320301741961707564) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 5903588682303826657288) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 891813893100847152) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279039888305635348) (lf 105562176585792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 9150539922645040398388) (lf 12416639157) (lf 12416639157)) (node (lf 2040033) (lf 882780300735184904) (lf 2040033) (lf 2040033)) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595545776) (lf 8486511185782886891584) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15235326117) (lf 6124994653782087483412) (lf 15235326117) (lf 15235326117))) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (node (lf 15771984035) (lf 1008892084881031196) (lf 15771984035) (lf 15771984035)) (node (lf 12101532530700077006856) (lf 1053958868151484500) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718415) (lf 828755800662294560) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 98965106819124) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 8265096202707324796972) (lf 3691405347) (lf 3691405347)) (node (lf 101553310987325458780586000) (lf 828744803935240200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304358887615) (lf 909835988728627270) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572181645) (lf 1144019867529101376) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 9150639001836842729524) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 6272559594774731063308) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375389)))) (node (node (node (node (lf 548869) (lf 3326247) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 119856096297036) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 1144014369366573110) (lf 12953559221) (lf 12953559221)) (node (lf 105785658223678075989245982) (lf 7674539165976971395084) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 1117021359509012586) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1035937872303800392) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 882786897804951572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 900805696441352220) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580074636) (lf 9150638988642703196188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314768067) (lf 1117015860944044118) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 936838889426518052) (lf 2023651) (lf 2023651))) (node (node (lf 1515671) (lf 1116991672963498036) (lf 1515671) (lf 1515671)) (node (lf 846776247694688404) (lf 8043600170231632674868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569875) (lf 7231871349203642138632) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 936857581124190278) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884652048) (lf 1008922873824018516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96114251527134608588390430) (lf 9150639002936354357302) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 193520556818464) (lf 7305676342096147333132) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 95118293049477) (lf 3441003) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503646887) (lf 7379508363183486566428) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 981901273039798348) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962027) (lf 828753600967917590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 1144000076319801372) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 12248998395249496195084) (lf 9150621011627589025888) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798647) (lf 8191246172719034187814) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1008906378532012043) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 9150485879449511854132) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 936849886690279432) (lf 52232641372183) (lf 52232641372183)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 128651921014870) (lf 15101075617) (lf 15101075617)) (node (lf 140200551833775) (lf 954868679890862144) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 8191246158425383026700) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 864776895462899740) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 1035951066443415628) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538450182222) (lf 7453250302382673575962) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12147925139) (lf 1035922479140667403) (lf 12147925139) (lf 12147925139)) (node (lf 1450157) (lf 9150485875051465343020) (lf 1450157) (lf 1450157)) (node (lf 13893198023) (lf 5682263782215928414216) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 7305766433879904206896) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397525) (lf 105562176667712) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 1116991671688151092) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 891787499989942280) (lf 52232909840411) (lf 52232909840411)) (lf 3293461))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 1144034160575987723) (lf 15235113123) (lf 15235113123)) (node (lf 9445602263833815416992) (lf 9371981922920320254016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1605796) (lf 7305604288900155785236) (lf 1605796) (lf 1605796))) (node (node (lf 1187857) (lf 85770966892555) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1144000075715411996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8634058127770183745620) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 882806692772347936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832446984211) (lf 954862082686615563) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 14027448521) (lf 8191029983444245594120) (lf 14027448521) (lf 14027448521)) (node (lf 140204310257855) (lf 1071965575314260038) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414157133615939724) (lf 109960491614280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819341467) (lf 8043645207327418089526) (lf 12819341467) (lf 12819341467)) (node (lf 15101305051) (lf 7231790286609372577804) (lf 15101305051) (lf 15101305051)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 128652189450316) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 1053942375477067830) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862863) (lf 7305631306099873546252) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 614411) (lf 3342687) (lf 614411) (lf 614411)) (node (lf 30239724199971) (lf 1144042956669141003) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412161093) (lf 8265123239698251857992) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 936830093333495828) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027202705) (lf 954848891969896476) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173196812426) (lf 1117021358502264918) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859763) (lf 792724800862027814) (lf 1859763) (lf 1859763))) (node (node (lf 1515669) (lf 864791188308672523) (lf 1515669) (lf 1515669)) (node (lf 34638307680279) (lf 7379562419573154644020) (lf 34638307680279) (lf 34638307680279)) (node (lf 186922681647124) (lf 747672311913824264) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260675) (lf 999913473465630800) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3162431) (lf 1597579) (lf 1597579)) (node (lf 106113677910173) (lf 1053958868151468043) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8486403099391829803072) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 7453277316283856453644) (lf 15101321437) (lf 15101321437))) (node (node (lf 774704907479523466) (lf 3244399) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879637157) (lf 9371756723147742019612) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 1117009263874179148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139946) (lf 7305766419586253045782) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161240211) (lf 864785695515344940) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 7379562415175108132908) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 9372063005305799114848) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 7305703380186586021930) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698143899) (lf 1116992772206690358) (lf 14698143899) (lf 14698143899)) (node (lf 135802505322647) (lf 981883680853688372) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419007622332438) (lf 7231979435594699227144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 136347495612427) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 9371900858127027437632) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925347) (lf 8191264172823892541452) (lf 1925347) (lf 1925347))) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 900805692481929244) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1053968763756265548) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 7674728324857902694426) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 981879282807177260) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 891817192172601406) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 1035933476472012864) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622839) (lf 9371927873127721943092) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 936823496263729160) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 1053965465221333003) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 109956934762568) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 109960223064075) (lf 5435957261) (lf 5435957261)) (node (lf 3288702989) (lf 1008892084881113116) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 9150593983432754987092) (lf 13490495625) (lf 13490495625)) (node (lf 17248936113) (lf 7305766425083811184672) (lf 17248936113) (lf 17248936113))) (node (node (lf 84023517546408279781031942) (lf 981883680853491723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 8634058105779951190060) (lf 1466531) (lf 1466531)) (node (lf 15101206673) (lf 7305604282303086018568) (lf 15101206673) (lf 15101206673)) (node (lf 1153061708849987774) (lf 130854232637544) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2214846491) (lf 1008916274136809483) (lf 2214846491) (lf 2214846491)) (node (lf 12819259547) (lf 900819986804178998) (lf 12819259547) (lf 12819259547)) (node (lf 15101304989) (lf 8191020978444014092300) (lf 15101304989) (lf 15101304989)) (lf 3211553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 139646433067015) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 8634058111277509328950) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 6272640659568023879692) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3490145) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 7379472334386467536924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295802051) (lf 9150593976835685220424) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755017) (lf 7305604289999667413014) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 1008892084880637963) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8486313016404165951532) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 8634085152666482901082) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 909828290939273254) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302433935496) (lf 100064886882358) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578646) (lf 8043645206227906461748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1144030862645379156) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117047) (lf 954868679756578880) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321377) (lf 999900281742016524) (lf 15101321377) (lf 15101321377))) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 11879637129) (lf 819740899860201500) (lf 11879637129) (lf 11879637129)) (node (lf 127007083520195) (lf 126450683002956) (lf 127007083520195) (lf 127007083520195)) (node (lf 876621) (lf 8191246163922941165590) (lf 876621) (lf 876621))) (node (node (lf 46732801122323) (lf 94563100622855) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 8633941012189639344172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 9372063010803357253738) (lf 7449731147) (lf 7449731147)) (node (lf 1144050661371723958) (lf 101166479114282) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143888236565) (lf 1144014369366392843) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 1116991671688069172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745097) (lf 855758702970912776) (lf 1745097) (lf 1745097)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 1008926169741606923) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421881) (lf 8265123235300205346880) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 936825695286984716) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 9150485866255372320796) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1144042956669141068) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 828753601639006240) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 864790093830291508) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 1116987273641558060) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 5903633718300100444168) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563509310) (lf 891820490707484740) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506840682645) (lf 1053947873035026443) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515701) (lf 9371954894725486215220) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 5682263784414951669772) (lf 122610245066955) (lf 122610245066955)) (lf 3195163))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 1144037459715145824) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 1117002666804346952) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 8191102047635353419796) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 126452897726475) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8265123215508996046876) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 9150639019429028773972) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181819056) (lf 7674737335355692335136) (lf 17181819056) (lf 17181819056))) (node (node (lf 100615985488019) (lf 1035926879402246196) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856916) (lf 8634085127377715462188) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107603027) (lf 828750301493461000) (lf 6107603027) (lf 6107603027)) (node (lf 17249067233) (lf 7453376426261984362564) (lf 17249067233) (lf 17249067233))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 104466222563482) (lf 9371846809433940754486) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701915) (lf 7231799293808627335180) (lf 69825498701915) (lf 69825498701915)) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 9060401228) (lf 6375858207) (lf 6375858207)) (node (lf 1548469) (lf 1035927976699068470) (lf 1548469) (lf 1548469)) (node (lf 52232909938767) (lf 7231817308207136849932) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13490069641) (lf 3359067) (lf 13490069641) (lf 13490069641)) (node (lf 1482917) (lf 1117019159478976523) (lf 1482917) (lf 1482917)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 101165002719252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 819740903148535836) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 8634112140179386712092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 1144034160575987798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 101166076461092) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 1053941278180196404) (lf 12416458903) (lf 12416458903)) (node (lf 846777897163571364) (lf 9371999926323713490988) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916739) (lf 720650714149552136) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 936856481612562500) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 116554004594699) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672799) (lf 8634112154473037873206) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 747674510937079820) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 9371999941716876279880) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 819749695282135084) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 9150639022727563657306) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 8191210143922015158310) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671595675) (lf 981884783385329718) (lf 10671595675) (lf 10671595675)) (node (lf 135802505339063) (lf 900818887292551220) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470535) (lf 882806691161735176) (lf 52232641470535) (lf 52232641470535)) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454621) (lf 123151745466379) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325175) (lf 1053947873035124800) (lf 17114325175) (lf 17114325175)) (node (lf 17248821457) (lf 882782499758440460) (lf 17248821457) (lf 17248821457))) (node (node (lf 385055) (lf 3539315) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 9150404801462079504412) (lf 12416589961) (lf 12416589961)) (node (lf 1035941177416278150) (lf 1053962166686400588) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833839) (lf 7305631313796454940698) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182981046450943836164) (lf 954857684640038923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450159) (lf 900814489246040108) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 6272523563778688778248) (lf 14027448519) (lf 14027448519)) (node (lf 25233924200) (lf 909828291610361904) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305635340) (lf 105558217064459) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 9371900851529957670964) (lf 12416639157) (lf 12416639157)) (node (lf 2040009) (lf 7453376393276635529224) (lf 2040009) (lf 2040009)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 1117012562409111563) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545760) (lf 8634085138372831739968) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1851588) (lf 675621314945531924) (lf 1851588) (lf 1851588))) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 1035913683047907356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 1117009263874195540) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718383) (lf 7305676353091263610912) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136348821) (lf 98961147199499) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 8486457131592242069548) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 7231799291609604079624) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304358756543) (lf 936857586492899398) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6936696433977169445004) (lf 109960223096904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711688377) (lf 9371999930721760002100) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 6493920523659648335884) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391773)))) (node (node (node (node (lf 548871) (lf 3162411) (lf 548871) (lf 548871)) (node (lf 12819112095) (lf 123154362794060) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 8265096208204882935862) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 693631315408535564) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 1117021358502264843) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1053952271081717832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 900805692213133323) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 9371999917527620468764) (lf 1433647) (lf 1433647)) (node (lf 981897982089117834) (lf 1144037459110920278) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635))) (node (node (lf 12416458901) (lf 1144013270459334708) (lf 12416458901) (lf 12416458901)) (node (lf 846777897163456660) (lf 8264961099116549947444) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 981901281160872082) (lf 7305658325498614562824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 999907975907491910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 1035944471588290644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11732696719070564040734) (lf 9371999931821271629878) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 6346382602072256233604) (lf 3457387) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005875298467) (lf 810733699934355484) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 1008922871206674508) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 8191102048734865047574) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 1144000075715018763) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8633895976193365557292) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 9371981940512506298464) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 936839988938145830) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 1035927978913873974) (lf 14698127515) (lf 14698127515)) (node (lf 105015642841239) (lf 9371846808334429126708) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907479) (lf 999900281473581064) (lf 65427317907479) (lf 65427317907479)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 128649974693899) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551833759) (lf 8486457142587358347328) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 891789699013197836) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 3424633) (lf 1187979) (lf 1187979)) (node (lf 101166211170440) (lf 864776896133988380) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 1053965465221333068) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538450182190) (lf 855785094605422618) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295408787) (lf 1053936877918584839) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 9371846803936382615596) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 5903624711100845686792) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 7674737344151785357360) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397517) (lf 981890277923356683) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 1144013269855027252) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 8781541966586139164680) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162391))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 9150639008433912496192) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 98965106622475) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 9150566961834990714964) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 891813892027105312) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 98965106901044) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 1053936877918928940) (lf 1499315) (lf 1499315)) (node (lf 15101206735) (lf 675614717875765256) (lf 15101206735) (lf 15101206735)) (node (lf 140203773386943) (lf 111063023288394) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414155484147122316) (lf 981894678989979720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685041835) (lf 8633941017687197483062) (lf 12685041835) (lf 12685041835)) (node (lf 14832853205) (lf 7305577262904345001996) (lf 14832853205) (lf 14832853205)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 136348502523980) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 1116992771199778870) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 7453205258689818394636) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1155211) (lf 3375457) (lf 1155211) (lf 1155211)) (node (lf 56628540137507) (lf 1144050653854679160) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926090784102505085681668) (lf 9150566955237920948296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 999880488116797460) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7674638256168252833928) (lf 954848888546885643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 810742496698466348) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 1144042956669141078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691))) (node (node (lf 1319049) (lf 900819990092513334) (lf 1319049) (lf 1319049)) (node (lf 30239992635415) (lf 864790089602433076) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 828755799051681800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 1071971067906293840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 1117009264881107028) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 8633977051981774651456) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 891813890684928012) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416508069) (lf 7379517370382741323804) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1144030862041055308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857655943338) (lf 8191210135125922136086) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7748434236364146507923) (lf 864785690750451723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 864785691555921964) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 909828291207708714) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 1116992771199516683) (lf 14698111123) (lf 14698111123)) (node (lf 135801968320663) (lf 1008905279020564532) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 7305766411889671651336) (lf 15101239497) (lf 15101239497)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 139647037456470) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 981890277923536960) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 909804097522712588) (lf 1859779) (lf 1859779))) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 900805693153017884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259986953) (lf 1117019159478976588) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943847) (lf 7674737332057157451802) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537312389) (lf 819754097288069172) (lf 10537312389) (lf 10537312389)) (node (lf 1581233) (lf 1008900880974053420) (lf 1581233) (lf 1581233)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 909831590682116158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230805) (lf 1035933474257109003) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 8486511179185817124916) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287405265141786) (lf 999873891047030792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 1117015861950873696) (lf 12148056227) (lf 12148056227)) (node (lf 6644342851) (lf 981894675969966152) (lf 6644342851) (lf 6644342851)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 9060319243) (lf 2214731785) (lf 2214731785)) (node (lf 3020201997) (lf 1053928081825906716) (lf 3020201997) (lf 3020201997)) (node (lf 14027399305) (lf 9371954912317672259668) (lf 14027399305) (lf 14027399305)) (node (lf 16040730801) (lf 7305793446681575456800) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671546515) (lf 1008905279020367879) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 9150566939844758159404) (lf 1466515) (lf 1466515)) (node (lf 1008921229322158224) (lf 7674539163777948139528) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153061708313116862) (lf 7674737351848366751806) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2214846487) (lf 1035937874518523976) (lf 2214846487) (lf 2214846487)) (node (lf 12819194011) (lf 8486403093894271664182) (lf 12819194011) (lf 12819194011)) (node (lf 14832803997) (lf 666609717644263436) (lf 14832803997) (lf 14832803997)) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 139647037456460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 9150566945342316298294) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479582) (lf 828753600296828940) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 10847144912192639614982) (lf 774704902915325980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295834821) (lf 9371954905720602493000) (lf 14295834821) (lf 14295834821)) (node (lf 197919140266056) (lf 8191048005539336503318) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 3422724115) (lf 1035913685262712860) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 8633886968994110799916) (lf 4228243495) (lf 4228243495)) (node (lf 5167996997) (lf 9150593986731289870426) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 936849888703545382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 954863185621057590) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 8265006135112823734324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804037) (lf 7305703361494888349704) (lf 14832804037) (lf 14832804037)) (lf 3383707))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 12953329821) (lf 1144030862041055243) (lf 12953329821) (lf 12953329821)) (node (lf 140200686117039) (lf 105558888251456) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345490641) (lf 101164465848332) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 8043600157037493141532) (lf 12416508041) (lf 12416508041)) (node (lf 127007486173379) (lf 128649974693964) (lf 127007486173379) (lf 127007486173379)) (node (lf 876589) (lf 891795196571336726) (lf 876589) (lf 876589))) (node (node (lf 29139004465157) (lf 94567060308012) (lf 29139004465157) (lf 29139004465157)) (node (lf 1369121227842879504) (lf 9150449846254446313516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7674737340853250474026) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 900825487650652224) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 1144013269854945332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040021) (lf 7305793433487435923464) (lf 2040021) (lf 2040021)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 8781587004781436207116) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 954848888547278876) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874249) (lf 1144050653250650188) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 7305658338692754096160) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408773) (lf 900818890580885556) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 1144008871808434220) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 6051207670890045292552) (lf 53331750395977) (lf 53331750395977)) (node (lf 141304358953183) (lf 936856486981271620) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 103914654638221) (lf 1116998269764829248) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 8634112153373526245428) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 5903624713299868942348) (lf 122610245066907) (lf 122610245066907)) (lf 3244315))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 1144037459110920203) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 1144024264971223112) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 828755799856988180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 136348502523915) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 9150566931048665137180) (lf 103915728511141) (lf 103915728511141)) (node (lf 58829979607107) (lf 9371999948313946046548) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973613744) (lf 8191246169420499304480) (lf 15973613744) (lf 15973613744))) (node (node (lf 819742003734659206) (lf 1035926877187244043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1387137825643986964) (lf 9150593961442522431532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 7231844327605877866504) (lf 6107619411) (lf 6107619411)) (node (lf 17249067201) (lf 7674737355146901635140) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228112411) (lf 1144024265575612488) (lf 4228112411) (lf 4228112411)) (node (lf 104466222497946) (lf 954863182198439990) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332690001999) (lf 7305586270103599759372) (lf 53332690001999) (lf 53332690001999)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 86441664369572614550798358) (lf 5771984907) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548461) (lf 1053942375476985910) (lf 1548461) (lf 1548461)) (node (lf 69825364451415) (lf 7305604284502109274124) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 1351813) (lf 1144040758250029158) (lf 1351813) (lf 1351813)) (node (lf 15235342531) (lf 981894675970048072) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 7305793440084505690132) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 819740897712504843) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123788) (lf 9150620974244193681436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416439491) (lf 1035951066443415638) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 7674737337554715590692) (lf 679987) (lf 679987))) (node (node (lf 1319063) (lf 1116991672695062580) (lf 1319063) (lf 1319063)) (node (lf 846777897163571348) (lf 9372062976718496792620) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14295916691) (lf 828753600028393480) (lf 14295916691) (lf 14295916691)) (node (lf 2105537) (lf 999906876395864132) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1138823) (lf 3506485) (lf 1138823) (lf 1138823)) (node (lf 53330676293649) (lf 981901276059746388) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732417495893667069982) (lf 9150620988537844842550) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 8781397853597086302220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282355879) (lf 8633850931400998748188) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 9372062992111659581512) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164155175485482) (lf 8191075027137100775446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013707411) (lf 1116978477548142603) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 7822239236948668891180) (lf 12819243183) (lf 12819243183)) (node (lf 5436448781) (lf 9371999951612480929882) (lf 5436448781) (lf 5436448781)) (node (lf 8523800631) (lf 7674728331454972461094) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194837147) (lf 981884780365135883) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 8486403092794760036404) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 891813890416492552) (lf 47834326425623) (lf 47834326425623)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 12953329809) (lf 126452897726550) (lf 12953329809) (lf 12953329809)) (node (lf 17114325167) (lf 1116998268757835840) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 7453376395475658784780) (lf 15101206689) (lf 15101206689))) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 9371765730346996776988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 1117012562409111628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 7674566195271317061658) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981059645083369476) (lf 981879282806915083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460911) (lf 8265042159511796252716) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 999900284157935664) (lf 16712130745) (lf 16712130745))) (node (node (lf 1279038238836817932) (lf 105562445021248) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 981883680853770292) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354475966664) (lf 7674737322161552801800) (lf 136354475966664) (lf 136354475966664)) (lf 3227925))) (node (node (node (lf 73735) (lf 3391821) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 1117012563684425818) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595480224) (lf 8634112159970596012096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1851556) (lf 828747003763834900) (lf 1851556) (lf 1851556))) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1053928081825824796) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1144030862041071700) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485287) (lf 7305703374689027883040) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136283269) (lf 98965375254580) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482931) (lf 8634031084182186917932) (lf 1482931) (lf 1482931)) (node (lf 12396644407632502292496) (lf 7305586267904576503816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140204310388959) (lf 999907981276201030) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117288054694580748428) (lf 954873081225707592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2039993) (lf 864791189114060854) (lf 2039993) (lf 2039993)) (node (lf 990912328639266970) (lf 828743704692031500) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440925)))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 123151745384459) (lf 14966595743) (lf 14966595743)) (node (lf 12953559197) (lf 8634031089679745056822) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 828750301761896460) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 221195) (lf 3244383) (lf 221195) (lf 221195)) (node (lf 12148056197) (lf 1117021359777448042) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 1117002666804428872) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 8191246162823429537812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879587985) (lf 85770967285788) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 1053955576127045770) (lf 1117019159478976598) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603))) (node (node (lf 1319061) (lf 1144013269854748683) (lf 1319061) (lf 1319061)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 8781650087062056714310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225552) (lf 1035944469373550603) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575607) (lf 900825483691229248) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457250336) (lf 765688909446594572) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 702640716170477700) (lf 3539307) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 127005875364007) (lf 8043591149838238384156) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883331) (lf 1035944469373550668) (lf 56630687883331) (lf 56630687883331)) (node (lf 129207851638955) (lf 999900282413105174) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 810742494416699403) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 9150639026026098540640) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 999890383721447462) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 1053942377423388726) (lf 10671579283) (lf 10671579283)) (node (lf 105015642742935) (lf 954862082686812212) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 101164197412872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 128652189450326) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 8634031095177303195712) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913024035) (lf 8781541968785162420236) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 8043645193033766928412) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 1117015860944044108) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 909828290133966874) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626131) (lf 1053936880133685292) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 954857684640301100) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 828743704423596040) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 8191246178216592326704) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682651) (lf 1008911878707740736) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515703) (lf 8634058110177997701172) (lf 1515703) (lf 1515703)) (node (lf 1558297154224275482) (lf 7674755336560062316552) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211543))) (node (node (node (lf 1122439) (lf 3260753) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9371999937318829768768) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616163) (lf 828750302298767380) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 2214731789) (lf 100064618266635) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 9371927890719907987540) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 999900283084193824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256632915856606773254) (lf 98961818288139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1116987273641639980) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 8781325793804024987656) (lf 15101206729) (lf 15101206729)) (node (lf 1153061708850118878) (lf 114361558171728) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8117414157133615890572) (lf 981894675969933323) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684976283) (lf 900819986133090358) (lf 12684976283) (lf 12684976283)) (node (lf 14832853149) (lf 7453151215494289850380) (lf 14832853149) (lf 14832853149)) (lf 3490079)))) (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 136347495530507) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1144014369366655030) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 7674566187574735667212) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 56628540203047) (lf 1144050653250650123) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 9371927884122838220872) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365720617126) (lf 5903651740395191353366) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 85770967367708) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1144050653250650198) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 882806693175001126) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1515681) (lf 100060658843655) (lf 1515681) (lf 1515681)) (node (lf 34638307581975) (lf 7822284277342989189172) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 7305676339897124077576) (lf 186922681532436) (lf 186922681532436)) (node (lf 3449251) (lf 1071978764487688286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 12953329823) (lf 1117009263874179083) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372719) (lf 9150485886046581620800) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425))) (node (node (lf 139275) (lf 3309935) (lf 139275) (lf 139275)) (node (lf 11208532105) (lf 819740899189112860) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 119852807929932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207784521898) (lf 7674728322658879438870) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1220629) (lf 900814492534374444) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 9371999958209550696550) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 936849888971980842) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043492070650799079562) (lf 1116992772475125814) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 1035926877187440692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950549) (lf 7674701293364533772296) (lf 16711950549) (lf 16711950549)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 3422871587) (lf 139646433148939) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028256) (lf 1053947873035206720) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 8781559983183671934988) (lf 1859747) (lf 1859747))) (node (node (lf 1302667) (lf 3187075) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 8486403079600620503068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1144040757645852748) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 936833391868379162) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147990677) (lf 864790093561856052) (lf 12147990677) (lf 12147990677)) (node (lf 1450129) (lf 1035922479140929580) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125297862) (lf 8191020976244990836744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563640414) (lf 999903583229689918) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914386186381) (lf 1053947873035026439) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 8634085131775761973300) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350219) (lf 8781650052977196253192) (lf 122610379350219) (lf 122610379350219)) (lf 3326231))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 1351843) (lf 1117015860944044043) (lf 1351843) (lf 1351843)) (node (lf 5033746499) (lf 1008916274136842312) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 8191075026037589147668) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473609) (lf 9060401163) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 1116978477548617756) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 8634112170965712289876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248690353) (lf 7674728328156437577760) (lf 17248690353) (lf 17248690353))) (node (node (lf 12282159251) (lf 1008905281637974068) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 9371927868729675431980) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 6125039683181291503624) (lf 1728595) (lf 1728595)) (node (lf 17249067257) (lf 8191246185913173721150) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228128799) (lf 1035937872303685643) (lf 4228128799) (lf 4228128799)) (node (lf 12013887643) (lf 8633977046484216512566) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 139646433067019) (lf 1318945) (lf 1318945)) (node (lf 69823350956079) (lf 9371927874227233570870) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371954918371161129118) (lf 7305658327697637818380) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912193109417990) (lf 7822194192156302082076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495621) (lf 8634112164368642523208) (lf 13490495621) (lf 13490495621)) (node (lf 197920146923592) (lf 6125039690877872898070) (lf 197920146923592) (lf 197920146923592))) (node (node (lf 5570207763) (lf 1035913683047514123) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 9371954915616207143002) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 999900283486847014) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404098780955983101962) (lf 954863182198259723) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091763) (lf 8486367063997741006900) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803989) (lf 7674638242969750470664) (lf 14832803989) (lf 14832803989)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 119855827861590) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117023) (lf 981890277923455040) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025113761) (lf 7305766414088694906892) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253963) (lf 3391859) (lf 253963) (lf 253963)) (node (lf 12416589989) (lf 8264961085922410414108) (lf 12416589989) (lf 12416589989)) (node (lf 927851487757353094) (lf 136347495612492) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 630829) (lf 936831192845123606) (lf 630829) (lf 630829))) (node (node (lf 46732801187861) (lf 94563100622859) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 9371810775139363586092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 5534653800828964536328) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 909820590197129258) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15944730714125) (lf 900825483422728203) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651826838) (lf 8265096207105371308084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 7674728314962298044424) (lf 16711950537) (lf 16711950537)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 1053962168632688730) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 8634058116775067467840) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 1071933684510949388) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 15772000427) (lf 85767678951452) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023300) (lf 981901273039814740) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911055) (lf 7674593220167616217120) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295670933) (lf 900818886352863243) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 954857684774584364) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 6124994647185017716744) (lf 53331750395921) (lf 53331750395921)) (node (lf 141304358953151) (lf 999906881764573252) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 121506840682637) (lf 1116998268757737483) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 9150620987438333214772) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (lf 3277083))) (node (node (node (lf 1188989884648439812) (lf 3408215) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11611185285) (lf 1053968765702455398) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 954873077937373256) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 828759098391920660) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219409) (lf 774704900767711243) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 9371927859933582409756) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 1035947767908483158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140753461969072) (lf 891800694129475616) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10805764245) (lf 1053941275965161479) (lf 10805764245) (lf 10805764245)) (node (lf 169328347742228) (lf 8634112148975479734316) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151171) (lf 7305631303900850290696) (lf 5839151171) (lf 5839151171)) (node (lf 2105593) (lf 891820485338775620) (lf 2105593) (lf 2105593))) (node (node (lf 6375596059) (lf 1144024264971190283) (lf 6375596059) (lf 6375596059)) (node (lf 103366039781530) (lf 100061330112566) (lf 103366039781530) (lf 103366039781530)) (node (lf 69825498701911) (lf 6125012663782550487052) (lf 69825498701911) (lf 69825498701911)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 119852807847947) (lf 10805829787) (lf 10805829787)) (node (lf 1548445) (lf 1116992771199696950) (lf 1548445) (lf 1548445)) (node (lf 105784551419033653416149022) (lf 7453178237092054122508) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1646729) (lf 3440987) (lf 1646729) (lf 1646729)) (node (lf 99517413499013) (lf 1144040757645852683) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 1008916274136924232) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 8191237155624174780436) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 864776899422322716) (lf 10805715081) (lf 10805715081)) (node (lf 846771849111306380) (lf 9371981903129110954012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129207314800843) (lf 1053965465221333078) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 8191246171619522560036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237129) (lf 1116991671687872523) (lf 1237129) (lf 1237129)) (node (lf 828761849185206420) (lf 819754093328646196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569923) (lf 7010510420318724866056) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 8191291226307494019142) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 10625612834976808796176) (lf 981901273039798283) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732696719620923834398) (lf 9371981917422762115126) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 193520556818512) (lf 828755799320117260) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95118293082253) (lf 3391851) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 9150359765465805717532) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 116554004594764) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 720658410730946582) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 1116978478823964700) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 5167947789) (lf 9372063002007264231514) (lf 5167947789) (lf 5167947789)) (node (lf 7986798679) (lf 7674737338654227218470) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 1008906381149601846) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669479) (lf 8633977045384704884788) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 909828288926007304) (lf 65427317907527) (lf 65427317907527)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 15100813457) (lf 126450683002891) (lf 15100813457) (lf 15100813457)) (node (lf 17114325151) (lf 1144019866924712000) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005126304) (lf 7674737324360576057356) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 7379562406379015110684) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 1144034160575987788) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 828753601236353050) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312403) (lf 1008900880973791243) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 8633977040986658373676) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477880) (lf 101166881767472) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1279039888305586188) (lf 954868683179196480) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 1053941275965440052) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3277077))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933327044768) (lf 9150620994035402981440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15168209060) (lf 7231817312605183361044) (lf 15168209060) (lf 15168209060))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 1116978477548535836) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8265123246295321624660) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485263) (lf 855785095008075808) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230220957683957892) (lf 954862086109429812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502259728) (lf 7674521149379438624776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204310388927) (lf 108864000032838) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615939732) (lf 109960223178824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819341483) (lf 7822284278442500816950) (lf 12819341483) (lf 12819341483)) (node (lf 999919527894007962) (lf 7010429357724455305228) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473693)))) (node (node (node (node (lf 286731) (lf 3244331) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 126450682920971) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 981884780365398070) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195679) (lf 7231844329804901122060) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 3318163) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 1144042957273284714) (lf 1368103) (lf 1368103)) (node (lf 42336097181763) (lf 1144024264971305032) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720846502) (lf 891794097059708948) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027071633) (lf 85767007469579) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 810742496027377708) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173398212746) (lf 1144040757645852758) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1859795) (lf 8191147093527231856678) (lf 1859795) (lf 1859795))) (node (node (lf 1220745) (lf 864791193073483830) (lf 1220745) (lf 1220745)) (node (lf 34638307680295) (lf 9371765743541136310324) (lf 34638307680295) (lf 34638307680295)) (node (lf 186922681647172) (lf 8191102041038283653128) (lf 186922681647172) (lf 186922681647172)) (node (lf 3252619) (lf 936859780147445834) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522871) (lf 1335435) (lf 1335435)) (node (lf 10805829789) (lf 1053958870097805396) (lf 10805829789) (lf 10805829789)) (node (lf 12953575599) (lf 900825484362317888) (lf 12953575599) (lf 12953575599)) (node (lf 193520556703776) (lf 828759097855049740) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 774698310208405636) (lf 3162479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8486322024707295297670) (lf 8633886960198017777692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 1053958868151468108) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139978) (lf 101165136936982) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 9371765739143089799212) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 9371999954911015813216) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 8781650069469870669862) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 1053942377691824182) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 98961818484788) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 1071957875511640072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 7674755338759085572108) (lf 1892579) (lf 1892579))) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 8633941003393546321948) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 1144037459110920268) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538449985582) (lf 101165405372442) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108525670547) (lf 1116987273641295883) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 94563771973676) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 17181671612) (lf 936845486496284720) (lf 17181671612) (lf 17181671612))) (node (node (lf 86322065875085) (lf 1008911876090232843) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 9150566944242804670516) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 8191291192222633558024) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 1315075282931302404) (lf 1053965467167572064) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5033730115) (lf 954873077803089992) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 105562176487435) (lf 3288473613) (lf 3288473613)) (node (lf 3288703013) (lf 981870486714236956) (lf 3288703013) (lf 3288703013)) (node (lf 14027399365) (lf 8634085149367948017748) (lf 14027399365) (lf 14027399365)) (node (lf 17248936145) (lf 101165808025632) (lf 17248936145) (lf 17248936145))) (node (node (lf 10256777031044682629126) (lf 981883683873701940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 5903651732698609958920) (lf 14027399313) (lf 14027399313)) (node (lf 1153061708850118846) (lf 122058139566174) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 12819259563) (lf 7822320307239519846454) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 7674512144379207122956) (lf 15101305045) (lf 15101305045)) (lf 3178785)))) (node (node (node (node (lf 548899) (lf 3244337) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 136348770959436) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 8265123229802647207990) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479630) (lf 7674584201973245181964) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 10846928735012479320070) (lf 6715389547731715719196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495683) (lf 8486511190180933402696) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 828747003898052630) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 85767678558219) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8264952087519248678956) (lf 4228243499) (lf 4228243499)) (node (lf 5436448843) (lf 8486511200076538052698) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 891813892429758502) (lf 2023543) (lf 2023543))) (node (node (lf 1515657) (lf 100060658843659) (lf 1515657) (lf 1515657)) (node (lf 11437512784544503578662) (lf 864790090273521716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 7674611221371986198536) (lf 14295916741) (lf 14295916741)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 15100813471) (lf 1117009265149542484) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372703) (lf 9371846814931498893376) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821471) (lf 936849886958714892) (lf 17248821471) (lf 17248821471))) (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (node (lf 12416589991) (lf 7822239228152575868956) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 123151745466444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071985919098699946) (lf 7674737329858134196246) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 29139004465171) (lf 900814488306286603) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 8486367059599694495788) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 9372063008604333998182) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 999900283755282474) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1144014369970962486) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 1053941275965358132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 8191210127429340741640) (lf 1843413) (lf 1843413)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 6644097059) (lf 1008926172358901850) (lf 6644097059) (lf 6644097059)) (node (lf 175926222913568) (lf 1144019866924793920) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 8191291194421656813580) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433739) (lf 3219847) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 8633977032190565351452) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120437257) (lf 1117021358502264908) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 7305649331493499338784) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295474325) (lf 864790088797028363) (lf 14295474325) (lf 14295474325)) (node (lf 12953460881) (lf 1053936877918847020) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 666607518621007880) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 104465953521726) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230797) (lf 1053947874981527616) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184565) (lf 9150593965840568942644) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 5534689831825006821388) (lf 121510733373595) (lf 121510733373595)) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185315) (lf 1117015862219309152) (lf 11611185315) (lf 11611185315)) (node (lf 6644359235) (lf 1053952271081635912) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 123154362793995) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 1144000075715493916) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 17181819088) (lf 882793494874718240) (lf 17181819088) (lf 17181819088))) (node (node (lf 12282224791) (lf 1008905279020367883) (lf 12282224791) (lf 12282224791)) (node (lf 169328347856932) (lf 8486511174787770613804) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839167571) (lf 6493974564656153624584) (lf 5839167571) (lf 5839167571)) (node (lf 2105599) (lf 936853183077679166) (lf 2105599) (lf 2105599))) (node (node (lf 6375612447) (lf 1053952273028038728) (lf 6375612447) (lf 6375612447)) (node (lf 104466222563498) (lf 9150485880549023481910) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332690034775) (lf 828744804203675660) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 53330676293663) (lf 139647305891916) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956063) (lf 8486511180285328752694) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 7453232280287582666764) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 774704903586414620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295801989) (lf 9150620998433449492552) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 828750302432985110) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 1053928083772227612) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 9371756731943835041836) (lf 7449600047) (lf 7449600047)) (node (lf 5167996941) (lf 9150621008329054142554) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 101166210678822) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 100064618528822) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957927) (lf 8633941016587685855284) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 792708308187611144) (lf 14295802005) (lf 14295802005)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 119852807929867) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819292335) (lf 1008911876090331200) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 7453340366678639755276) (lf 15101305041) (lf 15101305041))) (node (node (lf 647179) (lf 3424627) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 8486322014807327686684) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 139646433149004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 828750302701420570) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 94567328743468) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369129474381430800) (lf 900814488574951468) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 936842187961401386) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888187405) (lf 105558217064455) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 8634031088580233429044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 8191237149027105013768) (lf 1843401) (lf 1843401)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 1053962166686400523) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 9150566950839874437184) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442787) (lf 5903633724897170210836) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (node (lf 15772016811) (lf 981870486714155036) (lf 15772016811) (lf 15772016811)) (node (lf 12101532526851584983048) (lf 1008922871206690900) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911023) (lf 8191102054232423186464) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 98961147199495) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 8043735273822407524396) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 6493929528659879837704) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304358887647) (lf 107764488405060) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581241) (lf 9371981916323250487348) (lf 1581241) (lf 1581241)) (node (lf 999920078253867210) (lf 6124985642184786214924) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235))) (node (node (node (lf 1188989885118226438) (lf 3424599) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1417381) (lf 1053968763756265483) (lf 1417381) (lf 1417381)) (node (lf 15235326147) (lf 8486457146985404858440) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 855785094202769428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 810733703893778460) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 8634085118581622439964) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291179273090748661770) (lf 1053962166686400598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181573296) (lf 936836690403262496) (lf 17181573296) (lf 17181573296))) (node (node (lf 1237141) (lf 1053941277911760948) (lf 1237141) (lf 1237141)) (node (lf 103916265447573) (lf 9150620983040286703660) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 7674566185375712411656) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 7674755369545411149892) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 116557292929100) (lf 4228112407) (lf 4228112407)) (node (lf 104465551409306) (lf 981884780365316150) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701903) (lf 6272586616372495335436) (lf 69825498701903) (lf 69825498701903)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p35416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec064511d8222446e2a180e6a233044488bc54501cd1ffe3ff80a28f8f22cc3e3511588a2089a889c08f212144461aa90fca06321343ce47b5819240c43da510f9086210422b510d8686039a885c7d9109d44261e683b6a1c711d4871506fa0de0322825c3152095441e0889102a20b213c42fc8d710bd440e04b832101cd143e04c850e80f7019406487b511aa1e7403d800721b10d3e1a780e6a0e30324838816ea20318d437f45138132144a87fc0c90f6a235443385170ac543f6038832301cd43ee26b8560a1eb07ec04690f4a1f3188c2b34ac788a22b1a87bc395100d43d608f90f3872a4242878c03d014543be849880ea1db03d429a90dea1d314b4032847521d143ae03290e989a212ca873c0f50a7619cc86f47bf8f7e0322215c75308554396032816ea1c71a8c2814fbf8c4a3efa870d09310d5437e269885180ca214286ec7b50191436e172833aa1b3413414c48bd91b222f438350d380ca434a86bd093102d4356079807f80ca01fa869c04100ed4346079830f100d433e0329066a19b019402184d900f1432e228833ea0af18942b3480780ca41dc4478807052e004c0039056a0ef01943d287d320ed41be837829ca1931f3c3ed505d8032032482e878c9023223c40850c7864e1bb2424c8c51091215e41b88568fff1ffc06447b78f6e032282fc0c920be06727dfc0c90ace3efc3da50c5864e1bda861d0b308ad430624b8fb8a17f425411350bd80ca03ac04f80792177424c3d650b9823e05b285bc57b0bee1732169c08f05a542d643788370f654226049810305fa4222859c8cb1079411e064904700f142c62bc90448f2f1e5c43b50af9fde18a2856c7190e7d42ae46f888591b22212465c8cd11951ef63de80c8a153220444d88e490e7236443950a7865a1be281bd03706ed429639185fd0eb1428e1a98464a1430d4c230509f86ee4276413884311a61d0284dc54701cd42662a9861c8f2703fc3c9480b91aa202a84bc2530cf20a7a401c8c5100542563f99093918a1e82847c069211d424603380c920e205c23c7c8030f1e22c43664815a06e1cfa3d5c8150f5520364068815902a0cea847c03f00ed40e681c873ea11b03e483d508b91ae1eaa844c0590155421e189907aa10b235c406506fa0de200a83fc06920fd41ae0f881bb019202843ffc7b511aa1ea23c9c09300a202aa3c5c7ff100e1e2c3c9879d10aa41aa3dcc7b90191214606487b50f721e2c3c7879d10a241ae835807aa10723144285081900e223c42a507f84a60a6283ec4750b5212da83dc0c90f6a1e2c409833aa0f3047c836507780ee00140b6481591ae205283ac09920e71504073506da0da03223e7c8c50f9d41c63e7906f918a1ee2836c7bb1fae05b240dc793103541ae00484b28f9723543e5506980ce0104079906780ee41960649047a08e1e723eec8b30fb9414e82987fea0c707e40b6506191aa1ffa3ecc8d70fb1213646a884ca0bf1f6482ec8d70f6d416e3f78228a0b3089c06490470fdd1f463e888b31009415e0b6807720ab1f2c829c8d50f391f0e46b87c2a0a30d4c234504f8f26201a453c8d9114d413640380c90f261ef2825c253052d412619c80c91026411e46a87b49f5f3eac39e482f8e323eba3ccc7770db61dba132c799105d098e13182650e2941162c8904390ee1d043cbc79711a1236e38c903b0f371e6c46d504186a640fe3c286fe8c571494315503d8e361a6439e503b8e321d6281cc379206f2324410c8d9104140d64648740a06715bc073479b8f36231c3a050318f16219c2b1502f821e092a816c5770b2140ae39384ab0b5940a61b18384a04f04d41bc50258efa1d1a811c70506f1408638c8740a03f097401c501d844618a280dc8750b2140662bc85cca02f1c943ac5015880e055480a483988aa0e6441c882991ba20a280ac36507bb0f741c250138c4e21cc46c8894a023088c22a500b8472055c0f348238806402a3cac82308aa1e5441e500f91b6237440f500b87b2402a806c35b06f1402e1b2815d070922fe45f8706a0131f9443ac8cd10e9220e44188dd0fc1401e396876ea00b04c40978714a00721c4800c8dd11053ffe3838887119a22fa43dc8dd10f53ff61fc83fb06e20b8a7fdc8cd10450d161ab834501cd3fe6134832d05c53fde206874e9feb0ca41714ff38e7a3fc63138fef9196233444b4fed8eea1d1a7f5c72508360e5a7f4c5770b1d3f9e00f803509413f961fc83fd012e096c19582e29fc710cc1fc463b890218ea7f0c0990a9212042894fdf8ffe23544094fdd880a0ff27edc54f042e1862418c8d5106112f603984bc9fb3214c7ebc8b30fa13f562018fd386ca0e0a12fc0d901be00e212ec25d04be1c527e8c0730a9212f27e7c72d0c2d3f3637b86ff064e3f2e2a980e69f9315147e3c20d0c313f1629685649f87033406d824a9f8303841254fbf91aa219a31dc0990a92142a319c63b0c661d3a7dec2830cd13eee04c847b1f75186e2a1807309c611e425f46178c36038c30b4fbb8a82142a7dcc28d04f200e27dbc4130e9d3ed6389870b041e08441dc4fb389f217427d8c6891f393ebe39f8fad8eae3eae4638fa991ba236a7d3c71d0e813e9609881b49f471c7c3a045858b06161401c4fa18e823e7e38183769f3b098419482ae9f3717dc2bd85ca9f33156c7cbc4ab09b9) (ReplayFast.packedGroup 6 0x16443808740a4370de44bd52198caa194c01c434f8b02177a1a0c341069d485e202874ea42b174452d521383561782119c6e30dc2039c11985710c8d484637180e6a41f1c743a08241a1661152119c2410466039a906c74f141e482e35e840512914826203874ea40f04f40e25203811a02442f485ef2405481650786b90d7a29fc4a491ff8ca247fa901ca5b23be28b2900c41508a947fe36a91fd85ba1ac28fdc6510cc947e616e83f6a3ef0cb48fac25b05c547ce46588a8a3e30d1c23051efa3c61f923b4c76907f147b6046808b23d7088c0e151e9a16e479e8f18886a3cb087423151e391961d028f0c5450ae2039a8efc5790ba1477603488552106413c8edc7b9001e0a628ecc0910a72226a8ebc0930202039a8eac47909ca12f28e9c05b0159474623a84d323813e962a782071f4a176c1208618a39f08340879116a39b019c2d488c31fb205c2212c31108a210928e5c04301ea136403c51c98cae1aba8e3c31108a247163de88350849470e02184cd238312cc8dfd03100f146f62f481b5003e02b28ddc05101593e962ed8fa4a37319bc36650bf88a207d485f51b7879a05ea8dac1ff072a05b28d9c0f10092148c05151b183b61d3a32ec65f0cb946be01a8125024e13148d6c67f0d0a1c528d5c5f30e9d121624284830e29417e047831720bd46a68298298a1730e5485c87d1052d469e1ca811720961f440b651a5a1ba12828d1c543097d468627484bc8c2318443bc919f8dc21db28cec24f21a6414c14b519b8e121d1a8ccc54f0989465e298889aa32b00f426b852300f2464e85d80a0a3231e9c4378566a31f1bc43a7518d8ca2198a8c5c6d50d651e3e3c7907ea2f71134203917aa24701bc89151898dea1d3a8c3c0eb007a01da8c2c3190f71460e0728572a303171c0d0517f823e06728bec44d22f70dac1fe517988260c1a8bbc43101cd45d61928219223145ce10c8fcaa2e311b4258516f8dae039a89bc21500de44da8b6c2290142422c3f8516b87620eac38a5169861e19c43664fcb86663f2a8b3c54f0985459632886b4a2c71f143d651618f86050a8afd0950451457629180a09c8b39143398e52a2b7150c25e515986ee208441d8452a2af05bc8aacfd70031454e2a18572a2a311e4250514f8e961bfa8a6c5a902e1416e44d905aa19305bc864819ea29711e4262514985ca02ba8a3c66b098945163b58620a287424c03c51418aa211e425f481f8f22207a89fc46d096544f62b686fea2770ccc893c55101cd44763b58333089943ee2d690f591021fb2878c7cb20c543b6849807ea1d7424c03b50e7820a02ba872d0ef00ed438e82a8076a1bb11fc23e8714a1b307f444d50d180ee415483150cb8a66158a3b0c3330ec21132406c30d05ce094440682d4a17b226431347ab821e15ca1dec0ef0f56027a1dac3b50e1a0ef2840d08109651ffe04587fea12f01a486c506f80d241ba835c0ed20d541f604890eca0d30c3c873478b80d61e2a82bc1f320d1237607b90fa91b314c482b48d78622432a46ac09121c5233618d90f4918b01ac84b48c38a6e41f2460c08b217922fe0f99126917701cc88e48b983e6439245bc1f321a122d629790ea9167022c878407780ca01da03ec06500f901e60328078833b02340ce429780d20a5a051c08b01450b5604782d4833f02340cf41a1811a0682259c06b0965027e045809e89ff024427f44b180d612c225bc06b096d12d603584b4853701a414d429f80d20a7a14ec069053905c6033817082df019c0b7416d80ce05b227ec09109f9140604885008143022c05040a58116029216bc08f05ad140e0488502915f233445f487f919a21fa416c8cd1059219646c88648fc723643f148a1918a22823e2c8c50f89226e46a90dc8f1323543c4485d91aa22ba421c8d510b921064218840904f210c41347eb90861faa102c89b0409226644d88989113226c44448819136220243bc89b10ed216e44d885a8fd3226c3f448ab917222aa44fc8b9113d216645c88588f2323743c84837906e22da452c8371149224641b889090df20dc437484b906e212a447c88f1169228e44788a28ffb223c3fe47f591661fd23c6c8d70f19211e46b88468ff7235c3fd470791861c1a3f6c8c10e0d1e4645d8706840b1fb410240198f2200623c6c78d00311e263c48018a17f03cc03290bea09701a48255063823e019c831500b8be6402a847c1f1211d3fe604b8ff89feb025c7fa450b8132142a059c093016502be04980ae9f6301c47d8450d81321432288c0990a210abe03882ae85c7025c17144bf80e612fa0bdc06f02f502b604980ac8157024c05540b1812602c27d2c0951f4906d604a81b4898301cc26044c380e6130a7e8c4811fa13e760388f9ca2731de43a751378666426a89ac7f3044d122e329848aa17f42fc03b508f811a04640dc819c8cbb197401c47a18f42231440b833e83cb03d484741e383ca1d340f15133862203e489950b983f601a41ca90b89f9318f47e4513388a20cf2898c3110679131603984c4a25f1f3c419512d880a0fea895c6d522531ddc3b94835911e20d2233c7490e9a118222fc4670e96117a431c83710c51f5e46a87d6a09b413414f5127822e05b2892c09504264462891c20901cd44860ba8132a23f0b9c83d5049865a1bb214cc06905311eee22890488193)) (q (ReplayFast.packedGroup 6 0x1a4a7f6c72d1fd94c9e39390f520554c962bb902b0c4e21ec44953238d460b5a990c7a310a61344258800900f14c7e35586ad0d1910960fa8424a63b0c3c84b478b8f160a6241cc1f903f620e298dc2e326330dac98bc40507f14c561279313863a0a62988c5612287450c435530f90922182986c551097d467e3bb919ea617034c068876b0dd94c2623d850aa60f1cd43b753058b920682215c203063e10aa981c1f9023e05c2980c06704021ef297fc4890e294bf62ee863aa5f70c5414f52f9825a05ea864c1f9023e06e486452f784821d0a97ac8751079220e2a686a7091214320e1c88303854bce200874ea5e31b6c399876ca5df1c6c39e52c18e021c0c96052ed8be2191a929c3c324a54ae639a843925714bae105926aa5d30f8496c52e78c9e198a920c6650cc6018492045cb8bf2172a972c497093a00e2971c1c72012164a970c41b08a94b7e02d80b2a5bb361478a84cd1e2d4b6e7858f190d463c8296cc7810e8d4b5e049809705120c1a8d4d1a900f14b5604382cea5a73ce471d82e91e8d4b4643d85ae8f331ccc3cc52cf81b2035404c80950e161cb430f85e6a59b455445f47ed8fda21dc2c74a118d7a2842965c6d30df139b614186649ccb39b473281bb1bc94b2649f92c78132025c963509da13a0de2963c6b922ca2532962c27f06054b0e2068093012a17c412181e89423026404b86bb14214aee04c80950bd64aea960c591257f0de495ec82710f14aee2c085e4a5731dec3b852b588164ad28e8c53523a14ad60498097256928468b28a10a56f026404b918aa56b0d1c18252b38e82099446952b18bf2173285dc03d00f242ec45952af8476118a704c1bf03723822956d05502d94aae02d80ae85e72084179837ca553099c1348714a54f023c18687bca54b439c20980aca20b14d423a84b7220a140a951c6390c3d4a86034824f0f114a7e29c84750cf212da94ec67909694a6e08f9070a533024429b889aa52f0c6c10187b8a52b03bc07c8d40a527040c17b80aea5231c843ab528f821a4a3610580e6a5170434944c20d01cd4a1e2a884c2a50b38ec0228e829f43115441d883d1042232c7d05283a4d6039c04a83fca503146428a8de8a4ff09047d1477f8be21dfc90451bfa37e12c293ed0ab0b9949ee08781011bdd49e6351880ca4ef00f428c80a0a4eb172427e52738d120aba3d7c7dd0f5e02828bfc1f922fd49c603c926fa1c2158a936c6a30d9d49ae04b832b01cd49a608b811f1bb1499e3c6879ea4cb00fc03b507180ce41c2877d0ef05a5498e174926184a60b4a92fc0610071497632c925b8e6e1c5292cc30d04a20b9c16a52578a7a19bc2595255841e04a40bd52498a924922929c36308220e12928c103015d493e7fd883ca40b0dac1fb51e591be192c45e4a879f521d52541c41523c928b62bb8a2c94db17f48528a5b8c52291e44c88e4945b42942c8887511c127d60aa838493a709ec1c1497b8f021d3a4a4c5ef0e9d0f5e1eb8899110221dc4a48a83240a2a1c9298a6d0b7627d451643d7a49e28b4472894915060f5c928491d8aee0714804859087af296c48e894915064814543808d011649548f681c50386274c09e821d0f0225ec1eb840908c6291c20a90a4a4ab481454387e50fd621d443f889d13eb291c2fe85771fd227d4313524f929216ec541524b8cc612342c74a5ba496493c52d49f592922a0c9028a870e4616b426485c313e9494e4a485c11505493e4a48a83249e49462e08a6ca49f481454389491506023404885f9244e221c442887510fe225431385bb0b8628b44fa8a470af23fa439184c90b594936195844ca497101c2f68949248a2a0a924c481097d491e13f91faa48b1df43a7524380b6490623d84a0a47f21e491ec35b104e0dda90fc5f90c51482e1b283fc8ba718142e94a0f90e6163a4a4c949141d480e2c085a09293487c464920b110a25245369203245d29fe1448388929325242468a0f0d72463453f521587aa0e2a4a4c949141d406e0d581ea9293406c90f88c910ca221490a8a2d10e6163c38288210d721af453f89490ca21994136828906ee25ea90ad205150e0234048808b242a489c52d85eb0b42123424d89f5141e156c294523b8f0a0d4c37c52398bfa18a2906c35b08360e6223ec70f0cca198c030847d0941406e09a808d0116406c536920d038a247491ac5f12469486e136848d0cd148369068a5b026a023404887e50fc23fec80085d10e0a486c3f09001203629b49018403245d48de16e8fdca46b101c917c7830e9d483680d8a6d0bd21e0c90652258ca21aba911c41507f1406e9178a2d026a487409a9225245e28b491a901b14b6189c2fa921f11921f8c046808b244548d69028a870aea1644523923390e617f4918522fa44a4814543922f0b02485452d88850bf248c644a8626a45f04d4046808b245e24740e287e51196487a917d225240a2a1c38c85f30e82234444c86270bea17e49098a5a9fdf3fbc3a0522d8ca248ae24d8662a44b48945169205150e1c643a088c90fc648ac0ab891ca45704d4046808b038948a63a586f6a44f17e42e75215811a02442ba85812429406e046809123be15e480d8886a44b481454387190e8204d446488730b2a14845075223838a2474910c5ed2425487e9029021150d41463c29050a43b225444b88731196) (ReplayFast.packedGroup 6 0x457e8af8076a6bf1e7403b4f5985da028a748c7830c8d3a160398d4d1d123d640c88e849d13353403993731a9a133426981911d11353626380df019a00ac00d8d4d0942167c9af84d109a64e6c748535f80da131c015801b0942167c06f80cd26be354c9cdc5b70ae54e46037806d03ee08046ac4d4d80e64e646a693911d1535360c88d4ca733131c9c693709a9b131c015801b1a9a12829cbc879104e0df26a6c06d00e6167c6a68e8109a63a0a9cac02b0036166c250538f844618ba9bdc0dd01b61e1c3bc844ca66b14ec03182010b5223d483fc0f5061e226c838879d000a01da7a6c253212d3c1e18a907e9d27033400d92a50e9d284e7838e9300da284c7a68635032236aa7a6ce931e0e284c7a69335032216dc264806d1b46131c9c053359d26284c036937a9ebb06ac1b583f89e9b284c7a64f5b8e6a4cd2509cf071d26284c26684d7091a01cc7ad8635271d3d6e03981911eb5284e7838e9300e63d7431a819114263d8c2698f6c942701cc2688a12a71f06447b24f5d898e16dc9c081911eb94e06015801b09413c1e7498f07271e0f74036938103224e4e6d684cb1b454e062639380a71f0f74263807303224e049b95383a676187a7a6ce9300e601b49c14f079d263d34039806d03223c1a7a6ce93098e06447a65385919220848064e9380e601b47498d51270a4e3c745539180e601b46a8938f89b63a3a9c2c0731d263a3431a93709d27131c06f80cd270a13442698e911d2618d42b9538d8056006c9c5c5b709414e2612b82550f214e1e39e8791118d4e160368d55270e18d49c2538780da131c7979385a6be354a9c1c1911b4936f62658dbca703167c2e2537f8c9e199242dc85b11a14df6491822313b54dee0c88da8a0d70234835537990be20029bbc31b21ed4dd685e87548d2b20841be46918d2a1c243485373a6e613642668f66a6e73d642698f5e9eb73d8c2668f5aa6e3131c7975163802212da7a6c0df019a01cc2b98f6291f3462416646cf80e601b447c86cf1e0f3694509c4db1ecd1b3e47c807300de1b3c5098eb88d9f23e4367819109b601cc7838e8e9e531ddc90b4f07898e0f742af855b11f21b3c2e2858d032a0334039801b007e045c5098efb22c6392478381b701593c1e03880731e5200fc0a187c70f46434c0f28f07057a3d328b1c1bf22c5284e36784c707ba156c2e284db01be036c30c861f0bd64db42f5874b14261d0c4688899080e2434314822325e62702761c405015538167028ec3037a3842702c1bf037238129b7c7971fd14db63bb874e9b971f2c0b648f38e321d52367c55b11f201b40398dc711e601c46c5806f1aca15642af80df01b6018c0158191032a35446be811703e64db430c861f0b8e1d449b7906d0f6e1efc1c9839510be20dc6d9876b1b961b3c368869f0c964c9c2be84fd0a1a370a9b7c07100e601b46c5831d0636372c3b58db2a6db01b4039806f1aca07cc08b80711b16037c06d9071063a0c5418d8dcb1b2a36cc3b5861d0b8e0fcc8648d70a6d7093c98e48f989a2133c2ac855f00da36b49a9806d099e01c42688d9126ae155c06f80db0c3e1ddc0c881951aae4d4408b81f3267623e46dc876b0ded23e60318395063641b49b284ab11f14cee399933aa6d311d427e529b83f24a6a6b7c82106ed35266a08d4b1a7606ec6a44d41a6d235040de8d6ea6d306fc0dc8d3ea6cf1e1497951638142458c0a1536591ea41c29b1d26700f14d86039806d1b4a133c6d6535f80e601b46ab84cf1aa1470600b800723814d5e039806f00da35ac2678d64a6a301cc0368d83099e35f21eec3e507ba1df49a843dd87ba037c06e80db07ca3fb49a3844d0b8627ec9b089bb0836187c7aa534d843a066299fc6191f2b101c99f43dd87c21e041ee87470e5e3e549a9935f26ae4d329b0c5c313254d5e03893571e394d7e2e189f2a6bb010c03c8495108e1e7a9adc57720554d66039935909a2135c742535980e601b46a884c91a9d4d5e3398f6ea6ab1cc41e592d8a6a701cc0368dd31f16136c6e3535187ba01b43a38f95269a374e26884cf1ba54d3e869879d052a226a9a5c35b22b1470e23691c29f2b037c06d8f94a64b106c7914f958e5a187a7c6c29f0fa205c2797c0df019a15ca796cf8d1e5a3ca43378f2e9f1b3e547c586711f193e5633986791f290f761f285bb0b864d1c4bc83dd264a26aa1eed32f12f24d1c06d80df0c3e170c06e934d07ba11347aa8a2b26961ca4255934ea69727ec20d89ba9457274420d8a8492f31cbc81243dd81b64cbc06f861f269a16ec2e1878125b21c3438b872f26964d3c9a884ab14d628ac3138401112a118c439823b031a40b448d83dd027a25e29a8c7810b76170c4f289ef0c4e100444a846310e608ec0c6902d12120f7409e895aa69f036c06f861f00e2294c5208a450c4e224c7d487550cf219bc796534b882a4d3c9a884ab14a64d2c5205351950a4d2c535534f93f64d2c4f7534d80e63d929a5c71726931d6485ed0bd11c94d1e038806f0e624d161b583baa687106c80b934188a6239e42088e6a67f17b40d581e6a67b4a84996889aa67701cc03886db0d294ce6219840108c94cde2f6874ea66b01c4037844326670dac1df533180e201bc1b183baa65f0f947f6532d882e0e5a992c993134e267c992899aa65701cc03893298c9e))) (q (q (ReplayFast.packedGroup 6 0x3d3c7c184c709a2134c066807100363cac77f8e47036e06fc72c924301560af47c782f71e12024429a8da31e7d391e0f980f3007e457a71ec0f50c46134c268803f032a045c03880770f3a1f2c3198f2b1dfe3e448da81f322be18dc3a78f7703720fa476a4e11879a26c26fdc8990c5d370e8b087cc9b370f344d34d719ae201b46e193611b511ff606f80cd003615cc95287830b561d3a3e4c0cd003602bc6a282e50f921ff41374d7185d6134c26884c701be03347b68d9b1ae1370e6b884c71b8518ce10084df8b5205ba175c4df00e618cc17584c701be03347b384db1b363d8a6e1c0df019a366e32285729a8b0334015801b015a12840db8d448c670654175448f891e135c26c8f88891f3dec26d8f7c85ff0af433242eb89be0dfc03986331dd6366c77282eb091e0bfc77e8073098e037c06684db1df235466ab8572891f033400d80ae85d701cc0378ea3022e01c476d803f098e018c015801b1c22022c07582eb1aa21eb405082bd1dae434c127879f0f1a1f0c24781431de616342504d5180e638440758d5085d701cc70880eb00de3a8c0388edb007e38141758ef11b6707fc9bb42eb80e60fcc7718db305d60af476b4db380e201cc76d8253062a03ac87282d29b370dfc039806f0c663a8c08b80711db6137c0f2830f0f3a202c3e591b51de2366c6d98e111c0a0fcc9318ee29b670dfc26f863300e6366c0db80711db607943d2881b061e03d4066801b21b602aa6cdc07300de3a8c08b80711db607943cf87c3007e131c0a1858d27023bcc26c8efc9a8b16340a146338c66354c26f84db1a8a0dfc079803f1b3636ca6a9c6231aa536ce039806f1d7518ce6a2863309be0dfc0398f6300de01cc75b81f3022e03cc01f84c700ee457c3cf86230f86050c2c683e50b8917ee0f9811701e600fc031879d0f3e1e8c3e5889b0f861fd445c81430452163431185fb07ba17126a2c63309be0dfc07980cd00e601c4037801b036e06fc0dc8d451e4e3adc7238ed303e602ac1728db321120bdc7828f3b21a6093c18a90ee9b6701bc0398eb700e23c9c7a58db303ca43dc3ce8f7310160fcc9308f3a9a8b0dfc0db84df09b606fc0398d451c9536ce039830f06360c547a483f31e61368e18a90569b3707cc8af4d958f3a35f63eb917e9ae30dfc09a8d4f80de01b40cc41d5819a006c0ea8ec28c6701cc0378d4f03e607c40fa8e991d620fa46a781f300de01cc0fb8eb90c664dc26a7c4c701be03346a785729aa300fc8754d4f89be0dfc079803f1aa2353a6abc63f1d15354687587f29a9f188c26f837f01e601cc038806f045206fc6a78e1d1c0a37ec6a883e907da38f48d38e289aa3036c0db802700e60dfc6a78e05036a17a47454d4f836e3516066801b0159137e039806d06fe033400d8da509be06546be8d511aae371431f8d4f01da35149528e8a9a9f18fc3118d4f1d15355e311806d00e601bc6b281f3022e05bc3e787f30faa224406d80cd004e03ec1148d4f036e06fc0dc8d451ae206d48de85c70e9e18dc6e385310c0d3546036807300de35941bf8da509be06546be81f3022e05bc3e787f3098e3cbc6e280fb1aa608a40db81bf1aa235126a9c6250d9d3546036807300de35940f9811702de1f4c40d80cd003602ac1728d531aa236526a9c06d00e601bc6b281f3022e05bc3e6908500e2362c18a92609aa3033400d80ab05ca01c4039806d1b160bdc6cd830f01f20cea42dc1bf01da02822d5c02b003617bc25044df89be16ac2db885a9a9f01b4039806f1aca07cc08b80711b16353c11487f30fe21f3c3ec91b51b660fa48478d709a9f01cc03681bf1a8a033400d81b71d8535360df916c90b7131c015801b0942284a2d5c4df0c4601b4039806f1aca0dfc26380df0056006c3228d7d03e618fc32185b709423a4c6dd8d45009a06fc0768663045219443f8850d2116370c28e80a089bf131c06f80cd0ae601b40398da507ca01b40398dc51b4a01bc6b281951afa216c31285ab14e6137c2468a1289bf01c4039806d1b1601bc6b28da501ba036c26f869914d60f341ef933b089a269c1ca8db290b701cc036837f026a131c06f80db1b8e0f74367861f0c32171453985810bd61c742d0848d09be1a6499d8a6a89bf1cf442d84de9a9719cc18780f923ba12dc008801726390dfe06f837f019a131c2b98e811a9a01cc0368d4b1b4a368c2648da89a9735347408e84942701cc0368a131b76371426a8dc8942736f46e084c91ba10dfe7408d4d00e601b41bf8a131a9635f40c58d509a9701b46a58d4f031635ea6a5c06d1aa619140c88d4a9aa713240368d53031635fa509c37f1d023534039806d1b4a368c6bc84c90c8a36a21bfce811a9a01cc036837f272636921bfce811a9a284c039806d1d12355c6a8837f043a17d47488e8b8c861d3a744c63f1d0b06446a94d6380de01b46b184c91acd36f62678dbc9aaf35347408d569aa701b49ac8d529aaf355c03684cb1d09355e03681911aad0dfe1bf840727413a160c88d4e9d033a1402184d91d12284c0398e8b2736188c31f86450c864e740fb8e8f1d021d3c9cf93a107023f529d0c027003616dc0b3539f81e64e7a747c0731d1d4e7e0db915ea73b01cc73881911dd53a3e0c88e8ea737037c74580cd098e15ca745ce8509ae3a240398f6303223a2a9b9c395116d) (ReplayFast.packedGroup 6 0x1a3c346854f23aa0acc3334db586d60eda6d8c3e11fd9367e39792e89b3b100c1fb4d99a3e61d026cbd1c10535364639b83bb1b1b1c443494d8986ee1c142c74d8781ea1e2a6c1c713077535fe82a80789af70d9420183f89aef04140584d7385ce44ca3c5d1c10f1535c643583130f72159c10f9149067935b62a982190ed618726b3c25325f5358e3bc8770995301740b34b5f99521af45af45b18aee16c26afc7270e3a1c8c69b4d5b89a2123a6a9c7370c9e1a326a8c3fd05ea3f926a6c13d1459352e03680ff1f95351e07f91ba9a8b16042f04d438cb600e269fc7191f5e1d5269ec47922b5284e3c286fc941711bc28a84fc9407113420083fc8ffb09847fa47c9809e135424a45a78a96177430e43e98be2104c9174399842a11321bfc259055d0bae16e830084cb08ec206877b08c5095e33c931283ab095c0ea82eb04ca131c26984d100de037c06685731d79099603681d500de095c9b893571acd095e0ea82eb06fe1f2412b8d570c6a19140378265073207c40fa81f71d360fa4759439980de3a940fe82031d2a0fa4750426589a619140378ea7099a131c13280cd00de006c952938d1bf10996079803f0c4606fc8af42578f9201bc03681d51aae1ff45098d3d00de01b40ea87c90c8a18d46b493911ab2188c1bf80ed037e35ac03681d500de01c46ae82eb0ce614ec12b8d5b049e4dac84b8d5f063a1bcc6b6425780da075403780711aba0bac339853b1ae2018c15e8d5f1a960c3c98e85a70b460324837836104ae1c1c3fa8265045611441cc47c9898e0bac0ea938d00de358c26684d11d691e6e0e580ac8ec715e42c746cf90e6225431745ab9bf62342253c579141d12963cd875483cb01146a641d5898e129c015801b27160bac1bf8d7103ca129c36781d5032a4d441bf82eb1ae2079425386cf03aa037c06d8d53148212ac2d48a6b27064d4a148c7f710de15920eac195022e131c038806d00c600ac00d81d5011601149cc8dcd1b1a35fc29a847503e606fc07684a10b1a16dc2dd8143094a1f043e58789052222fa0eac4c70b5607522fdc6350b8e18620eac4c7032a045c038806d1b9a36346bf8d470a6a11d40f985fb1b3a07540b787d510ae12dc3398dd083ab06540368d7f03e601c46c6801b0b52373c3b181d51b6a4a4c8d38d968ec74e5431b8d450e9d17ee263939503e601b46e68535012201c46c6811700c603e41878d410bf641b42d4838d072a373c6da81d50c464dec11481b90e9e0fa46b941d5a72a037c06d861907ba187c2e287630b2e17940ea874e8d9f129c0f28d71032a0dfc08b82eb026a131c06f80cd00e201b4015801b0b561284285850d0b1a166c2db86cf1b1a35fc0f98a031b3a1f2418780f91a8e02bc056841303ce17746e7853b0b524d92501c02b01be143432882ff1ae11b3e1758d3f1416280c2d486ce9a7f01cc038855b148212ac535890d8da61a423e4c0450b8e045c6bf81f3037e050c3e087cb0fae18cc0cf8dcf0bba35ca254c5dd0369129e0f28d7106fe0bac26380df019a129c3e48573032a350c69f84a9022e18d42db8d511aae033400d92a5121935460f9807100da36246cc8dbf061e03e42d4853b20e134fe08b84c7019a01c4036801b1aea35dc1878d3f1e5e18d46c082010a7616a483892a5252912a608b806d1af6132c6a880c5095205bc3e988351b6236446c38d829b2301b46cf4d8780e201b46c38d909b6301b46dc4d87872a10926bdc117098e037c066807100da018c6c48d7b1b3236c418781f301f2114470b4d5180da132c6c184cb00da367c0f984cb022e131c06f80cd00e201b403180f91aa2361c22883111c2f17ec11686230ae5354607c81f3022e01b4031830f20da0e546dc4d45819a006c20280ae9a8307cc07c9070921b0fa409a806d1a82078c48884911219350e50984c71a7f037c0668d5094270234045808f00da1ff469f83ed1a851ff6066801b25491f260f28a12894b045c44d87c1094917ee3f987ef0f9e226c254816e894f35c415e866883cb07949cc84a68b57037c066802b00364e2c2b944a7894e0bac26984cd1ae2065477b44a783ca0bac26984cd06fe131c06f80cd0ae603cc01f81170056006c31186350b6e16ac25081f3022e129c3e787f3045206fc72145ab81e61ff487184a78c663e12252cda302850796175837f007e35c40ca85ab094e03cc25281e500ee134426680710f923c920f2c1e50bf51f26263803f022e1e7c3e18d448bf7134c26884cd007e045c2638f830f923c220f2c06303ca134426982bd1e9d07960f980f3022e0794187879d21261f2c83088b9095612a48ed44a589a2134c2528e5909a613440388f2b04da03cc01f84c70bf5129607984d309a200fc08b807100c6385c79584a51e11385e07984d101be036c0388e211c2e434c3ce87cb20c218cc45c91b51cae12ac720861f262a1dac72d4da38b1a17122fdc077037e022c0f980f3007e045c031879d0f3e1e8c2fd87cb0f861fd4187831b117e0504113839322b1129604584a4894f13442698efe894b093c25390d3094a499a3e4c24f0f91129e127808b01d6434c3ce87cb20c24a840b784a701860a622d5c4d1099a065426380df01b600ac0138da30bd216ac2f88631036a142c77a8f811da23dfc2d485c92191368e2db8623099a134426981951c7a)) (q (ReplayFast.packedGroup 6 0x238c2eb86cf1eb231aa367cd2d1a7245646a64527a5f634b454487490f0a4b5c6358d9904463284248855b0d9e16520e2c8ad14b60b6c16c9263038a485c47185d70a4e3d645858719159e1d044698841253a0cd4229841508364c6c560452786924bd4286848908f6199c136813d25821a520e2c8ad14b64bec16d9263080a13dc3a4878525ae3d240e28acf123e2c2c5728aff16061c643a088c911a6208443288731082366456b85270d32156c19a86f50de23e4c7c8875308a5366604c92e50cc619a42448529851600e2293caff15ae12442ad85290b1e026c382830904da0dda0e2c2db0e924b5c7a4878525f6366429382f50cca1c3c0e285e08a4f4bec6cc92d71e92443c0e2c19b027a149c63687190389149e09e90e30e3204f40e2c74111921f8c43981c50a4e1652871cd2f1a6a1c6c871510f8bc2121c28685410a9a1bea6ccc13d19b2310c6658223243a18a42fe8cba94b74bec16d926317c22f545578a5b11c636645cf8f59869a4a726cccbe30e324c1494e4a5b97c61c6497d8bd5176e2abc3a48785173e088c52d819b17c932e61678d4706112f961118741119223443f1889923d614943174a5b97c649cc20a8bc71eb217f452d48ada5f6498c9778cb9242e175c35c88ac91c73d249bf803505ea4bd428648ad85b60b6499082d109ee4c4c19a82f526fe22b46cc8ae6915b0b444718c4519b6333466982231f1e443c45648e391c633246208cd50e324bc2471c13d05a21c6c9a886c11f1e22a44558ffb11c640343ab841526362f949788c00a6a3333c9788c4699731ae416d874925ae3d243c292fb05a2498c27b9351069232e29a8cae719b6334c09e8f8f115221d48168cbc9e93193c3328663051611ec12f850c997332e46cccae91b322b8a65cc13d1e9233246208cd50446487431485fd19713d2609e84050e364d443608f8f115222b44558ffb0fd6238c3ab841524e6066c903809b1e920c229a8c13d0e822324439902d197d4bbe35c92ef0f0a4c861a69313a5ea4c468ae850ca5df2ee45dd871925f62ecc9318aab25de2e4c982c33525e14bee3c185e9242d4bc611190c2a5df0b6c16892f125ea143401a92eea5eb15042a686fca5e30b6c168874925ae4bbe35c809909ee2eec4b08bb91b322ed4327866325ca490296bc58903661782963c35b21394a963868e94a5471504286529d8dfe1be42a09048a52f110c39a8770a52b0d2437f528f8902152428652738bc21c4c98b5263880a17b40d585e11c82162424382db0a1a097c054815303d5498613f83009e7711ec79d517d836a45f26e6cdcd0ee1494e7ee83f7042206d2927c1d513dd490e1ad9036923b04f448e5231a01240b27c0c40b1f011a5634a8740a4270d2437d51f381c611328edc71923c547363ba8efea38307544fc49bb83aa26ea8dec2232377106c93f49f783aa27da8dcca490bfa2a3a8d7c88524612f7e9778bdea187430c3a051a786920c228cac72508361d5a8b6c22f01cd45864728754a2bf192c38d93868d2f1ccc34b515d891211ec331426984d2096c33245cb8e32479c2e5481f86b6207c8065159882a106c98d8c288fff10743ff5149891a198a89ec20f025206d27ffc64b1ffd44763a08ef9919220844398ef8a1ef4af42c850ef84da43962468666a0073e6c801902ca1c747bc0e050db8446071a864d3970b2142e61a38f2aa11311041dc4cdd8bf217f466e46958d2a23222e5c5790b95401e09e9006a0bf163c2d684c90c4d41162bc91df2006163a811c8791082114a682c6051a09401e111900d249e115a7fcc0fd0f693fd622b90b30e7d3dfe2bb8f7e9fc740044494f7b8aee3dea7e5d0430b293ebe255867a9f1f192c36086a49f0b096c3334f81868e0c227bfc13d1ef53df643b88d120793dee38e90449eef4bd48164f73a70a3e8a6a6cb091a9a34427accbe3214a2f1a7a7c28b0ccd3d2e10380e694270d345094f4984da0df279fc6731a7d3cee13f86669b331c64360864b1b321a924adc1d512b53cc613f86689e5f09fc3324f2b84fe0c22793c32d0df53c2609e8f089e4b07544844f09a72e16524f2c1d513c9070611181c09e0b13a43484eff8e5a1dc277ec20704953be681185909def03dc9884ef583f6417a0f2c0ed03c93bce07b93209de301a494b4ee584024732771c53d23713b6e18d90b89daf15448d745b18e3a16c26adc5571ab5352e0498d4a9dab011c7ac4dbd89a636f2769c1fd26093b4629e929c9d8703c48ae4ebd864a4a3a75dc20d2545174e2bd85d29d6f1e0c89e4eb581e2465246cc0fb11b1235e07c88d691ab14d446a48c586322312461c06b1185230601e88c09b7f17ac6df4a0b8a5a282a2d3c2130b4d3ac610984a893eb10444fa485b808a216a751c33124e53a8620d90169d37086488e4e99820a4a9245fc067117d22ce07588b29d2b10047f14d9d86ca3672749c40f25ad3a3e35e92c69d1705549294e898eee4bc2354c6a91ff13a163ba90069c7b02b402d8e3c9c43388472c80ae9d03143c286858108f6168272dc50f0a1a121c9094e598042008c72bc2e301ca1432723c6790f15390e0d58e418bc21c4c1fe4e3d8046015c90185109c43034406982e3006e143270bc553065a039a6fcc54f23a9292e0488a4b1f36297a6e6c70d07ed1e5e3cb8fa69b7f06ac6a24db98e8e) (q (ReplayFast.packedGroup 6 0x42f447953af8e6e0aa4327868ea04f17cc20393af0d721aec8138b50a75f409c9d6cb710d7a330a813c5f90e321d0446488c7104222147d48759082a409c2e6819b07f21c4433150278aea1c1481353ab8bfa314a9a0d3410ead36d62168db4a53b198c94e8668a6e34dc435d86b916a54ea61b5937f0c9e1cdc7f28715012a161415593a78d261a3c9d2c55109794e8e07082191ff934fe2fe8d3ea72f126c9735027a04e16826b7c35b0eae35bc46f53538e960fda8f7c36b08860fe288ec36b08860fda71ec83b08ad062e2f6818b1c852f9623d851095d721fc443494b8eea44720e2c057015504ee9a981c50b6e04ec2dd81c485a31afc37c413b838a17ac9b382d102762f845ea82d1038a36fc5578b9f176e17ac2c085e103362bac3bb8be30e322f9209dc13b0eee2baa09dc2d1038a36fc2f585810bc2066c96b85eb0132252c23d849b093e14344fb803901a638f409d840523dd04ee4a5849b13ee11ec04c849f007219542c083710e2a1c5c58d9371027631ae62186bd167104ee6358be5027633629b8cccb0d7a2de24a5c09922ba143406f9371272e19a209dc71904461d0446488d30fc621048f5845705e2252c09d53a186860b129b8c0390caa198a168c1c50b760b42948c41b2149481615c86909837306c62f841b1a4d196e39b865b0e29342630285f91a113fd635d8b1e9e930ff41fc832b05c50b4616893529d03156c3134cd78e921bda455c2231fe91ffe38883f68fcf42bc3a042d1838a17ac9b381c50b0217ac2f0819b25ae36fc3ff85b71cb2335c90282d10d723112168d2170eee3d2420284f71d021f9c3f088ab1f521ae466d8cd30d823e3c8ca929105a24dc460352058d72333249cc65504ea19923ffc7ff038a17ac6df92d709ee1ae435d8ac91536101490b8f490eee2b8c9cf8ae90e821b0446488c7114e3ea47c79291232a0b4420a920515691ffe49c87fea3df09dc16d8306927307142f592d70b6e1ae435d8939187e2ccc90b8f490eee4e7c62387411882231c7d493610bfa30ea49cc6bb0d7207142c085eb0bc216dc0cd91ef15d624e45a9877702762d6a8f7c6b9038a17ac96b84f7080a485c7a48777273e47bc6678cc90e821b0435c88c9118e229c7d48f8f232a4a441689371180147be7a48777273e16042f585e1033647bc740539f8e321c6c66a47ff838a16042f585e10b6e4a3c0cd87fe9e934dfc13b8f489d03070409a85a11d02127c23d825f12bf195413b86648fff1ae435d8d4d17262ecc90b877717761c64111895f23762e1c9cf87410e32088c46488c711a21f8c7d4889923d6070447987570c5e01143ff539f8d7e1b046a98bb48cf7192c33d413b84461c643a088c911a2234c3f18899108207048f586290c5e404409d87ff8a62180407887fea73b0dac21f83f6a7370cd4861539984464b829cbc5eb0b024e56030805d0b414e4e2fc888711c2489c911d03b0336488a9c8c4890cc54e361b587310e293e167c282e2a71715ec5ae53879fe242b29c2c36b07fd4e0e2bb8d009f0b19547c2538189ee172a887c755221e189a9bdc3491d6d4dc620a9204a6cb1aec58a4fa1843a3e829b0c6c10e421d529acc35b117a40d29abc6bb16e507160e29353a2ba14428bec1b522fa0fea9a8c6bf0df54c862d48df0a57f4afc2ca53138bfa1d5233dc4ab0d3219ea982c2bd0dfd19ee3a088cf113e19ea900c21d24014bfe1ad87290f214bee1aa86fe9f5f192c3608faea5e31aec59a50c5a18a1bfa863d0c70dfd417e44c888110ee1c8c82f52ef8e4617f475088df11c22394439887f1132417a56bca990d762b5a974cf9305de114a82fc5770bfa417a94ec7111fc949ce324826d0cc943de2bb90f72019498e2039244a487490c7d1509f86b6427a930c35501cd48763be91589b6b0f1c6da510d86aa44328acc731079e1d1a88ec72d0ed9443e2ab86bf0ded2bae8ae85aa838b2bac0e2910f16ca1af4657510f95d6071435d86b91699366602c80b295d72bac72181c51b3231ac0e28aeb1c86366435d90e38d722a6a7c9c35b06ed3d6638692e89c8717b42038e429b3307146cc8acf22ba14342a0854d1cae247c58d4e5b890e4bfa6ccc1c51b32457428685410a9a395c48f8e598d721aec5ac4e578efa1bda710d37f0d220ac437d497b880225ea6ccc1c51a9b1aec35c8b0e9a5b1d1c15b86f895ff15b437b418b95fe396471087fd0132396c20381ab03d20394071850504be17840f58ffd04ce1c2c0be818b04760eec2264cd78d722b9a656c33518df155c37f4aeb838a2bfc5754c6b954a2e0635e8ae496372e0435e8cd695ff00cc01a8e5695d739648ae850d04d2097a567cb1b0d7a2eda555c05901592a2635c8c388d9f1b3c1bd4a5b880a219248fc13d11c74b0488e41c5880a071443248ad804602b2432c34924c11b3e38285928a4f1ae455541c5838a0d243bb82db25ea143401580350912366492041c585b6071429345ab8a1a15042a686f6838b0b6c36781c525f60b4493187490f0a4b5c7a48865189a33e46578aeb19de28bc67a82231b3232042ad85ab2079219643286b91961219635c84f7196632b44ff8f8f1b3222a463788cb20791bd635c8bac8d9f1df4293c8e3253a0bd43328489110614342a086f6838b4bec16d82d924c622b452d81c519ae2c2409e8527242e) (ReplayFast.packedGroup 6 0x15ec57585cca46710548f4c7230af6181493e87589dff1dd477f90c10c3146e6750900f1f25449e2fc93aaa1831dd474285531dfd2bae57585ae9fc7152c30c4fb380e6449a7d6d2d920313d662fb86289b731bfc15f84f49a9b12142624a5d857e19920c5c6630cca13bc982415f880e057c2f68a5d0315309e069861e94bb057c0d5840706ca4e4a0c5d245031528be7d6874094371c748f4415f82be3d6456746a181c615ca0afc40702be4db41b2939303a63f8a146c64f1b7109e62a9861882c71dec30c877282bf4dc46a6873b0d420a340b1815f218228bc52e9233151d057e0b184071a9a1cec350836502be09e414690c1272600a4015819b184e367420a93ad2372286c51c84f91f664114443848d23c64b9c38d8a84a37317e4919903b13fe237c27c8885244d27d61ec89f49a9b0a347ac8d4d23722f5453790c0a373353458d93ad051a058c7ac84070efa46e48608be3177e260c5e3929d03364f6c887c89511be443a6a6cb1b1eb240546a650c1880e0d9413c815f27764a7433190c10cc949ce2a5850ea183069c86052338bf21c648f1888711c24ac481d819b082a35ea8f7c19b1f650a360b1828d0b893ffe58686bb174d0a367ac8ffe82bf057c1468388a3cb48cc7f44fffa02a2b3a7acc163080e0dd40c591e51ffe06ac7ac85c323dd3ffe1ba818b23ca36c47ff50138922156c80987629fff3ffc0b18375031647949b892730b86101c9eb819b27814f5e9e893ad0d7a2e0c5a392b109224b6644388750ec549ce35c8ffea21f1c8c2fe910ea0f30f848284fff82c60dd40c591e526e236c49aa84071ffe4f040cd93f09fff101c9e080950336069c7ff92e726fe49cc3978061092e4cac83c80389fff4d545c193ad27a24f5c35d92b10af21c941ad8fff16a949ce39792e726fe49cc96c53f199b2330c6578c05256215e41ad8725110e22bc43a864924954fbe9e6805b03d547968f2932f031547960c5840723ca4fb62f69244a7d70f943a353e9a5ca198a8f2c18b02c61df48f2872f25ce4dfc3a385c324e7018432784a108f20acc34951e5831649cc9b88163243a2e0c9d693d127ae1ae435d85f90af20d6c3928b3316aa479475053e78e1a1d1a939d37124e6062a8dcd1b907b949ce0b1921d17064eb49e88c6b27ae15e42fc835b0e4a3a8446f8821117a49cc7c9524d87fa49341fc53e58e4232229e0cf5927253ff62198ffc83171a840b181ab0bda101c9b693c1031647bc38985e522ba4f8e2a5850ca3df0ff41fc832b23dd4f862488fe8a7834f043319393093a125c389837106e6097c28685e4831706ac2f6818b0bc54a769c9929d06e20dcc97253df8dc215a437b53dd84b64eca9edc88525614f662fa87708d432b3c35093d884cb0f7c13253d9a7b62c6c9d693d70e3e4f629e9c71f27a54f6e0b193d0a7af4f5c35e86b916554f662bc835b0e8223244108873117a0ddc3b1864921dd4f5e60293d58d762c8a9e9d0430ec500663ee80189fe33fc43a053d1a7a21af435c8b64a7a332bc35d8b4c959f353456746a18d422c6a9e6c1e703d604040574fb38af23eca8f7cf8505c60086010803709411a8620386a123de068c9e653cf892241129e6c4430eee4a5c98391e78dc21862350d1e70d41129e25393aca3cf0dac20393930336479c5c15393a7823f9433246a182c60dac2038b8327962d7c2fc87190e82231c46888cb1f5222649c987550c4e1a8428b8caea4b7193c92d51e78e324dc49d691e725614eb69d686b90d762d42958c57925614f2e65586b919dd4f1e1428668a777195432993baa7870d6c38f8396a7831c4432a8f48a35f07ac0c681e8804b025401293bea0f300cc2c590789b7f4edc1fb4c27a7864eea525c4bd0d2109e604a802f1e9107b638c871f0e36309a0b1d3c1093e12642f9840714960d940b18385071209e40ca81ec94974f0420385f31b7e4db45254dbf8be616046df81ab0bca402e2a5936094974f04525849b080e4f148d7819b0be6055c80592ab03d546be9e393cb279a156c8d78bc5178e13e42e753cd8d7a2c328d7d1af0d7a2c529e5cd4d176d46be85b85f7235d4f262a5854d12953f8e14183888b9f189c7f185cea4c717cc93153c7a78e2f442fb8bcaa78f17f42fc8bc4a78b2ecc35c8bd4897312e434853c381ba0b8a9e0c5f302ae1684387866297bf42b45ef53bf87f20fec04b93b6a77b025404b83faa777101c9db8039034e3d22525c4070be64db452553b981a618620f6c407276a07b40f392ab034e033401c53b786e20dcc01c53b5812a024c0f54ffd87f60fe404b870d1ff94a9695293a288c710cc23153b386420b8a7fec77b08663ff41fd832d0edd4ea61fb86a90e294e8e3bd84330ee1292e2f984071496160495d8dbf035617942a593a30c3d4d8623d850ca0f30dc432a87149497292c5c1cb830d721aec5ad4b8397061af466c502785661d1a72cc5f7235e3e6a525d3710be6101c81384990936127c72c85f3080e1c6452586b90d7624ec5a885f926ce2ccc3a088c71f524d847508b5527522c8a525c7190be64d9c63587411192231c46888851f5221ec44c93ad0e3217e43aa86271d4240ec314831f0a66107c07d8a4b19761af42ad8b46949715ec85b8a4b0b5e019c83c5027a04e17cc2038e59a48a2c6e72c8b1aa04f409c9b853b18bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x29e48ca8a2f0c0a273418d8a57068e1e2c91080ab01d637da1c7c07100e61a4435f8fa90d2619243c8838f26761d5c53c48f780e601c403783cd1b2111de0ea89ef291e5234539871d00de1cf4463887b0b7228a42bb85b108ee366c75744779ad607544f785b914525234539873d118e23dc03780631d5e0f640ca8191271225d47538e63260a03cc01f813908ee4d8a6b5c06f00da35aaa47c07100de3aa4a468a730e3a0f341ec89a7291e25d2a48c5eb0e9d523e1ad92b3073552362e1924ea9171ddc98354898daa4892a43c785069a1be2a42ca4128ff198c246849b1fd228a28fcc40523f11ffe8fe82dd0ffd4fce246855709e94aa619692a9263542e620590b888c71dec23144118eee4fca1c5c411071541462049050a81317b4a044d4b8432352a175c40505d53b560778ed4a7b717b49ed4d11880634426b8c8171ae14d3e034934ea0db019c836483983e220e28e3c1f5238d0a36397828ca10319e48408256a53707cca1a51bf89ae010c03c4ef39de613447eb88b9002a00148df503d811a4a6a71ed23502bd0bce17882f31c7930a63bc85e928fd0d2e219846506963ff24e9c40f13a518362e0860d18512fae9c9879895ff198c49c92e48c1b183431a85b70b7e30345fa8c1115fe23244398767a7c23012306c7670ef2304481e86470c1a16dc2e085bf183230346148bf50af61c745f59034a07b30442f48c190af617bc60685bf17ea2fac46485c10c622bfc6144d6380be12825f5c8730b1e12446024affa07a3a2461149ad821e426a3b3c6390ece1de44d789ad0eda358c8cf833304163af4073810f0dfd1d9e3b3872d185252145f58717043a1de4861833515fe44a431e86fc95ff26bc4d68237048e48423b3c72d185252145f58733184608743bc84150ece2bfa120c2410e7d2bfe120903d15fe2fd2a42c6410ef24bca908c6e12421520e2309481864e4a2a21ec43d0876039aa3fc60d0c8d118e2008462a18f431c37b4e6d8c9e39b280bc5f9202d3f4e20882831fa619943888191071151f604a80990bc950a61dc82b3077d45ee0ba83baa0ff1c2c3868132804b101c04a809701aa035c8bd802493c724e44f1841304fe0d24432937f0cd2199418480970e221c24329865100b6029c67391a520fe009ca14547b8e6e0aa49d3547981fe02baa3bc6530932198aa3ac6690cca194c2505473893e4f1aa38c1e324aa0662a2ad44d28a927de35d89f6a8df0ed4158866528db1c4438483b8a8d706540c982caa8d31f643cf54078e32501aa33c6870e29164e2bc8592a8cb06440c782cc894f232425393d0a8c74dfc32782a928be51861429150a8bf1cdc34949e3880e48d40af86510cc61994142827528be12649da89e328534edca1449e3926a075435e89e2a8bf48d42e24b27964e1af45ff53b58be6055c9da54298be61614a14803899bf342466f8d1aa8bb082c0f1545b8caa1992a2cc039034e4efa79dc1472241357e6af8f3aa8af17e42e6525d86c64972a2acb3928a71ae459954518932160c2d0544f8da61ac2a26c6bd0d76310aa25c095012e0ff2a24d41b0df550de04c9436a88f18742d3944584320fe2a21c5450c3d51067e88690a7b706a49ed543f8c3e178aa1ec321064e1ac2a1dd24124491a8606786a0a873506c37c53ff80c2198a761c0491d8534461b283849a0334049ff8d10a86f11ec01c52f588f64bd42854fef8e323fbaa1ac11702dd121e243850a8f2b1e541bb53f5819e4fd2a03cd5f280d50ce19986eca86316a494d507f84be00e42b980dd20fd50be2f6858903524fc4a05d3e30bc94fc62f6940b0bc214340d4825ea7074fc49c18cea834b06942f0542da5ea143aa15c70d26564edaa14c14f080e069c099818503cd506637f94190df1509e0bb821a9943328435c8c78a84b1cdca0b8714a84700fc03c4f919f16374c7c85421899e136c6d2541f86ce0da401c541786da505aa0ec05b21cd506e06880d30dd950662a38572a82f0dbc01c54158a8a15ca83fc6ed0df528be38c8a2e894b1c642524f4580d241fa380c7010b1d3bb678e8dab1e8a3ab445b8eeca827156c3174cdf8bfa340266eccdd19bd504666784f91a39503e53c8a670bee294aa06c57b0c0a40aa673c5f1245d0e2e0aa838a99bf337c3028ce691c31ce438a482d905a2382093c125024e1c528b6c23922d9502e2f685dea7b716242f04f3b8e36343a720c4130ca20b7435893db1e7606ac2f68e4107f60ccc3b5821922f54f6e9ed8f3b85ba194435a86b10a9a3cec2855177885e45da49ac1d5126950260d585e4a80f1c84686540581a2033c226540384da0b12a00c47909814ffe27c8cbca7fb090c20392b0a0a30f4c82853fb864a11329fcc4430f314fde7dc8382a1531c8c8548754a4fb1c8c302857b24fa1d529fac0d30c414fce22286e30edd08ce3bc85f104661db29c5c57927154fc62bc857b19c54f6e2f69366868b1e141a28468a44702bc0f44d438cb2350a32dc65b007142a685485ae8b9b232446388851f52488c2e653d7878e42863c290a0a3b742948ed88e0a5a34b4446353c1889a0ccc1978690915f0d6c39288aea5630f7c82850ab8bf24ac48559016a77704d481653aba16a15829c9c7770db63a2437c91750ded4d6642187a8a10f03f484353058e3e4d6296cc87b118d4a7695e859295d7) (ReplayFast.packedGroup 6 0x6540c8922100e64df4491813d1ce129161c785f714c217d40398a4524424df47e18eea948b01c403785a91d5219cc7574a25871e25be396895583aa23c62e18a4090730e3c4ed83dd0e5a27843e3c5fd1391081623b87c712aa08141c787170e1227242fe89e10e6a263c4dd924304da1d044648873148a523a3e3c205071e1c5c38487c70e8223244108873107223c44b785f7133e3e4c9f9826d144243943b1496f907208143e381d511e21c5c3a088c910e620843848a3d134627ac7c9826d0b72291451248f18e6a295a41cc38f10721d242f585ed0e2e1d04469884111a22264464887311e2088c22b8909995a18ba478c709122224548a48fe890730e3c10285f50e1620e41118961071e08143e387171072088c4b78741119220847c9826d10e6075438488f1121216e44888a45a1ca3fa24b7c38f0e1617d44b785fd148a48844814a458e161cd4927496f8e16258241cc83904092586910891491d309b416448398e2e0e3c3a088d31082115c46888990c5e03f403184550622080c298870b0bea23243f188390bc2066c2ef81d501be00ac3da850d11e223a429291ea91e31c2c2fa922091d310542fa912b125217f448a4839a3da23a23e3c2050bea0e3c38587c712a63e8c46488d111a61f8c4398899108220e44c5896b0bee25bc4788415244223fc111862f13a2066c8f589610bbe037c015912b0a1925862f5896712c2148c7f449d18e1a1c2c2f0874d07f123c6910901111fd20e61c785fd12d51f1e39a8d9112d508161c784770e2e037c06d80630e82234444c8205071a1cdc39a861f0f8e23bc4e889e111b6129418f86c51382189c314855d03ea47123e3c38d0e2e1d04469884100e201bc03687c708aa114c10e83351dda0e8c7918db7116e3aca3e3c07100de10542e6c3cd0769081606f8a4501b60814399861f071e1c5c3a088d111324e0480e81d50e1a1c2c3e38993136e240c2dc899b0aee101c91085cd13451f1e9c082050e660e3c38b874111a2226452288c71f52232443981d500e601b475089fb0b7229bc51c4205871e1c5c3a088d111324e0480e8a45118e21ec41488c91042075439d901912b6264c4f988f106b63e4c84e857f040a18b46d187c68c5b234c42088d11132089431680fd08ad081610f816b083220e4102457f822e15fc2d747c780960754039807100da018c0a187c10f8e1e8c03c90230b5a362c2be92a0a04712bc256933ca0330e3c38b874111a2226452288c910e6406481185b912cd40661c78717148a1d0446888990b722324439807300da4064537899aa0330e3c38b8a450e82234444c88c910e601cc0368a6f071e1c5c52293810e82234444c901d0b7223244108f9304da234c42088850e1a01c403689112032105420383f9033606ac85b8a24a92b0cd41625381948a0e3c23b871713764e04a47c5b9138d4e064dd874111a222644648873204701cc0368a6f94de3fa2524c8ef118e21ec464887300e201b403185b9138e40b42bb8fe9027216bc2d6846d072a408c6c74a45871e11dc52287170e82234c42088d11132232444288210e1a01c4036896b1392267c80e8f93122a09b49f98a211492406622983350591292620a840707f2066c0d590191479291638b838f0e82234444c81d508ee1c2438580df01b61cdc39a948f148a272430f89e7094a1b0480e86bf149224542dc922114421abc9c08a3ca927272420d899ea91f1cd4529548d880e0fe2840c53d049e4202a42c6ab0a193e0e03980711f053756039806d1b8e19e46ea547fa42e057aa2fc3df08c5503e09e900c91d348844744ff78bda3fda090c121022e16429f9c1d50b72279a995c5eb26cd493e9108928847716e4037806d147240b409a813d033208ec494520d827a16e451050958aee16b2811c8c9118e234443988991fd218a402180f300f21e743c483610f2319343c84f838d223cfe35f84a49d4f19e479f4e6391b60e549688fa69b3701bc1ca8eac9b2317f44c54d6b80de01b409a813d033208ec4914d5581e6089c84a807894f346fc6c74a73863e189c314853301f607d4064889b0fea1e7411381b7027a059c6aa91bf1d0d29be9f9862694d713347c14a57871e503c2fe85f9147929064f385fd13f511de1ef8476939b2a4c2fe8a4e934f267c2fe89b691ef1e141a686fe905b04f42ca438f948201c40368d9111ee29ac1c7948d14e6037c06d807300e2193c348932b28be1afc39989a714f2187c1ad882d072a28ba416c38f14520f7c4e69195105a3faa514c07300e227be78b89758b523c7247bd48d14e61c7447b89a714ae35ac4ba835b03aa1cfc4f788c910e628a48af8a6f0ca251fa6b5c07100da35aa52bc07100da295c6c8c9751ad70a0c1ec82ca94af23dc4d3948d14e61a644f78a290e3a0d6c3a088c9118e21cca4286490f2128a62bb85b9145123de1e688f708ee01c403783b5082a01b41668335139a493c811948491ef01c403787110e120eea23bc07100da0d4c166438fa91a29cc38e8741118e21ec414847703aa27bca4785b9145215dc2d885af0ce617d453588f7134e0e3c1ef83d9139a25d49068e8914f10e3e23b948f291a29cc38e8741118e21ec0ea89ef0b7228a42d8867314d623dc4d3807100e61a4435f85770b5e14ec2fa8fa9019a01bc036801b1ac20b341c7870b0e66)) (q (ReplayFast.packedGroup 6 0x17fe19a94028b971dec20691aa8b4b1c7c474909e8b4710549ec44af81ea01e2256d0af1f4d0de620a82058eee1dc2090c121071e037c06d861f040a0de44c58fa7118e3ea485285fd094a0c7c4ad88eb11a2226443d88c910e61c74038806d00c616e44b38577205a3fa43f386270b5e16b42bf81f301f614bc3dc906d2126398c53c412186f2081406f80db0c3e013c1c78121095a168c0c88195079a269c25789b68b470e3c1e689a7136e3e0c4d544af9e7e0754038806f00da17f425285a31d563b7c6c784af1cf1168e039806f0cf2375477d8eb91d1a12be07988bf007e35fa256c04f040a0de4090838f1f4e231c7d481d501be036c30f84ad0bfa429494884a50d7e1c741ef89bb149228ac03980710d2112b6027820506f204840ea89fb032216e40ca8a39071e3e9c4648873205a04f4494813f1fd215dc4688899118e21ec44281d50e3a3e5452b8a670b5a1f9c3138a1b1f3611b484785170fb608ee424849482430e3c7d388c71f52232443981d501be036c30f84ad095e048411d89fa895f12b41c780df01b6187c03884af1b6a26da257cfa7118e3ea4039807100de17f485284a51eca3c7420a86bf1d4e0ed434889aa895b0e3c7d388c70e3a037c06d861f00e601c40378063095a12bc4d388ed136e263c25288db1d5a3d9478e862d063e14f420f85a51d4e4e2482644af871e3e9c4638fa91192208438e807100de01b41ad812113c23e4c84e826d026a066410e94952185048603885fd02424292256c07100de4d121cbc26d05950de6027820512d60de452989c92042234c42081d513ce23d41c780df01b6187c039807100de01b403185b91442247c4718139027e0e5c25686010bfe12bc22a8a2f08a6089418990710f72420c84980791aba3b446b244af80e201bc20a9333292512b681088c71f5201c40378ea111b6267c20a83bf0e2625821cbca53071e4084468889911ea018c52b8a3d0c52129446d862d0c4e172c0fa831f0a6643fa1bcc20512d607544f388f514a60e3c06f80db0c3e01b403180270036113c1cb85b906f2288451e9021094a236c46488d110e622643b1848d14e50e5e0ea89e714a6037c06d861f14ae0de638c85b914420de42ba870f0e822324439924a86f3238c9068960840b08141bc8a4e840b037c06d861f009e0e3c038806f040a064425783dd130a0e5c9a289b0872f064409a84ad15260e5c51685a3072a28a2257c38f12aa2732102c0df01b6187c1c784af03aa081447883dc840b07540ca80dd01b601cc038806f00da018c54989cd11f626148e087230b7228cc10285a307be07cc4ed82250c9a38441c6841b23724d0c2269349061e3dd46568db68c9b276c038806d1ab2363c73c838d007e01e409c92ac8b4715dc391807300e201bc03685af215235a47558eb910fa14f433c80f310e6470c7f442059b0239d476f8efb1d4a00fc09c8204895f037c06d861f071e01bc0368199043a0de44e68985072e12b65128a32872f2a4c39188fb00e201bc03185770c52225444b889310e621fc7d48fe9205a16bc2d690a5009a35ac2bf841513b608141da8d5886f30e3c4aa83dc840b169439185fd0c52225444988731f524e247f490a508da45548da41219b363c72027c4770e120e3c10285a307ba26144b781210e6a47044d888810b7228cc027821d0c52193444a404f87ba1c5c1c788390e662a0439a91c113620d6c2dc8a330aee12b425784c711f61c24038806d00c60de49be821f044a1934415887d112a189c1cb85af02d2013a1cbc3dd0e6a26c447d87170e1a037c06d807100da018c1cb8415082e101c3b4889b07f2298430c879d0336363c8df8fac809f0d6c14a82930cee417438387ed009e48f23b4c70d0e1606ac91084070ed1193641088731f2643bc7f443798aee0d6c3148895112e2274410887310fe21047c983791fd216bc2bf845708aa013c1ca8d75117a03d43264881840a168c1ee91c10b7208142d183dd238225bc1c7871700e601b451985770b5a21f443f8873112e29ba090c96f08ee081441c85a307ba23ec1c7871700c62a4c0908a45146617142bb84c70b5a21f4440887f10e6239444b8fe90eb21d5431486270a42107420f8533044a1ed2090c2050b460f748e085b912de168c1ee820508ee20e406f80db0c3e04846ac8737150212bc1c6807100de3aac549898511f60e3c0368a331b16105420e841f076a06540c88edf1cf2089409c906c9b1729b45168f23043a04d41d181989ab32a4c06e80db00e226c422693248243037c4b780db0c3e168c1ee8205152611dc41c898511f60e3c38b80dd00de01b45228a33024226c4226841b268646e46db8eb314da4d241878cad8a5e415a090c57711f61c5c031838d0e6e2a0425686790cee1d5485488df11ca21cc45e8899205a04841ae8629027e4b32522c2050b460f74512c5b9238125be10285a307ba293a2d1c205071e168c4b78a4e8b472894102838f139a1cd44c2847710721ccc54085f714c217d438b870b148a32b42d485a3095a26c41ad91c1098e23ec1c7807100de01b403185b9032a06445198d590736398474e8d5d105604e409f8225117a193632693629ab3470426389b111f601bc03680630526362c6ac8e5f027204fc933807c9b1748849be4cad840a47042dc8477040a26143858a33071e) (q (ReplayFast.packedGroup 6 0xd5437f810b059d41ce3128ee09ccb0d248394db79b6e399299ec37f059d4ade20292b6834b17b40d2514381ee450c1ed533388da495a85dc0eb21754c9602b8166a61f017c0b343db8a2a0f6a0b9c17302654b3e85a8562a4db0c6493652cd8e5e29863698a60a58b005425852b79fba08441fb52a585ba0c12933c61d2392039a7c3ca41129618d47c352618d7a2d2a927c57b0b59482ea1e86d90df13e1e2a286a10c3d3e0e39193e494831df437b86d7218a1bfc5208f4f1f06084c9304f838efa1bdc36b86ff1296170430f8f830e9a47ec76f82bd27cd3e0e3be86f7129646d42dd8f871f05370626884c91b8146d62e086169f0f220c9204f838bca1c2c9f54dcf9b9e134c7c34a418b82252c1ee838f03aa29024a5c77d256e1b547c1894b0dee17d431a83dca2ab193c36d8733236a1a32750c64f0db63a24399920b0d193a3e75091551d1d138e2718662a497026404b809507f60ffc3a687130bc948f62f89138a41b4ad48e2815f0e22442a8bcc093012e45e2750c3491d1f2844747838291cf239c750520b9bf24b9a8e4c0d901aa026404a943ea38b1004a2551b986921be28dac78301b200c436d86f70ada12f28d8ca170d722a32452c70d0e221a3234ec03d0d3a397c45287a6891f134c2474e11832e0b1a702ce051c21409e327872f0d26409c9bf519b85924dfc1575161858219928aac093012e4b126c6c70d1b1944b604c80950e1644b4967514d8c3e44b62f485e4a22f025c04a84432709442e04c80970d6943fe0dd8228a1df036406a861e86070d2418150e5812e025489650d7812e0254860c40107f542c604b80950806482a857c8c322163b4a1c5c27b071542a6202909f05b636fa84fc03903664efa84ec651006a0b741b991fd22ca3f742a681b30a153d3e04b809922c90c1e24f8f4e85d70b7420282eb060e040c0565073881e09ec180505f86661ac282ec5dd1f8d0956127825506ed0a6e127829a902b1c7c40a8f92a06340c4474504da06201f2823c0f7237d40ce28c8ef6a0471b8c37c50198ade4bea7f9c6b916113eb61a182a505993e862b786fe9f071b54760c7751cae3b0437c4f579e3e3abc1ca8f569eeb0f4c8504e85841a081c9524463886643048e68e8508021deca418462814f029c1844f3f882646aa146c775051a252a791c55329013bee04382c89ddb154c2a591c89dbf084ca22422b8c4a08aa768c06501ea0c340644d759aea434a760c94b22ea3a1275cc5f911e53ace38e85f71fe5027e0df804501da027c35e885a9d5717a42f881b49d4f11bc27f930f092939e602894789bab195ca274db79cf236dc6ea4ea58be6168274ec6d323913a3604b832d135939e60df8dd49ceb3d443398f129cd30c6c14e4e618d560b8a723c53d1c8d397e07580789c1f150c26148e791ce4b82701ce03037a06e47074e039c0606fc7604e119bd639c40dd8e689bab38340dc8e009b6f06f475f4db5808201e240cc22b0fea20626cdc03d013d364608f816e9b1f1944a1e91189b17152c2ee93089b0f1fc43ec908e9b03152c9844d7f83e635526bad0d7067135ae18d889a9ad3138c69e4d6588ea14d42594d5d8a824d82656c061093200e25a9c08f011a37fa425c84b0f652d362a4848109892cce8ee84b3161f004449fc017212d24ee35d86cc8f2f299c2f285e12016199a1e2c53f0a66189a1cdc06700d20e6a1a3c40b068e0c021c1c3c516b22d3c38e8383161e1e5c59f869916aa4b9c327937f04da427c591947b28ee518a3cbc797127624fc5a98b3306a6021c1ef82cf059a4b9c91d8b4d16b70cc41bf4b53878a2d643cb8383161e2d4c591924304da19a25a9c383161e2d3c1e28b590f2e1c7449d893f079a021c33193c7127219a438887090ca600e413681750d2a0ee409a84151f4206625a6c087079a0d4c3c2923b0dfe0b3411a83310ad240ca3cbc3c516b2126c5a6848d169e19b63cb8fe887b714b42b143c587ca0f142dd8b4c878b0f142e08b52878b1df43a38b4f0aee0e0c587873116460d6c3978b550e2e3fb45ad85fd0b862cfc993905f0cda45821c1c3c516b20f6c1418cad07061d2c6acd19b0cc932b63888664878b0f145918e6d16aa1a6459f82831f7a1994246849b0e2232b45a64a6f87b229ba656cfa3119221cc2ca813514e50e16a0f803902920e1253cc56d0f061bda539c40307110f165398b590e620f12539c363078239b45398b54878b0f148124a73927624fc38d8699167e0a0c8fd8383070e199433489390e9a04d4972849b02462d3453390b116a129be14189391f7a19941c3847f00be052401c4a678e1e17842f2848927c5298632b868e846b08d421b845e94af14242ef4a5386a61e149bf86ff0df219942a386510dda0cc4524c3df058d291620083fb08ca081c4d64a3d88160d343c2846494730184a1b4a2da6de4082515c06f277e04a401c4a298b923b1a512c6790ce23d9a4e6c30f1b0d26de16f82d902bd269e1038095021e41ca4c5c1dd236125be07e856292c30194823495581fa0cec2b1886f103923ee01f8119037203cc0cf946900f123d628a87c891e3042c0368219222d23ae04b832901cd23a629a84750961224e08c81f1033d2206100914c909313cc08588398c6a5052383c1050a8202b4011850a8cef1944358464d8daa1be2316c5eb1a89) (ReplayFast.packedGroup 6 0x37941d28dd721a253caa81c215042253c6a788dd6aa0335446f354ff8a622582a6dc219041a536aa7ec5ef0b4153ee29e85330a7237ac6f794f99bda53de2748fd0a9cf16a425a453f8a7e082ca738ddaa9eb4c7469d453fa63a14fc04694f39bb2081ca6dd4ef1bb514fe69d8de7063e53bc6ed8207041a37646f8853f29e601046ee82b129b603d46f154f3841a37c429f831f00ce07bc83380f529d353ac6f154e7a63a08646f8853f0422376404681ef01c634ec07994e729d237caa78d0631bb135d669d8de708a20c4407993891bba01046ba82e505ce37841308fb11f3a0b8c6f5866b0d5647446f654ef9a7603cc6f394eb1bc6235c40b9389212653b68698ddca9d70adc6f254db811a07bca6d90cea9cf50c4a738deaa9d3038c0708d3b01720c6418f83131bc2379c6f18261042a084410c8dd71bb249a46f882b11bba010403b90d10f3a1e941c687cb11460abc319866b1bd647546f484d90d35539e04690cf008651168ea8de8a6bf019418e86712643425c8b4c89b000e4d7a7efc0731d1e039c935830b065e0c946f08ddf1bc6094c7ef8299101220dc8b486a3288a37b2300c31d0a56153c2a185490da237c46f78ded09b603dc9f986010acd415e07b89609b6b09846f082591bba00bc0148db50d12415c9908dea9b6b09846f082591bba00dc017802929c637ac2d48df10aa645cc3b582191b6a3aeca5f8112a9cb1a24a71c5510989538618c8df5061a378c82b8db4a9bb134c06380b9061601c4747847529ba19ac7ce82af06fe37840198ddd061a01046f180790f3a213425894df1bae16a46da91731be1537e10a817aa9bb02e48e894db8082532aa6cc311063e378c6fa81110a8e43f26cbc4d30ce6365aa6bc16d03e606546ed54d5821a448aa69c52d08de13faa1fc2b9293e378a98ec2bb1bc944ee26384d9097e11e46f448f588de23d27efce8f0ce619c46f5913b1be93e361948de1011e0c8c6f183311bea019c18580e501c203f429987bf0f6e20dc3ec86cd0da21a8c3a887531bda37c431085c70bba376493481a0853f07fc03383951f1a1ee4848880300260a7a7c6c00d001e3e3219dc0fd06160cbc1958ddf1bc250fc6ee8f071fbe0cea981c08f04a64c723e8c29f0fa24c0aa68c1f303ea52e66eb83ad1bcd415e04786891bd601ac07480d3019e034406590571a76042c08394c71bde376c6f1852f061a0b9ca5c907aa0af1a246f58df301d2010426980790f4a415c40d8de3233b0c3419d50f98c4608b282bc1111bde01046f984db294e19ac3d288a31be6136c34d5053a0a601e26dac1111bde534407481091a7604446f7810d1bb646746ef808f01a603446da8deb29a60abc82b83171bce0ea41d78d4c9b6b04346ed81091a7607cc0478065022237bc07480d3019e134477985a91b6a37c43ce87a72126226c43794c30632379c6fa876b21f2187aa69c03701a61312a68c52d0a5e37b45a68deaa33b023c0f98315233a415c9bb838d0a6214cc6f28de71be237d4a67c45b1d350b4e18682e705a553362d494a8a95f08040fb8dd71bb60604a578d3a9f7f14c47df514d84321dac355914d0c41532e6f282b31bb95326a1e8ddc90ab214c42a8fd7209e05bc0098298a98f01b408480e6a98b07d4188889aa987023c18b87b88307060c6f254c1817614bc29685310a6637ac6f68df11bea02645a68f2327ce378a883c30f062a378c8838de0a97f151c3b586350c3d497e86e925ea97b01c486980771bba00ec12c8043007243746f454bb9bca0e946eb54b983e652d2a5bc4cf1be552d60c38dd6a96712cca58c6731be552bea4e8de301fa010403c879d109a4e046fa85530a9a37c46f688e90b5252b60c28dd6a95701048e854a982f6375a990d173264123c629d88f11be1529e07b8078a94b0c446f354a385863792a50c0fd0acd527e40e8df2a93b1344a4dc1931a755266196854d0d561bb4286850f0eee00dc2eb921705c50cee173833aa92f35346f5549582ee0ee26a8c3a11bc91b2e1f7875107ce354434f86e70d9637d27a6c08f1e9950fea47943ea927065c6f2548f81fa0c742688e46a90735746f448f18a6a14bc6f68def013223c2a40c671289e51ee047808d1bc251e61f98dd8a89f0c3c03490970f7a41ec1268253111e0b946f086cd07ce0fcc34f83ef1e9151162a480730ce20c3c9358de11e0e202441b86cd0d3e4a3aa1fcd3b287b0b046f24ee39bde19ac18791a91d1e01d419a807b0a5e14cc2988deb1bea37c403993e71bb6044c8b98de726e6375c10b8ee2a353000c00791a8a7cf08342a780731be63a3c36f91cf27ce039a9f9c0910a5a01ea9f3cdf31bde041c69d84db0d12377c335820d27ce379c7718dd71bf20e546f48e6920a6472a771c66b1dc60e3473490610f3a01fa9f3c54f27cb1dac75d53d980fe34ea771c17b25f204ac8d6493b8ea2187a450d36f1bad207618980fd103a0cec337852f114222c449d48a18cde133c450869a903b19bc267831301fa14bc40b8813103a420c42e886f24ae12d477186d10ace11ac23a85fd0d3e37b49f18df0a703378c18980fd09a2391c6ef938127130acc6f253819bc637cc26883130a5e03f46ee804100f21e743d3885d10de3b8c35c896ea6df06246f253638a7a220c6fa53458cf211b429e84b6903311440fa8818a687)))) (q (q (ReplayFast.packedGroup 6 0x5b48368fd700061e8c46680789f4b00b4013816f01ce4dbc6eb8035040207cc0fc8df11bb637647d2812f0a021312a6dd4eb1bbd451e40191471acd53262a785491be217246f654b3a39637caa55c7db1006094ca52c395052d528e19c867926d65322954c4c700f54516a4e8e471a750b5e289869f05ad24fe013802d02de03a417380e70a8e37ba428c93f096d1a2e29e943f1a76134442886838cde37ca280c6830d161c52096c30b025a45146fa80330a024aa436982aea8cf05bc3198df10c3e18e431a94eb02254c6e6f7810b1a76134c03f52a98a0253ac6f183112a0148166f582af056219ac9028ddd1a7652ac6f9514d806a53928a2d1450a01446e013802d0216446a096c501025a37d48a2c31329d13f666f8884f9da637b21d6c3ad02e104b6280830b022a00cc8a285470aa2154c2a68def1bd637c46f6884f055e0e34a5b812d1bae16a444083ad9fb223a2096c0330a020c2c42782af025204b41d983ad1bce4aa4a51484fa28a15446f5854d1bda11d42a98df10a8e37bc28080c7022a00d400f8027005a19ac6f984cf0966213c3ec93b71da61a040988dd8a28b00b4185802702de039c2808035003e00cc9db91450d020abc3768355088652946f146818d02519a8a2c035005a009c00f93b70a020c2c08a803302de04b42c481311bae144c6ec8ded229a19ac3448deb262e42bc8a28df0a62f4c5c3fe83fea29b0abc376844326364e12280c30b004e00b4019816f1bbe0c3c18a8de31bc252cc280834105c514066ef83151bc20c6c6f383f329660c746fa816f0a0237c43efc76b229a162431045019bbe0c546f0831d1bea1aac6f6869f0636379c1f98dd92966009c8838def018e04542e48ed30fbe218c281850108ea541494054b39bbe0c746fa854d1bda15446f584750aa637c401391071bde0c546f0831b1bce031c08a83f31bb23b4c3ed9083296e52ca883c31d1bea05bc2a39106a9b31c2435754a9a1c252827dfc1f71f7d1806338831d0532202443788370c0100be019816f295219ac01782a31bbd00bea6c82e7049a00bc0b7831d29b6023c0488de11bda0c8412d85491bba531c69d829920c21e7486954db863a14cc173824d212d53660178029040207cc0ff8df11bb6379c2a78ebc8fa30c742d486790fa152d6299853d0a7237bc6f58ded013222ea214c7511bb607cc1c680e90196378c0b78075022637941d08de729b21144214883321260acca7654a3862e3782a4dc1ff00ce0b9c3ce800d11360c6c18894e91bbd51163358689116a37aaa1ec04126bf0ac46ee51818a660c7c3dc513391b237c284dc3272135447e047911e89bf413c6b3416f9db605bc26f8def119b136c6f9416f89be37bc173816f0a6237c446691331a75233626f8def02de14b46f688cd1bd640f62768fd082df05bc76dd4931a7505be0b78ddb09be37bc17391331be239a603f8e118f4e12fe43788d8852b21bc2b0416f89be37bc173829502de377c0f78193040e082c69d8dd91bce023418d807a85cf03dc07d82e6852b19ac4668deb052a34ec27688cd1bd6038c26142958cd623346f581ef01c60a5473484bf249211e46f68de90122384214ac16f1bbe0c6c14a8de726be540a734c66b119a37ac0f784e51bd2010c4b080910c0538460218960919b137c6f788cd1bae08246ed80fb041e376404681ef02de377c03482151bce0c6c10b8df11c2234ec2688fbe9c232334a5a4db5899245c2466c4df1bde14bc0b78ddf03de23346ed80fb1b6a16a46f882190426379c6ec926906360e54046906c9b6b137c6f788cd1bb603ec2978db51bce08446ec903d02de377c1878de309be37bc4668ddb0a5e03ec7798e109b6b137c6f788cd1bb614bc07d816f1bbe0c6ca58829e919b137c6f7852f02de377c0c98207041a082c69d8dd91be2379c07b85a91199137e6da8de309be3846a518d3a9b6b05bc26f8d3b287a0cd470844df89be37ca599c04320cd137e0b78ddf09be03cc6ed8209040e082c6eb8dd91bce0e54a788edb0fa63f5c003904f0f4653cc3358e6889bf36d40b78ddf03de46046f5867309a62ccc18d8de709be4d7e82a807ea30353dc6f6809102de377c8998df11b6a07bc071935f1bea46048669444a30305bc6ef806903de1e7494c830f0de6378a6dac0bb226637c429d8db51bd544ce0b78ddf03de085c10c8dd71cc34ddc6f34db58a6e53e26b9c6ab2302144a301cb4d1bd914fe2749248874b136ca7f416fa9d205bc19cc0f901ea0b9ea4d8dda82df542c0f780e11bca0aec1598d3b1bba0194a8394db0f4a37c440d816f1bce0c4494c8ded05ce375c1048ddb08a235cc89995091bc20b946fa82611cc10b9e6f282bb02de379c1888d3b2a0e1e9440d94db1be2424c03283a505663774a8587d70f9614fca778df51bb6081c3019269067218cc1738deb1f6237820b7d50b0f960e940f782150422137c6eb92691bd614fc0b78df51b6a3a8a301c1ef0412081c10594f11bae37649348de7082e05bc04681a10c061ee226fc1ef042a084410c8dd724d2137c6f8550b8f3a541ca7a550986260cfaa83cdf329d2038c07a91cb00fe37a42699505a3aa37aa1d2d389074953ce03b807d01ee13642698def1bd2186c6f543a59bba0e94a7454f18412081ca7843a5a63a34ec020838d01ea01dc3ce87cb2a06) (ReplayFast.packedGroup 6 0x1ef43df88910f6e1f6408a80350fa21d4430485c70b9237b435585128fa3506c355884e88b300b401380e7006a007c9858e9b08b24edc3ef83fc8f7b4dbc6eb833f1bbe1a2c1ca8de7071a378c33f85fb1bea066c03d8deb006a007c013802d02de14ac29d853501ce37c46f6876b26161aac365d3b714051a2e6f1867f067e377c03d8deb26de375c013802d02de14046f3868b0a5614bc47880e724f634ec45b8dda8d17378c2808de7067217ec6fa936f1bae07e4046807b1bd604b408a816f212216a46f885530ed652fc30f86370dfd140633f8339067e377c280807b1bd64dbc6eb8027005a05bc295852f01ce37bc085927b1a764dcc6ed467f867217ec6fa833f1bbe4dbc6eb81f900f637ac0968115006a05bc0728333065a379c6f08395295614040d0853b0a6a14bc2e38df11bda37bc28986e90c6a42622fdc33f1bbe4dbc6eb81f900f637ac09686790a7a1a2c2fd8de3067219fc1ca8fdf1bcd17ee34580e500f637ac19f8ddf26de375c0fc811502de0c841928de11bce094c1ca87d1118a19fc6f8880105ce1f646f785fb03411a2e03d8deb067e377c33c936f1bae0454013802d02de1a2c07482e701ce37bc2a285411be242bc6f6468b80f637ac29e833f1bbe4dbc6eb81f9011a019c09687bd209e1a2c6f194a304ae45a469d468ba6de375c19f8ddf1bca01ec6f5853d03f204b404680670f7a413c33c82bd262a377233fc07b1bd614f49b78dd703f204b4046833f1bbe19e483744c580f637ac9b78dd7022a009c016816f01d20b9c0738def0a8a15046f88ee51bd90cfe03d8deb26de375c08a8027005a00cc0b7833f098a03a417383391bde378c19190fd2136446415785411bea37c41c68ded1be619bc77244c583360cfc262936f1bae07e4046807b1bd604b433f8df51bca0aec6f98d3b0cde437a33fc08d26de375c0fc812d00ce066c19f84c501923f5c08a803306620abc1c6816c898b01ec6f5936f1bae009c016803302de14ac29e853b0a5e37d46f88def066226b488c82af01ce0dbc08581331a76162421493f4895f1dac9fa433f83364dbc03d84af067e37bc0cd84c5065e19fc9b78dd703f2023403d8deb00ce04b408a8027005a05bc2a38df301ce4c6c085879d0f96226c29d94670ed637c219fc2a929d6378c0cd84c5065e19fc335936f1bae07e4046807b1bd6019c096852f0d161ef43df8df51036215c6f984cf29ce0cfc6f8844f1d3519fe03d936f127e12ba262c4c51be514069b78dd7011a07e408a812d20d913160cd807b1bd64dbc6eb8027005a05bc2578331127e1314295852f01ce37bc93d931b0222042c6ed879d1bc61f2c831838d1ae913169b7807b033612bc198893f0cd64dbc6eb81f9011a01ec6f5812d1bca0aec86f8d3a895f41fc452868d0e1e04ca03dd36f1bae019c76d84c500f6377c2578dd903f204b4046867f0f7a223c3db87d90d1237d43358115006a007c013802d02de4edc280858903421b4436694c90d3e3f843a886211fb119fe262807b1bbe0a9c013802d02de03a417380e70a8637ba257c12f0262140203dc67f1a76131433584af26de375c01a839500f6379c05b820103f237c46ec854f07e6378478390610f3a453203dc035005a4dbc6eb84af072a379c09684c50cd63b6c33f8d3b1fbe0e340b78de5200a378c22d88bb1bde0b9c22680671e9a37841f98dd9011a425c03d87bd049e131c4478ddd0d9612f2802c4c5200a154409683391db619ac33f8d3b1e9a37849b78dd7095e0e546f3803507e6376425e808d2551401609683391db613143358f4d1bc24dbc6eb84af072a379c6fa944f011a51e27efc3250656378c6f083391e9919fe257936f1bae46847ef816f098a3b6c9b78dd70326376c0f99303223637bc173866b1bca0b0c1608de31bba37cc9b59481011a37d46ec86850cfe4012981c66b064a0a9c1958de31bbe378419c9302a343379c1ca8fdfa63a377a76dcedb1fbe02ec2958035229b01fc26384bc9fbf01d429584af071a4dbc6eb80270f3a41848d08def0a6614c4a608df51be23f7c6ef8395229a379c6f294cf0225468601a852b23414536262866b095e4dbc6eb802702de0e547838de724d6378241bd36f1bae009c016816f22ea04446f390fd072a377a262c035106e13128a3c04322864bf46f6511187e637827d2c12d1f3a37840478960906f150c6f782e726de375c033852b0a9e37c4100812d0a9237b4048889b0f3a00d426084e509da37a48df8d3a895f12bc2a78df126de375c29582010a8637bc1738115025a15246f6809120d912be01a84bd106e3f5c3d184ed1a7612bc6ef8fa51bc61394a598de89fbf14cc8a68df49f4b00b40b79110895f13b469d88371fae1e8c3e9904f098e04b42578fa51bc602ec8a34fa5898e04b47d28078895f12bc7d2c007052d20de263936f1bae00d40b794e51bce53b405b80c5040207cc0fc8df11bb6376409781311f4a377c2628837235a49ec49dcdf51fbe37ca41bc12d006a05bc262866b235a0a746fa880910de20dc2b386d10c4624ea7d2c32f1f4953b69b78dd7022a05b2a72d36f1bae04540ff816ca28f4dbc6eb8067025a00d4a728323064a0c846ef8de71bc207fc04791470f720b9c8d08deea9cb4dbc6eb812d022a009c016816f01ce22eca6380e9021a37bc69d8ddb03e6)) (q (ReplayFast.packedGroup 6 0x64c8e78d3b291e37ba0b8c16b0012377c03d8deb26de375c09681a902e210ac6fa8679053e379c192832b1bc6378419d8f071bde202442b929f268a37b47dd8de882e303940b580091bbe0aec6f8807b1bd64dbc6eb8115016e0b9c19c8def1bc620dc193832102e237d46f087d30cf2137a215c16b0012377c9b78dd7025a0454199832d1bce37840ff8395222506a60b580091bbe0aec6f881a11bb24dbc6eb812d022a17746f68091035210ac6fa83331bce07fc879442b835206846ec82bb1be217746f685c702d600246ef807b1bd64dbc6eb812d0cf20a7c8828de70d460cac6f041a981ca05ac15d8df126de375c08a80b705ce0ce46f78de3106e0c9c19081711bea37843e6885f0a0105ae0048ddf057637c403d8deb02de05ac1738339067e37bc6f180e50c6a20dc19383210c3237d46f086791ace4de4280416b80f637ac9b78dd70012377c15d8df10342376408a8027005a10ac0f981ff02d6376c6f381930c721a0c69d85fb1bea37b433c84750352473c6f788b510a63f5ca6b8de4835318e406880e51d763f1c21d81a91df910ae0048ddf0856379c03d8deb296200246ef81a11bb204b47a69110885701ec6f5936f1bae00246ef8395085637d422c94b1025a00248378dde885710ac0048ddf00f637ac096867920de01ec6f580091bbe19e435f82bb1be206846ec8035004e00b40b7808f01220f5c6f08ded0a96177428980e727ea1ab434b442b8012377c15d8df10342376403d8deb006a05bc072842b011e02446f08ded065a17742898df50c421ab433c869707ad10ae0048ddf26de375c033812d0f72200c2158df5065a412c6f0442b80f637ac09686790539002615d8df100120ca46f083311bea023c09683231bc60ce49b78dd700ce0cbc6f381ff0f7e218c280889b0fde03940b7842b1bb611440ff90f90c3114060d08dd900f637ac2e385dd11aa37b2215c00906523784047812d0646378c19c936f1bae019c1978de703fe1efc43183311bea039415d8df10342376403d8deb0c7217ec7e38ded0b8e2352004c42b057637c419f81a11bb204c4097936f1bae04b408a8033001234ec0c98ddb03e614046fa868108b20abc1c6906c8a0301eca1f8dea801301ec6f5936f1bae10ac15d8df1067e06846ec812d022a00cc280800903e607fc6ed8de70c7217ec6f686831bea01ec6f5842b057637c419f80331be6354440e92051bc51a0e2a993e48bf7152c82e4501857637c40d08dd9006a02446f684c58a9612de2ee850a8013019c83687bf219e0e3442b8009055e19ac45a442b857637c419f81a11bb201ec6f5936f1bae019c0968027005a05bc6f791cf0a8a376c07381f30c6a18642ee8ded0122226c3ce931b1be50cfe013802d02de03a417380e70a8a37ba15dc42b1bbe0aec19c94e8857706846ec82bb07e63784047833e857710ac6ef807b1bd6009c016816f057612dc07482e7067237bc6f1909b064637d434184c4896f379c280807b1bd604549b78dd7057622043ea88570f9e10ac6ef82010b5206846ec812f00ce04b40199091298600446f084b7065219ac22c82af1bea0ee439a875314a9140615d807b1bd604549b78dd711021f5442b842b1bbe08042d4812d056e14046f184b10672004484842bb8856377c9b78dd7040201ec6f585a9025a0e34a758de31bca0ce415d82b30a0234ec6ee804100f21e9c7d2896110ae19ac8b14501857637cc2698d3a885710ac6ed85fb1bc601ec6f586cb1bea19e49b78dd7025a379428080f30d15140610085a905ad10ae3658df50bf6378c03d8deb26de375c08a8501064a379c1ca842b225e2202280c07b1bd61b2c6fa867926de375c10085a90342376409680270a020b9c6f789a71bda215446146cb8bf6378c9b78dd7040201ec6f585a9025a0454193893f20e211660d08dd9006a1162345c2c31a7519fe33c82d68c1344bc21245fb867214069b78dd7040201ec6f585a903423764096803505ae19e46fa833f08b3023c0488de11bda153435581b30a250cfe9b78dd7025a080403d8deb0b52045483842d7a3ba2c3c25b41a180f637ac9b78dd700ce04b404681f9067e377c3048de305ae0ce433581a11be216a429d87bf10ae21420d0c60905ae0cfc9b7819b20fe01ec6f581a10a6a37b49b18692834317ec6fa85011bce1dac01686091bc619fc013816f06721164073936f1bae07e40468067025a04543db87d90342171c9fa45018c12378c19f8ddf26de375c1ca85008c1317ec6fa833f1bbe4dbc6eb81f9011a01ec6f5812d022a009c016816f064e24fc22c80e7022237bc2978de5286241b46f8838d072a533c6f344598bf637d49b78dd703f2023403d8deb00ce04b4295854d0aa6151c3df8ded1be237bc42b845885af17ec6fa936f1bae07e4046807b1bd6019c0968de306721ef43df885705ae15342a985471bda37c46f7845988ea16a4a5b84b085af378c19c936f1bae07e4096808d00ce1ef43df88910f6e421419f8ddf0d1637941ca8de7071a19fc2fd8df5033600d400f8027005a05bc22c8df10fa23784365833f1bbe094c03d8deb26de375c2d481f9025a00d43a886090b8e172416b8dec8fa301ec6f5936f1bae05bc0cd85fb1bea378c33f868b071a0cfc6ef83951bce379422c8df10b5200b401380e7067207e4096808d00ce) (q (ReplayFast.packedGroup 6 0x1e2a0b5c1ff114102ee00b8335292634ec05d83311bea06846f7816b270237aa0b5c2a30176005c0d08def0652378419c94931a7637cc26d825f054e3774924816a854702ec1988df5002e06846f7853306523784047832f1bce0c2c06b80710672524c69d800902de131c12f8ddd04b2527c6f58df3054637c420f866b055a05ec6eb81ff1f190a8ea498d3b00ca002410183a5113600ec433868284bf010403c87a5103646720d0c0bb065237841988df5002e0ce4a498d3b1be64e246ee880d233a1a7c35188171bda424c6ae91cb1bd105ae12c8017292634ec05d83291bc20cc46fa830b01ca035c03880091bda1a8c0d091cb1bd2018401c847908fe37ac35b84d30cde0a9c64e40bb80e205bc05d8def20ea37b40b5825f1bd505ae05d8def00e205bc2a1816a84bf02ec6f7807102de097c6f8854502d705ac073425f817637bc0388df3002e524c69d816f1d1e039c2a38df50cde0c4c25b907c817701c400b8335292634ec0b78df31d1e136c073825f085637ac40e8df508b2154c2a682af1be237b41c68429297616a41d688e9000a215c3d380ba84bf524c69d8df3002e0ce4004816f057637ac344854f0a9237d46f88ded05520a8c0bd825f08490aee33594931a76136c00b8339103a37d42a6868a84bf08046eb4183808600ba00bc0171bc502ee26894a6802f005c6f9402f89ae450a00bd4db002e3a3c0b786710ce637d46f583271f65005ea498d3b005e01bc03880731bae0aec6ef8deb09a602ec0c189ab072a379c6f282bd1bba093c02080790f3a21348308017053237d406394cf29ce37c20c1c02f292634ec0398deb09a601c46ef82bb071a060c6ee82bd1bc902eea498d3b005e01cc6f584d300e2377c03782bb1b1a02ec1c6873707760af46ee81838536010482940bb9bca00bc05d807300e21a4406e816f299e116c744844c8177524c69d80711bbe01bc15d8dd71b66379a017c0bb1bea3a3ca498d3b02de18040178ddf0d220b9c88180e71bc2060c192808f1e0e379c40190610f3a01fca498d3b09b237a46fc94fb1de237c2017c601017637d474794931a7605bc87e802f1bd60ac46ee82bb096900be1918e8f001205bc45d84bb1bde1a6c01d825f055600ba34dd4931a760c8c747816f117637bc26d94a70f4a228c34d46018c02536a25ad4931a76134c020852b001205bc8e880791bda1e742a5884d1be212d4a7394bb2999180605d8df51d1e524c69d816f063a0b9c88180e71bc2060c78390610f3a18046f5853d0d2d1806a498d3b2276524c69d80790086452c6f442e7863a3a3ca498d3b02de039429582e70d2e37ac45d854f0a9237bc6f88ded09b64fcc30081fd0406094c6ec91111bcd1a5e269878a85cf524c15d8d3a81773a3ca498d3b02de02ec1938def01ce0b9c26d85510a9a37ac345cded21d2215c3d3949327b11a0e01c8479090237a46f6868189aa0f6a289c3130f7114061f98de689bf14bc264913e896f07dc10094ad1bb5116619a8df50aa637c403582e70a5609641308ddd1bc20c34a57911e8857378c19c85510a9237d46f6842b04b209846ee92791bc110ae2a48ded0a9e37c42a88df506720024157842929ea109626d84248853080410194b8884b019404883130a563fe44b09281007611e412f441f9bf223346f48b4d0086450c6f642579bc635446f38257012a4e1219fc3cd08bd095ea68838d067200241b58425106620d48499077297a0ecc6eb4017a0c2213412b801724ad0cee2ab83391dc637ca16bc6510ccd0aee0798ddb035306546f241839a7603cc6ed83391bc60b9c6f780e901ca0c9c19183211bea377c6f086711e0e202442b81831bd606a42368de90c8a0a7e2778572830734ec0798ddb0306375c19c8de30646377c1928de7072a0c9c6fa86710642378478390610f3a20147eb82e71bde02dc0b6800500fa131c26c8d3d1bd106a62699256834305bc03888eb1bc21e9440d879d10ba019474780e721fa0cc41978de31bea379c19c853923b2542420f926c825b07dc94c40bb8222426a03dcddb1a7602ec06280c700f601c40968ddf1bc637940d08de7299e0e3440341a1817603140388171a6ee377a03dc16b02de01ec193911882d73a3c6f9412d817603140b780711bbe22dc9b981d5071a379c03f8e9b0f46113c3fa822d0c4604b203dcddb1a76378c03d852b02de039c0b58ddf02e2068421491e10a5605bc30f41a19a7601ec6ba8df282e3376c69d852b02de01ec3b5861f02de47820b5c07b02de4dcc6f391e1025b1dac295861e80f70cc41998ddf26e6379a004c03500f637ac0d08dd9025e04c4004852b0a7a14ec29a852f1bea37c46f68def0bba144c35387150eca18d42d34009834237649b78dd7025a0454013802d02de0aec6f8816b02e200246fa84590aa6039c0d48def24f644946ed8d411bc506a60b882bb1be200246fa8459067e05ac9b78dd7025a04540d48ddb03e641c20d4c171057637c419f807b1bd6064ca4e8d3b0352215c3d3807e835301ec6f5949d001237d415d8df102d6154c0d08dd9006a23a425b8dec801305c415d8df1004e06846ec81a91bc644946f7807b1bd600246ef8679067e05ac9b78dd7025a0b5c0f98ddb032645120d4c07b1bd600246ef8679057637c40b8833f02d64dbc6eb812d004e00b416b81f31bb6) (ReplayFast.packedGroup 6 0x14cc6f88df50d12107a006d36f1bae005ca49852f0a7a14ec6f7927b001337d403d8df0800f0d945394005800a02ec3ce880b26de375c0fc8dd9001a001c6ef947b001e378c1f98de1299609441694005801a001c6ef947b001e378c9b78dd7002e03a4a498d3b00ca419c01d8005008601048368de91bba0e340b54007a92634ec0048ddd049e005c074800d000e1e748308297101600bc6f182d31bc20a649b78dd728f60fcc9a781f91bb1002600b80e9005e378c004844f0f42001e00b80e9292634ec03b80bb0006001a004c02f1bc600349b78dd7002e524c69d947b000e07e410081f31bb237c46ed927b01761e7483080091bd6523c6fa8e9b071a412c8884009802e4dbc6eb81f31bb649ec1008df103f2376406980cd0196524c69d800902e209648a38de884b3018423c8039049a0a64335914a82e3005c9b78dd703e6376c93d82011be2524c69d84d71bf237a205dc01726de375c0f98ddb24f608046f880e9292634ec8df807f1bd252746fc8dea800f00bc6f1936f1bae005c07480d3292634ec032889b0f72419c7a2879d1006001c03f8299098e12ac33584c31bd500be006947b001f4dbc6eb8017021a376c0f981111bde03a406994931a76019444d90670f3a010c03f8de909a25412006d36f1bae005c07494931a76379c0ff817129d2005c07494931a764dbc6eb8de703fe05c4017936f1bae379c0ff94931a76019400b80e9001a226c3ce800f1bd202ec01d80411bba05ae12c801701a2033406594931a760024157866b007250dc23c8ded1bd641f46f940bba6de375c6f381ff292634ec032801701d20034833400fa92634ec02180ba801b379c9b78dd70006003c0068ddd01761e7483094a52712377a05dc01701d2524c03b8d3a801b0cd4a49826d0592005c6f3802f001a376c93d810f292634ec0478de10022000c19a80e91f3a37cc26d80790f3a2134a2286fa801b524c69d808d1bb202446f6800d00064dbc6eb81ff002e03a40048451217e434c0db879d0f463ac441887cb0fea37c445c822d0bfa109a017d36f1bae379c0ff801701d20334a498d3b00120e340178ddf0176023c048800d1bc237b4130816b1bd228e40d08ddc84bf18e42fd41a182da4154869416b81760034001838d26de375c0ff801701d2524c69d816b1bc604446f784d7255a01e20b5c0bb001a0e349b78dd703fe005c0b5927b1bb618240b6416b871a4dbc6eb8dcb292634ec3ce904681770e349b78dd703fe005c07494931a76019444d879d02d602ec8238de882d7005c07494931a7601946f7927b0222376c8e38de281774dbc6eb81ff292634ec00b80e9019a032c0048de5073e0e9c05d8ddd008223344b040bb84b2497a017d36f1bae379c0ff801701d2524c9bb8d3a802f06846f5829f002e153c25b8df0802f06846f5829f002e375c0ff8de704be05bc0fc8dd9012a01cc1008df122e624ea00bc16b1bde06846f580170176377c18794931a7600240b7817b071a0a8c3ce9061052e0a74003866b169a452c6f6802f1bd10a8e0b58def034237aca498d3b002e0ce4823807f1bd2131c23c84bc853f05ac6f7825f034237ac00b80bb1bbe0c3ca498d3b06720a7c6f4804309ae25848d480910cd6180a14fc2a31bc2025c12f81a11bd601cc00b80bb1bbe0c3ca498d3b067201940b78479053e1ee40488ded0a92039c1968df5057619ac8d484c71fa10aee05d8ddf07ae19c46f9429f834237ac14f84bd053e06846f585491bda0244260866b05cd0a8e0b58def04be06846f580170176377c18794931a760ce4032808f04a63d3495387b90cd6204484990471bd211e414f9249261a37b49918df4853f524c69d816b1bde424c8238de9034213946f5416b84be06846f58073002e02ec6ef830f292634ec19c806502de150c14f8df31d1e039c1968de1011e05ac3dc8f4d212619ac8e5861b1bd105ae14f81a11bd601cc2a1816f1be63a3c073833302d6379a14fc2a3034237ac14f866b1c1d0a7e14f8ded1bea06846f5854302de01cc1518323057649ac6f086a30176377c12f8017061e1e3a191c29f1bda024417380170176377c1878339053e37b404894931a76019412f81a11bd619ac30d8b331bd10b9e12f80170176377c18794931a760ce403293208577379c2a1816f040607d46f88ddb22ce18f43cc861e854706842748dea853f06846f5853f01763c140d08fd11bd5097e0d08deb00e605bca7d8df504be37c429885371bde37b427490750dbe492212fd4fb1bea4dbc6eb81a11bd6005c19c94931bf237a412f8def09d201ec9f3928684bf524c69d80c5034237ac00b80bb1bbe14b426b8ded06762d320d0c25f018a4dbc0d0425f8176377ca5894931a76005c18783390d2e37ca0d0c1a11bde005c05d8ddf061e524c69d83391bae379412f866b053e37d46f986970a7637c40ca807a853f097c33594931a76005c05d8ddf1bae06846f7830f067205bc723853d0cfe07547a685a91bc237c431a85450c3e49ac3cc425f802e02ec6ef830f292634ec19c806504be37d433c853d07ae4c8212fcdd7034237bc00b80bb1bbe0c3ca498d3b02de37cc2a3867309a60f5c4e6907d20d237b46f8807b0c7a097c6f08f0720c21e748e5829f1bd1097e74686ab00564f8a0d0c0170176377c18794931a760ce4268852f2962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8691d898312fe0d843ae878506a60ca47d0801f015a10323aec98312fe2fac5ed8bc7174e4a1c2558db117c21a641ef8f66881b42e456743618f0a1d945ea8361178e17dc5e683cb8bda48221b0cbc706c21d945ea83cb08662f8c39187b687971d940af4361881a1e14851876506c21d740af4361843a1d945ea84ad17c2057c118840d0eca2f541e593ed1dfe2e345f1872b0f6d0a4e397937f05664ca2112cbbf178e15dc38e876517aa25f44c08b9f0e821f9c46488c711a2088c112821f10e620a443d8899205a3fa42d785ad0afe189c026846d028214bc3e0884d0f961e2444d84df117e0a4c1b0932c8fbf15dc38e87410fce232446388d110e621ec44c902d1fd216bc2bf8627009a07cc0a080fb0f8a44d23e9c97f13061a645f58bda8fa3104c92247bd8446239a3dbd48711ee1afc2ab93748f174b4439e403b8a8e00ea3b2c7650f163a245ed8bb70b7e2e9c2e085b717c22f1c5df8f7d27c11e2e2e08be10f162b3a3d0d46325cd1e2e202878b073e2efa3c5c3490f162f8c3db90ad119221cc5db87a11fd22f1a3d0c7830f4215ac37f47b78f0625fc4c18eb70dfe1be45d385710ad61a6407386df17b51ebe09d834e8f171e2c2db8bbe8f17038c3c58bb70f4312343c18491174e15b497390c68f172f1c5168be28ecb18d43c186f70eca2f842fa86bf0f161e0c4bf89830c264bec908478b894a2f8a3b2c5f50f0625fc4c18bc70c6a16d45df876517d61bdc5f186bf0f1621c43cbcfe90f1f1234973478b8e462a1a3b2cbc70b6a2efc2bb85bd174e17d45ed902b10fa21cc9f08bb68d0f03e4343475d88161e148f84701865e3e741fb46db9482431a365c4070bda06ac9e646b7880e4fb2353c27f26fe47ec82488648d4719143d5426b85c209aa197c32f055d1a6e108844c8d2f39e40cc4351848a0d42345c52f0ac51a26024849310960282343c81911ad0d461a884688d0714bc779465b83e608a230dc2190ed6186c32d81ab0cff154c310465b880e07a230dc5ed0be235b2304c71106de0db49f446038efa46e2300c485097917ee3808740830306041da459d87aa344229fc5410a1514e629b92748a2707a402b81e683d7017402c81ea8a03032c06a824a8987101416e909d1c82494a260d04928660fda25dc36324ba196a25bd2190512199a25ac1230369081e09182070369117602b80ac88b3116422e85bb19b5117635c845c88ff1214260445d88b216ec69c445988b217ac6928cd90bde34bc2cd85b91946344c2ad8eb30d324b9c69a445988b217ac2cd859d0bde11fca0886b9198e16e463d8617197e1c742fb857b08ba3acc39e88c9118e2344442887b113242dc2d68f5903721324743447f88fe1ae42dc8c7a88ff17ac2cd85ef0d72331c66792e708ba4e7c39e88c9110a3e6c65f445d8d32198c3278cd488b32ba435c8b0a885716242c38fb88853331435e8b72884f1534984442599be34c220fc04901da06ec3d7819e881f185c10c879886070b7418143ad9d5644e21d2c4890a210e7e3c18948873b47ec030918c84fb09f48d343698daa1dba19dce9d1baa18ec98f43398eee0d0c811432995fe24e490c92e5278d0c8e7c9900f23290c760bb836b21110c3e36c916e85cf102490a42bb86c60f0c0ac8386853b0aec38d8d17053a1c7c9d78c1685770aec14e871d0e3e303c38b877908861dba169c41303cd0aee38c871d1a050a7638e8719053a340a151c40f14fd0a7e2028308853b1b6c38d871d19f90a6e04c854b25110a6667e85fd1a2d0a5e1098fe2829b103c1b4814d14fd098635e8cc084b314243574257a3f61e5a127c413034e0ff417c81e28353123451641a182ae3a920b8c2190c3d05be16e86b482d70e8c22e875d0899031608280aa8177101c8d5407b84fe4dfa020c5310406226a01dc333251900be07c8512802f1034232400f84225172006c0fb232d002602d9436800b00140068ddf0012379c18894e8801300346ef94eb001e0e340068ddf292634ec0d48005018e005c0748de302260c4c18680091bea37846f58df31f3a537433586871bda470c98f9482801f4dbc6eb94931a76001400b80e9001e378c1868311001237846f38deb1be6134c03f83f30f3a43c46ec400f801a377c002936f1bae005c0078de129c24d7a007c00f1bce00346ef936f1bae524c69d801701d20fcc6ec943d21a1003e00b81111bde00346ef936f1bae524c69d8005018e030c074943d00ee1e74a4d8dca801b3794002831b1bce0c746fa8017019a441c6f7830f1bc6524c69d81a91bb603a40068ddd21a61e9c4378df309b6003ca679132801f00146f994931a76005c074800d1bba434c3ce90610636379c06380d3071a0e8c1ce829b1b2e19aca4b400d800a0c3c15e8de2801300141888de7061a37841898df5061e377c6a88fb0800b005c06680050012530493d4009800a524c0078017022600246f6800d29ee37aa004d36f1bae524c29c85370011003e0178005018a4dbc6eb801701d20344a498d3b02de0444a5a8def1bea14c40078df11bbe3794a678e60805f0014062936f1bae005c07494931a760e3401788071bbd00be1c680c526de375c00b80e9292634ec9c48ddd001e37bc93d81111bb6068483b825724d2206c00b800f1bde04446f1927b1bb6235c280400f801a37aca498d3b0a62) (ReplayFast.packedGroup 6 0xed420a821d031606a41e1401b8036279410e81a9238207540c5899303aa3e8c1ee88c912b621cc68893bb13cd006e10e801b091a06a48e081d50342264c2db8fa3071e279c01588d10b0222647ac89ea8343006c246807100de11fc2db802b81b603340d0401b831606a400d802b043a01bc03883b5082a0f0e8e081d5241e279a015d1c11a9e00ac4f285b70b3e055c1c78ee904463c92015c1350056238c4ad402b83aa4cc439a89e7145a27ea00dc1d5035247044c9871f0316036c066802b003600a43a088c711a23ea444c85bd043a06342ff85b7071e092c4f392911eb20f0c4fd89eb0b0212b42fa912b27e117fe0d491c103aa264c38f8741119221cc4f28fe913cd16f60d491c103aa264c38f8741119220846a78135201a256c2de815d13c916f66a78135035247040ea89930e3e3f2a1eec71f0e822324410807100da0d6c1bb85ff21850f0e0d491c103aa264c0c5806f00da10549a6927e8343068412541a9a68e170c06e80db1fda11340c58fed00e601c40ea899313f6106c3be81a90e8e1cbc73a89f2867b088c536418b831601c403682cd069224c435e89c0835301c40378f56831726ec0d489e10eee062c4e086510d72275a0d4c1a90b7e26ea0d4c3c313b606a44e4838f1f4e234444c85fd094a476c18f81b711de018c19e84ad078a03ec0fa905887870e3c3e383dc867b1c643e38ff08353272419e81a90b7a26ea0d4c9bb0ada01cc03689db0b6613d40d489c6867b037406d8751078611344c78723120e26ec0ea88ef01be01c4031838f0242187c2fe83dd13b63e9c8ed88d10846108425684a5113208841e286271b3a226c3da85b90322204c35e89c7000e24c419e857705ea398c78743c38ea20f0c4dd85bf024134e617083fc9a4b0b7491b83fb0e220dac10c874f0ec247f268ec3f50e2929ae38e871f133d0d461ef8350916b22d46e88a6b1f1122d66ad88b51b91166609385991011345e2218368960314644594af995f206f40dd8e7295f300140dc8e1495e32be457886051601344e04a8f4a99fb38ec0df8eee905b1e1437c462b905a04f43154cc58116024470344878bb2152c2434c9d812a3ed462584b48da314cc18986d090ab14cc42a48c58e3a2312051c52d0a32158485a80a2992b023c04580911c5532462c285a098971c5460bc5890b0e00e25f5c20b04952f8e299856697c305bc2a691fc97b715c437e4bd5912251a4543475b8c6e034c067875b0c3d2f3620292a4978f1534a424bbf83661624099468181fa1a025dbc0971c2d2e9e04690d8973f17e42fb8c8e971b10cc5b9c40107ed2d4e7d18fab23292cce0a381e2944b3dc45128f1e961f4edc9264aff8e1e1aba557c76f1e461dc2543c03f01e601da539c4cd14e529fe047830d0f7129ce8b880432099291e047808b1c5119363bb864c8a5314a44af92e494830b7433b4a039fe62b9a4e6c57b0bee4c9a4d5c36f224125261a484130e9609fc4a449838ee222642fa901c8ff31fe413749818c92199a4bfcfbb0d5d25f62a6850a92df09fc1a489498cd21bfc431829e927f115485990ac8a5314a4331493b806a008c0b34529a4320a2c334427184e214a2484cfe7261d23ee62586c1189923c62468f30862f0c6c18b8f0a91d73e7415783310ced18ae95e837a838f18ac0e348e78256537a46ac57b0c0a16b2466c71d0af617dc39e92d90b59231638f87191829230e4618cc70ab63472461c5fd0ab632d20adccdf1a4d052e0a5815b0071201e0f888068077043c01d44598be6116245dc1f111f522e610c94be916f1c8c98948b5899e370207ac08f1da101fe07a807e906f14cc4b74835806620da3ccc8350f31229629a9368903313a440c48a38a5e36d21b4c77706d12286961920c87170f641c54893807a397a448c1b9112508d61e4823491031d44a03402580620092419c73b10650d3e2f5834e840f0724103487d81162d4a431c10523a5215607c8d7090a3152ca23484f880e5162425c533210d20de00f942e906b4cec9c94025803a0092419c7191abd20c62008ffc903b1ddc9ef48198a861a8a40bcc85192a17f46484811a67a0b32406c10123a51e6e080879a852f177414b480980ba407a403c0ed21fd1f4e0fc8d908f6f0ba46cd4765865a1aac8fa457589964cca23fc70b1b050d86384871108fd08962ba8777044a1edc5f0876517aa0d845cf8bc70e3a3e9c46888991212430a2bac76517aa2f8c2ba85fd178d15d65f182250eca2f5431487b71fde2f82112c361173e1d945ea8223155e1edc1128bbf0b72278c3b28bd506c22e7c1128bbf04462abc0ab85b9174e2f1c3db8be112fe260c5f58bdb100e233c463885910f61f4c2ba8ea5091a3e645db45758eca2f542ba8581205617dc5e64225978e0d845cf876517aa088c55787b717c225fc4c1858d044a17d42fb8bcd27b60ca43b287b71b45201e3db8be10e361d02402c17503311ede3be87b6900717b4a3f47b78eca2f545db87b70ab6200a400c5fd26911ede2dd8bbf176e200455787b71007170c5d348018b762efc3b28bd5176e20045e685c3174e404c2fb8bc6900317b47db8ace8f6f1d945ea8361173e088c317889510e64f845e347af8bd61eba3aec5fd2522291c80e440d8e261c2c9d185db1d290d2e3bd840106950d861b0923b159e102c47b85470d4d)) (q (ReplayFast.packedGroup 6 0x7549d140b1820602c200dc01b0b3126c600d8c90935b006c5db49a78036344a4d1c01b1939267e00d8c4a9337006c60b4809803620224c9c01b155d09c600d82708297006c0a54529803614a24c7c01b161d118e00d84628077006c01d498580364432304c01b0c1110ae00d842a896f006c25b429b80360a6a4b5c01b1a8512ee00d84ba861f006c1874967803641d2004c01b0011256e00d925e92a7006c51c4941803642a249ac01b284924c600d909e9253006c90c49238036499a48dc01b1d81245600d8d8e9223006c656490d80363a32483c01b1b7d10f600d843c9207006c4d648ff8036269a477c01b14dd0e1600d838491db006c908489d80363c8a194c01b0651213e00d8a449027006c42747e7803645b23e3c01b286d1e5600d91768467006c11947918036507a32ec01b282d0d1600d83448c4f006c7dc45ff80364eda2dec01b277d16be00d92e48b4b006c97545918036440a2c2c01b251512c600d926a88ff006c941447780363af21a0c01b068111b600d91d687bb006c8f043ad8036473a1cbc01b22e50e3e00d917486f3006c7e640e78036039a01cc01b00710dd600d8584843f1b543bb91fd05ba1c44384918b1fba0a5c3b641e78eee1cd4221929700da07568f3876e83830d941ec89d283533d6444b871d23c5068600d8735260e45d43b6418b880a34920b6c62d0bd616042f2850707ce48bc0b840b381664b7c02c82d682bb0f647ea41418036305c52b80388243101c80d40df8036197206ec14901b7006c9fb40cd87be117a05bc01b1c86488416d8c1680e711b4249401b88ee006a038cd791b5618946d4406f8bd6480a036c4071eb900a608f8028809f14bc258402b8b8e142a014c5c7033d009e0f38e9903c5006e00d83cd00360754013802907ca27e2014c01b004e00ac06e806d0052013c13f83492335013e01381d5132601c403685a50036009c49a82bd23f627da015c3d912b5009e013802b04fe16e44a086bd13fd009e039802b004e01bc2dc8a330316244438f85bf071e088c0c5939b009d01ce0398349009d01ce2df91fb02bd013e038806d059100ae00d819500360f6401585bf009e04840c880b700e6057a05bc77701be036c36a933f0ed901ce038834904fe3bea031c0b700f100ae013818b00de00ac03185bf019a0e3a031c0270e3e00ac0a0818b00c601cc48d40638316075403185bf1f460e3c46488d111a6088c3f387e31132210422a845723da18bc20c84170a623fe2039c07300e21a4499d86bf16a624a20a0c5bf071e009c015818b0b8603347d188c71f52050448a891b25224cec494414183163e8c469884111a2226411186b9203a4b8493f85f5082a050499d912b14f905060398071151e243454240cd92462a04527933b0eba2a4a015c5bf071e009c00d872907b20f940668923130a04f401540cd83163e8c46488730c46013c0908777019a088c47f89152486486c7f440cd8fce168c93f406f87ca006a013c5bf11da006c0c58063071e009c4cf85c30b7206444d8899b1f4e1c742bb806f1192231c468887310f622647f4804d019a0f742d685af203a189c2bf821f08da05b43e687d50f861e3442b814106ba1e4426f40cd871e17dc4d180cd1f2a240a066c01b123e0f644a9406f933e006c816887711a23e9c1f289b0804f065400dc027031603340d0838f0036288438e8fa711a222640378911044611fc80e406f94423e9c464882100de01b40ae8199026a05544b38121201a3d6c4cd415d843a06340ae8d1112cd05765108fa711a62104038806d06ea115c0278335072e266ca019242803716e400d40cd804e006c0d485b91465009e00d85bf035203340ae89850b2206a41c7818b019a05744c2802700de01b47e1937d0332115452781351eed009e038806f082a0ed44d8841b152634442018d7b026a05540cd8923149e009c1c792310381009e06d802707590336066838f034316fc00d40cd83160574037806d019a08741118199034204d47bd40cd80de01c406683b5082a188c0ae818b06f23a2c998871708fe1f9a1bcd20f12d50336311815d019a0de44b58a6b07ba11fc2c8c1551a2111fe0c5807300e201bc0368fc31d3e3bac76c8d79266a430a1bcc0cd0316057410e8223034301bc036896b122a05540cc40cd80de01b47d38577119221cc2c88135269a15dc7d388c910e616447f4804d026a234444c862302ba036c066806f00da0f7431781a1208e1e7c3e18199049606dc75a8141022e04646fb81cb1d2d057600d81a9031601bc036837502ba04d42df838f009e066410e812108fe17d42de839714d61d04469884106f211521cbc07100de01b41da83bb082a0d641cb45bd803616fc1ba81211eb6062c0d4801b02ba16fc036806f026a0e3c0cc821d08fe17d41ba8121009e01c44d8835b040a10541cbc3970f2911fe038806f00da18a444a889d1042210422a8457082a0cd41da83dd1362500c7c943dd94d61f9a1e1c1f704510686039806f00da35842d48da482bb006c0d488e300570dd452785bf024240b443c88271eb640344d8401b8352006c6a7802b02ba27948e08d4f026a07547bd89e68057006c6a78135035247044ad802b11c62792015c18b003606a48e085b7071e353c0ea807300de055c79289e7044612b474f85a91dd5006e03780710036) (q (ReplayFast.packedGroup 6 0x3a3ca3981a128ee24e432e895b02ea110ca1447a18cc22a0234acb410d322d8a1dcc15107721de452287351d1e10d430889e701cd0ee61e6815115261a54142827507711bb6a7191990ed90ee639a8e8f0eee18245bb817513b60ee41588a210dfd1a560a881a183421b8421a8777079a1cd4747866526861c44073844b889652522e6c67722ca1b9c285456f8c9e4ca423c93a683431ddc74786f703421be21c1d44d07061ae459c43a1859e0e841644449a032039a21ac4490dc6522a1ddc64922910ed64cd85de85e34dfc0c0c939050a00e20a8c1810b7e0542155c5e90c1e191a0a8c1810b6e0542152c2f119a21af45be422f961a05de35e8ba082a31cec4f181810f0625bc0c087831d1e0aac15286ff0dee0d5415882bd02a21b5c187838f02ee0ed20a8c1810f060a9415586ff057a0ac414281510776198c2468b830e76278c11743bb9d1e1c244ed8928854b1cec4f18181055605443c18e8f0ae215ac1dd86f9054a46341878909071e0f340bb83b5056a08e2152c1810e76278c3d082ab0f060eec37c856b28661bb407082a5086a3f9c2e691b7030e0b3221ac6630e221c2488443bb8ad60a140a88e8f05620afc15e89850776198c484842d82ee08e21ddc7110e1224a40bc83ba8557054415542f18d721aec1c142ab8e76278c8fd8669091a08bc5c14239846e0662117c2f1045e2b3c9e88577027a2a7c35d8af283030aac747832902ea0aac0c0922b0e12126c3348e8f06524e5c01a8609047210d41dd82c1057a10b221ac2b1056a10b637d94e309e908e60c082ab1d1e182424d922b0e1219a4a1485690ade0e3a0c0c2ab03020d2413f8087079a0b3a117cb13119240845c1418183020aac7478329003e021c1e68175028e3eb40cc822f047227ec057840702be069c1878cd7235d0c764318b1083030aac04383cd03020d2413f82ce83032c1c5db8e8f05561824194831d10664634246843504da2abc0c08175079a1a5410e8a6d0df61afc0c68bbf0e8210b446388d11f5222645af88f319e63d646724a0f98721af459a46958556021c1e68e8f065205d40cc8135176e0c74419918d091a10d41368aaf0d2a283c52b4beb82260c3a583c2ab063a24d6277918c863b10d41558e8f065205d455783cd010e06045db8609063a24d45838198926b29b449a4b07906609b401a813502463f9491494e309ea1234583431d85563a3c1e680871f5a27ec27786630e120c7221ac2ab03020f340438e8f065205d45db866923f60b3c2468a6d033204d44198b13206906067478353247640fc21a8180976f0aac973873705521394994432185c60c847934b779d1e16bc494866296a71b5c9844b37970640844688dfb26e12c4e439859527a12c468e9810328912c1e3a088c910e6165434a86f50449283e3a088c910e620841c38fe90e0a283a49ac9350df52a160bb84410769295e5d686bd1621283e1bb862b975e1af4589442d870e15e42bb8bc50e0a15e42bb862b15dd0e1e821858e855b1cdc36f82ad0d1d0bc681088c9141e4f420a8c9391d1e0f041b182831f7a19941c3865302a2358a155c93905561cec4f18e8f079a10b4549947728e60dd40a5865d007205d40998833166e0bc452b874111a222645428a8fa4c231ea542c699160e34ac66a88c38446504a178c2ab085a1cec4f183cd12722a4ca3b8e8f28e600e40ba8375029619740998b371066066c4618a8f083a0bc44aacc750d7a2d1220eca990d7a2b42178d02111a62104468889911921f8c11191eb203a4044861862f0a621074178852512a9230e1558e8f152651dca39865d085a1cec4f1893906ea00e40ba814b02660f3434c8a85177e230c59bcf2f0692252413f830107e651b2461d02111a2226458788c316ee1af46644b0f95461af457148c384464074317921f11852abe747836311dd2a4e39d85c4951f30b45478f2f0d7a2cc2547c6510d7230ca542cc410d7a1ae459b924718c910b691d842d03012a062cb8714869f187c988834e94fb4f8c09d49359382506c49a86ec94df1a84817445b95560c12168c785082a116c1688a2e92b73a3c494895b0cc529b6a37835517d529ae2fe901c94af31a434c8c3685571cec973937f00c2193c39b8e8f05561712527c0d3126b038c12542aba8ee4e9c1558934948b1cd422586130ee1279e4c289e69473383c6bb8e3293c304d44f045a3a03a168c8084a338a8a1bda4f0c9e100d9240e4cd85e6879317a43a74235880210b49eb418186a608d41e4845f12063eb4198818092073a3c519890308bd28ce3c2914f08c110de0678c26886b10dc21a89fa9443112c22489fa93ff160438a493586ea24d24fdc5690ade039a479ccdd11e50e3e21f844101cd05961c786f682a305940a849f98c3e084c2f249f786aa269a4f9c7190bf23fc24f5c7490df1279e2b886fe93cb086407349e1a4023e520a8c151007112ee39b82a9079a276c15d84ba93b70dbc8bd49b1829e26c215dc2810575275e2fe84a4895b088c2fe84ac8fff10143ff49d3a01a08924e4c4091ee9033612480cc86d3205c2fc8605190d005e3c38243002d07562198369274607547e38213147a20c21dfc36b042e084c98b83be938f1b5437b41c3838617424e0c0d11f8108fe11f82311f8e26b40d590c093770c34785459987c2118a0eac4330ef6) (ReplayFast.packedGroup 6 0xd9c2d78666905b457c62047df8e3e1cf44688899036e25643ef85f7016e2e623dbc13502aa3dcc5ca902d172d1e4639d86b90dd6271437e41618b02502c316414f82c2053c49446fd882617cc58384650a52126c4af828b13610a9613b8413160e4db429481a706e60a94071924c84f72de4a098b56806f00dc13d86eb8d76514a1c9c5770e3e0e4a2d8c7770df90e4e325915f095619f41c985b08d4f1ddc79f469b8d724f52346c6bd16551a0e35c8c2c835b17bc90b402d805a06b20b9c37302e50efe22083be8cb31e0c5ed455f81fa2f8a282c72311a912ee07587b6845703ec11544b781e61a0a242d1550f3111fe01a8834885f1de452243d9811a33121d5c3ab11cd0f0686b884e870b2524353424f86e6093a1b1c0f9298900360fb800c8577492c498422b83ee08aa153d3bd145509ce74984b6848b43944a041599e9e245206ed3bd120d036e35c8b92806f070413983d901ba1024858815906a6414485080db006e0d946888245085e3d2436e820713d61bec4cd8505075a177a06ec3d921620d9406e8d1113ea0aec34d8343054e519215dc659004600d401b83650e6612141c2427387823f548588403078240a413983630e6e0aa44ed82bb1d1612ec4b589a31e911116223844508fd0e1620183651faa3f948588733133e1a340da86eb088e157a06dc3d90f22036a090c7631fd22f1205bc5ed1f2a048410e80a90c5217d405b42fd82ae17cc16942e78e66267a06dc3850066036a140c2fd24a103761ec840301ba34420acc28102b20b9a232c49b0cd10a9601a801f102650141524215842e08543b842a5806a007c20981ad034e0dcc4c78fdd04160be40f441a1854a119420981a102a21d5e1a4807b04fe3bec7ce83008ab33b2c7a98da11eaa3b9c73f85c917a909f620980a904f91196152844980f60c72218c1b112050e0e0d883830bc61c4c76f4383836217920d6c405006a007c48385bd05b206b40734287850e056400342a5854a068440e87771d1e0ca449c833905c611241a8c373088e06b41ff42a59c7a0a9214cc2990bf23412152c1a10b7e06842dc8b83086205441a881ed03423a3c3a088c727a20e0c1528fa9065224e41b98465159e100c1418f490246001a232c151123e1b7c20d91950ce21562218cb8308021e140a8835103da06843a088c71f520d4c2188465043a31bc59b46df956a1ae456045b386a60b3c166837f066220b21a8c1a1118a16cc1a846278c1e26121a8c15f06a112e64398fe927a10d46747879906a21d5c0d0815107b23a3c1b284031faa344434d8fe502461b7c15384b90c4d1a6e1b284031faa157c34d8fe48abf0d942018fd523ea0fda1a8c7570342102482883d31392082c1a987851d1e021c1a882cd054e27ec2af80e68eaf2b3c0d08e8f26fe09b4973848d0f324e5c0a8875724862adc5628a2d15711d5e0d09397123e4f42233c9eb08ce1bfc01d846888633a3c20a8431085e1d5c4fd93508343068474788ef8506199438888ee84f7399413d83491f3a0f6416342c98d7a1ae45be41a185921cec0d085f315662a8a0d0c1a1063a2a8e5518a6c955f101c5834aa385921cec55785f315462ace2098b06955f2a8c0d0831d86922524798827f12de0c243bb831c9547068434c82a490cb104c432445b88b60c024f3c13d257d219618480a928e91a56a0d941885931a540d0815112920d2413f88651f3a0b1c0cb82c88d2b1a547ff8e3d0d2a279c34a8ad702a22aca34ac69903422afc58187830d2a17c4904469595461a640d0869495471a640d0815115462aba581c6990342054434a815f16222a8e38f92c7027a2a8c35d8b029623057c55746958d2a1aec67a4b07a6da278a579cbf50d762c8256bcf7315ae04f44f34ab3923e2aca55fc2250d762c62557c91f157d068603d81a095572fd435c8bec94db29b459f86b9168d29b635d86bd18ed157e36e86fa8ab34acc9e144199f46234c42088d111321c7c8088223082e1064861862f0abe156483d4a4b8bde27ce3c19216891f123c6de8dbb09aa37124add4211b52134c7b1434f820a2aaa0d0ca6d0b6e4dfc1418e8f0f3229b4a3b937f04da0d3c1ea8e8f0f3229b4a3b92e7093e50ac0d0937f02a22a7c49c818102960dd40b989f301ca1b748fa844d26a6256a4f9ce8f14da51dc973849f28564dfc0c0893902960dd40b9879902a212f452586df23ea4f044c283f713e6453a0b9c1ad02e527ce35f855715e64ec44f98c0e949712f49bf92e71d1e1e644ad8a4b1c421d2c3fe86a12782241a1a7d2e70b0217ac1a786dd155e177c2a2854f1c412abe94792a31c410d3e9b0834e83432abc3c28a6d25ce127ca3b937f1d1e1e640a88a9f080250ac4ad86dd0dbe47d41fb82d103412bce59486bd18012abe9bf826d05060f5254fcc090d7a2cba1a7c5810bd6177c2f28213069d2a4e3a088c910e62084327866326fe12341368d88950304f40024a6d80f623169e88e6d118928869218b0c918b4dfc13692e7091a3a3c3cc815114da23143a088c910e63fa45108c1494db054446283870e0a408481b8ace94430e1c92185771795256e37c82b112b5279e64086bb1681256e37b8d690d2123ce59286bb18190f569218ace87731014180830507d22aaa1a2c1f72119091620483d5034310c43ca8245068905460a883b90e6a)))) (q (q (ReplayFast.packedGroup 6 0x1e14234818d1a2100167028d49099a380c00282a30376399a151ce6f099a39c201dc78513d611a401d846085131954333425584aa3612141c6bd18f109ee82b896101d638da139c2730ce219cc7b442739e2e19bc79042559e2e134478d424f8d7a2d22122c6b10d66026406f420582c207067aa8ead072a3c720d4c2f527b905861b48817173e326a0aac03f007a00120a4c0f3045904fe24788b48273256c6d68f6d09a23d9a09bc9850dfd036e2c0816108f61792025c71d0cf5006639a8204800f00640038c050d1a112400c8007180a012c3068c2b034230442db8c0d215a232443993e10b7e2fd2025c019000e304438e81a10e7a2324439804b17ea036c3b38c0c81b700640038c1100962fd46108157180a1c740d0873d11a2226446788590ab63a0475985f50bfa3064615806f1d1212347cc8c228097001c00c804b0b723032025c00700321c740d0873d119221cc7f4848d135e1cec602866900961af43a482a51655012e0d08c210e3a1cf446488731fd2148428d8e591006306200cc0190096052400c800701b6012c00386b90dbe2e1c5fe8f7f17f5036e06d869a8243104c09040b786621dba00cc1a1000e012c00c87430d721a6c464813717f5006635c869b17f630045c3891f11c62ad45fe813f027204d43a188d1113223244428873132a26644cb85771fd212349738c0322be0d7405b8bff0352286c7cd908f09f60062025c0070d36001c224873b0d761ae44cc86fd1645001e0aa8007142223ba003c007009605544a688ee82ab093c0038225048a1c7c0d0873f119220840e086bd0b6e05520e0c007044a0d6c0d0871f009640e41278245154a04f40e0424fa46a09160ae80070096089438f81a10e7e23244108f9302be31ac4688899048a1af417781a126e222ac572424596f22a9448f822316ca16e413d8a6c838316dc5b2404b809611220aacae5281e32ba025c04b01b7104c39d81208097093c38f81a10e7e2324439800702aa341c06d804b0449055638f81a10e7e2324410815511a222644398255044a20541368245038233fc52680b6838315dc0e08fe884ab1c7c0d0873f119204de439813682ab04d40aa89d2849f1c7c12781a10e7e231c7d488c9110a001c12a8cef195e33849488cfb082606849b685ed19d23e6c28b8eb284ab104c39d93b50df9093e20980070e763154090800718861c7c00381a118c61cf4464887313b227540db824f18da1a9c62688f11fd1093e38f873d11a222644638fa90bfa429445b93870c52108c21083c50aba4162122c57927a60706982848d1301048691e85bf13c5029e8bc8341014e039a003c007048a0524090415d8506057206dc28901b500de32782e6800f048420180370242091412781c10e3e068439f88d11132231c7d488c910e61aec35c937127a22d3c54d8223252240b480e92f7170604d42fa84150eee001c6e691f72251036e06d8fe8849f3f4c0904245904604860908245034209542df86f50e3e1cfc46488730d722ebc3cb824e84ab068440a826d04e60484122871f0e7e23243c1896f0cd2123435d86b904a909ce91a8121824209cc2248ace84e70484122871f03421cfc464881504da1aec35c937f0cd20c74246825589722d3a090c24503421cec12a812113c63a8435c824f8e3e1cfc463887b119e227c5d68baf17420e4c5da412184aa0914139871f03421cfc4688899119221cc35c8acf17662eb44b28baf176240b409085291eb204d4246821d049e19a2139c2a30e7617b423f8273160d0a8e2098ace84e71ae456789650a51095612281a1102a09b412a874d0bda1aec35c827302be0a1e13e947484e709b43328649260a1d5c1514255848a068440a826d28b609543328649260a09cc35d86b9050e0a8e9c58b50850f104c3ab427388fe1994334870f28fa16ba122c5b7048a1c7c01b81a10e7e234444c82730a4e1ae45d98baf203a17d42fb87af176109162db803703422054136846504e61c7c39f88c710520d6c1cd86bb0d72091456e8cb7140a106463842458e3e00dc35c81a1102a09b49bf846504e61cfc1ad88c7048a0a1c1518cc91982192c2bd92fe85471ae435d871f0e7e231c414835b0736234444c88c90fc640748f685f7083231ca143cad115c22b8c56f864b1399091638f80370d721aec0d082730e7e2324410900d026a234444c85eb00de514424f87af048a17d454d901d26e109162f58161080a1ebc12281b11e5210dc1f9844d064a116a139c5f30b72095639d8aae829b055c202944b05b6052a06dd02d091a04d406d866682930a0c47785bf0cd2007401884a080970d6c1b34037806e012a09bc289050e001c09a81490b2a123413940db8e220a8a025c3bb029a036c0d0871f0e7a233c44f88c91042231c7c9826d26fe403402586bb0d7230b44e18c3b18822b2432584ab25fe04dc33e857d254209543fc43bb829a06842dc871f0e7a232406d88210e3e0d6c5448367281e2b2a16dc37105b60ff495b84b4829b05342df85f10e762c1c20986ea86cf21cc2bb8fe9077622f20a6c14d03421c7c3c8873d118e21ec467889f15121ae439d8683187627141c989e30f3231020a6c14d0d7230fa0a6c1a10e3e1e4439e88c910e61edc54486b90dd630ec2bb8367029a1f7a1b3c71f06b62a4c416414d9d260a240a682a30e22) (ReplayFast.packedGroup 6 0x4d9c0f5918f024e05ac067820b244505ae3b0830f02d60ebc18e41478dee1d240a381ea83a748d40e9422fa766429a0e9c15f03a6101c4f18b070ca252242f9924084374c348d186f683b31aac23341d38efa48d41ca815d0efa38f416f80bb08fa19449c692411d3a0dfc8c6839d244a1b5c2508479091a3e1c4a592350d6e101c922826d012e20d409a81d903a641e41f2883328ca40940bf8335130a1c5c10d841502720584425875911be08bc410887306f61b3c1ad8bee90972fe45d5934b186d20d61f287e7059a0a04a38483387ca0b3481286f329b120b691b871102dd0d3e02c8e99069e1ddc99b40ef81de29fa414c52d0a2a2372345c4c90d1503f607e907b05ca39e2411c7cb109a16a429d92c50c65205e0218079208e03cc76e48038b625052400ce5b0a15108621081b51e911ff606891828f6f35243db84d11c091fe678b853b1e391fb60a8882e8fbf320c0028aec854b0a942558160829f126c0a786628f6f2be47628af91c1239aa22dc5f908b50c1e387830706e909268b58248846f194411b943a8f5f1e4c0588d99059d0aa639b92e7055215ba1ddc3bb1f211e461b094010cc51e2e18786f68f0f33dc09e8b048ef32d9c09e8aa68ee7104c9f647579cb6144239ec36b23f1031602c80c48dd315dc39387ec8cf3156c8f2466786d6110c8fc426b86d609aa32ec5530df5112e22580e68c231ddc4e345ef8bda4f6c0a042e185c2204a2d5ce230cf2392a170c2e101b9116e2fe8aee868f0d1c22d8f808b47027427c8e52847f154c11f43b9819e0ee20b6c3f302d915f607d8fbe88630354218414185420502253c7231001107e0f8841e88b71dec21982d9147a3a1423686e10b56284a175c2dd05d60c0c22d801f004601bc21787110afa48da217c16f17c2142a1dacedf0c3d0cfe558809d17750cbe541921e8593042ca0c42a1812a02642f1428788264cda025d37f009508ce203911c826f1f1c1da404b809608cc09b844d0cca1c4438791790a52069c79d413784661194334844d026e1cd4119849d091a012c32c91fb0cca516c3878711059211fc2f6947d0bcd04de09b8233093a123402586590cca47eca2d87110e120b2423f85ed2392179a119c23300961ddc1508f3f050d0a86150813702be012a164c4a70e850a86119844d05131cd468b423380961cec4f1413780960a2422684350be21de47db842f0e6a0e6c308877904660f7409b40a381e2028a144d1fb009617c419f873b13c6339c75b856d0f06104c19a86f7218e154c748821d1066430ca2a404b865e012c22687770cb21d0c469884111a222641648735067e168c14486bb0541168e226804b05920cbc3bb86590e86234c42088d111321cd419f86bd05431124a2a82a10dd10cbe2db87568593113402587350eae3d3c16b8651093e126432e871513fe0dd4170832e8543168c9b8428991a6210446888991996310c2d18ae480971d5c23291fb067e1964419873d11a2226415085ef0ee6012c24686670512194c3c38ccf19aa31ec25588cd143e0b2466347878d7214846368b0b271e34ba025c8330e7a234444c877311a6210446788590f0e33646678cd5188e286450e8ae918f61aec7cb804b203a4044455820310951e1e35c8d3519463e6469745ef854247ec3ab85ef13e62e0a150d1fb089247ec32c88330eae11941cd8665054219a2164c14b00dd0a8639e88c710f6233c44f849f12520a8406dc5eb01b50a8653682c90f0e0a82164c2c90d721af45b5940d16e1036e0d980da8f0f1aec5a78faf16a90a866688cc3281a32ea135c2a104d51dce65f8d0b18ae323c4618af68ecf194435a8b530ced1d5e3ab91fb0891007600e89848eaf47ec0ae865927a22b3c37586e9078f1aec5c0414f8e1e053c752433f867e11341a983c725a910e624f8038867f0d4c226875714a60cfc95c843908be1dec31e86fe8eaf0f1c226433f8f0a4d0ca0c424984920cfa394c49d092e204a37ec15d159d1bd62a390488dd704f49608ef90e791ba68718aa48dbf04f494e940e8d671b5433b444d889a4dfc5298353067224e41578a488d4f154c912430385d6016c181469b8426039a123c223185908de11b8247061d1a362cb88e08d0713041a086fa8cfb163c9e8467b8f0e0f2232cd1fb034118a62f485e08c1b32c404e8b668beb1c743c545e79252267a2e6c74914cd16c606793b88b57151c2a287728afb4adc0da455d9a8e0d3c09f41eb83d64f32293c6e90dce039a140c0590501145e28b8c130e4e309228bc7290e56343227dc1110ae512e68c681a088971cd4225448f99c633dc2558c8288d31ae4669432f8b9a11ec8b240b7855e0cbc05b44678a7e1bda230c6d50b61069630a81a488b70bac02b8302889b47ec00344258e6e0aa4530425986aa1092122c2b10df1037e122809701be096401c4425a8361962210c0e105c61082211d1f507ee1134210c3f704220ff2201c4031aad10661888f1088134a1c70786f6872b0afc1ca43d3800e2c6a1e2c1ab0bda161c28485e485b703948f942a585b60a921ddcdcf09b6374c6e3439b94224b221cac08128310e4e2d585e686d31c3c885837486cf4ecc3fe82cc86bb1e141a984670e9d0c7604282cc85cf1af466942db853234842fb8d0e854b0a64695415b99be10940ad85f71a290a8e1a983d30812)) (q (ReplayFast.packedGroup 6 0xfcc763451181a611e427384bc80ff12c407f807f1b09133e25884671e3603a42b085191c36040ca508f0c8007119c78d8f1d0a62002c70d80ff0202028c6c28ed908ce3c6c25880e900ca21ac4339093001a000c03c40a38962119c78d80e90acd002e2338f1b1e3a14c425880e901a6022c0058ea900ce080444d84ce8017119c78d8f1d0a6212c407480d301a2032c0058ed9020e53546c28f0d007a52a403c40859b0a00f42338f1b0a6212c4819400b8116119c78d8f1d0a6212c40688511108600340328001001636140848f0d010a3c6428c80a309fe0b9417682e90d3e3c048fa8f0a810b01946c280851fa1144625884671e3603a406984cf90ce158429184ce8a1739dc0918f188963119c78d80d309623c7c26a84cfa3aa3c52258c4671e363c5c254c4cf1e3d12760f98469830e3aa2091c1b703763b1c09184a888cf042c08882cc813f1e7c845809e88af07dc0fa8f1d11723c4a205c8931b090f2613691fa831706ac16e818a878309dc14585e685d709b432c42e783ea07ec75f41ad8af204f440f401785d606b40ae8bdd0f0e005c6338b05024234a411182e719ee1014798834904fe1234184809b25c61c1495f412182420b9a175c2e704fe06b466982e705d6102a1dcc7e50fd23fec41f828d06f9062e0c58e4284af1d9c8c641ad99a6102c6698e4108cd048600b8c67024210540d68d370836309439e8468835b334c1e086d5081504861e081210daa11a2090cd370242005c0d683330d7e319c12b833511024d0212bc783080a0f2466980170d7234cc84e82dd0772095a0d6c78308ae06b467b4457a6f6327c0908b0502ba2f74202813d0f060f2468f8cd30af2124436f8593184a21c439e9319200247bc699440b8d7234ca00bc2e7002e0f0666986b9148234ca00bc0170dae11a200bc2e7002e1afc0ae8bdd046a30942198d370e4a10541a6840b28660b74180826d1add08c6219834d081623dca4385470f2a50cc08292a4802f48ec24e82e7069a1e1400b8d3305ba1b641e04017893a0b9c51e834d0f0a102c34f896f002e08c4486845707f5127647b82e6829f17cc0a78b0685cf0b9c5bf446988d234ca233c6bd16fd115e0af8a3d039a4d9a1f0c0f320b50f762fe90bd116d00ae0de8119011a01ac29e831301921f74015819e875f11bc28e853926b202821cac54513c90e4e37f84ef0cd10e26047918486f7352c30d42b989460dec15c82bf04e63c0c78f90811ee10dee6d7866f1b5901c66c28d791b4e36ac6d480711b2601a404881f701f60c5482d43239ed6146471d431d8ef22c72181c1270cc90bbe10c84b0851b0bbc22b416d8e5e1d1a087ce4106060b5a01dc28d007605b4617843313d20c7451e948711ee3a1408788ec863b00ec0b68c2f05e310cc3bd835324761bfc49c83390c9a0b8c1e0403b82da30bc4f4878506a6294c37f826d05e22fc47c9882711a610049b3803b07c23e8c64642f182da08d461742a784fe012a0b6c31d02da323c36a82f082db05b464482a70d7e1b0464582f194822d0c35e8c7083634894328877d1cae46347c386f90a823eec4c29241036218b2153c2a706462fc41b582f1082a31c435c8c8b0d7a47e45a142f18fda487464642a782da3e0c13682a726820cd4178840506020b7418ecc8b0d7231c2178c2ef16850a9e20d8bf104da48740258c8c851f105439e428d82ba2e8a0b6c64f1e5e2d0c0b686d31c7a2b4c9bf92e718e2366404e828d18fa05745d1890915010a369bf92e700c227a4a3b85ff02da1b4c36e936118e2322c327893905e20dd406d8715190a1cbc27c8c8d0342394a0b6c9e9051a195c74e8dd51fa2388497387991f7649040b680dc851b05745d1828d191a068415393af102a2fc2146c28d191e367c617872f02ba2e8c32793af0d1e2fc4147835b1fd620ac4108f93054f09b49bf4257880a0b748be40dd81320c74195915d01ba1444285918d23f6034c071854d00c21d9c3c586fb245209a417a82bf024e1e142de82a7149e0af425a819881bb457418e82570df6453c4418bc70cc6199403080dc85f7055403c425785f6095c2eb832b02b2169c8ae809925ae060217dd15d063a19943348655110648a417d849f05750bee18e8665110645748fd92290caa1c443348257065605642d382fb1ac60e2409d42fb8cd2127415d4257872619941c9915d01320bec3a5874d04ae0dea1c9d15d0e1e19449f185cd07250cfe19f8b1e85f7457417d866286f717842c4818085f701842de4257863a1bdc44186630bba121c2ea82570e9e0bec3b2847b0132198c03085ff07fd0cae18e80990f061bfc37b90c50a9a220c33186652612018419585e90bba27dc748432b8c4e18a413a899a863b0c7449a832a863b0cac8fd8275065619448c691fb0a824c24920831d0c5a06cc4a9432ba54635749c8431d8132194418e815928861e0c90583dc863b15048c693090c1e13bc35041598eee0c7489586d50a96463437b86f9261218540ac431da2ba14349f1854d22510b7e16f86630ca6194495184f485bf463494741eb8efa1b6a0ecc0fb0acd05ae03580910a6a1ee20a3c77703b25222093d23503a6057c8c684ef03a6057c8c6825b012e1ca40af81d3012e096c8c685af06560fcc1f381470dae049c3a486ff050211dc5994127a31a16bc03086510e9e) (q (ReplayFast.packedGroup 6 0x6d47588562822704ac78a84b108ce0bb40148d85102e1e7442180491db2000c78d80cf0376044c7638f19025e06d4041c5c7141500a61768ed901fe386c01481bf08c100a60958f1508ce3c6c07f8e1b0a460424786800305da3b641f784b11d861ea43d987d710de20dc790808307560fc42578ea900523b1a041c10900920bb42588083083d01260958f1505da3b6425884671e3606dc2358ec7090e042407f8f0d1c3601242918ec30f6621bc41b8f2106f63c4c22f8451062226fc616906b0a5e13b478b448788d63b1c0db812b1e2a000c1768ed907de12c42338f1b01d2361440b80431d6a1e743d18d551c361f5c3fa810304523c3431184510b623c4c2e383ab033e047c754446b836e04ac78a84671e3611ac6c28eb500fd11ae0db812b1e2a0bb476c84b108ce3c6c074810901fe3c3470d85231d8614f43d887b3103621bc41b8f2106f63c4c2289130825704ac0408d84883f3c3476c8f1308be2b1a1f7c1f503e63c4c1b6c3ab1d51044e0df811284cf22ec763412b85da3b640958ea903e601d4032800308ce3c6c0748df91e2e14bc24381031e1a107c8498a7f1e16099c1b68091011a3c64763812f00110db6001807505da3b646fc8f17090e040c786806502563aa40f984671e3614bc074841f212629fc785836d07de3c4a1b6c07505da3b646fc8f17090e040c78684671e3614bc03283630f3a142a095c07500ca0bb476c80030962119c78d80e9019e0eac095817b1e260db40bf8e77007e37e403c8f170f3a14bc243810300123c3478c809106c50bb62358f150196034c06885851e1a033c2368e1b020e3614001870d0e2612c42338f1b11261e7440585670a323c6423d84c527c63b1c34f82ed118206f473b812500be00e440482671e02496478542ed8006032c1768f0100c217fa2b3c4b111261e7c845803d000603a406590bb1daa028429e8f01036e3b1c03081bd0bfe12641b2893b1ced11ae06580d301a2161478680cf08da386c0838d8500061c3438984b108ce3c6c07485230ace3b1c75a90bb037a0bb473b8f01024a2024235935c8acf033c06880d308da386c2338f1b0a46032c2c28f0d020e361429e88b30f52210c31c85b1052e158e2e385628a7b000c388870d0e260ba429e456394163c6229ecd1d1e15142e6c2841f896243521dbc3ef1e15059e0db815d02cd0b566c2803d011612c407489608247119c2928f1a8227048c73b402b896a3b1a001c00308ce3c6c07481131e2e01ac29783b71c360b540838ed900563c5429180490a163c4c78f868b10d621a4841885f2116137c20f82730b8e12ba285c1071db20424786808b0962119c78d80e9062207d43da402b85aa041c76c81091e1a0edc70d808b08ce3c6c0898f170a5e01ac00180e901a60154278850b0a323c6423d8d81098a12842e38ec70b3e07c473b889100561f7479080c90b5e26ea285c2d502120edc70d81131e2e000c233850b0a731ddc37f450b820e3b642338f1b0a5e12c407484370c461584434908b10b611860c78e7685ab0edc70d84671e36044c78b852f1b0a0b5400183b71c36119c78d85191e32148c78a900b0196034c06881131e2e121c76c858508c23aea243ce1b1b0a00f42338f1b0a5e12c4074855f0f5a1fcc430886b08163c542438561100e1464267cec71b163c62243c4671e36188c2d885c70a4a107e07480cf10b60284452850a881714bc2918562876f12c407f81011b0a3b6486a84671e36000c0898f1702023b640818f0d0a5e12c407480d30f3a1e943d3885d103621bc2b386231e3e235c78981710ea21dac79082730da105a620a845106c6117c4de4113822601fe03f8e1a8227000c6fc8f150962119c78d80e90a46044c786810d02123b646c285a721963c840b48b4d03070f6c78c41699e2a119c78d85231e3e000c25880e9019e46b434284871e3214b42b08623086e16c47f686e50ed6171c2ed81a1076e3b1c65e92f9180e107c0b48ea88227000c6fc8f1508ce3c6c291809b01a60cd420584ed1b0a044c16a86391f8e060c2998f191e422d342ec91ac8817459c30086850df50b5625884671e3603a493788928007000c051c4671e363c743128ed9020e043416640039e3a000c78b807f1c36028c76c810701de021478c40ef820e361401e840b08ce3c6c29884b11dee043478681071b0a119c78d85310962034c29185af1e2a3c2c23d850d0d3e03bc288880e81df0ba4186806b05aa49641268f0112a6144407781fd04023b1c0948ea88147022c03584671e3612c42be840b08ce3c6c29885931b0a04247868311061a3c4c78580a310d2217c84584cf1e3211d428c85390a79133e2338f1b01d2034435585af1daa3c048fa82e507e6133c05245af8a462f1c23d8f1488173c842058f0d021236140868ed90962119c78d88d90b4f21ac2afc4b10a21102e045806b08ce3c6c25883130abe15f44358ed92126041c205407f820603fc16640039e3a000c03f8f19090216bc70d81030b4d16be78e800300fe3c6424085931b0a04242d3cf0d06260c347908bc71e15164e2338f1b0a6212c4051886b0a23424c44944cf83763b1a03fc4671e3614c425884cf10d621a4849885f00fe3c3408181090816386a03fc4b108ce3c6c188830d1e263c2c03f8e1b0b263c5444985111b09164e50585c90a7b) (ReplayFast.packedGroup 6 0x3ad478d86451db2196c3f99093219a3c7a02fc89301d6464a006c073001a021c6c2400d80e601d4006805f05bd00360bf8ea91e32017c78a800d00e6063c2748d851e2e14d4539800d00e613a478b80670b52020c78e40c78a8a3a3c033800101e607cc866879d0fae226c18580e7042645fc7634083801a01cc2748f170a6a017c78a818f1b0a010c78f8091098e01f43ce884d1aca09cc45c8f13031a3b641b186f31e1901f603e8d8480bf00342778072808303ec449879f0f46422c3fa9277100e133a006cf1b00e6131c000818d031e05fc76c8d851d52019402f8f1709ca3c5478f90471d1e1e743d290931086206c0418f1d00ba3b1c046800d1e1a010446b8e1b1e26015c42a83971e41020e82387a710de1e8c3fa80fb0c4a14c432d88dd036e028a02ec54f052e084c78c80830c310036823879f108e1e743e58e8f00863c5c0f9806501f60004046811f0fa6418c39580c7001a226c78e85330a5a3c8478c83971dae1204789839101a21e34126803900ba054c78080a30f910346238847321f5031e823879d0f96418c3d3886f0086000418580c701a23c4c0ec86251e3a153c4f240d18002105c18b8d7f036e06ec70d82f70389017e0c68ed902fe3aa40f9818f1b0a019478d80fb00e6131c29784b70b523c74068805f1e3e3a3c0838ec7011a04243d687b9005e3c340898e1b007a06ec29280a0805f000401783111e420e5c7894113831e0a041654109a1da3612083cf1f1b0a019403984c7052e084c78c90ed01eb3a3c297800110d605ac18580e70aa63c848658389062614647858f0d2526386a068c18f094613d403940a581f6189441187ef0cb5028e000852308ba386a039c0a5031e36140518f1501ea0344039810189b23c7a068c0a31e2a000422e8e1b0a46040478d407381ea01cc1518c75048e2b42039c0f50002063c0518073127605fc75480d122b63c5c96e803b0b52505478e40d181ea00040c78d8501463c5478d80d108ba3c5478d90470f4e21bc0798e1b08163c5c7e8818281eb063c6c280f501463c540db81071e36042475a8e1a820f03d40c78d8501e6041c084c1df03c24912083c0a31e2a063c6c28043036e000470d810101421eb4849889322a64b72080c0010a3a1a843fe89671e3103d603985c48147063c6c28073031a3b640bf8ea90b8a028c78b80f51e3612dc2d48f1d01ff395c7c3877d1fda154c0b690c681eb0004a0a8f1d1e3e16a4269803a814b063476c40a380e6017c8a840738b72028c78d80a501463c6c2cf8f1501a216340c78d850086411c3cf884700e6124c78b846f01df3f4478c40d189ae030e0c78d84814b167c2908f14814700042cf85b922a6505478b8f1d031e4b7401d85a9010b05fc754407fa062224a024c4770599011e07892cf0141010629187ad10c221ac4598ed5106e0b941748f011e423c2c12d8765065a0b8c78c869f29a500ae0c28ea8805314cc2988f21113a3c72005c5230d110006000807e8007384486a400180523c740018ed908ce3c6c3128531096203a404581230ac221a4433886d21161fd4005822b01420004023803d001a3c046c282bf1e1a0cdc052400b808239dc0018ed90016033c0db81bb005501062338f1b00523c740018ed90c4a14c425880e9008a06fc0958f1500824eac05040418016119c78d80d30a320122001c0291e3a034c06780d108da043470d8f0d000639dc02087db010a14f476381fd037a04640ce408580821eb406780d101a611b470d81071b0a002c2338f1b23662c0478a8049a6123c62020c0cf01a2034c2368e1b020e157c6c24003801600a478e82071d8e07f400180cf01a2034c2368e1b0116041c6c2803d021a3c342338f1b00523c7429884b104f60c4418683b71e25002e2e3800b00823b1c0248e1b037606f476c8e77020e0434042805d0589021600185c70016010476380491c3606f473b8125005218b40b340498052000c2e380410c5a3b1c00581b702023b640dc8e77024a0d94992404188ce3c6c0148f1d0a62000c1f88f1307ea080c78580411c3603fc08181011b0a3c3476c80f50c4a11443fa81488083000c1f88f1307ea3c2c0148f1d0406119c78d853101d2010478681091b0a01942af94c28083000c1fa8f0b011e0fc4789831700523c7410184671e3603a40208d85020e3b64312804908a208b2020c4671e3600a478e8531096200f482b400b801600a4051400b82263b6408380411c3600a478e81690186002c0428f1701de3c620b4c0e908ce3c6c25880291e3a14c40208e1b02263b640838d85021a3c340da812b1e2a000c30381691d520eac789831105a906d6288888c82d300a478e80d30b52475478b412b8a464eac761411380523c740fb84671e3618940748229009300a478e84671e3612c425f87f68083119c78d80291e3a14c400184b101d203fc08181011b0a3c3476c80650c4a01241d58f1308be1144188822b0fde05a402085bf139d01262338f1b00523c740808ed90c4a03fc0748ea90cb61fcc849850a8053000c25884671e3603a41768ed907de04ac78a80291b0a205c021879d0f3e1e8c3eb908b0fea012476381131d8635541148e1b0c46040c2d88f0d0b8e11440cf8f13023e0db2089c11300fd01260958f150962119c17680291b0a205c3ce88430092000c78d80cf025e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40048f1503263614823879d0f96424c07b8065000218cc78e8639052e0a6c763830b011a07e43dc407d801a39dc08b802a80cf0024033819301320342033c0091e2a003473b81851d52045c12f8f1d00ce53dc78b87f90c6616a43ea885722e2132c78f4067830a3aa412f8f1d0402003473b811700ce022c0048f15009a000478d80f1014214c478b85491fa2269c26384ed0616419403e40a1899214bc04dc6330b52004e3ea885722e100260068e770012386c0a48f1700263c6c02f80f1037e06f476c8ec70326361412a82fb0f3a0614754882304be3c72009c1490a8213bc092400980024aac4af8009014a028400984c709de3c6c04d81491e2e361407b8109116214bc78f805b000202b42a5854d1e3a4f6c79082730d222f9414c869f0d91029600092ab00b602b423d8e410a19028602d8001015a0fa4955401380b6000405692ab08f6128479f80131e361504321857280270004955805b015a11ec250858d001a39dc04d8d85007e06dc0a48f1705ca026426880f700f21e7c3e187fb02860454009827104de3c0204dc05b000202b4955841308f6026427884a10b76053a022c00d1cee082410782671db1002e00581931db2061c75481f31e36003473b8df91e3a05243128f190a320792005cf1b1e2a002c00ac4d51e3d002e78d8f151d861ea44218eb51b0a148c0068e77008a026c005858d01423c5c27680431fa200ec78c8193141631d456885f703c6017478e400b9d861eb43e280f1008a002c00a8142814314bc095405f80be3c6c078800d1cee01140528f1709da3f4478c85190a5a02843d487b3108621bc2b28153032637e476c86251e39054e31184ed1fa23c6478d8f151416171c0a98f1d0c4a059e0c98ed882a7459c2a7840f0c31029678d800d1cee011429780a51e2a04ae29184c9008d029678d852f001a39dc02280a51e3214642548046814b017c0c38ea903263b6427880551e3612a423d8f1b014a3c74250854b27c603742db861102e1017e78d800d1cee01146c2812b0a4a017a0a4c4e51fa104ae78d8d8509b63c7a092c03d0d463b62068c00d1cee3b1c0de8d8502323c5475a8f1b29ee4b74449879d0f3e1f5c845819d001a39dc0de800103fa07ec78e8f130a96169423b80d0823f3aa406181f3001a39dc0778f150a3a079431184f301d503be7548d691e2e21244ba40eb8002454ca0a89ee8187003473b929b0f9a422c28f885a807b3c5c2a08001018600f46c284f3109215cc78e80eb1c36014405783e91a8d00f60618f170a82003473b800100ea03cc083879d0f4621343fa803d036e06fc70d80ad0e0e218c6bb80230bba4b742868f1d10463aa4107925512ce0b74202939c807b000408f8f151e3e15d479086f308ae044c786896701de00f2091c6230c6a08a40fb8f1c823f1504000847b09de13142b98f1d0c460f0a083c00d150e39da061c21d001a39dc7638119037207c40618d85007e03cc08f87f30fe2424c3ec8079033e041c96e411f843a030c6c280f3001a39dc01f8ec703e206e42a080010452188c2b984c700f2424c08f40c39d8e1504006800109e615cc31f80c31c36014401380ac823f003473b87db211d044e19383331e1a03bc78941078b8e3eea077c0f9222903ae31180eb0c8a3b62075c08b0a7601ac0068e77000207dc07681bf20b608a418587f312ce1f3c1078ea90b5250d2061c00d1cee188c3228ed91b0e201a051cea9022e18ca043c5a908d1021652e86fe8087010c23c808500aa139c25040859e36010c23c84e51fa23c640428d8501ee003473b803f0c463f14875886a810b1464250805b1c35015e0068e77042e08341098ea91db23b1c0dc865a80873c543118f1b008618e478e853100ae01ce0c98d8480af135c82380f72321010e78a86231e363b640218d8500823c642df8fd0808713b47e884691e2a3c6c78c85150a5a03ec311800d1cee07cc0f28e1b1a8e06dc148865a8083411c8708828807b0844789400d808601cc00681071e290036006818f1b0a021470d803d01d6188c02b8f1b0c8a18fc31a8ed91e3a07dc0438f190a6e11bc28e80a31d8e03bc0a4804101862182020cf19008213f427f85c7096a084478984511e1a1bcc96d83ed231103be3f980c3a126461a051c1bb075d021e02180731fa1015e0398043031e361402b852d01dd0216000804108b9010e0c78d851e2e01cc0218f1b04aa14bc02b8f150b3e015c78a80f700820034311800123a6358c70d847b11263c643d385190529010e039800d0082010c78a859f08062422021c00d0c8a3b6431a8f1d031e36140798f17099a010c03c879d10460212039c5bf0019015e020800d0c46028c82390e111b9010600680411c36000402b83e9015d010600681b70c4601cc78a818f1b0a021c76c80c31e3601042638255020f11e42cf8d62808303ac44980410f463c743fa83c28187030c76381d11aae0032068cf0b09763c32061c0871db2063c6c280731e2a026c00685f10c46066c40381e90fe61d2c84987cf1126131c061800d0b3e18d46b18f1d02fe11e47548f17023e18ca061d2ed1bf20952043c18f036e00340e48ec7010e05f475440878c8a35f478d8d8501d61ea43ce927711263c642638fd104a9020e79083131e1901ce03980eb018501ce006817f1d52063c0db86231b0a) (ReplayFast.packedGroup 6 0x1e43ce884d22e213a478b402b8de63c82009c01308d100a60008311061a0c4c7898f0b1e42025c89b40138182000c78c80091e2a11bc0068e77009a002c0fb8091022e4a6c8ab80131b0a030c70d802900563c341868f0b058e0be40e987928057014415f8f0104a20172014c00d1cee045c0018f190a6e131c275809b1e2d004e7eb87a3020d00260178ea9001a39dc005802b25361f3c3f98013005202e432d86230012131c0018f190002030c70d941d0ae60d242a380828053002c0178ea90056003473b811700063c6429b81f7012241c46a080ed005100ae2d4802a805f00240c38d851e3e134c0154009802600bc7638095007a083c00480031e32002c29b81f7001a39dc0008065007e03cc03c879d0f462134421812d0fea0c2c11480e70a8e150c7908f1708ea23a46b285f70d86140a01ec00b001a39dc754803d1b0a00fc07980790f3a208c015403d89de03bc01d402f8016000c78c800d1cee04642e488bb112236143ed87cf030e3aa4319802b9ad23c5a014ce1b1e1a0d24a0e4013801a39dc0db81bf10c6386a005cf1d00163c5c009802909523c6a014c03d1e39004e78e8013000220e40068e771e3a01246c2803f01e601e43ce87d7212600ac0058f170086386c02d805f1d5207cc014802e80bf3c7401580431c36016c04980130076002c78b80031e3214d423a800d1cee01246c2803f01e601e43ce884d09661c9c849806b0122000410b802f03e20fbc0fa8ec71e2604a492a839707623c8486e8675007209343c4811b023a43d42bf402f8126000c78c853500d60244000889b061600bc0738f0d0aa63c841c4805da5263c2a024c02b000200f40218e1b0092015e0db91d2809300f40218e1b1e3603ec009802b093a015403a80031e32002c78b84750a6a01ac10e809100923b1c10980570aa63c8402e8f0d05723c7c6b2908301e9017618980fc80af024c07d807500063c6423a853500d6024400080e706161efc06488570fea12cc08982b901fa3c32024c093000201540cd91d3015e0bf47f389291e5d010e0068e77037e017a01ec001002620e2015c00100561514009803d0ae500ae0018f1900163c5c23a80131e2a00f401588691e3603ec1ed403d9e2a000c78c800b1e2e14d40068e770c4618d478d80fb0a2a01042b08d8510d221b484587f510b6386c6a381b7030e196c754402b801a39dc02680031e32000401594151e3500ae42385150929004e01585bf002500ae26380031e32002c78b84750a6a01ac0068e77000213bc2788f1b1b0a3c7c07d803f00f23a3c084879d0fb621342598273072e3c4c0fa94c31e1626b4014c21300cd004e0018f1900163c5c29a806b0122003473b80011e2a004c2a284f31b0a3c7c07991c3219a3a3c139879d08ae226c18580e70426085c7638ea90372031a009c00b1e2a000c78c8f1b0a2a03ec2638f171e3e13d40098ec704261a2c43588692106217c26f8a0b04e6171c13c40139d1e000c78c8f1b0a2a03ec0068e77009a11d429a806b0122000408c81b900be386c01486812196004c7868f211e020c9c1cb88f51e2621147538ef50f121a7c785824d05ee0b8a014c515009a11d411d886a8027000c78c8681057e3c32005c21d00063c640068e77000237e478a80131e36002c2768d850082411c311879d0fae210c02e80668017000400680131bf2153c25e8483001653f4021400b8a9e12f424191670006002c0148fed13f2185a005c54f097a120c0118001001a004c6fc85c500de3a947ed8619015a06641098e1b1b6e002a014c74902d9004e2a7863509d215ca001c00d1cee004c76c80031c3606fc014805e8013061c6c2400380263b640048f1500523c6c07d802b0a92152c78b8f1d007a13240fb8625045206dc6a380031b0900ae02480291e36004c76c800d1cee00ac02b8f170c763f4497e85c709da3b1c45d8d8480af012402b8d851a8e39e420980a10c6e18c43a740a180ae361473c82e51a8e06dc02880291e3614bc035804900263b6407d800d1cee0a5c76382d3011a04640f885ed0c32143c10c8f131dea3c2c35592931e423c3418f87ba80af00a478d80091e2a01240098ed9001a39dc823879d0fae015c311829700cf423c763405780523c6c0048f15208e1e8c3fa852f00d601240098ed901f602640068e770002015c073830b00ce3b1c2ee84c50c42143c01184890a4e47f40574067811a07c40dc83e08093004c76c80291e3603ec0048f151e3a07dc312803d045206dc6a38d8509ae39a201ec0091e2a1fcc84990471b0a00f481e8f16807b002478a87f32126411c6c290831e3a021c451402b80123c5426384c91fa23c5a014c0131db253dc01e4013801a39dc0048f15009a00040338e1b0052150440c86a31e2e131c2798f1f002603840248f21005615d2024c54101321bbc187898b115a1432015d04d1b09004e01485410d46131c40c8f1700123c5404c800d1cee000414d88ff22463c743fc8ec71d5216a408c80130c6500a60048f150132000478d81931b0a019407b90470f3a1f5c03e802b1e2e1524240802901ce0a6c4d381ef04163c747638f130a622e9c18f83171ae63c82014c0991e36064c0158f170a92061475480091e2a3614823909301c23c6c6c280f700ca00040248f1303fe0b34014859129863c2a015c02b0a5e)) (q (ReplayFast.packedGroup 6 0x1e403a81a119fa3a0a03ccee11c4e06fc73d4075862a094c03a8e2f1c1a38e471a8df701f207dc29b8d010b52425c3358a3880eb183403a809d05d22ee409e8e7c80eb2d245ac8b1d09223c22035c06703422c2457d8ae7154e13e471a8f3305d23d0a033cf391e8e38ec9699285062a0ef2015c783057e355c37f401d8b7e019c3c186350dee154c37f805f0b6a03fc01582bd218e51d4309801c80cf1e0c31a86ff06aa1bdc02f80670c2601ac14087830dfe1bdc2a98613130a0d24820805f24e648d488b800700e5019e49c86ff0692013437b85530cfe431c109821926fe4b9c1588df91b1a0ffa02bc7830c8a1bfc033805f035201d408690c500f201f44d3805680fb019c02f87830c8a1bfc0d48a5b057a0afc37b8551027216fc53640798f06191437f806700be06a452d83530b820f4a03ac7830c8a1bfc320863900ce0a8415e8e8f0132024c04a8f6f1eda3dac76783230b922822039ce8f12a2249c5468a170b462992033c5c1047a1e0c4b7805f00cd01ae02f88ed009646c2033c04b1635018e4d383fe80bf0e7402f87830dfe18fc02f87830df23d3c37f86511d6e4b2c3a780630d6a09a41f383eb07da019c38a806b0b8215c4187864d0e721914a13406b8f06017c880406786d211f2031c05f0f061be47a786ff0ae20c3c328920b0cc63adc195924125ea0e541088d4480bf19447a7805f00c629e4331856d01ba1b5c21384770bd23a441aa839680c7017c32885b72481017e7a792250dae261474e92250ca247ec35a82f5057e0a0415886f302ba0bfc2df86d70ca2198c8a581390daa17048fd86510cc6018409382691e9e017ca3b839f0b2e167c48885ff07da04cc0bc868c80bf19443318f4f121208dc542823924aa36dc20e405d84e6289202bc38f2709014612d804c809f088c59a404d845e0b8a024c40106b901168c6815e808719440b782770516427428480388083088c97b8743082a260c468403f95ea12ac56c402f8e1e19842d0402b8e5e4b9c9bf874728c20a4a00ac4e505250036017802b07ca00345b080150e8d00be3be802b99e200ac605800d16c205745de803f102a09b4087802f19e200fc0ae8bbd0056302c40a826d14a6001a01fc00d16c200f613f8658805f00345b0827f005633c40068b61021e0d1c003402ba79633c40068b610cce1cf467984150fda1afc52040298bda062a00ac7091e5d003635e8caa80170dfc19882448007097433240018012131c0158d850002000c78c84e909ca3c6c78a80f70a2a11bc9ae400980163c6c000800910323b62005c0031e32002c78a846f0056361407b84d70a2a4d72005c00108f212f49d2940100123b6403e81850002153c78e8d691e3614ac3358ea9001600ac6c280f71e42000c78c80911e164b6c18c9301111e1b32005c0010a9e3c7475482010056361407b8f2100ca000c78c809100161e7484987d723023c4c1f98ed31d8d002e0158d8501ee00349328e768003002476c818500563aa478b80031e32003473b8d85007e0004005802f11d1002e6c280291e2d00066c2800b1d523c5c2d48f1d0052003473b803f00063c6478b853500023c6c07b92708003002476c8639041a3c5c0018f1900023f24a2185c71e3e2294747886111da420c1398d648017003473b8ea9022e000c78c8f170a6a002476c800b1e36005478a851d1c36024c01592dd01363c7410685450c7a0eb47e39443069e4e82017c85310ae3f5c3d38063286900ae0048166802b3aa40058f1b1e2e002476c80151c3601cc0018f1900123b64277864501d601fc014c4d31e3d0056754800b1e36002476c886303ba076c0c988f88017000c78c80091db2146428a8e1b1e2a016c406879b036e3b1c00580f700e5002e2ab800d1cee002476c81931b0a095401f8d9500f100260068e770002002c0fb80091e36010c07d86251c36005478a91d3036e08a43f987cf00523c5c01580a2805300240218e1b002a3c54000805b015e00a403d94008057002478b802b030e0952015c0031e3211d4849908300123c6c07d800d1cee013c01794231b09005600480431c36002c78d862500063c6429b81f70a2a01046c2801501f6158443687f5045206dc6a340298016002478d862500063c640158f1700523c5402084ed1b0900ae263802b00523c52015c0031e3211d400580091e36189407d85370a2a01042b08d8510d600bc841804e8053131c00480431c36002c78d862501f607dc00084f102121fcc02b82288027355c3a7877d0b8900260148013001a39dc0048f15009a000c78c800b0a6e07dc0488d8501e6433a014c00900063c640148e1b030e047a014cf311cf1004e0148d85002613cc000802f1e2e456c18585430062039c01e8ec704223c4c188831f00563c3201ec0291b0a002c00984f3030e3aa405c80031e32003473b81b90b9222443eb87ef024603aa017c087001500a605c800d1cee002478a804d00063c640058537005e131c03c879d09d200a478b402f80123c54080800900ea0c2c0068f1500160874000803d1e2e150c8ad803101ce00bc0cc403d801a39dc02680b900f21e740018f190a6e128c014d1c310463aa40148f0d0de609cc78f402f80063c641078a290089004e05c80091e2a004c6c2802f020200ea017c00d1cee002478a804d00063c640058537098e) (q (ReplayFast.packedGroup 6 0x21d443f85c30b7616b44f8800d09563fa43c783d680ff023404580b9021a1e040ae811d00fe170c2dd8a4313e200347fb8919141a481c80493e0823b05743c0811d12f63fdc08f892b121e170c48b80c71215047e2f685eb1225047620087812922047408f8a010d7a1ae44a180571461047e046808b027a481c3f288750b2a40b42e180098012281208ec98d12d2258c2e1896d018e257201fc3d7011a022c047803f023a37f470c8e1d293219bc712403f87ae046c046808b011e382c7169499007d047604586710ce639343558a46823702440458e451c3d0466045808f1c4d04360868117929e044e35e8a14821b285435c8057151502e66d8877b02ba1004219840d14a2043449281ab28121da491081a507f61dbc4d680b90d560d2a086c987011a022ca48891d1469042671e81270ced041e50d8f9b033613dc41641018bfe0ff207fd1ed120103f65738c450446333207dc6b112fa1ad207bcaf10bfa03da034c0691ad503e623b899281ef17dc57e404f801a013c54e40f5a45a001a079c7d1027617b493940f18f0a017c71e40efa47e163a076c70301d7054439f40d182a21d0a066c71f1ff6232c7c982eb0e7d007639787450f2204e200ac77d25ce05b400a801c819321e443987eb112a071a03ac6d300e9015e7a78056818f124433c40c38cbe09aa060c36f1e7502e6121823e815b0a8409b40a78826029a033c3e300cd02961b580430985028e90e89e281430274050921d13c6112453640a1800a08d490e803b01420544025827f04da1c7439f88c910420ddc1af870513c6107454789550e3a1cfc4688899247217f469f91db03ea088c1108ff10bea14cc18f89bd20d9028663c86511e5e093a04ec09d014247ec13f8b210d7a2fb2050c44915e5014e13f8052813b278c5558939073a47ec9238f87231a074c2f78766813704d4365409782a242b2049c77d248e25bc13f8f3f00a5021e60f8d2b08363182041c2f50df21bd437f407d8ca205bc84e8952805b01eca4388f7069a1e1495a807d1f4214a4016807b00fa0d343c28fa1256a23dca438547087a0e12016c547005901f6a4388f70a8e4ad43d58231147901e603f8078807b00f45e9807b00d500f603e806b007a020c5eb91ff0341020e997803d80fa00f45eb866b00d609fc92383490c061df41c98694807b00f4035407d8cd62e6c03e8bd900fe2f5c5ef88c71f52020c5c591950d7e01ac520800681074f14335807f00fa2f5c5ef88d31082231c7d48bd90e422e6c03582e512e625dc04187ed2076090422986c50d8e0d12041c28f00d501fe03e806b0efa180c1a486ff0a8e0e1203ed32f00f301ac1538bd680eb1cbc3be8d2d259901c691689e280d72c5c35e8bb280cf1e04957405f8ca20c0c7fb825680af010c08740558dd60032029c77d08920d241c98864807f16ac72e40318ef64ce2015c28708910076327872f0cca4b9c3be856f056605b2002c00500ae007475b856d185200ac9bf864f25ce1394018870b05621a4a018c057000a17a400e856d1d6e1e0c323860b055651f44c2401d800a17a4010801d0bbe182c307947d0f062614880401da2ba0072015c0050bd2015c02f87830c8e182c86340218b0211f200ec0050bd2015c02f93e325463a42009c795071e001a005d1590015003e22388ec8013124401d4005800a1c2400483df0055002600287090cc616dc2df8027094211e40188fe700424904332870d08fa1704007801d00ae017c009925b0e6a278c0ae827f06ce3eb412c87af195232540cc842d227a45ac1d980e71b6e1564004852b0ad60c6c17380710272055413d401380be16dc2df847d000a1c2433286631fce004c00385c104fe2c6a009c00f00ae0a8c9fe8ca9007d00162df85b708fa003c02b80050cca198c7f38013054648d465483df007f06641a980cd0492537a009c013000a00ae33285c100be00fa009c5bf0b6e11f4002800f00ae198c7f3815d0cca170491a8ca9033244f413f87af0e2a0dac02b805f000e36dc5014005a46a16dc2df802b28ea1704007805700be004c002913d03320f7c01fc27f079a0f4a009c19102fe1c442db85bf00564694327836100be0e94007801d002606846d68f6b1ede3d9c7af8eaf0a6e16a45394013832204d42db85bf28ea09b42e0805f2706004c8648ceb19f232c424784f91ec1004e2db85c1024216fca3a806b0b6e170400785bf00be04fc31f8013070208945e78bb917822f2427c849109563de2002c5b70b7e00aca3a8711234a193c1b0805f074a1954329864908fa1704007805700a6015401c89ab000e048428b806700d6157400287df16122bec573803f09f212447bc406b82ba2ea2033c0671906324c56c81ad17ed019e2ae80050fbe2b9c5618af509220d6c37440558e22025c7ee839a80a71c4432786550ca611f40298039256a0e6a029c133135606242d9402ba78e48d400f86550e22007402b805f0f0600ac323874d08921082015c5c100c2017c3c1863f0096485c58d4027a7fe1992007c5bf001e199433487110e1201542db91a4801f09b415f82b500a60b0413f85c11cf200ac3a694650b6e061c3c1801d00ae24e402f804d02ba1bfc2b8856b285a16fc311800900d606dc4f1802700ce121419c80950342048470780e70ce6003c7758f410d0e3d42035cc9500d6) (ReplayFast.packedGroup 6 0x208400c80090112012c13686bd128605744b48f93014a267200cc0090022113c0038023011a0064548809711920dac44287e303420224048804b000a29c491391ed14be24840d5806d08fe38f476783a30781008e00481a1004622a446587428047006401183d70012004422780070e6e0684048808b011e193c9bf82ad06d601043ab8f3d1ca60be48fa40418c9e009c973937f0012004422780070e6e06840448091011e0dac92d90dd133e10ac53e825b1e79008e048808f1f1e1ae450e4019801200442278007088602e41eb80231192229c0048011089e001c39a81a1000a1ddc00c948b077e1afc0f3805b12420104538405b8122023c02d40b98012004422793f9000d02ce025800880ff0244045808f1ca62f1c7164011802205740048235054e01fc32880f10f0a4bcc046808b011e02cc05c915d017a03ec2eb8dfe817b02e4355923a8173002407880b30096194474e86af07ae2d6c8c6811b2082138c8a0407f80121e14033807f00a2012a054c08d01162414903899c80ff00240d08091011e3cf2033d15d14f9016e32586a4805b00140164059811a02444b491df12e1008e00481a10e850046004804b04da008c464815d12ae002492180108047270c41086b913b2008c35e893280470024025826d011205744ab8f93014a2642008c74302a22642004c0090022016405e401180b20044011815d1259008e03f80590022019c4a391ed0fca3fec01180a9125e503c2dd89428023019c0ae80230022016c03c80ff0efa4cbc3f1898d221e25b202dc02307ca019c03f805b017216ec812835b001a1c248a489e680b7008c90e805b00fe47b43f4883f0fca3fec111828d1f2502e690e89a881534874011407f8022016447e86bd121d019e2e0802280b3024c011c00913ba0044492800514ea47b43f09001021a016453140118022019c54580231c82253a033c01100cd016604690b714a1008e089801180121dfc1f285bb00b21adc05f84070022008c386872d0e5e3f3c03f80a9017202d203fc5c300fd02e620a841b07ee0fe453d8a551f3a49542fb81c0816b24bc02dc6bd132d008e008815f00b6105432880228153269420d8a6880b701640ae86b7017e00442e1807f0eea02a402d808d0122047408f888711163fec42080b50d7a250c9e78936816b24f49748996815302340488a59001a27c49e78a0c80ff023403f8a7b14b247a4521407f811a01fc5138a3b23d2288a03fc08d012201fc8ef9045110e21fc05489b914aa27f42fb872b212a132472c40a9811a47a485589a080ff26945348a3f25de27b202dc9450d7a281a011c0590022023404880231d9a02440459255016a38d2011c0590d6e0044203807f0152008c02d925507ea046405ac1cf03961a5a02dc01102be101c046808b00b60fea054c4070d6e01fc008815f01520fec355853f1cad02a61fa80fa80ff1c541fc8e5b0262162a02cc07f06d61cc402c8091011602d405c8407015102e60468091017201fc1b5873100b3396c93186b70022057c02c86ad0b164e3203fc0590022057c04680910116007c0d383d11d9a016e70086ab21ce395a02cc0110d6e0f3c1b5840707fa069c119815f0122022c0478f331c4e21440e58f3700b201fc02d82d680ff023c1b5873101223ccc72d8089018600e202cc08f0116389c02c90e700fe29ec52c8605148502fe00880bd92661af44e140b9879e3b32054c1d7248901fe8398f3480231dcc008932f236900463e880a90122022c0088e51011e38ac16e83d907e6473471f81cd00fe02e405e8e12815340543b980a905ba03ca054d0150ee6004443e81a3018e02fc05480f3a4e604ea05fc3f1017e4f2416d40c78116023c1e88e26817f143c4008bcd0e621cb49fd40a981122f3416e87ff10fa153405440bd8122022c3a98e550a8e393c3128a0d0d7229c205cc011011602441ec808f1c560fcc71f81a30ee6104c044861d1ca249141a0807f039a38c47098451139617e44e740b5879e38d2054c1a306810046008877d1e7e02a40468091011e39041c580f31d920be417b839328e901fe50e86b91c822a42008c77d03ae3eda004c005011a0244045807f0172002453180c7146a477c44587eb002205742198987240e0994492401180fe02e40048a9514a202e403f8009022e02440468a63018e28d48ef8885112a222c3f5888710fe21d42bc844f016a004405f80bd011649f439190031fd2173c7ac850515d604d4264859d130e481c11387f321061f3c25988bf0cea22ba08bc07f0172002453185f714a1031e03f80b90012298c04680910116031c54a85cb124a045c0e1857b14a1045e10e807f01720024063945f1529031e03f80b90012298c0468091244e17e444488e500ce2a2c11a89b30e4a405c3aa84150d7e1ffc08b40678d722852004c15d01120f8c00484630b76289c2e189ed147e29a40638a06801316ec2e183e30f020234048811f00ce288c004904480cf02241f187810b7604742318401110a2254046806714760cbc8f440678bee15ec04483e30b8616ec08e888b08c610043f5888710fe0234045920712f20f5c815890b13fa48cc033411f823a221c43f896d12ba25a42fb935b02da0f5a08ec08d0122477c7cd8a22817301fc53a8a590112166453d93551352290c392808d012215ec30285d3110e)))) (q (q (ReplayFast.packedGroup 6 0x22c58382a702b602141dd8b07032e09fc65c408b8e1e00b416d80d30a5209fc3348301053e0fcc06091d2803304ec00980190a86484a00cc7490efa15542b48405160e1122009c4050e22512c32787090e1e04ec015895f005a00142608d4d011e1d243be85df00260d0437d8019087e0e3c4fd810506120c1433083f301150066003801880271304a2580cf0882004c00cc7010031023e327802b080a1c4426091b8805710143bb802b1e5e1c44384944b0152023c3b88447088a0d0429c81051e55023e20280051dbe1862020c04104260de2046c7770df21dbc0b2876c80571ddc015408b86d609dc2e28307012205340454085986a326456c8ca5067a00ea029c05300ea4cbc6274075854e00a400d800680a7283c002800d18a2014c2fe8c4880a7014c627807518a2236c25284150d7e1ffc47d405380a6491c5074053989a014c978407582ba2e540428c4d00ea313c9bf826d0112490c5f3408580f64bc2039c02900360f4a034c0a90eee039c47686f9064a1dba023cbf315aa2e9463f8c97200e30c200dc77722b210d400280030eee171440e83cd20320e6c304844a80070e6c02380030eee1be491586a91f4248aca3980968007011c04780290eee0014a3b9419019601a42c0801b00de127c06d8929000600e2034c0470eee1bfc002941902161be4371808f10061dc403486650caa0e848cd4069800a011c3bb86ff2832042c065808f01521eaca3b85bb005202340c0801b07a60f344024047811e1ddc00294770152011c9cb849b08ca1bb46dc87770de604443b7876d04320c941ca92bb0c31011e0478085008e01a495d801a80d302140238005011e02a427d9477097a027c014850d0b7629b400d807300d2012a00dd47702961954331801b0cc902160ab8084813f0a0408192ab0cd102163bb80bb008f001404780a909f616ec01494770a1a12f4052809f0162011c1cd8ca128ee023c054800509f61ddc37b90c502720afc04294c70cd2195435483510871011e02581a1057e04e47b38f6d1d0638ec9428f6b0a5e33f428c8046814b1ddc04780a9073603e204fc2c3013e0af415b946a813f51dc3bb80291d42086c002808f015213ec04f813f14d9027e01485bb011e02a43bb849f057a19940258655009a0d549559361014a4aec04f40a98eee1b84519919e814b0d543bb800509f6025c37b409f812a078c039409792520d44476408f8e5a00a4046873507a502363bb808d0936023c38480970137199400282bf0592021204bc08f0e6a1ccc04b408fa65610cc047409787be16ca047c777011a126c002877110064102046d32b005200140468f8524761b8404740918b06122a047cb8d0e1a0752014c08f2912457435981470bd600a2047cf4f0daa246c32880050b8a198c2778610811b0384072843b0dc6058a044c0890551022e4d58270811301ec2129397011203444648821009609b41bb870510e64b9c246867c8113193c044922b055102260ae93f90096193c39b802701123a746ea833b14c2442c06e825b0752267a044c0d1000a01e4464887301124b9c3278027044a022c4eb86bf1aa613948a8408b8d722eba044cbcb0f2e2f0a034c539057e0af409c4009801201a203fc009113500c67428030808b3cc4022405980b2349c68183e502ba2f442dd921d204a33b460e87090aee198c332848d04da03ba02cc059054e2dd202cc6bd198d015e04f8a8680873dbc3398f648083151434d403fa5ce3eec7104029a6da1acca4483e702b1008e00284070356057c1e28651004e0c0c080401982b63cb400b401193c62ac2004c009002223240688019002223240048fa71341006600888c91f460022008c15d007e2084014802300820064008865100ae51dc217404192d23e4c4ce40238022008c41080190012199c04b80eb1f3e2632014c04100520244046888523be16340088821003201643338f931349010605980110032022402140298166004400c808900860244046888523be16340118821001201645348f93012e2692008c01102ba00fc01486bd008100fe13680b28053008c4108009125a3e4c1bb80ed125d00463f1802302ba0014004804b04da2084008802907ae1c6c7c980eb016900a63f1815d000a00449bf803f25cd008e0ae802900fe008c3f1800500230044004873b011201ac04d80fe805301fc01188850fc60064008844f00120574525803d01fe00a44b6810712e101fe011888510420234048808f00fe02cc136837d06ee04d4382806f01161af42e88a068137101c0a7408b811a024404d407f811e0024011804b007f208400c808904da1984030837d06ee3e4c09a8359093202d401f8d990be6101c36593ef05c20fcc07d403f8012054424d849900320244045807f1ca638ec7e88d53007e0e9c3d0409b8ba22512047c01900db208402dc10f04da0ddc1ac80570985008e0118a0100460104048808d110a477c3f180190022113c0458a0702ba258c9038029121d01060598a010122023444291df011609b40ae88210fc60a144b18a07240e0df404d890e8047234c4208009004601040258091011a22148ef88210fc60044045826d0d7a25140ae892d1f26481c1be892f13c223f2020c0b304da20843f180190082057402d8f931c8202a202dc8850032022402180588083006404480a48047) (ReplayFast.packedGroup 6 0x5743a088c9118e21cc7d48763001a3ae401a8bc28023007439d804b04da057401a8010804f0a9c01980070e763d3c8fd918d004e1944a3b947312720dd400185ff11c100d69218a9e8067001491d90410a8e1eac20092b0804f09d41428e9d0da645743e39441048a3f4401a803e8043311c35e8b3c8033006401085070dce4892010c0211e9e0ca4000918d0042006400e801700861d2432880271e9e00cc2c4899f0c1204bc47585e122961d7c02e4019a31a008424b91fb0ca200dc358825b0d5e141c7a78651004e1d2c3a4918d000a00642ff83b4806f1d243288027231a00dc49c80050dae05c400c4037a31a008424b874b0ca2009c8fd80dd22ca096c15d40219272008401b874b0e921944013918d1e9e1f1c0a080df22ca1794109830f07e605bc1fa875b275100de3288749006e46340138033003100de3bb918d1fce008402c800502e2037401b40598a0e1a9a01bc7491e9e194491285e5025e06bc187875b13fd00d63a587491e9e17fc96b81b3006e3bb41da8edf0cf6263a014c001006a00a471e8029002a00d6153803480771e1402f403582ba10a4014802d9c82004a00ac651002900a60028001005a00d462c8c5f007600b40ae8b99159a247c0298029245a0164025800b04da408492188c9118e2fa4410887b06ee314c04491270e0a40ac62d403b805a317435c8c3c806b00d401d8d190d72330201dc0351a360a743a0815d006a01e4464882100b609845b74035807600d457d822302ba2f3c03184551076208402d842880c700a4016841518361cf4214403b806a0574691801326ad00d6031802900b200ec01a922d0016408446488d11042226402d806d0446230c91c8cb480db2b7c35e8aa0806b018c0148651007600b4025826d00da2b7c35e9243154200d455d406d923e01ec5af406382ba004c9d6403b82ba00ec009806280770574556822300762e2401491bb00b100ee0ae81510512016449f84150e7a00ea031d365044900b611a8063000200b4214406380c6012c136802d24862c9a031c15d005a00ee58a86bd176100d6202873d05ba10bc220843f006a45f2005c0010076002c536403b82ba004c005c15d00160e3401d8029014205da01dc063001605440ae8029000a278c01d8b0d00f22eac554802d1722088c147893e807700a44f1800500c6002c0368b4516962a6411a8b31095a00ea036c00b00c6034403688c8801701f40ae8029013a002c1e48063144200b49218b90801701f40ae8029013a018c4f180050106033441e807b0015020e0318079175646f4554407d8ca21994136806302ba00a404e924302ed018e031807b92be0574009810f00fa4632031c2831691013648f822300a5011e1b88d38803b007403a404380861cd400e8029000d010e39687091e5e00a458d401d854e0bc200ac30304ad002e5908a9916964e645a24001a65e00043be8005001643bc21b944306f1002e2e180e3002a00040f58f870efa00142b984fb287100062e1877d0016007415e87470e12198c000912d0e1a0a14997921d06860d541a98939012600643a6859b084649040d88431061d0076005801d12720d0c90e8015055e0f94165401d8efa0afc1618d5880031df400593eb0e12199415f815d265e002c1a9921d000202141a183990efa16ec1f293eb03321c24021866280031df4005815d003a16ec1f293eb0e12199433182bf008e1df49f587090016199415f80270e1a0074997921d002a1024000835501261cec002817f24aa0134a4680ab1c0a020c1dd8f8b1b8e1a74724404da43a49543be800b27d61c24331870d1272024c03d804d07fd0076031877d001624e41a1921d002a0abca3582bd0e8e1c24331807b057e4cbc2048001000a3d9400e816080f71bcc4bf406380160d4c1aa89390686487400a82af28d60af4049800500c638f45274063812624e43be804d0e8e1c3403140019272002c1a1921d002a0abc000946b0b86002c1a9921d0efa000415e8fed010a1d1c1aa800500f627441e58efc810b082c9fd407b8016024c3be82bd0e8e1c243318fed057e000449c8343243a0054157835506a6001403d8e57084e022c125818504160074102809c80f70014379810914dd00062dd800b06a6487400085c3265e0d0c1cc815d0efa0f949f587090cca198c15f80478332010e33280932482022c484400187ca002c1aa877d0e8e1c240138093015e00140ae893906a6487425186630cca0afc2dd80850b861f1c8e68343002a0abc19a808b1212066492a817b13a21a8403d804702c2010c000407b89461edc1dd82a500f5022e002812722ca057a042c5c30efa1d1c3848fe70cc5002e3be80050dfe002c27982c88017487449c877d0df2002c75183e50599002e3be902707ca1df4166800b059d020e07b807b95e2116c57b401f82ba004e00f8005080a00ac00990ef1dbe01ec7988a5b069209fc16c8309010a197404140858a8a029c4314083880a1a0a00fc7111e5d004e0098f2e80334b5c056401388921c4400984052896194c4af827d1025004e2028711289600ac016801305b6021400c801f0a52028a00cc02b0026006404280bb0c9e038c07284050e22512c49481a707fa020ca3a89fb252902164b78019805600b40098415080a1c44a25870f027600143a4877d0bbe006437885470aa2)) (q (ReplayFast.packedGroup 6 0x5c44b887f001500ae0018005005e014c027804d0e4629ac3ae889700b221fc154800b002d00a60018036804f005401e804b007e01143de8026802b003c2dc80328017002c9274011807200c4014400f82ba01ec002802b0d7a0114001803d0092004400a804b00da007487b902d0bfa009c0648235001d00ae00a815d002201ec002805700b600ac003823500a643dc02c402980aa4f8c014402b80b604f4026402580ea011200ac02d0006009400a401f8132015200ac0151c790036006801e804b2284012401f8006007c01580990196035406b80d9004a00ec9fe8922805748d400f8003005a057c01a802b008600ec02a855315fd00d620389b707fa0fec388905e8057007c016815f0056101c02387e70a26204c2ff803907fa00d421b82ee805700ac02080548077003400f805c806f00ec35e803c8027491c009402f80d600bc2fb803680bf1b5c0219224801712ac00540298bc200a202ec5e3005101562f280288087141c01440418a1200a2018c1b3005100ae2c38028803f17b4014401b8bd600a200cc00100e1004603d80190d7a0152003c055009e013402880070021003e0258223007d000e00f804300561ddc00787110dfe29743bb8005005618440af80a90dfe00c4001850101f1000e3bb802b0dfe0d5419a80311d42006c007871300ee0dcc002861102be010416580030332085402e8068800705740018ca8808300ac3bb86ff001e1c4417f40318eee00ac37f84110c2210cc41893a306ae435c020400f8056184449c8321171a104400d800502be1ddc37f833506aa0174007806f00820ffa007c7770eda003c3b8402b8056007e002821f003d00ae015805f006201ca02fc02b0de60354021808c80570ce4030802b00bd018632694890222259a02fc00100110176002815d0002000c033806100ba019402f900700c501ce000807280ef098c05b40758ab6002a037c447008601a2016c38b0059001e00380fc80db001c18e4017800e005a035c0071a11019e003898880cb001c4da4063800e249a030c00714ed017e0038a3680bb001c4ef405b800e32c202cc007180d015e0038b5880ab001c5dc4053800e32f2028c0071889013e0038ccc809b001c573404b800e2a9a024c00716cd01160038b7a807f001c59d403d800e2e1201dc00719b500de0038d14805f001c6984027800e2cb200ec00716d900660038b1c80132c6c003c04b004e09b41538019000e002403a80d11192208401d801d0cc646340378711005e00a43a68459006e0ddc9b8870528ad0076153839b000e126c004826d01a22324410803d06ee05441e68089280200741538d991c7600ec942835f06fa002ca3b838d04ea51cc00c858d06ea06040ba89ab1d5e00fc7778a4f14de27044d38081027100fe0df8dc3117d00f6003803b003a0a9c6cc800901a2234444c9477003201d40a8838d0b1a057401e80371e9e060408a803f079a05d49428e3b1d5e051419f87c10c561f2c45f9238807f05441e68e828077002406888c91042001ca3b827504da04d41be80371e9e052a01bc2a70df9002600c800701ea002201ad3db0051009e2db800680431604014401d803a006439d807513c500762dc80068033001c11a8026800f01ec003400d835600a2003c007071a113413692430069001e0038151006e001c25c848d001a2094413887711a617ea006c0070cb209b425c848d003a054401a815d00320ddc3828386800f00d400380d111922084439800d009609b4010800701a2232441080350076012c1368005001a0f341be813d02be3d7c0ae80671ed6146c1e38a9a8077012c1368007001a03444648873104200d48c68021891a3622006c01d001a2da435e8cb2801b4f44002800d01a2234444c8021046a014c01d86bd009e48e45ae403b95b629ac6534007800e00de59286bd17f5001e01b801d007e2cbc35d8c2b0076001a01fc005006a11341368037215a2324410887306ee1c142c7848d008900de01a891f152e1af455a403580f6057437e8035231a123452b8a2d0c5500d600e815d006a08947fa801f006b0074328815d1786198c246866d179500861538020804f16e400440078042001a011c62d005100867a7801580460052008c2f30772436a004c01d0012001c529801d00120574009826d002200d4567401180220024003878502ba004c0288711238a2dcc168804880230014013801d001600240d08743119e2164003815d0e76004c4f186650cc64104136848d0aae031427080110aae06843a188d1113218bc24683d503421d0c4648873000e23cc2ca805707be38ea00cc7030e321c7c1bb8b8e80231d0c464882100d63e4c02a8abc80131944013804b231a01848a89241244a3a7401b801907be19440258027231a01840ae873b003a490474e92250d7e2d6c13f9151006e00648b082ff13c6366436b8909091a3d3c00486ff229e1d240ca838317d500260058005004e00740f6873b0e82234444c88cf10b2278c0ae804b1b32155c2b980e9002200245178699161e021c317804d04462e72004c4a509c21374032815500ee1e7441782030a7601fc004841880230074002804b04da0574010803500224e3c03c40198db219440058019013604e43798810806f012c13f8027003a0014014804b231a19449208e9d03da489435f848d04da) (q (ReplayFast.packedGroup 2 0x1aba003c00b0022000c012805680070024005800d002a1af40038135001e006ca288021002e000c02f91fb030200c40b9861f00450046007801b0042005c915922d08ca1954329939500210036005800c802f025400f400b801e000c0048019245a0014017802900561af400e804b004e011439182a914d6) (ReplayFast.packedGroup 1 0x20574009815d002a000c028801500061af401f4003800a00a400380090006194400e804507ba129c35f841501ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35416 : (runProg 6 (evenMask 217) (s35416,get4 s35416 0) p35416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h114 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R Z4515 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5457 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2411,(R Z6922 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3722,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z904 84),Z4702,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),Z5668,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z7130 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),Z5041,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1895,(R Z5794 u107 107),Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4299,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1331,Z5308,Z1331,Z1331⟩,⟨(R u121 Z2115 121),Z6790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),Z7809,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R Z4554 u107 107),Z773,Z773⟩,⟨Z1571,Z5490,Z1571,Z1571⟩,⟨(R Z2453 u107 107),Z6966,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨(R u84 Z945 84),Z4929,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1760 u102 102),Z5703,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u54 Z2722 54),Z7193,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z402 1),Z4107,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),Z5210,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1936 54),Z5831,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3029 57),(R Z7596 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4335 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1372,(R Z5352 u102 102),Z1372,Z1372⟩,⟨(R Z2187 u122 122),(R Z6839 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z799,(R Z4594 u107 107),Z799,Z799⟩,⟨(R u93 Z1591 93),(R Z5603 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2493 108),Z7004,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 Z312 7),Z3840,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1010 84),Z4962,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1815 u107 107),(R Z5725 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2836,Z7299,Z2836,Z2836⟩⟩,⟨⟨(R Z461 u12 12),Z4214,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 Z1212 120),Z5248,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2007 71),Z6716,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7690 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4426 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z5380,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6861 u116 116),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1654,Z5633,Z1654,Z1654⟩,⟨(R u114 Z2596 114),Z7040,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1067 93),(R Z5005 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1844 u44 44),(R Z5757 u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2859 120),(R Z7424 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z484,(R Z4270 u102 102),Z484,Z484⟩,⟨(R u57 Z1250 57),Z5270,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2052,(R Z6754 u28 28),Z2052,Z2052⟩,⟨Z3246,(R Z7748 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z696,Z4466,Z696,Z696⟩,⟨(R u84 Z1438 84),Z5413,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2344 u125 125),Z6889,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4524 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),(R Z5463 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2427,Z6927,Z2427,Z2427⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u114 Z908 114),Z4714,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1704 65),(R Z5675 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7150 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),Z5052,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1914,(R Z5800 u107 107),Z1914,Z1914⟩,⟨(R u121 Z2955 121),(R Z7559 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4308,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1339 u122 122),Z5319,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2128 121),Z6810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7825 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z780 u12 12),Z4562,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1578,Z5504,Z1578,Z1578⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6975,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3805,Z290,Z290⟩,⟨(R u84 Z952 84),Z4940,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,(R Z5709 u102 102),Z1770,Z1770⟩,⟨Z2758,(R Z7217 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1946 u46 46),Z5845,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3033 57),Z7615,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,Z4343,Z632,Z632⟩,⟨Z1378,Z5361,Z1378,Z1378⟩,⟨Z2207,(R Z6843 u28 28),Z2207,Z2207⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z803 76),(R Z4606 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1597,(R Z5608 u107 107),Z1597,Z1597⟩,⟨Z2507,Z7019,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4980 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R Z5733 u102 102),Z1819,Z1819⟩,⟨(R Z2846 u56 56),Z7337,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u76 Z469 76),Z4235,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5256,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2016 71),Z6732,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z7698,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z679,(R Z4434 u107 107),Z679,Z679⟩,⟨(R u76 Z1426 76),(R Z5388 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,(R Z6867 u116 116),Z2310,Z2310⟩,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4647,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1658,Z5646,Z1658,Z1658⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7061,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z3899,Z334,Z334⟩,⟨Z1079,(R Z5011 u102 102),Z1079,Z1079⟩,⟨(R u108 Z1849 108),Z5764,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2866,(R Z7445 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z509,Z4275,Z509,Z509⟩,⟨(R u121 Z1271 121),Z5276,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2062 120),Z6761,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3256,(R Z7753 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z702,(R Z4480 u107 107),Z702,Z702⟩,⟨(R u93 Z1476 93),Z5435,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2377 126),Z6893,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4540 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),(R Z5477 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2435,Z6939,Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z928,Z4719,Z928,Z928⟩,⟨Z1723,Z5680,Z1723,Z1723⟩,⟨(R Z2662 u116 116),(R Z7165 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1922 u102 102),(R Z5812 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7586 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4319,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6816 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R Z7846 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z787,Z4575,Z787,Z787⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2481 108),Z6986,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R Z297 u102 102),Z3821,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z997 84),Z4951,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,(R Z5715 u102 102),Z1787,Z1787⟩,⟨(R (R Z2767 u118 118) u125 125),Z7258,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4202,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5235,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5852,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z7636,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4362,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1386,(R Z5365 u102 102),Z1386,Z1386⟩,⟨(R Z2213 u44 44),Z6848,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z4615 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,Z5616,Z1614,Z1614⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7024,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R Z4991 u102 102),Z1023,Z1023⟩,⟨Z1825,(R Z5743 u102 102),Z1825,Z1825⟩,⟨(R Z2850 u56 56),Z7372,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z476,Z4248,Z476,Z476⟩,⟨(R u84 Z1225 84),(R Z5260 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,(R Z7734 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z684,Z4450,Z684,Z684⟩,⟨(R u76 Z1430 76),Z5396,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6876 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),Z4659,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1668 1),(R (R Z5654 u102 102) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,Z7075,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z3927,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1092 54),(R Z5022 u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u108 Z1859 108),Z5772,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2913 120),Z7454,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z519,Z4283,Z519,Z519⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5288,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u120 Z2076 120),Z6772,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3260 u125 125),(R (R Z7768 u28 28) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4487,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1485 93),(R Z5445 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2390 126),Z6898,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4549 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,Z5484,Z1559,Z1559⟩,⟨(R Z2449 u107 107),Z6959,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),Z4925,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u114 Z1746 114),Z5691,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2674,Z7181,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z4095,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5203,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5819,Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z7591 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4328 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1364 u28 28),Z5344,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z795 76),Z4586,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1586,(R Z5598 u102 102),Z1586,Z1586⟩,⟨(R u108 Z2487 108),(R Z6998 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1002 84),(R Z4957 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1794,(R (R Z5720 u102 102) u107 107),Z1794,Z1794⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7275,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z450,(R Z4209 u102 102),Z450,Z450⟩,⟨(R Z1203 u20 20),Z5243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z5871,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u107 107),(R (R Z7650 u28 28) u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z653,Z4367,Z653,Z653⟩,⟨Z1390,(R Z5371 u102 102),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6854 u116 116),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z4623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1633,Z5625,Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R Z7029 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),Z5000,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1834,(R Z5749 u102 102),Z1834,Z1834⟩,⟨(R u120 Z2855 120),(R Z7413 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z480 76),Z4264,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,(R Z5266 u102 102),Z1235,Z1235⟩,⟨Z2035,Z6749,Z2035,Z2035⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7741 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z691,Z4455,Z691,Z691⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5402,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2332,Z6885,Z2332,Z2332⟩,Z3443⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3715,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u114 Z899 114),Z4670,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1689 65),(R Z5661 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7104,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5029,Z1108,Z1108⟩,⟨Z1879,Z5784,Z1879,Z1879⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7469,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z531,Z4294,Z531,Z531⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5294,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6783 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3293 126),Z7797,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5453,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2404,Z6909,Z2404,Z2404⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R Z4518 u102 102) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5459 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2412,Z6924,Z2412,Z2412⟩⟩,⟨⟨(R u76 Z185 76),Z3733,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4703,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R (R Z7135 u28 28) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),Z4062,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),Z5047,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1897,(R Z5795 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4300,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1336 u122 122),Z5309,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2117 121),(R Z6791 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7810 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R Z4555 u107 107),Z774,Z774⟩,⟨Z1572,Z5499,Z1572,Z1572⟩,⟨Z2454,(R Z6969 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R u84 Z947 84),Z4932,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨Z2735,Z7195,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5211 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R u57 Z3030 57),Z7602,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4338,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1374,(R Z5354 u107 107),Z1374,Z1374⟩,⟨Z2200,(R Z6840 u28 28),Z2200,Z2200⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z800,(R Z4595 u107 107),Z800,Z800⟩,⟨(R u93 Z1592 93),(R Z5604 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2497 108),(R Z7014 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3841,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),Z4964,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1816 u107 107),(R Z5728 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2838,Z7300,Z2838,Z2838⟩⟩,⟨⟨(R Z462 u12 12),Z4215,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5249 u107 107),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2010 71),Z6719,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7691 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4427 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),Z5381,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6863,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1655,Z5634,Z1655,Z1655⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R Z7051 u116 116),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R Z5007 u102 102),Z1072,Z1072⟩,⟨Z1845,(R Z5759 u107 107),Z1845,Z1845⟩,⟨(R u120 Z2860 120),Z7427,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z485,(R Z4271 u102 102),Z485,Z485⟩,⟨(R u121 Z1265 121),Z5272,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u56 56),Z6756,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3247,(R Z7749 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z699,(R Z4470 u102 102),Z699,Z699⟩,⟨(R u76 Z1439 76),Z5414,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2345 u125 125),Z6890,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R Z4526 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5466,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z6930 u116 116),Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 Z909 114),Z4715,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1706,(R Z5676 u107 107),Z1706,Z1706⟩,⟨Z2659,Z7153,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z5053,Z1129,Z1129⟩,⟨(R Z1919 u102 102),(R Z5801 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4310,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1340 u122 122),Z5320,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2131 u107 107),Z6811,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R Z7830 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z782,Z4570,Z782,Z782⟩,⟨(R Z1579 u29 29),Z5505,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6976,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z294,Z3806,Z294,Z294⟩,⟨Z958,(R Z4941 u102 102),Z958,Z958⟩,⟨Z1773,(R Z5710 u102 102),Z1773,Z1773⟩,⟨Z2761,Z7224,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z4119,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5218,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z7625 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4350,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1379,Z5362,Z1379,Z1379⟩,⟨Z2208,(R Z6845 u28 28),Z2208,Z2208⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,(R Z4607 u107 107),Z808,Z808⟩,⟨Z1598,Z5612,Z1598,Z1598⟩,⟨(R u57 Z2518 57),(R Z7020 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4982 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1821,(R Z5734 u102 102),Z1821,Z1821⟩,⟨(R Z2847 u56 56),(R Z7353 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u76 Z470 76),Z4237,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,Z5257,Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z7713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z680,Z4439,Z680,Z680⟩,⟨Z1427,(R Z5389 u107 107),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6868,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,Z4654,Z859,Z859⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨Z2613,Z7063,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3911,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5017,Z1082,Z1082⟩,⟨Z1851,Z5766,Z1851,Z1851⟩,⟨Z2869,(R Z7446 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z512,(R Z4278 u107 107),Z512,Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5281 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u120 Z2064 120),(R Z6762 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3257,(R (R Z7757 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z703,Z4482,Z703,Z703⟩,⟨(R u93 Z1478 93),Z5439,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u126 Z2380 126),Z6894,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4546 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),(R Z5479 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,Z6940,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨Z1734,Z5685,Z1734,Z1734⟩,⟨(R Z2663 u116 116),(R Z7170 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5199 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,(R Z5813 u107 107),Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4322,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1355,(R Z5341 u102 102),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6819 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R Z7848 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,Z4582,Z788,Z788⟩,⟨(R u93 Z1583 93),Z5594,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2482,(R Z6994 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R Z298 u102 102),Z3823,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z998 84),Z4954,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5716 u102 102),Z1788,Z1788⟩,⟨(R (R Z2769 u118 118) u125 125),Z7262,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4203,Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5236 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),(R Z7646 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4363,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1387,(R Z5366 u102 102),Z1387,Z1387⟩,⟨(R u108 Z2279 108),Z6849,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R Z4618 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7025 u116 116),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R Z4993 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1828,(R Z5745 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2852 120),Z7378,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u76 Z477 76),Z4254,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5261 u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7735 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z685,Z4451,Z685,Z685⟩,⟨(R u84 Z1431 84),Z5398,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2321 u61 61),(R Z6881 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),Z4666,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1669 1),(R Z5655 u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2623,Z7077,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),(R Z3931 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u54 Z1095 54),(R Z5025 u107 107),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 Z1862 108),Z5773,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2914 120),Z7461,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u76 Z520 76),Z4285,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5290,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2078 u102 102),Z6774,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3261 u125 125),Z7777,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4494,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2393 126),(R Z6899 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R Z4550 u102 102),Z754,Z754⟩,⟨Z1560,Z5486,Z1560,Z1560⟩,⟨(R Z2450 u107 107),(R Z6961 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R Z941 u20 20),(R Z4926 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u114 Z1752 114),Z5692,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R (R Z2689 u20 20) u50 50) u56 56),Z7185,(R (R (R Z2689 u20 20) u50 50) u56 56),(R (R (R Z2689 u20 20) u50 50) u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4102,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),Z5204,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1930 54),Z5821,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3020 57),(R Z7592 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4330,Z599,Z599⟩,⟨(R Z1365 u28 28),Z5345,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2173 108),Z6832,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3341⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u76 Z796 76),Z4587,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1588,(R (R Z5599 u102 102) u107 107),Z1588,Z1588⟩,⟨Z2488,(R (R Z6999 u28 28) u116 116),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),Z4958,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1803,(R (R Z5721 u102 102) u107 107),Z1803,Z1803⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7276 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z457,(R Z4210 u102 102),Z457,Z457⟩,⟨(R (R Z1205 u20 20) u56 56),Z5245,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7668,Z3071,Z3071⟩⟩,⟨⟨Z654,Z4422,Z654,Z654⟩,⟨Z1391,(R Z5372 u102 102),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6856,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z7030,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1054 93),(R Z5002 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1837,(R Z5752 u102 102),Z1837,Z1837⟩,⟨(R u120 Z2856 120),Z7416,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u76 Z481 76),Z4266,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),(R Z5267 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6750,Z2041,Z2041⟩,⟨Z3243,(R Z7743 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z692,Z4462,Z692,Z692⟩,⟨(R u84 Z1435 84),Z5408,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z6886,Z2334,Z2334⟩,Z3445⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),Z4671,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),(R Z5662 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7108 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1113,Z5034,Z1113,Z1113⟩,⟨Z1888,Z5785,Z1888,Z1888⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7471,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z545 u107 107),Z4295,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5296,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2095 57),Z6785,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3294 126),Z7798,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4510,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5454 u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z728,(R (R Z4519 u102 102) u107 107),Z728,Z728⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5460 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2413,Z6925,Z2413,Z2413⟩⟩,⟨⟨(R u84 Z186 84),Z3735,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4706,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u65 Z1701 65),(R Z5672 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z7145,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),Z4063,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),Z5049,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1908,(R Z5797 u107 107),Z1908,Z1908⟩,⟨(R u57 Z2947 57),Z7547,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4306,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1337 u122 122),Z5312,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2119 121),(R Z6808 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7815 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3569,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z778,Z4558,Z778,Z778⟩,⟨(R Z1574 u29 29),Z5501,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2463,Z6970,Z2463,Z2463⟩⟩,⟨⟨Z271,Z3800,Z271,Z271⟩,⟨(R u84 Z948 84),Z4933,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,Z5707,Z1767,Z1767⟩,⟨(R Z2745 u61 61),Z7199,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5212,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1940 54),Z5834,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3031 57),Z7607,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z629,Z4339,Z629,Z629⟩,⟨Z1375,Z5358,Z1375,Z1375⟩,⟨Z2204,(R Z6841 u28 28),Z2204,Z2204⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z801 76),(R Z4602 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u93 Z1594 93),(R Z5606 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2498 108),Z7016,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z4965,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u107 107),(R Z5730 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2842,Z7302,Z2842,Z2842⟩⟩,⟨⟨(R Z464 u12 12),Z4223,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u120 Z1217 120),Z5251,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3107 108),(R Z7694 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4428 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,(R Z5382 u107 107),Z1424,Z1424⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6864,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),Z4644,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1656,Z5643,Z1656,Z1656⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z7058 u28 28),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5008 u102 102),Z1076,Z1076⟩,⟨(R u108 Z1846 108),(R Z5760 u107 107),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2862,Z7437,Z2862,Z2862⟩⟩,⟨⟨Z486,(R Z4272 u102 102),Z486,Z486⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5273,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2054 u56 56),Z6757,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3254,(R Z7751 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z700,Z4474,Z700,Z700⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5432 u102 102),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2346 u125 125),(R Z6891 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4527 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1542 126),Z5469,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,(R Z6936 u28 28),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3753,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z910 114),Z4716,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1712,(R Z5678 u107 107),Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z7155,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4078 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1920 u102 102),(R Z5809 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4311,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨Z3319,Z7831,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u12 12),Z4571,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u93 Z1580 93),(R Z5587 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6980 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z3809,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z961,Z4944,Z961,Z961⟩,⟨Z1779,(R Z5712 u102 102),Z1779,Z1779⟩,⟨Z2764,(R Z7254 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z4191,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z5848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),(R Z7630 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4354,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1384,(R Z5363 u102 102),Z1384,Z1384⟩,⟨(R Z2210 u44 44),(R (R Z6846 u28 28) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z4608 u107 107),Z811,Z811⟩,⟨Z1604,Z5613,Z1604,Z1604⟩,⟨(R u57 Z2522 57),Z7021,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4983,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,(R Z5736 u102 102),Z1822,Z1822⟩,⟨(R Z2848 u56 56),(R Z7356 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z472,Z4240,Z472,Z472⟩,⟨(R u120 Z1223 120),(R Z5258 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2019 71),(R Z6738 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z7715,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z682,Z4442,Z682,Z682⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5393,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6869,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5649,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2614,(R Z7072 u28 28),Z2614,Z2614⟩⟩,⟨⟨(R u7 Z336 7),Z3915,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u108 Z1853 108),Z5767,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2877,(R Z7450 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z514 u12 12),(R Z4279 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5283 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2073 120),Z6763,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3258 u125 125),(R (R Z7761 u28 28) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z704,Z4483,Z704,Z704⟩,⟨(R u93 Z1481 93),(R Z5443 u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2384 126),Z6895,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4547 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5480 u107 107),Z1553,Z1553⟩,⟨Z2443,Z6941,Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4731,Z935,Z935⟩,⟨(R Z1735 u50 50),Z5686,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2664 u116 116),Z7173,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,(R Z4086 u107 107),Z387,Z387⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,(R Z5816 u107 107),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7589 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4325 u102 102),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6822,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3333,(R Z7852 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z790 76),Z4583,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1584,Z5596,Z1584,Z1584⟩,⟨(R u108 Z2485 108),(R Z6995 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z302 7),Z3824,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z999 84),(R Z4955 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,(R (R Z5717 u102 102) u107 107),Z1790,Z1790⟩,⟨(R (R Z2770 u118 118) u125 125),Z7267,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4206,Z440,Z440⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z5865,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),(R Z7647 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z647,Z4364,Z647,Z647⟩,⟨Z1388,(R Z5368 u102 102),Z1388,Z1388⟩,⟨(R u108 Z2280 108),Z6851,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),(R Z4619 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5621 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7026,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z4997,Z1046,Z1046⟩,⟨Z1830,(R Z5746 u102 102),Z1830,Z1830⟩,⟨(R u120 Z2853 120),(R Z7390 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u76 Z478 76),Z4262,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5263 u102 102),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2024,Z6745,Z2024,Z2024⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7738 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z686,Z4453,Z686,Z686⟩,⟨(R u76 Z1432 76),Z5399,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2323,Z6882,Z2323,Z2323⟩,Z3430⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u114 (R u84 Z894 84) 114),Z4667,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u1 Z1672 1),(R Z5656 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z7079,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z340 7),(R Z3939 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R Z5027 u107 107),Z1103,Z1103⟩,⟨(R Z1867 u116 116),Z5779,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2924 120),Z7463,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u76 Z522 76),Z4286,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,Z5291,Z1288,Z1288⟩,⟨Z2083,Z6780,Z2083,Z2083⟩,⟨(R u126 Z3291 126),Z7779,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4495,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1490 93),Z5450,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z4551 u102 102),Z758,Z758⟩,⟨Z1562,Z5487,Z1562,Z1562⟩,⟨Z2451,Z6964,Z2451,Z2451⟩⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨(R Z942 u20 20),Z4927,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u114 Z1754 114),Z5698,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u56 56),Z7189,(R (R (R Z2692 u20 20) u50 50) u56 56),(R (R (R Z2692 u20 20) u50 50) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4103,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5822,Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R Z7594 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4331,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z6834,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z797 76),(R Z4590 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1589,(R Z5600 u102 102),Z1589,Z1589⟩,⟨Z2489,Z7002,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z308 7),Z3835,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1007 84),Z4959,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u107 107),(R (R Z5723 u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7285 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z459,(R Z4211 u102 102),Z459,Z459⟩,⟨(R Z1206 u56 56),Z5246,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),Z6714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7676 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4423,Z657,Z657⟩,⟨Z1392,Z5375,Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6858,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,Z5628,Z1639,Z1639⟩,⟨(R u121 Z2550 121),(R Z7036 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1058 93),(R (R Z5003 u102 102) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1839 u44 44),(R Z5753 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2857 120),Z7418,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z482 76),Z4267,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1244 57),(R Z5268 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,Z6751,Z2045,Z2045⟩,⟨Z3244,(R Z7745 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z693,Z4463,Z693,Z693⟩,⟨(R u76 Z1436 76),Z5410,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2336,Z6887,Z2336,Z2336⟩,Z3446⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3718,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z902 84),Z4694,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),(R Z5663 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,(R Z7118 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z344 7),Z4055,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5035,Z1114,Z1114⟩,⟨Z1893,(R Z5791 u107 107),Z1893,Z1893⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7472 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u76 Z573 76),Z4297,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5303,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6786,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7801 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4511,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5455 u102 102) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2407,Z6919,Z2407,Z2407⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4523 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5462 u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2423,Z6926,Z2423,Z2423⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3737,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z907,Z4707,Z907,Z907⟩,⟨(R u65 Z1703 65),(R Z5673 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7149,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),Z4070,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),Z5050,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1911,(R Z5798 u107 107),Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7549,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4307,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1338 u122 122),(R Z5316 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2126 121),Z6809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7824,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u12 12),Z4559,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1577 u29 29),Z5502,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6972 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3803,Z287,Z287⟩,⟨(R u84 Z950 84),Z4935,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,(R (R Z5708 u102 102) u107 107),Z1768,Z1768⟩,⟨Z2757,(R Z7200 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),Z4116,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1943 54),Z5837,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3032 57),Z7613,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4342,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2206,(R Z6842 u28 28),Z2206,Z2206⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z802 76),(R Z4603 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u93 Z1595 93),(R Z5607 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2504,Z7017,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4979,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,(R Z5731 u102 102),Z1818,Z1818⟩,⟨Z2843,(R Z7322 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z467 76),Z4227,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1219 84),Z5254,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7695 u28 28) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4430,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5386 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1657,Z5645,Z1657,Z1657⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7060,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R Z5010 u102 102),Z1077,Z1077⟩,⟨Z1848,Z5761,Z1848,Z1848⟩,⟨Z2865,(R Z7444 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z491,Z4274,Z491,Z491⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u56 56),Z6759,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3255,(R (R Z7752 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z701,(R Z4478 u107 107),Z701,Z701⟩,⟨(R u93 Z1475 93),Z5433,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2347 u125 125),Z6892,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4535 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),(R Z5473 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2431,Z6938,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨Z1713,(R Z5679 u107 107),Z1713,Z1713⟩,⟨(R Z2661 u116 116),(R Z7156 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4079 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z5197 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1921 u102 102),(R Z5810 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2961 121),Z7585,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4318,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1352,Z5326,Z1352,Z1352⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6815,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3322,(R Z7835 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),Z4574,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u93 Z1581 93),(R Z5589 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6982 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z3818,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z969,Z4948,Z969,Z969⟩,⟨Z1782,(R Z5713 u102 102),Z1782,Z1782⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7255 u28 28) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5221,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z7631,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,Z4356,Z638,Z638⟩,⟨Z1385,(R (R Z5364 u102 102) u107 107),Z1385,Z1385⟩,⟨(R Z2212 u44 44),(R Z6847 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4614 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7022,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4987,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,(R Z5737 u102 102),Z1824,Z1824⟩,⟨(R Z2849 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z473,Z4247,Z473,Z473⟩,⟨(R u120 Z1224 120),(R (R Z5259 u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7725 u116 116),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z683,Z4443,Z683,Z683⟩,⟨(R u84 Z1429 84),Z5395,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6875,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z887 u20 20) u50 50),Z4658,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u1 Z1666 1),(R Z5653 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3923,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1089 54),(R Z5021 u107 107),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z1855 108),Z5770,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2912 120),(R (R Z7451 u28 28) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4282,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2075 120),Z6764,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3259 u125 125),(R (R Z7766 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨(R u93 Z1484 93),Z5444,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2386 126),Z6896,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4548 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z5481,Z1558,Z1558⟩,⟨(R Z2448 u107 107),Z6954,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z4922,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u114 Z1741 114),Z5688,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2665,(R Z7178 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R Z4087 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5201,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1927 54),Z5818,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3018,(R Z7590 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4327 u102 102),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1363 u28 28),(R Z5343 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2164 108),Z6824,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z791 76),Z4584,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1585,Z5597,Z1585,Z1585⟩,⟨(R u108 Z2486 108),(R Z6996 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),Z4956,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R (R Z5718 u102 102) u107 107),Z1791,Z1791⟩,⟨(R Z2771 u125 125),Z7273,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z446,Z4207,Z446,Z446⟩,⟨Z1184,Z5242,Z1184,Z1184⟩,⟨(R u7 Z1992 7),Z5868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z7649 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,Z4366,Z652,Z652⟩,⟨Z1389,(R Z5369 u102 102),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6853,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),Z4622,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5624 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7028,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),Z4998,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1831,(R Z5748 u102 102),Z1831,Z1831⟩,⟨(R u120 Z2854 120),Z7404,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4263,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u120 Z1228 120),(R Z5264 u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2030,(R Z6746 u116 116),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7739 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z687,Z4454,Z687,Z687⟩,⟨Z1433,Z5401,Z1433,Z1433⟩,⟨Z2330,Z6884,Z2330,Z2330⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3713,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u114 Z897 114),Z4668,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u1 Z1675 1),(R Z5659 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),Z3947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,(R Z5028 u107 107),Z1105,Z1105⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7466 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u76 Z525 76),Z4287,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7789 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4498,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5452,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2402,(R Z6907 u28 28),Z2402,Z2402⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,(R Z4552 u102 102),Z768,Z768⟩,⟨Z1563,Z5489,Z1563,Z1563⟩,⟨(R Z2452 u107 107),Z6965,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z268,Z3789,Z268,Z268⟩,⟨Z943,(R Z4928 u107 107),Z943,Z943⟩,⟨(R u114 Z1758 114),Z5700,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2719,(R Z7192 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5207,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1934 54),Z5830,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3022 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R Z4334 u107 107),Z621,Z621⟩,⟨Z1369,Z5348,Z1369,Z1369⟩,⟨(R u108 Z2177 108),(R Z6837 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R Z4591 u107 107),Z798,Z798⟩,⟨(R u93 Z1590 93),(R Z5601 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2491 108),Z7003,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z310 7),Z3837,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),Z4961,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,(R (R Z5724 u102 102) u107 107),Z1814,Z1814⟩,⟨Z2825,(R Z7297 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z460,(R Z4212 u102 102),Z460,Z460⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5247 u102 102),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7680 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R Z4425 u102 102),Z663,Z663⟩,⟨Z1393,Z5378,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6860,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4635,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1653,Z5630,Z1653,Z1653⟩,⟨(R u121 Z2551 121),Z7038,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3882,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1064 93),(R Z5004 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1842 u44 44),(R Z5754 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2858 120),Z7420,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z483,(R Z4269 u102 102),Z483,Z483⟩,⟨(R u57 Z1245 57),Z5269,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,Z6753,Z2048,Z2048⟩,⟨Z3245,(R (R Z7746 u28 28) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5411,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2342 u125 125),Z6888,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3719,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4695,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u65 Z1695 65),Z5667,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z7128 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,Z5038,Z1116,Z1116⟩,⟨Z1894,(R Z5792 u107 107),Z1894,Z1894⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7481 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4298,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1326,Z5305,Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z6788,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),Z7803,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4514 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5456 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2409,Z6920,Z2409,Z2409⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35416 ok35416)
