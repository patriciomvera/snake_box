import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s37428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 999881586957287446) (lf 57349)) (node (lf 55528894275619) (lf 1080966172666970123) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 9150404814656219037748) (lf 12819325087) (lf 12819325087)) (node (lf 15101321431) (lf 666607517547266056) (lf 15101321431) (lf 15101321431))) (node (node (lf 352267) (lf 3293521) (lf 1044946174962384928) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1026943867054456843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 8486367065097252634678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 7305793433487435923464) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403094675) (lf 94560953008139) (lf 909828291610361904) (lf 10403094675)) (node (lf 62126769446957) (lf 1080963973643681820) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 8634085135074296856634) (lf 5436465227) (lf 5436465227)) (node (lf 16175194343) (lf 828753600296828940) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946378261) (lf 1053936877918584843) (lf 127558247759960) (lf 1946378261)) (node (lf 135802102669463) (lf 8486313016404165951532) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587159) (lf 8412697199984778100822) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122552) (lf 909828289731313684) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1335431) (lf 3391797) (lf 828755800259641370) (lf 1335431)) (node (lf 15369412773) (lf 1053947874981527616) (lf 15369412773) (lf 15369412773)) (node (lf 12953526449) (lf 8855301945472603127860) (lf 12953526449) (lf 12953526449)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 3342687) (lf 882795692824231972) (lf 253969)) (node (lf 8633913990596238000266) (lf 1080989263955099748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 8855401025763917086774) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404901) (lf 1044949471886704648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 98966046916740) (lf 117656804573212) (lf 127556101013566) (lf 98966046916740)) (node (lf 16174686353) (lf 1026926274868150300) (lf 16174686353) (lf 16174686353)) (node (lf 16040714443) (lf 8855337980866691924032) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 891789697939456012) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6375596055) (lf 981883684142137396) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 8043618180232095678508) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 8855491115348650704982) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 127553281654804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 127553684307994) (lf 2483200005)) (node (lf 12282355879) (lf 1117002667811340360) (lf 12282355879) (lf 12282355879)) (node (lf 15235342531) (lf 8412697181293080428596) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 7453223270889304653832) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 3457387) (lf 101166210547750) (lf 1433735)) (node (lf 11611234445) (lf 837764092583575580) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 8634112154473037873206) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 7305577262904345001996) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214780949) (lf 128649974218759) (lf 127557308973136) (lf 2214780949)) (node (lf 12282388643) (lf 1035945568885194780) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 8486511185782886891584) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 6051225691885624573972) (lf 2023651) (lf 2023651))) (node (node (lf 4362346525) (lf 900819985864507403) (lf 4362346525) (lf 4362346525)) (node (lf 105015911276699) (lf 8265105209906579554348) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 8855464099248444571744) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 828753600967917590) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3260743) (lf 882806692772347936) (lf 319495)) (node (lf 15637815461) (lf 1008926169741606923) (lf 15637815461) (lf 15637815461)) (node (lf 13490495621) (lf 9150639001836842729524) (lf 13490495621) (lf 13490495621)) (node (lf 195719848296484) (lf 7305703361494888349704) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5436219409) (lf 3539315) (lf 999890383050309670) (lf 5436219409)) (node (lf 7449600047) (lf 981883680853491740) (lf 7449600047) (lf 7449600047)) (node (lf 14698504387) (lf 8486403096093294919738) (lf 14698504387) (lf 14698504387)) (node (lf 1071985919098699946) (lf 6125012663782550487052) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 50031738740763) (lf 837764098019508268) (lf 7674737355146901635140) (lf 50031738740763)) (node (lf 12416622741) (lf 1053967664244621340) (lf 12416622741) (lf 12416622741)) (node (lf 1761491) (lf 8412697192288196706376) (lf 1761491) (lf 1761491)) (node (lf 16712130775) (lf 6272640663966070390804) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885984291) (lf 1116992772206690358) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211743) (lf 9150593961442522431532) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410617757850) (lf 6272523563778688778248) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 127555698081814) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 6051252716781923729434) (lf 548869)) (node (lf 10773132750418740527108) (lf 1116994971498381370) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 8264979113515059462196) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 5903633718300100444168) (lf 14967070927) (lf 14967070927))) (node (node (lf 1400971) (lf 3359067) (lf 127554086961184) (lf 1400971)) (node (lf 96218878664867) (lf 1053965467167572064) (lf 96218878664867) (lf 96218878664867)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288199) (lf 1044942874816839688) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013723795) (lf 98965375057948) (lf 7305793455477668479024) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 963872580610506780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 8634103149472806371386) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 765688908372852748) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214830093) (lf 819754097288069172) (lf 2214830093) (lf 2214830093)) (node (lf 135802505322647) (lf 7084369473998944649260) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 9150566962934502342742) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577716415) (lf 7453367392674450538516) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1597579) (lf 3522869) (lf 7674611231267590848538) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1116998268757737479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 8412616116499787612212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709957996704) (lf 6051252706886319079432) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385031) (lf 3375461) (lf 1044946175230820388) (lf 385031)) (node (lf 26941055131661) (lf 1053968765702455398) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 8486484158687564480566) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1071931485487562760) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3691241495) (lf 119855827861532) (lf 909835988728627270) (lf 3691241495)) (node (lf 3691421747) (lf 1116998268757737500) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 8412679173491640680512) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 127552744783884) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12819112095) (lf 1026919680415924276) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 8855274919476792344620) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 8634085152666482901082) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 7453178242589612261398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 8191093047033168429088) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1008923973335646294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9150566944242804670516) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7231871349203642138632) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695919) (lf 3342703) (lf 7453340380972290916390) (lf 1695919)) (node (lf 11611185293) (lf 981879282806915100) (lf 11611185293) (lf 11611185293)) (node (lf 936859236700815496) (lf 9150639002936354357302) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098538) (lf 8191020978444014092300) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5972959255) (lf 131948911755275) (lf 130854232637528) (lf 5972959255)) (node (lf 6863008549520194945170) (lf 1008926169741606940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206673) (lf 8486529200181396406336) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 6510092321) (lf 981884783653765174) (lf 6510092321) (lf 6510092321)) (node (lf 1581243) (lf 8855401020266358947884) (lf 1581243) (lf 1581243)) (node (lf 6376087579) (lf 9150639026026098540640) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 6494019608349008805910) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3424585) (lf 127555698163744) (lf 1368199)) (node (lf 12416589961) (lf 1026940571136852058) (lf 12416589961) (lf 12416589961)) (node (lf 15369543813) (lf 8043618185729653817398) (lf 15369543813) (lf 15369543813)) (node (lf 127558718603460) (lf 891813890416492552) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 14026940557) (lf 3424633) (lf 909828291207708714) (lf 14026940557)) (node (lf 16040468655) (lf 1053941275965161500) (lf 16040468655) (lf 16040468655)) (node (lf 129207314768067) (lf 8265105217603160948794) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 7453178237092054122508) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120407194820755) (lf 963864884028997643) (lf 1044949475913236548) (lf 120407194820755)) (node (lf 1499191) (lf 1080990361923141660) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 9150566955237920948296) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 7453232284685629177876) (lf 2023607) (lf 2023607))) (node (node (lf 11476967587) (lf 963872580610506759) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 8855473077860397006892) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794653) (lf 7453115184498247565320) (lf 794653) (lf 794653)) (node (lf 3440925) (lf 882787996242837526) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 7453205266386399789082) (lf 548899)) (node (lf 12148056227) (lf 981890277923356683) (lf 12148056227) (lf 12148056227)) (node (lf 1441187619047604256) (lf 9150422829054728552500) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 7231799291609604079624) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 765702102512386084) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 1080987065200279648) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486466154191170060422) (lf 8633977046484216512566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 8191246156226359771144) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7748434236364146507923) (lf 102263641554972) (lf 8191246178216592326704) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1035930175722176540) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731143) (lf 8855491099955487916090) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 909828289194442764) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214846491) (lf 864790093561856052) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510599358) (lf 1044943975133790228) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 101165405241370) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 981894679258415176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5570601027) (lf 8043744285419708792884) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 7674566185375712411656) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 3506533) (lf 7453250308979743342630) (lf 1187975)) (node (lf 1351106279510458380) (lf 1117019160485757030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12101460473106039078920) (lf 8412724203990356328502) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638257865) (lf 5903624713299868942348) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546408279781031942) (lf 123151744991243) (lf 127556637884486) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 1026930672914726940) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 9150548936441364922432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132506722107568) (lf 6124994653782087483412) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14966579355) (lf 1116991672695062580) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814629402) (lf 8265006130714777223212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769431) (lf 8855464095949909688410) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1044926383752790048) (lf 13221601413)) (node (lf 15637733541) (lf 1035945571099918422) (lf 15637733541) (lf 15637733541)) (node (lf 13490495683) (lf 8855446060660679245876) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 747672310840082440) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731789) (lf 3457393) (lf 7453376409769309945894) (lf 2214731789)) (node (lf 3288719399) (lf 1053936877918584860) (lf 3288719399) (lf 3288719399)) (node (lf 1044949476249731208) (lf 8043645209526441345082) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962059) (lf 5903633720499123699724) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972860937) (lf 136347495137291) (lf 7674737351848366751806) (lf 5972860937)) (node (lf 169328347856916) (lf 1080983764853276700) (lf 169328347856916) (lf 169328347856916)) (node (lf 132505178546321) (lf 8634112159970596012096) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147495) (lf 6493974571253223391252) (lf 8121147495) (lf 8121147495))) (node (node (lf 105563922088080) (lf 1026920777309929483) (lf 105563922088080) (lf 105563922088080)) (node (lf 1581229) (lf 8486484153190006341676) (lf 1581229) (lf 1581229)) (node (lf 12765570287405265141786) (lf 8855491123045232099428) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4899086345) (lf 3195211) (lf 882793493800976416) (lf 4899086345)) (node (lf 828759099600830600) (lf 1053962168901124186) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56629748359235) (lf 8633913996089433210934) (lf 56629748359235) (lf 56629748359235)) (node (lf 127558718357668) (lf 999900281473581064) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 11879587985) (lf 3539321) (lf 7305793452179133595690) (lf 11879587985)) (node (lf 12819226791) (lf 864791188308672540) (lf 12819226791) (lf 12819226791)) (node (lf 13624713357) (lf 8265123232001670463546) (lf 13624713357) (lf 13624713357)) (node (lf 110620845065368920025317422) (lf 7453205258689818394636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981871590588432522) (lf 1008900880973791243) (lf 1044949476047454278) (lf 981871590588432522)) (node (lf 11437512780695877238806) (lf 1117024657037197340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 8855446071655795523656) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7231889370199221420052) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 981886979388424203) (lf 12013854883) (lf 12013854883)) (node (lf 106115691372719) (lf 7379517383576880857140) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909938767) (lf 6051198663690790535176) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 891795195497594902) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 6272640667264605274138) (lf 1204357)) (node (lf 12148121765) (lf 1026926277217255488) (lf 12148121765) (lf 12148121765)) (node (lf 12953575585) (lf 8265006135112823734324) (lf 12953575585) (lf 12953575585)) (node (lf 53332689952801) (lf 675614716802023432) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11611021453) (lf 3162463) (lf 101166076330020) (lf 11611021453)) (node (lf 129205167022243) (lf 1035953267681312868) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 909801897425715208) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 29139004465171) (lf 105562444922908) (lf 999895880608448560) (lf 29139004465171)) (node (lf 106114751766673) (lf 900825483422728220) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 8265042170506912530496) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 7453340366678639755276) (lf 1974385) (lf 1974385))) (node (node (lf 2080595991) (lf 963869285364187188) (lf 2080595991) (lf 2080595991)) (node (lf 12416639157) (lf 8855256905078282829868) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 9150611998930776129622) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 1044946174157078548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 891797394520850458) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1026930675263766600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161584323) (lf 8634040095779488186420) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 6272631650169745866760) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302667) (lf 3424615) (lf 882806693175001126) (lf 1302667)) (node (lf 11879686315) (lf 1117021358502264843) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035271) (lf 9150593966940080570422) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 6493920523659648335884) (lf 15638241481) (lf 15638241481))) (node (node (lf 963857191810515078) (lf 125353654517788) (lf 999910180299456586) (lf 963857191810515078)) (node (lf 12550840499) (lf 1117002666804314140) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 8634058116775067467840) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 7453160227091591118868) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 837769590141796363) (lf 1318945) (lf 1318945)) (node (lf 12819325083) (lf 8043681230626878980140) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 8855491117547673960538) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 6272631657866327261206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 8191120068630932701216) (lf 7231862348606289805445)) (node (lf 15637880999) (lf 1053959967663112203) (lf 15637880999) (lf 15637880999)) (node (lf 15369543875) (lf 8855464075059188760628) (lf 15369543875) (lf 15369543875)) (node (lf 195719848542276) (lf 7305676339897124077576) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 3288473609) (lf 3391859) (lf 909818390100131878) (lf 3288473609)) (node (lf 4228243499) (lf 837768490630152220) (lf 4228243499) (lf 4228243499)) (node (lf 12175328519692063694858) (lf 7896107285733515526202) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 130857656139978) (lf 7453160222693544607756) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1261056276323024904) (lf 819749693805658119) (lf 8191264200311683235902) (lf 1261056276323024904)) (node (lf 101716973740181) (lf 1053965465221333020) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 8412679177889687191624) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1044923084412551188) (lf 7986798647) (lf 7986798647))) (node (node (lf 1008911880453079184) (lf 1053942375476805643) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356244535) (lf 8412724198492798189612) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 9150666050922397696102) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 891813891356016662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900799099506311300) (lf 3178833) (lf 1044943975939096608) (lf 900799099506311300)) (node (lf 1044936280432230536) (lf 1117012562409111563) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630151012419) (lf 7896071254737473241142) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 7453340364479616499720) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 3383707) (lf 7674755355251759988778) (lf 1204243)) (node (lf 1450033) (lf 1008906378532012060) (lf 1450033) (lf 1450033)) (node (lf 13960298636) (lf 8855419042361449857082) (lf 13960298636) (lf 13960298636)) (node (lf 132507192090855) (lf 7010501415318493364236) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143888236565) (lf 1035922481355735084) (lf 1071965570348023878) (lf 18143888236565)) (node (lf 105015777091751) (lf 7896017206044386557996) (lf 105015777091751) (lf 105015777091751)) (node (lf 14094467220) (lf 9150620998433449492552) (lf 14094467220) (lf 14094467220)) (node (lf 25233924184) (lf 7453277320681902964756) (lf 25233924184) (lf 25233924184))) (node (node (lf 8338730055520019054755) (lf 1026922976333217803) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 8412535051706494795828) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195735) (lf 7231790284410349322248) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 8191264178321450680342) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 127553415872534) (lf 90117)) (node (lf 55528894341157) (lf 1080966174479351866) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 7084387492795500675124) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 8191020976244990836744) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 3342673) (lf 936836689329520672) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1026943869671735392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 8633941017687197483062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 7674728314962298044424) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013707411) (lf 94567328481308) (lf 101166881636400) (lf 12013707411)) (node (lf 62126769446929) (lf 1116992771199516700) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 8855446063959214129210) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 7453232280287582666764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946378253) (lf 1116987274648551468) (lf 130857453863000) (lf 1946378253)) (node (lf 105015642841239) (lf 8855247897879028072492) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708339384) (lf 101165002588180) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1597575) (lf 3424565) (lf 7231889373497756303386) (lf 1597575)) (node (lf 15369281669) (lf 1080969471201902599) (lf 15369281669) (lf 15369281669)) (node (lf 12953526433) (lf 7896107282434980642868) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738332016672) (lf 828747002958528520) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 253963) (lf 3440993) (lf 7674737337554715590692) (lf 253963)) (node (lf 8633913991695749628042) (lf 1080989262411497483) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 9150548930943806783542) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 8781587002582412951560) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1237015) (lf 117653515763723) (lf 891820490707484740) (lf 1237015)) (node (lf 132504104607889) (lf 1035933474257109020) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 9150485886046581620800) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 909804096448970764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6375858207) (lf 1008905281637974068) (lf 6375858207) (lf 6375858207)) (node (lf 16711622837) (lf 8264979109117012951084) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326211) (lf 6051225692985136201750) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3326271) (lf 7231862355198526914592) (lf 4630814725)) (node (lf 15503646887) (lf 1117002668079775816) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 8486484157588052852788) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 7674584199774221926408) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695879) (lf 3539307) (lf 999900283486847014) (lf 1695879)) (node (lf 11879686309) (lf 864785690750451740) (lf 11879686309) (lf 11879686309)) (node (lf 128106595131529) (lf 8855473083357955145782) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 1543675913) (lf 128651921014812) (lf 1071971072872398928) (lf 1543675913)) (node (lf 12282388627) (lf 1053959967663112220) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 8634085138372831739968) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 6509830173) (lf 963870384875814966) (lf 6509830173) (lf 6509830173)) (node (lf 105015911211163) (lf 8412679162496524402732) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3293511) (lf 891813892027105312) (lf 581639)) (node (lf 12416491657) (lf 1008926172627337306) (lf 12416491657) (lf 12416491657)) (node (lf 125907571875973) (lf 9150666023434607001652) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425541) (lf 7453277314084833198088) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9731940489) (lf 3252619) (lf 127554489614374) (lf 9731940489)) (node (lf 11879702699) (lf 1008905279020367900) (lf 11879702699) (lf 11879702699)) (node (lf 15772246211) (lf 8633977048683239768122) (lf 15772246211) (lf 15772246211)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 864785690750451723) (lf 891820484265033796) (lf 85231410240267290920763402)) (node (lf 101716973625493) (lf 1080989262411497500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 8486484168583169130568) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 6494001592850987663380) (lf 16712130743) (lf 16712130743))) (node (node (lf 2886000675) (lf 1116992772475125814) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 8486529189186280128556) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 6493884492663606050824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 7453340372176197894166) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 6125039693076896153626) (lf 155659)) (node (lf 10773348923200854310916) (lf 900825487650652224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356162593) (lf 8412553066105004310580) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 6124994647185017716744) (lf 14967070879) (lf 14967070879))) (node (node (lf 1663115) (lf 3391835) (lf 828753601907441700) (lf 1663115)) (node (lf 129204361732267) (lf 1053965465221333003) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023044291) (lf 8043681236124437119030) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 7453376393276635529224) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 100059182235659) (lf 882802289893998640) (lf 14161207443)) (node (lf 132503030849709) (lf 981886979388424220) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989323) (lf 8855464078357723643962) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1044928581433901068) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1946329101) (lf 819754091852234763) (lf 1946329101) (lf 1946329101)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 8412724221582542372950) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 8781532965983954173972) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1044928582373425178) (lf 1335443)) (node (lf 1368103) (lf 1116998269764829248) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 8633977045384704884788) (lf 1597507) (lf 1597507)) (node (lf 15101313184) (lf 828750301493461000) (lf 15101313184) (lf 15101313184))) (node (node (lf 385055) (lf 3391845) (lf 936838888352776228) (lf 385055)) (node (lf 24741897609229) (lf 1053968763756265483) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 8634058111277509328950) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145191) (lf 1044957168468213768) (lf 16175145191) (lf 16175145191))) (node (node (lf 5838725143) (lf 119852807454731) (lf 936857586492899398) (lf 5838725143)) (node (lf 3959857203) (lf 963880277192015900) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 8486466149786613104704) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124957360) (lf 5682272796012252938260) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14966595743) (lf 1053941277911760948) (lf 14966595743) (lf 14966595743)) (node (lf 34638576050203) (lf 9150422824656682041388) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553853078) (lf 8855446081551400173658) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3514795) (lf 693636811892932630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 828753601639006240) (lf 13221568645)) (node (lf 11879637157) (lf 1026938371845161046) (lf 11879637157) (lf 11879637157)) (node (lf 55530236715075) (lf 8412724202890844700724) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363))) (node (node (lf 7600842271574581133446) (lf 3375473) (lf 855775194571587622) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1008900880973791260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 9150666024534118629430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1630363545428901930) (lf 1044916486805815308) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5972877321) (lf 131950724382748) (lf 127558248497246) (lf 5972877321)) (node (lf 1482805) (lf 1026940568519524380) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 8634103152771341254720) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 6051252713483388846100) (lf 1728691) (lf 1728691))) (node (node (lf 87046201075363972919820304) (lf 1008906381149601846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1532085) (lf 9150548925446248644652) (lf 1532085) (lf 1532085)) (node (lf 6107521051) (lf 9150666047623862812768) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 7453250300183650320406) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3457353) (lf 7453340377673756033056) (lf 1630343)) (node (lf 15637881009) (lf 1035947767908483083) (lf 15637881009) (lf 15637881009)) (node (lf 15369543813) (lf 8264979114614571089974) (lf 15369543813) (lf 15369543813)) (node (lf 127558718603428) (lf 909828288926007304) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 10805715081) (lf 3449251) (lf 101166478983210) (lf 10805715081)) (node (lf 11745452199) (lf 1080962874132037660) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478159274122) (lf 8412679170193105797178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 8781343810401557757964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073901723) (lf 963864887586111532) (lf 127556502880324) (lf 120409073901723)) (node (lf 34638307581975) (lf 1117019159478976540) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 8412724213885960978504) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 747678907909849108) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 963872583899070522) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 9150638997438796218412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 191321466421276) (lf 630578720528236552) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178785) (lf 1044942875756363798) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 720660608680460314) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1008911878707740736) (lf 15369281699) (lf 15369281699)) (node (lf 175926222913568) (lf 7379562419573154644020) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 7453277329477995986980) (lf 9887652990688889487364)) (node (lf 102816082649251) (lf 1117015861950873696) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466157489772093574) (lf 8855337975369133785142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1044943974328483848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 102258473926667) (lf 909823887658270768) (lf 1220629)) (node (lf 12953460909) (lf 1053944574500093980) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 9150666026733141884986) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 936849886958714892) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214846487) (lf 864790088797028363) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 8412535047308448284716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15973728446) (lf 7674755343157132083220) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 872488965) (lf 3440955) (lf 127555698114586) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1008916274136809479) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 8265105214304626065460) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 720650713075810312) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302673) (lf 3539301) (lf 828759099599880230) (lf 1302673)) (node (lf 1351104630041640972) (lf 1117019159478976523) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614661) (lf 8486511180285328752694) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 6051198665889813790732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118209782145171) (lf 123154631229468) (lf 1071965575314260038) (lf 118209782145171)) (node (lf 3691405347) (lf 1035937872303685660) (lf 3691405347) (lf 3691405347)) (node (lf 12396716465226540187664) (lf 8265123235300205346880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 6272568606372032331796) (lf 974947) (lf 974947))) (node (node (lf 12819095703) (lf 1116991671687872523) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371814563866) (lf 8486367059599694495788) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510288983) (lf 9150612001129799385178) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 7453205264187376533526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 6494019613846566944800) (lf 11074183301)) (node (lf 12416589991) (lf 1035945568885194763) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 9150593965840568942644) (lf 125907571876035) (lf 125907571876035)) (node (lf 8634112179769926238370) (lf 8191102041038283653128) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473613) (lf 3482023) (lf 7674737338654227218470) (lf 3288473613)) (node (lf 4228259887) (lf 1080958476085461020) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 6051207673089068548108) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972959241) (lf 136348770959388) (lf 891817185730150462) (lf 5972959241)) (node (lf 1387137825643986964) (lf 1117012562409111580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132506252353681) (lf 9150620994035402981440) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 828750302298767380) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108132496) (lf 1026920779927552054) (lf 123156108132496) (lf 123156108132496)) (node (lf 1482925) (lf 8634058105779951190060) (lf 1482925) (lf 1482925)) (node (lf 122610245066955) (lf 9150639028225121796196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 792716003695263766) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 7453376406470775062560) (lf 9740205138888510980100)) (node (lf 1044936280432230564) (lf 1080983764853276683) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 8855274924974350483510) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 127555697967112) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 3187075) (lf 882798991359115306) (lf 14027071633)) (node (lf 16040452263) (lf 900819985864507420) (lf 16040452263) (lf 16040452263)) (node (lf 14027366541) (lf 8412697184591615311930) (lf 14027366541) (lf 14027366541)) (node (lf 13503521126143666798638) (lf 720652912099065868) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 981886983952621706) (lf 1008900883859898412) (lf 8781587036667273412678) (lf 981886983952621706)) (node (lf 105015777091763) (lf 6715425585324827770924) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161584277) (lf 9150593976835685220424) (lf 14161584277) (lf 14161584277)) (node (lf 206716307161176) (lf 7453250299084138692628) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15235080355) (lf 981886982677020730) (lf 15235080355) (lf 15235080355)) (node (lf 12953575607) (lf 7896026217641687826484) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 6124985639985762959368) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 1044943975268007958) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 828753601236353050) (lf 1335429)) (node (lf 11611185285) (lf 1026926274868150283) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389105) (lf 8412580087702768582708) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288977) (lf 8191029983444245594120) (lf 6510288977) (lf 6510288977))) (node (node (lf 11610988677) (lf 3211615) (lf 127555698196516) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 1035953265466703883) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 8412679167994082541622) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 8191264170624869285896) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3557007381) (lf 109955994845191) (lf 127555160703024) (lf 3557007381)) (node (lf 132503030833297) (lf 963875879145439260) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730831) (lf 8412616123096857378880) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7305793435686459179020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112411) (lf 963869282075574283) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 9150404810258172526636) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 8634112172065223917654) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 8781559987581718446100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3211583) (lf 1044943975536443418) (lf 1409392645)) (node (lf 11745419427) (lf 1035937874518523976) (lf 11745419427) (lf 11745419427)) (node (lf 15235326147) (lf 8855401024664405458996) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3457383) (lf 891813892429758502) (lf 1433739)) (node (lf 97318390292621) (lf 1117024658043895920) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 8486529194683838267446) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081641) (lf 828743704692031500) (lf 16712081641) (lf 16712081641))) (node (node (lf 963870385950048390) (lf 126452897726492) (lf 127556906319946) (lf 963870385950048390)) (node (lf 12148170915) (lf 981902372551442460) (lf 12148170915) (lf 12148170915)) (node (lf 15101206735) (lf 8855419045659984740416) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 675621313871790100) (lf 811059) (lf 811059))) (node (node (lf 2214846493) (lf 837769595577647158) (lf 2214846493) (lf 2214846493)) (node (lf 12550824107) (lf 8265042159511796252716) (lf 12550824107) (lf 12550824107)) (node (lf 66526963769417) (lf 9150639022727563657306) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 6493992586751244533782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7453277327278972731424) (lf 1105927)) (node (lf 15637733513) (lf 1080981567373705302) (lf 15637733513) (lf 15637733513)) (node (lf 1646789) (lf 8634112153373526245428) (lf 1646789) (lf 1646789)) (node (lf 195719848542244) (lf 7453250292487068925960) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 5435957257) (lf 3424627) (lf 8191264187117543702566) (lf 5435957257)) (node (lf 7449468971) (lf 864790088797028380) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385788735498) (lf 8043681238323460374586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 675616915825278988) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1261056276323008520) (lf 819749693805658123) (lf 1044946176975650878) (lf 1261056276323008520)) (node (lf 12148170901) (lf 1080987063388209180) (lf 12148170901) (lf 12148170901)) (node (lf 5839151171) (lf 8486466154184659615816) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 8781370836397368541204) (lf 7986667575) (lf 7986667575))) (node (node (lf 123158188531856) (lf 1053942377691824182) (lf 123158188531856) (lf 123158188531856)) (node (lf 35738356244527) (lf 8486511174787770613804) (lf 35738356244527) (lf 35738356244527)) (node (lf 122060489244874) (lf 9150666053121420951658) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490073) (lf 909828289865531414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138699) (lf 3211601) (lf 7674755349754201849888) (lf 1138699)) (node (lf 1044936280432214152) (lf 1117012563684425818) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687948871) (lf 8043645207327418089526) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400238163494748198) (lf 7674701293364533772296) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 117656804573195) (lf 909820589123387434) (lf 1812111379)) (node (lf 35737416622125) (lf 1026920777309929500) (lf 35737416622125) (lf 35737416622125)) (node (lf 13557596300) (lf 9150566947541339553850) (lf 13557596300) (lf 13557596300)) (node (lf 16175194347) (lf 7453223273088327909388) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143888236557) (lf 1035922479140667403) (lf 1071984267951456326) (lf 18143888236557)) (node (lf 105015777091735) (lf 8043591158634331406380) (lf 105015777091735) (lf 105015777091735)) (node (lf 14094467220) (lf 9150639012831959007304) (lf 14094467220) (lf 14094467220)) (node (lf 136905775456441) (lf 1044931880505704468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 8486322028001467220020) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 7305577260705321746440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 1044946174291296278) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1071939182068957206) (lf 155653)) (node (lf 55528357404677) (lf 1116994971229945914) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819292319) (lf 7379535397975390371892) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 1044916486537379848) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155211) (lf 3359063) (lf 1044949473497317408) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 1035951068658057312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127007083520195) (lf 8855301946572114755638) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 882780299661443080) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 98965106622492) (lf 127555698294832) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 864793387331960860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 9150593969139103825978) (lf 6376005711) (lf 6376005711)) (node (lf 16175194319) (lf 828755799320117260) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 1116987273641295883) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617327796375) (lf 9150395803058917769260) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 8634058128869695373398) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577847519) (lf 1071957876316946452) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1204363) (lf 3473717) (lf 7305676349792728727578) (lf 1204363)) (node (lf 125905692565637) (lf 1080969472745799744) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953460897) (lf 8043681235024925491252) (lf 12953460897) (lf 12953460897)) (node (lf 123710025113761) (lf 7453178234893030866952) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385035) (lf 3490145) (lf 891802892078989348) (lf 385035)) (node (lf 1417261) (lf 1117018060974129252) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 8265123229802647207990) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257893) (lf 999873890375893000) (lf 15638257893) (lf 15638257893))) (node (node (lf 3691175955) (lf 117657073008668) (lf 936856486981271620) (lf 3691175955)) (node (lf 8855301943827497320592) (lf 1053947873035026460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714439) (lf 8043744292016778559552) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 1044946173620207628) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805829787) (lf 1008905281906409524) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 8486340038001930223660) (lf 16711688377) (lf 16711688377)) (node (lf 999917328870719638) (lf 8412724223781565628506) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 7453223284083444187168) (lf 9463472261)) (node (lf 127005875298467) (lf 981902375571374166) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235375299) (lf 8634058110177997701172) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 738665111585325064) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 3285391) (lf 127555698212902) (lf 1433759)) (node (lf 97318390243469) (lf 900814488306286620) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 9150620988537844842550) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076604459) (lf 7674512144379207122956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5972877333) (lf 128649974218763) (lf 122058139484248) (lf 5972877333)) (node (lf 12550824099) (lf 1080981565829988380) (lf 12550824099) (lf 12550824099)) (node (lf 14027399313) (lf 8855446067257749012544) (lf 14027399313) (lf 14027399313)) (node (lf 2023603) (lf 6272586620770541846548) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293661) (lf 963870381587218443) (lf 53330676293661) (lf 53330676293661)) (node (lf 102816351084699) (lf 8486466138791496826924) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087635) (lf 8634112177562782056544) (lf 6376087635) (lf 6376087635)) (node (lf 3162383) (lf 7453232285785140805654) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3342663) (lf 909828290536620064) (lf 1122439)) (node (lf 15637880997) (lf 1026940568519524359) (lf 15637880997) (lf 15637880997)) (node (lf 1876165) (lf 7379535399074901999670) (lf 1876165) (lf 1876165)) (node (lf 125909316706469) (lf 792708307113869320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715085) (lf 3375481) (lf 7453277332776530870314) (lf 10805715085)) (node (lf 11879702695) (lf 1026919677798285340) (lf 11879702695) (lf 11879702695)) (node (lf 15772377291) (lf 9150485882748046737466) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929895) (lf 828747003226963980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590831888008332066826) (lf 864785695783780396) (lf 1044943978355015748) (lf 85232590831888008332066826)) (node (lf 12148056213) (lf 1117018059967332380) (lf 12148056213) (lf 12148056213)) (node (lf 1728707) (lf 8634058121173113978952) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 828753600833699860) (lf 2023655) (lf 2023655))) (node (node (lf 3422871587) (lf 900822189115768890) (lf 3422871587) (lf 3422871587)) (node (lf 96111964126363120197550110) (lf 8855464070661142249516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794715) (lf 7231754255613330292744) (lf 794715) (lf 794715)) (node (lf 3293467) (lf 855766398478565398) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3309867) (lf 6272613645666841002010) (lf 286731)) (node (lf 10773348927598900822020) (lf 963875882433953856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926223028272) (lf 8486340042399976734772) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038159) (lf 6493929528659879837704) (lf 14967038159) (lf 14967038159))) (node (node (lf 1155085) (lf 3440987) (lf 7453232293481722200100) (lf 1155085)) (node (lf 102815948431523) (lf 1080987064931844192) (lf 102815948431523) (lf 102815948431523)) (node (lf 7896134315035445444742) (lf 8265042165009354391606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526567) (lf 7674737322161552801800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 100064886702108) (lf 7674737344151785357360) (lf 12013756563)) (node (lf 12953460911) (lf 1008908577555300380) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 9150611983537613340730) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7453277316283856453644) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10477894764999764770828) (lf 837768490630152203) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7010591510958326464662) (lf 7896026213243641315372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 8486511197877514797142) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730462) (lf 7453376399873705295892) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1597587) (lf 3522871) (lf 7453277323980437848090) (lf 1597587)) (node (lf 56628540137507) (lf 963880280480464968) (lf 56628540137507) (lf 56628540137507)) (node (lf 4765294659) (lf 8855337974269622157364) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 7305631303900850290696) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 127554355396644) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1080990363466727526) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460473106039095364) (lf 8855419040162426601526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136904835915977) (lf 5534689831825006821388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838921751) (lf 119856096296988) (lf 108863999901766) (lf 5838921751)) (node (lf 3557187619) (lf 981894675969933340) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192777) (lf 8634040102376557953088) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 5903633724897170210836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10671579287) (lf 1053941278180196404) (lf 10671579287) (lf 10671579287)) (node (lf 32439015923739) (lf 7379562415175108132908) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 6272613643467817746454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 7453232291282698944544) (lf 10000375941)) (node (lf 12416508069) (lf 1026938369496236043) (lf 12416508069) (lf 12416508069)) (node (lf 55530236715013) (lf 8486511179185817124916) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504007331) (lf 7453232278088559411208) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187857) (lf 3408241) (lf 7305793449980110340134) (lf 1187857)) (node (lf 1433647) (lf 1026915279751708700) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 7379562422871689527354) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1630361895557480490) (lf 8781316788803793485836) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214764553) (lf 136347495137287) (lf 7453367415764194721854) (lf 2214764553)) (node (lf 29140480991253) (lf 1035947767908483100) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 8855464081656258527296) (lf 132506252353737) (lf 132506252353737)) (node (lf 135255098540210) (lf 6125039689778361270292) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 123708011454623) (lf 1008906378532012043) (lf 123708011454623) (lf 123708011454623)) (node (lf 1532077) (lf 8265123224305089069100) (lf 1532077) (lf 1532077)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 765694405930991638) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3490121) (lf 1044939577892519968) (lf 1122313)) (node (lf 15637815433) (lf 1035947770391609434) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 8412553067204515938358) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 936849886690279432) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 11879456905) (lf 3473785) (lf 127555698245674) (lf 11879456905)) (node (lf 12819226795) (lf 1116991671687872540) (lf 12819226795) (lf 12819226795)) (node (lf 14027415749) (lf 8634040099078023069754) (lf 14027415749) (lf 14027415749)) (node (lf 61030076833871) (lf 6272613637970259607564) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 120409073868947) (lf 981879282806915083) (lf 1071964470836396100) (lf 120409073868947)) (node (lf 11437512784544503578662) (lf 1080992560946429980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 8486511190180933402696) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8781397857995132813332) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235063971) (lf 963872580610506763) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 6863008549512073887796) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7453376400973216923670) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 828752501724708890) (lf 1106053)) (node (lf 125905692565667) (lf 1008911876090232843) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575609) (lf 7896071253637961613364) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 7453160220494521352200) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887652997286160605194) (lf 3178845) (lf 792723700276658212) (lf 9887652997286160605194)) (node (lf 129204361715875) (lf 1117015860944044043) (lf 129204361715875) (lf 129204361715875)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1946329107) (lf 102263909990428) (lf 1044946176036126768) (lf 1946329107)) (node (lf 11879686289) (lf 1080966172666970140) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 7896107289032050409536) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 101164465717260) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228128799) (lf 900818890580885556) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 8486322023603420708908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 8486529212276024311894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135255903944894) (lf 909808494495481876) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1008916276754251848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13356277955) (lf 8412679166894570913844) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 8191075019440519381000) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433745) (lf 3359079) (lf 7453277330577507614758) (lf 1433745)) (node (lf 1351106279510409228) (lf 1080992562489983082) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128106595147973) (lf 8634085132875273601078) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 6124985642184786214924) (lf 16175145189) (lf 16175145189))) (node (node (lf 118209782210711) (lf 125351036682247) (lf 936859785516154954) (lf 118209782210711)) (node (lf 3691405331) (lf 1053952271081603100) (lf 3691405331) (lf 3691405331)) (node (lf 12396716473473078771728) (lf 8412697187890150195264) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 14966579351) (lf 1116991672963498036) (lf 14966579351) (lf 14966579351)) (node (lf 1414162721943142426) (lf 8855301941074556616748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 8855473103149164445786) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 720658409657204758) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 7453250305681208459296) (lf 13221666949)) (node (lf 11879637129) (lf 1035945571368353878) (lf 11879637129) (lf 11879637129)) (node (lf 1614019) (lf 8486529193584326639668) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3539313) (lf 891803991590617126) (lf 5435957261)) (node (lf 7449485359) (lf 1116987273641295900) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 8486367067296275890234) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 6272568601973985820684) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1261056276323024916) (lf 810742494416699403) (lf 7674755366246876266558) (lf 1261056276323024916)) (node (lf 169328347742228) (lf 1026943867054456860) (lf 169328347742228) (lf 169328347742228)) (node (lf 8855446076609906933904) (lf 8043744296414825070664) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 7453205263087864905748) (lf 8121147447) (lf 8121147447))) (node (node (lf 123158188531870) (lf 1035927978913873974) (lf 123158188531870) (lf 123158188531870)) (node (lf 105565599989932) (lf 8855419034664868462636) (lf 105565599989932) (lf 105565599989932)) (node (lf 122610245066907) (lf 9150666049822886068324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8191147084731138834454) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13490004101) (lf 3293515) (lf 7674737335355692335136) (lf 13490004101)) (node (lf 1044931881714614408) (lf 1080983766665396314) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630151028807) (lf 9150422830154240180278) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027202705) (lf 3219847) (lf 7453376411968333201450) (lf 14027202705)) (node (lf 16040583343) (lf 963870381587218460) (lf 16040583343) (lf 16040583343)) (node (lf 13960298692) (lf 8486484160886587736122) (lf 13960298692) (lf 13960298692)) (node (lf 13503521126143398363182) (lf 8191075021639542636556) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 981886983751221386) (lf 1026915282100977708) (lf 999907975236354118) (lf 981886983751221386)) (node (lf 101717107957927) (lf 7084360466799689891884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1720516) (lf 9150611991234194735176) (lf 1720516) (lf 1720516)) (node (lf 25233924214) (lf 765693306419363860) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013887651) (lf 1008908580172857402) (lf 12013887651) (lf 12013887651)) (node (lf 12953575599) (lf 8043600170231632674868) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393488019486) (lf 6493920521460625080328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 7674755344256643710998) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 7453232287984164061210) (lf 1597573)) (node (lf 15369347237) (lf 1035933476472012864) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389089) (lf 8486367063997741006900) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510288929) (lf 1044917586049024008) (lf 6510288929) (lf 6510288929))) (node (node (lf 774698310208405636) (lf 3277151) (lf 7453340379872779288612) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 1035953267949748324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8486466144289054965814) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1044946173351772168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147925139) (lf 109960223064092) (lf 909831590682116158) (lf 12147925139)) (node (lf 12953460881) (lf 981890277923356700) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 8486403099391829803072) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 882782498684698636) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6375596059) (lf 981883680853491719) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184567) (lf 7379535393577343860780) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 936830092259754004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 909811793030365210) (lf 2483134469)) (node (lf 12282290339) (lf 1053952273028038728) (lf 12282290339) (lf 12282290339)) (node (lf 13624729795) (lf 9150548929844295155764) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 7231862342004387381256) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695883) (lf 3391851) (lf 909828290939273254) (lf 1695883)) (node (lf 11611234469) (lf 810742494416699420) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 8634103147273783115830) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 7010429357724455305228) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870386419851398) (lf 126450682527755) (lf 1071967774337515594) (lf 963870386419851398)) (node (lf 12148170899) (lf 1008923970718318620) (lf 12148170899) (lf 12148170899)) (node (lf 16174948559) (lf 9150566950839874437184) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 1044917586854330388) (lf 679987) (lf 679987))) (node (node (lf 4362346527) (lf 864791193073483830) (lf 4362346527) (lf 4362346527)) (node (lf 12550758555) (lf 9150485875051465343020) (lf 12550758555) (lf 12550758555)) (node (lf 6510288969) (lf 9150666044325327929434) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 7453223278585886048278) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3211591) (lf 792721501253402656) (lf 73735)) (node (lf 12416589989) (lf 1117010364392734806) (lf 12416589989) (lf 12416589989)) (node (lf 15369576645) (lf 8855473082258443518004) (lf 15369576645) (lf 15369576645)) (node (lf 1603336999258325028) (lf 765686709349597192) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288604689) (lf 3473779) (lf 1044946175365038118) (lf 3288604689)) (node (lf 4228243495) (lf 900818886352863260) (lf 4228243495) (lf 4228243495)) (node (lf 14698537163) (lf 8265042167208377647162) (lf 14698537163) (lf 14698537163)) (node (lf 130857655943338) (lf 5903651734897633214476) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1269787) (lf 819749699509993516) (lf 936853182003937342) (lf 1269787)) (node (lf 99517816152213) (lf 1117015860944044060) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 9150548940839411433544) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 7231862348601457147924) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 1080963973643681803) (lf 1335331) (lf 1335331)) (node (lf 35738356244511) (lf 8634085127377715462188) (lf 35738356244511) (lf 35738356244511)) (node (lf 122060489244826) (lf 5460866824533992112136) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162395) (lf 101165136805910) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3244369) (lf 909815091565248544) (lf 106507)) (node (lf 1400875) (lf 1026943867054456839) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 855758701897170952) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812127763) (lf 136348502523915) (lf 1044946175633473578) (lf 1812127763)) (node (lf 62126769446959) (lf 1035927976698888220) (lf 62126769446959) (lf 62126769446959)) (node (lf 13960249484) (lf 8412724206189379584058) (lf 13960249484) (lf 13960249484)) (node (lf 132507192090831) (lf 738667310608580620) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214830107) (lf 1035922481624170540) (lf 127556905533514) (lf 2214830107)) (node (lf 101717107859607) (lf 8264952087519248678956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1605780) (lf 9150666034429723279432) (lf 1605780) (lf 1605780)) (node (lf 16712122600) (lf 8781442893991406600212) (lf 16712122600) (lf 16712122600))) (node (node (lf 29140078338083) (lf 1035930175722176523) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325111) (lf 8633895980591412068404) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 7453151213295266594824) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 936831191771381782) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 1044957169407737878) (lf 286725)) (node (lf 55528894275589) (lf 1116994970222805003) (lf 55528894275589) (lf 55528894275589)) (node (lf 7084410014100092207262) (lf 8043618184630142189620) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 5682272789415183171592) (lf 14967070935) (lf 14967070935))) (node (node (lf 1269899) (lf 3490135) (lf 999887084515426336) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1035951066443415563) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007486189767) (lf 9150449851752004452406) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 98959536390155) (lf 7453340386469849055280) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 900822184887795740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 8486529196882861523002) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 7453250294686092181516) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214830101) (lf 1116987274916986924) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 6863008545114027376684) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577847487) (lf 7453340371076686266388) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1335435) (lf 3506485) (lf 7453250302382673575962) (lf 1335435)) (node (lf 125906229436549) (lf 1080969473014235200) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 8265042163909842763828) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101313232) (lf 693629115311538184) (lf 15101313232) (lf 15101313232))) (node (node (lf 647179) (lf 3514795) (lf 909817290588504100) (lf 647179)) (node (lf 26941055131685) (lf 1117018059967332363) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 8412697182392592056374) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 127552476348424) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5838659603) (lf 119852807454727) (lf 107764488273988) (lf 5838659603)) (node (lf 1466419) (lf 1080969471201902620) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8265105220901695832128) (lf 16040845519) (lf 16040845519)) (node (lf 132506789224625) (lf 936825694213242892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805829783) (lf 1026919677798285323) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120780468) (lf 8633913990591875072044) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553951382) (lf 8486511200076538052698) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 828747003898052630) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 738678305724858400) (lf 10000343173)) (node (lf 127005875364007) (lf 981902375839809622) (lf 127005875364007) (lf 127005875364007)) (node (lf 8338874188302428700867) (lf 8855419039062914973748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 3309935) (lf 1071957877524906022) (lf 1695903)) (node (lf 11879686285) (lf 963864884028997660) (lf 11879686285) (lf 11879686285)) (node (lf 1044949476249747652) (lf 8855491097756464660534) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630363545429098570) (lf 666609716570521612) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214780937) (lf 128652189450268) (lf 15570763864) (lf 2214780937)) (node (lf 12550824083) (lf 1117010363385823260) (lf 12550824083) (lf 12550824083)) (node (lf 16175079633) (lf 9150593972437638709312) (lf 16175079633) (lf 16175079633)) (node (lf 1859795) (lf 6493947549655459119124) (lf 1859795) (lf 1859795))) (node (node (lf 4362346513) (lf 981884780365135883) (lf 4362346513) (lf 4362346513)) (node (lf 855786745484361882) (lf 8634040091381441675308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376087627) (lf 9150621011627589025888) (lf 6376087627) (lf 6376087627)) (node (lf 3211535) (lf 747680007421476886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3408201) (lf 101165807894560) (lf 1237127)) (node (lf 15637717129) (lf 1026940568519524363) (lf 15637717129) (lf 15637717129)) (node (lf 1613957) (lf 7896044233139708969014) (lf 1613957) (lf 1613957)) (node (lf 128108474179749) (lf 882806691161735176) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3408249) (lf 792726998811541546) (lf 11879456909)) (node (lf 12819243183) (lf 1035926877187244060) (lf 12819243183) (lf 12819243183)) (node (lf 129207314800843) (lf 8043744288718243676218) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929871) (lf 7305604284502109274124) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590957989897410068490) (lf 900814492534374444) (lf 936856480538820676) (lf 85232590957989897410068490)) (node (lf 828761849185206420) (lf 1053968763756265500) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 8855419050058031251528) (lf 1728659) (lf 1728659)) (node (lf 2023639) (lf 7231871355800711905300) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 900822189384204346) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 9150611975841031946284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 745501) (lf 7305541231908302716936) (lf 745501) (lf 745501)) (node (lf 3391773) (lf 7453367393773962166294) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 6493974574551758274586) (lf 548875)) (node (lf 11611185315) (lf 981890280943468608) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028256) (lf 8633913994989921583156) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967038111) (lf 828744803935240200) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 7453250307880231714852) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1080987063388209163) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486430125394151096454) (lf 8412616117599299239990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 891787498916200456) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161240211) (lf 102258473926663) (lf 891809489148756016) (lf 14161240211)) (node (lf 16174686383) (lf 1026922976333217820) (lf 16174686383) (lf 16174686383)) (node (lf 6375989319) (lf 8634112156672061128762) (lf 6375989319) (lf 6375989319)) (node (lf 16040943823) (lf 792710506137124876) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302559) (lf 837768496066019380) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 8043600165833586163756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 8634085150467459645526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730430) (lf 891794095985967124) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1597603) (lf 3359035) (lf 909828290133966874) (lf 1597603)) (node (lf 56628540203047) (lf 963880280748900424) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730115) (lf 9150485879449511854132) (lf 5033730115) (lf 5033730115)) (node (lf 15101198496) (lf 7453205256490795139080) (lf 15101198496) (lf 15101198496))) (node (node (lf 1187979) (lf 3457381) (lf 828755801064947750) (lf 1187979)) (node (lf 1351106279510458404) (lf 1080990361923141643) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12101460469257547055112) (lf 9150566945342316298294) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712016103) (lf 5682263784414951669772) (lf 16712016103) (lf 16712016103))) (node (node (lf 47832447049751) (lf 123154362794012) (lf 999907981276201030) (lf 47832447049751)) (node (lf 3557187603) (lf 1008916274136809500) (lf 3557187603) (lf 3557187603)) (node (lf 62127843385361) (lf 8855401031261475225664) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367650955440) (lf 6051207677487115059220) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12819095707) (lf 1080962874132037643) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629418) (lf 8043645201829859950636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348809) (lf 8486529214475047567450) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 828750302432985110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 747685504979615776) (lf 11074117765)) (node (lf 11208532105) (lf 1026938372113596502) (lf 11208532105) (lf 11208532105)) (node (lf 1459205866317692932) (lf 8634085131775761973300) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15772442819) (lf 7674593206973476683784) (lf 15772442819) (lf 15772442819))) (node (node (lf 1140957193) (lf 3441009) (lf 882796792335859750) (lf 1140957193)) (node (lf 3288719403) (lf 1035922479140667420) (lf 3288719403) (lf 3288719403)) (node (lf 1044949476249747592) (lf 7896071256936496496698) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13355938164155175485482) (lf 5682272791614206427148) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972959253) (lf 136348502523932) (lf 7453376422963449479230) (lf 5972959253)) (node (lf 169328347856932) (lf 1053962166686400540) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 9150611986836148224064) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 6272613642368306118676) (lf 2023543) (lf 2023543))) (node (node (lf 123708011454609) (lf 1008906381418037302) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581237) (lf 8412697176895033917484) (lf 1581237) (lf 1581237)) (node (lf 50033349713947) (lf 9150621013826612281444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4899020805) (lf 3162443) (lf 7453367399271520305184) (lf 4899020805)) (node (lf 15637880969) (lf 1053962166686400523) (lf 15637880969) (lf 15637880969)) (node (lf 47833655337027) (lf 8486340043499488362550) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909249589412) (lf 101164197281800) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940553) (lf 3506553) (lf 7453340383171314171946) (lf 14026940553)) (node (lf 16040452267) (lf 837769590141796380) (lf 16040452267) (lf 16040452267)) (node (lf 14027415693) (lf 8855401027962940342330) (lf 14027415693) (lf 14027415693)) (node (lf 61030076833839) (lf 7305631306099873546252) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 837756402512576650) (lf 981879286095626284) (lf 936857580050448454) (lf 837756402512576650)) (node (lf 11437512784544503578646) (lf 1117021358502264860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 8634085142770878251080) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 828755799856988180) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476983971) (lf 963872584167505978) (lf 11476983971) (lf 11476983971)) (node (lf 12953575611) (lf 7084369478396991160372) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 5903624711100845686792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 7674737329858134196246) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 7453223280784909303834) (lf 1138821)) (node (lf 125906229436579) (lf 1008911878976176192) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575601) (lf 8043645206227906461748) (lf 12953575601) (lf 12953575601)) (node (lf 53332690018337) (lf 7674521149379438624776) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9731940485) (lf 3195229) (lf 909828290805055524) (lf 9731940485)) (node (lf 129205167055019) (lf 1117015862219309152) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 8043744286519220420662) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 7674755336560062316552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3556941843) (lf 105557411463179) (lf 936845485422542896) (lf 3556941843)) (node (lf 16174686381) (lf 1116994970222805020) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 8043681241621995257920) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 127555697999884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6375612447) (lf 900818886352863243) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 8633895976193365557292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8855464093750886432854) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 8191264177221939052564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7453376403172240179226) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1008916277022687304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713411) (lf 8486466143189543338036) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 1044923083607244808) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695889) (lf 3408231) (lf 855785095410728998) (lf 1695889)) (node (lf 97318390292645) (lf 1080992560946429963) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 8855446061760190873654) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 6272559594774731063308) (lf 16712016101) (lf 16712016101))) (node (node (lf 819742003734659206) (lf 125351036682251) (lf 111063023157322) (lf 819742003734659206)) (node (lf 12282405043) (lf 1080973869248479260) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 8486484164185122619456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 7305586274501646270484) (lf 974899) (lf 974899))) (node (node (lf 14966841503) (lf 837769595309211702) (lf 14966841503) (lf 14966841503)) (node (lf 12819325099) (lf 7896107278036934131756) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 9150621008329054142554) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 1044923084546768918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 765699903489130528) (lf 13221798021)) (node (lf 15637815463) (lf 1053959969609433174) (lf 15637815463) (lf 15637815463)) (node (lf 15369543875) (lf 8634103146174271488052) (lf 15369543875) (lf 15369543875)) (node (lf 55531981545509) (lf 7231889363602151653384) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731785) (lf 3359091) (lf 7674755353052736733222) (lf 2214731785)) (node (lf 3154468903) (lf 819754091852234780) (lf 3154468903) (lf 3154468903)) (node (lf 12175328513094792527882) (lf 9150449853951027707962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 6493929530858903093260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1261056275651919880) (lf 810742500255236140) (lf 909831584239665214) (lf 1261056275651919880)) (node (lf 12416622771) (lf 1035951066443415580) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 720657310145576980) (lf 7986798679) (lf 7986798679))) (node (node (lf 1008911880453079184) (lf 1053942377423388726) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 9150639029324633423974) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1044931880639922198) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490069641) (lf 3342667) (lf 891800693055733792) (lf 13490069641)) (node (lf 1044936279761125512) (lf 1117012563415990362) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630687899719) (lf 7379562420672666271798) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 7305766411889671651336) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 891806190613872682) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 981884780365135900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362766885004) (lf 8634058113476532584506) (lf 114362766885004) (lf 114362766885004)) (node (lf 13503516619794991923246) (lf 6272631652368769122316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618172539877081226) (lf 1026915279751708683) (lf 127556637098054) (lf 8043618172539877081226)) (node (lf 101717107957911) (lf 7379508371979579588652) (lf 101717107957911) (lf 101717107957911)) (node (lf 1720468) (lf 8634112164368642523208) (lf 1720468) (lf 1720468)) (node (lf 206716307161176) (lf 7231916391796985692180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15235113123) (lf 1008908580441292858) (lf 15235113123) (lf 15235113123)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 828743704423596040) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326245) (lf 909809594007109654) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 747682206444732442) (lf 1204359)) (node (lf 12148056197) (lf 1035933474257109003) (lf 12148056197) (lf 12148056197)) (node (lf 106115691323553) (lf 8633941016587685855284) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510223393) (lf 6125012661583527231496) (lf 6510223393) (lf 6510223393))) (node (node (lf 139275) (lf 3318163) (lf 7305793448880598712356) (lf 139275)) (node (lf 8633913991695816810634) (lf 1053967664244621323) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 8634040096878999814198) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 936823495189987336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147925125) (lf 109955994845195) (lf 104465953390654) (lf 12147925125)) (node (lf 16174817457) (lf 1008911876090232860) (lf 16174817457) (lf 16174817457)) (node (lf 14966972619) (lf 8633977051981774651456) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 7453376395475658784780) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 4228112407) (lf 981883680853491723) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 7896044227642150830124) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 9150621006130030886998) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 999880487445659668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 1044946174559731738) (lf 4630618117)) (node (lf 15503515811) (lf 1080973870792310856) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 8265123228703135580212) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 7305649318299359805448) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302663) (lf 3441003) (lf 936849888703545382) (lf 1302663)) (node (lf 95119232770189) (lf 819749693805658140) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 8855464076158700388406) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 7231790286609372577804) (lf 16712016073) (lf 16712016073))) (node (node (lf 7896026205551422750854) (lf 126453166161948) (lf 114361558040656) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 1026938369496236060) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 8412724209487914467392) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 8781325800401094754324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214830097) (lf 900819990092513334) (lf 2214830097) (lf 2214830097)) (node (lf 105015911276715) (lf 8043744281021662281772) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 8634103170363527299168) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 738672808166719510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3227975) (lf 8781442900588476366880) (lf 188423)) (node (lf 11879620745) (lf 1008926169741606919) (lf 11879620745) (lf 11879620745)) (node (lf 15369576645) (lf 8855491096656953032756) (lf 15369576645) (lf 15369576645)) (node (lf 1603336999258325028) (lf 7231916385199915925512) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436088337) (lf 3506547) (lf 936839987864404006) (lf 5436088337)) (node (lf 7449468967) (lf 963869282075574300) (lf 7449468967) (lf 7449468967)) (node (lf 15772278987) (lf 8412616119798322495546) (lf 15772278987) (lf 15772278987)) (node (lf 129207784521898) (lf 6051225687487578062860) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 50031738724379) (lf 837764092583575563) (lf 127556100227134) (lf 50031738724379)) (node (lf 12416622757) (lf 1035953265466703900) (lf 12416622757) (lf 12416622757)) (node (lf 6107586627) (lf 8265123239698251857992) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 7453223277486374420500) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1080963975456096310) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211759) (lf 8855446056262632734764) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489179290) (lf 6051162634893771505672) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163)))) (node (node (node (lf 221195) (lf 3260753) (lf 8191264183819008819232) (lf 221195)) (node (lf 58827831877675) (lf 1026943869403299936) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 8412580088802280210486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 8191210127429340741640) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 94567060045852) (lf 127554758049834) (lf 10134659219)) (node (lf 35737416605713) (lf 1053942375476805660) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15944730714125) (lf 1053936879865249836) (lf 127557308186704) (lf 15944730714125)) (node (lf 135802102669479) (lf 8412526040109193527340) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 136905708339384) (lf 891813891221798932) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 55528357404707) (lf 1053944574500093963) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325103) (lf 8855256909476329340980) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 7674512142180183867400) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 1044949472826228758) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3641d581e300660aa414392fd901a4b0e44f87c10125210644f8840907b0b74030819b258620f491852b7a56e200297dc2dd03360eac91883eb107b1ff4471883ca5f342f497bc36b1fb521de4228876a5eb150c27a47dd91e61f7294dc01325362002979c1a701954bc6355872aa5134a24143519d81124672113c04b044d4bbe0308232a5db038428280ac8f971f2c056526181a24982975c0f525d31464065524fa49e024a186c30d01954b9e18780caa5cb490c3d852e391aa21444278412a5c31f7c42e52df88664b6605692d90f8d4b76042808b09f1494692880aca5b70b5c918487191ea21c23e2c05d015a1f1447987b100e6001c42d431b8636032a96cc8f510e21352275c08b09d54b5e43c8530a5ab129c29845338e3614ca969c2a9259d4b4607384fca5934b2427552cf8066024a965c50100ba10cc96552cd80ba4b2e250847ea593008c06547cf8f9e02b2963c0ad0f8a23cc3d88072a58b058c2f38166a567186495952358f8a02b242dd2350465214e42d88f310a6113a95fd2bf0159236647b88d90e7d4a869508800a5870eac1f252c18c3214da928d251046d4afe3e5883f918a20fa3e9c7d30fc148fe00980ad247e1e6a95ec89f10194916044924490af238c42b52bb81fe4a32432c84510c94ae642092b7913e1f92927d24f01594ad63e380aca34302b48d08530a56702b429b91a1a3421f12958d29d08254abe94187be85030eac14052ad81020a02418c8f710614aae462880aa553220c42287c2a54f0a0c952c08f25472034950c89f0f814a7e04280e7058a49aa94ec8e910951e863d08882a537227c3cf488b91ee222a474c8eb11d11f363e680aca4cf05041a851d186560d42402c80523a20c12423c1e324ce48c2417c40d108e20ba94cd213069d4a5e2a3872ca52b0cac1a7529381ca492a948c51b01954a3e07187f8a45302cc05c9228a51b019c0d9837b026d4a2e20e80eb03a149fe195927ea51302b491f8806a50f23cc402528591c61ff2941c8e30f69494e02f80ad24a604c2940c819061149fe1a781f3076149f647c882ea4f710dc27e527980fa0ab40495277869e49d69098774a4e715040ec5271900e495418351c7808e471a90ad2150ee91ef647a87bca45748ac183526f8cb648e639f9239115149b62248574a4d7013c04e5269810201840f1925b24cf0a0c3fd926591ea201a928d2510ff9498e030925aa4c306440bd925f815a0244927c7c511e61eea3fcc085008a02723d2cacf15ce080c5af47a1815a1e943e747998ff220043cc87a10f62218c92747c98f9202b2927d24f00e5217e471885ea4bb200444f8862a4b7078c11952598866162c2415257811e0c143de925591ea206a3e9c8e30fa5494e3e9925191c61f2240ec7a11039493e004847ea49b115c334524b810a48a2924c8c50fc548ee91d87f8a48f23cc3fc47df91ea1f7a922c1e90545490e479885aa48302b43ef923f91ea1f1a0b9c08702e548f607f81368fab1f5446287fea47723cc3d8523991f2235a919c089246546e604591b8a46f1e8440048bd91ee22f291ac801015a1e843e6523385da0a7a0bbc08702ed48c60f1823082ef041c0bb522f8d7219a2916c305245702b440c88f30f8948a6026809c91a30e7c3bf47a98f522342913c4650cd1489629484f4a447021c0bb52218a46189a8fdc5410e5120b6380878e8f5b1eb441641f3a3f620ba0f8c1f103e61d3290fc6ad0ef9487622484fca4371d443b951f3a3e620ba90cc32b242f1ddc90ac3512427239c410c8f7104122162b1920a8f4f23a43d3884b08191ebe44287af11ca1dda908c2f90819483e3ab84770b1d48362b18576a417116c2ba520982260d42903c1130aed481635d877e8f071afc3c1520383da00c2423c7af108d48060e4840ea3ff103c1b791fd908e20ae47c882a9047208c20787a7109547ee47c881ea3f30ca41a851f7825a0dba46dc8db0e7d47d62a5872c8fb71d743c747ab8f561f6a444c8f9111147ce47c88e48d4f1a9c3be51f191f222128f7d1eb0e9947b6475882286230c8c18880caa3d700ac0168652a3d307dc177829ca3cf1d6c2d9812d0b214796176829aa3c70c0c0e38412a3c30bac14e51df88ca13d28eec4e509e93c7678e82ad2215476e0f482bd053547662ce85970221475e1ae810302414756045851d087a13aa8e9c0ff024147464798818a39f148c0da859d0c21473605b80c703a5472e24f8e92a39301ac247876b0919471e03280eb00f1471643091c3918a1f528e0c48f237f19fc344874ca37b02f4061803083db07ac0f6874c8b4b1dac2d2806b0a3a123a8ddc06b0a3a12328dcc51f09d546de1b18120a36b01ac3be875f0ec212528d9c0eb034e07428d8c527019546be3a087470b4d46b60d58610a3571d9c6c9489991e622620edc0b1017e075a0eac1db016607528d4c75d0f01469e31285190aa9469621291a381e20c928d0c8f310f116ae3ae87650d8113062d587430b4912ce28b806b096610d4247422780ca03bc2608078842f089c10b8030a33f1d542df8776a33b0bbc14f519b83de0a6a8ccc7750cb6465e47388ab91ee22aa2a7c53f0a9e032a8cac7530b721dda8c9c10f02e146463aa8776a31f15942b38030a31b0c04390518b86620f641d7518983de0bac124518786020aba8c2c4770959) (ReplayFast.packedGroup 6 0x149988e5a800b01fc16983ab03c60a1c406889f0f82001406c807f25a63bc40a98f22800b0b4c71780051bd13e3603f82d3216239348268f03075603640bd803305524a9223cc4791cb648f478fcf730ffb054487d4479a47a069c1698067010211e47a4901d1c4a3ba401a806103c6036415482831012201c40688e311ea227c3fe881b0f8248c4182808f022a0f8409b802d265911e691e81a705a6019c0cd83ab266e04dc16980810756078c143880711ea1f1c40488e30ffa1ed43ce8061033600b407c930726720364056925b09fe19cc7c6817f006a004c0398479092e123c78f4f8d8ce613fc7618033002601cc23c8497091e3e3299ccdfd02fe37a299bc0811e063da415480fb02fe0a149558162a47b069c837c0672479166e119859b205a42d4872807f03360eac16e81e3050e203444f87e522024cbc82d933320de3de299ac15322254cce03f80fb02f2058a2cdd2bf0466166c72d932f266341fc82a530b8c9e00c283fc15321f541ee38882f6a0e7209440ac8d31029166e95f823326624ccc2cd8e25202205347a4902f20df03fc0268e8b86c204822cdc1e300c20204169806703360eac1438809100e238c47a87b50ffa1f1c41d9335261603fc09b813b036a166c06c80ad24b619cc745840b20fe4bb4287907b20e612cc83e906f1d3700e425480729d17066c16983e68b3706d40cd82d31c5e3a6c06e92ed015a3a5c2878e8b0b3613cc2ba533585a602040f183ab050e201c47a87c71012238c3fe87b50f3a066c03080fb260e05e471780d9006a02b492d801300e613fc339842b08e2125c2479072a6170b4c04081e307560a1c40388f51076066c9858f54a6670b4c0338e4d203a41340cd83ab081605347b480ff026e02cc99988f5100e3fe2999c83b07cd4cc6119932f834e019c09b8019034e4caa996c1e300c20204404880711c623d43ce87b50ffa1f1c009807324b602b423884970ce613fc2479036a6570394042809d26530f440e8531181ca0214164809ca57f4afc988532780ce069c09b532580fe03e407f816302fe3de2988d101222b09bc88a52bf84664c4495f9308a647098c84747f9808a038c3fc932187a6048298dc10b0aed4c5e3b0877ca57f0b4c04081e3257e4c5c98d8ee920220aa498cc283100e23d440d9318a637078c169931b1e224194002c0d3055205ec002531f85523c4298dc1e326360aa4153931d84c63bea98dc2d301020eac143880711ea206c40488e30fea4c6477880d3000a05fc98d80471ea9001604083ab050e203444f87c1260e0014047531985a64c6298dcef102fe3d5407f812106960d8c822803d04114c5e98d902f03c602041698263202e0a9c98b8282a637078c04082d307560a1c07187f9054a4c5c40388f510360b4c832931981ba102c1825317900e23d440d826f262e0374840531785a60c142059080a57f078c04082d300ce03ac0d3813701f203fc95f93171dd2034c1548283100e23d440d92ff06094c5e0f182d3260e46cc2118f1102fe3e0298ac2a9054e3bea989c26f207d4c1e040819b07564c1c0b1531185a642c480e83ab2622413420580dd07560b4c85e808104c642340f082a7100a0a1a92ad255100d4c460408067034e04dc07f8f69257e3c0c06982a9007605fc952d2a505094afe07591b307a21fe2119c233257e4b0a84ec2a704c64272987d09d04c64472961d11d04de456a95fd2bf205a42d48728fd121b701fc0cd83ab05ba078c1b5930d050d435e847826321d12006069806103be0ab401e823125862002868c2d3216240747e28f030102066c1d5805f01fa034c1548285100e203447a889f0f8e206c3f280ad02c605ec0bf904d1ed203ac8e38305081207440d590db25da143c86b84bb21a14afe93592bf261343a497ec26f21f94afe16992bf1f520dac0f1808100c248c43fe88e310120a0c15392c5a02e098c81752bf83c6020416983ab050e202447187fd00c20b4c91892f906d609bc7fd526ba17a09bc86e4233846639e4423c8471fc5436601791df0451211e0a591568fc701fc9844233908e08cc85a90b11c9a40747e280810756066c07e87e325893fe60408085050e0a140f082a524d642323f1c3ab01020b4c3f188c510160a141528ff9028e41327fcd29302863da27f6c14b21b117c62f881310fae3f9e42083ea8be317c495f83ea8467211c03082dd25fa0dac7d48fd11c2a3f2c03f819b0756078c1438809100e238c47a87b50ffa1f1c41d82330ce63f9c7fc8fed1f664c2e20583e69fdb066c07281ab1fda4bfe20481d09fdb0b741f34fe781b202b4976850f1fea3fb42598fe7007201cc2548ff6a5fb0b74030930b1c4a409c7d4808103c6051c91890110ffa050c4718f4910124a4c1528282908f4bf442392ff216a42c4726901d1e060b4c04083ab01b20aa4142880d113e1f0496752ff86d64bfc7d44847a5fa211c97e807f03364c2c85a90b11e060b4c1d582a9050a4c3640388f510760faa24ac06b09294c2e16e806100fe4c2c1d581e3050e202447187fd24614c2e9828fcaa5fb4324883903521de39e478c82d100fe078c06c803305524bf41414847a03a40b4774902700c20b7403e82a9108d4c260b39307a5560a1a982ce5b2607052c87d53018df61e4a955d2ab0fc54bfe03f82dd06d63f4470a8fcb1db2)) (q (ReplayFast.packedGroup 6 0x4a8c1414f0381020a9c0f087c69003200485e8f031fce423413290dc9fcf034c15482cf046f00f40f08283257a1f0411b4439887610e43a648f9833a21ba400d0bd000a1ffe20e80e50ffb06a40e846658ece18043c641dd8fea2022002c0051fce077481690e5220e078c16c83e987560e561b490c886ef05fc47541dd87d23f9c0ee839521de43a482a837720fe396a1bbcf0720aa102c813817b26460b44069803d055a23e20eec0051fce0e5481383e91e0e1ffc87783691002396c874803301a607743fd87bd06ee423c868809086ef00cc06987fb0f7a0ab411bc183011d07761bb83810066069c069819b00fe0b440308369046208dc0ee81df211e43443fe8f7301fe0d8c02981390ac21d3492f81a70272158487a82a5045219942ba50f58ce600cc069808f0f7e1f04941881d00e60c1c23a852b0aea43d425990f8a1af1ef404850d182fe3fb47b94801a1ae034c16881df055a08c49238819060a10248d947ff871a3f2c1b4807f10024c123cfc06104621ffc91b91c30f6e1f3409884ff0afe01cc3cf849708e610ac24690f490030b441318801211d3fb607f9156872b3f9c0f182d107d200141b483951dd20aa414187b590124a148ac439583c60b441ca828705060eac1548f1887d33f9c002836921a23fb41f48e5b26621ed40d38f1f20d7013499547b5a6063f2a1f4cfe71fda00148c983e91cf21ed4835483b850e499441d43e983c60b441b491590ff61ffc932883f050e0eac808840b032a0fa28cdc76f071d464e0f182d106d2464c73c91590ff6499414182a5252611e623c8f86a3270da40f182d122b21fec932828705060eac1528e25252643667a48151207923ae07d88ea9fdb3f9c00283691fda4346883902d21ca0b641d581e321930a1c1cac809250a08c21c6c38d0e8a0e527f6cfed26113fe692e847e9fdb3f9c168800506d2078c8ac87fb24ca0a1c14182a725860eac9624fe7800a0da480e90c9216242d41d582d91fce3c0c15480d3050a202c95e883f0f824624204840b209a3fb44648e4c9fdb46cc8684fe7a03a43240cd90b105b20eac85a800506d202149358e4d1fda3f140338fe7209a102c1f2814d10763da4932804d01fe0a1c14281dd03c20a94018908d1ff203a486c836321793f9e80e8fed1f8a069c0cd83ab01ca0b640e88ff90812202c41f83e48fcb3f9c3f245f1834617c23e3c2cf0f8d436600e90d891f301f492b48f780fa493a42dc06110b523d6030925091e701ac8e0479980c61e622d2c5a50b4d23ae16c930691c7018497d428181020a02470c0db25a9237e28292c091bb144c2fb48db8a164962469c5032599232603e92ce918f0b5c93448c58956472a039c05d00e5058e03f816284630184118409380fa024a141c0810505059603f816482cf01fc0b3447f80c611fa047c07d011d135e04184d688fb018c23e448380c6120a240c063090108d603082348473018411c423780c208da098c05f0261135604184d489b3020c26c409180fa024204ac07d01290a1e040828689b7020c26d428581020a1245cc8eb11b522b647588b890d323ac43448a791d622b2408c8f710211f9e47b87e68f3b238c3ce47f591c61fd2437c8f324691e5e479879690a323cc437484f90a2213a41cc851107120a64288828902f214440b48a5914e2292448c8a71121221e453888690db229c43648c191a6230245dc8d3117521ae469886a915f234c457489591f2225245ac8f91169211642288c8914321144504883908a220a42cc84510b1227e44f88c6913b231444e47ed918a1fb23d1c8f50f451e6e47a879a90ab23d442a47f391ea1fca39fc8e10e7d235e46f873e912f237439f489591ae1cfa2f5c8950bd51e8e44b85ea80271e8c009479f8f3e004a3cec79d00251e6e3cd80128f2f1e5c00951898756066c16c83e4a2b3018496d515786c6014c090515583224cca8a7c1a9251545363b08780a1f702248f4509d8112478281ac08923c93e3602991d69d3702248ed480d81e6469a124c06904910a8e04482a28537022414d429d81120a7214fc089053d201e044919a85430224150448f80d6123a09bc067026d04f6033813c827f019c09f407980ca01e204ec085013904ee033813a8273019c09c4805810e464a0b8c08702e105be043816e82eb021c0ba449180d61242249c06b09251236035848c8d4f1d7c353459b887a46ea119c069231102b617a9290800b08cc00290c9220e40d487782d100fe078c2cd906b01ba02b478c82a902f60a0c406889f0f82023c019803d261e39e2056d1070b3641ac81a819121de01fc7c68e79029a02b47c347c7900a0a0a056c0ff01ba019c09b81b522b202b415292288f6b054c8ab40ad83c60b44030828324d22024403867311c623d43da87c7015a4bb42879155229e12cc8a68e9b22ad3e362cd8f8d1f0e41ac0a791569f1b011403380e300f2441c83580dd206a064487781e300fe0b4403080ff026e06d48ac8f8d0f8e23d44038283213a44727c6c0ad25da143c8aa84bb229d166e87781e3206a01fc88382d1247a3e1c9978f1901a60aa401d817f254d11e60a89156800b08cc95f859b000a40b473190b521ca3c3403f819b05ba0eac0f18287101a227c3f29325264e4cd482d400585a611e4002901d1dd2409c808807d0552078c98c40059f1a) (q (ReplayFast.packedGroup 6 0x109c0e8511582fe0242889c1e3107a0da4788923d06ef0ddc7c0441b9c2a39ac95d841b1bfa0ea407d9230a203190c334441b83660b9c20d837b080d43e637d86dca1eb43d4712502f884e40ba87ac269205d439697c9158a1bb001485ac26904da44ea849c313251d41fe03392f29fc7066c0cc8fe2a05b170c0b34fd18812109c8c48369247a4be27c9c1b7080d3de61d5819b02c53c3685e800504d64372781c2e7036e4baa31ec1b70c7907760f0828303ba082a731c6490dbd235e2b0920a9003188429846fd885a11f21d6c6fd019500161d68005220102b60d98067015900161d6800521d118f617a91b0811f190c36f4005875a40bc40081e305a200141548283257a1f04069808f02f60252002c3ad205e0eb4788808f075a0014735855f82a644da25dc52309190016042808f0322037440082d1075a0014071804500f2157c31e8065010201847ed81b301fe04dc1b49159246e1f3427f80cb05ea44f42838511226a12ec894463d829244da1d6c005075a18f487288d720b63c0c7c98e629e073c3485a82d7205a416c0bd80d11e06098c8494f03855641fa46bd14f1cc6235c7bc92bb1fa2052c88948d782a2444a31ec3ad000a200416888d70c7a409c77481e31e063d2495d8fa926263f9e0a38e249e0703740c2803b1fcd18f631e8f03029a051c7b992bb1f9541ae19583ae9e070b440f18f03006641aa781c14d1d864aec0a38ed88c7b18f497e8e5a8c7b078c06e82d10c7a3c0c6f4463d83c60374168863d1e070aa40bd8283257a1f0404a463da63a03740fd8f03038218f2835c0dd02f63f9e1548fe691af200416883ad000a235c8138ee92022078c15480d305064af43e0914f1192389246bc005011e41548a78e5b26063f2c95d8f1e9003407440090b0875b001446b83ad1cc61ffc7c9905a9feb145c2464f9b869e2084424840c9f2705340a38f7925763f421d6c8d7000a0eb472d8f931ee64aec7e58f9b028e41527cdc1a920d53e6631281d69f271ffc0a69054875b3e4c07488d7000a3e6c7cc8f9301d20eb47cd4f939f26039446b80051fea3e647c980e51fea0eb600283ad21ea4aec0a981471fed3fd604790109f27235c0028f9b1f263e66712814d1e924aec0a38fa89f273e6c7c980051f320eb27dec1471e713e660c880dd03c601847cc90f52576051c7fa90f904ca3ef287cc2cf01020a9c01b8283211a20249329283256a14ac0394f999f324aec0a38ffa9f3305347cc50f5829a054c7ca4f9b800a023c8dd90109f27200480e48d791ae44527afc58b0261235e97e931300da0eb22afc04500f2157c262913a8abf011404780dd032220040f18061059e020446b8065010a023c002855f0ff3053c89b43ad800a200404783ad25761fe470a8e4182923a6246bc7cd257a39022afc4ff1f2614142838f971f3606dc46b43ad83c60b3c1d68283054e157c7af50a7a1f2101a2afc2630abd0eb61d68f5f9bfa053c74c43ad87ae09bc13183ad0abf3d7c0a790a6875b0b3c404928524c6078c1188759101649243fa80dd0322018404082a71e0607047cc80fb028245540208165075a082c3ce836f0c66157c39f4fb38dbe190c32882289de310d424a408f9002078c167808f01b23ecc87a924f1de143d67d9808f1002001487a80b501b2078c16792351e22493e1548283257a1f044645235a4ae06a406c82cf083a4aec92787bb24a248d292bc1e3059e496478882a924ae4a1c141525983520b3c20e924f24ae3c8e76181511e45495e3dd80d924a30aa4464524f83c6491c9438231050e0da41d48406a46b3b648ebc14b1e4543d60478fb3000a06a440091bb03a203640f1808121e93ece8eb906523ae001404792351eaa4aec7d9814b20f948d60a8907ca463058c9558286a3af023c06c880103c6020400281a901ca1ffc8f49293054a475a8f4cf8102a244da8f2c1ed0451413682691db828605447fb51a7a50601ca826d04d1e71238643c88e0a09b052c7ca4fc58a4a3c9621a848e9c830a0c3e3c2a5013910c63338278846f225440f408f90020b3c0028431011e3bc471782a901a64132047c08f01a637a4788826f1e49023e0f182cf01023f146f482a905061f1c40492bd08124a143e08231011e0da411b8e6b1c820d8c1d390a984ca425e3ae877c9f8b453c8d382cf262a3c4411b90968c7b09bc85444319f8a0014218863d0ffe39aa8ddc1a9083a074287cc2f50f1918f60028e4d01ca011403c80e121f110c600281a910020f5c8dd906b1bfa03ec2188e4d1c8110c60f18061059e02041538f030082231c14188090fea4a143ce820b041208c431e83290eb2103c42488ab11b210c432c51bb800a20048dd91daa3c33e047ed8145226d476e0d4914f23b60a9c84b51db81ca078c04091d7a5fe1f1a8e5c42d08fd470e28b8494a383032420351bb84c6469e133913aa3271d9c3c650f9a29e43e2883c5410e6143e613984c52269413611b904c811f37a499c808f1bf942a698a82cf215241fc79250f588124c7c3e3408f8076023a3fcc0e3009a01e43fc90d1820a482a7e2cfc51c5d43262a18730a11b0b3c9388282a09b411413190649f8b419413790809c9b013c98848d785ea032a443c88711ad2006400904d000a49ac72690bd029a3da495d81471f891cfe3d6873ea0ff00f40f08fe7811e) (ReplayFast.packedGroup 6 0x49be2e684d4a4d318040ea52578956129c7f4525581ca07420b1c19901fa058a927c2e7080d48d604482ed019547a63a58576a3c31e6c3d951db80ae00c28ebc1e105564ab289ec26f0ef944e632591358eda1d32894c2cf060a4954956511d859e07841538282827f06b4083813ea1eb148c24950b58a3a42d2877c1af07860bb420350e9a3da212a872c6330cb5437645a88a8a1b718cc93750d98ad2177286bc10102dd42d621e848ea11b1d0c2ba50818cb2229c45f506590520d3a82ac45b0af941362b1857aa07f1acc334503d8e461b62817c5631ff711942bd4fe38ede16b27edc31f0e553e1e2b085789e4715343174f118ac215da74bc45d0af938be19b8366953713942f04a8788ca19ba535c83323da474250fc4e50bb5215642a887a92f7158c2ba489391260d4249ec6470c8a00c2449c7370eed20e674b8a87127a29ac2fe8a9b12f63a5c543893d14d617f450f8893107201fc0408f111c5e17743c983d707663c8a54dce97150e24f453586cb8bfa2a6a18dc08301021b2a185c30b063538be50f888f118238ba788ca1f111e23043a18e2f0f1939ae38380ca955f4a742074a1f955e3a5c5438a1f1567151c3134aaf9d2e2a1c50f897b127a2a6c5354aab86020ac254dc4e514a7177c7c385da943f01fc04185ed0bfa18045358a5313fb15642e8497b953625ec3a185db1fb525ee5558aaf1d2e2a1c03f808301021e443c683d70dc60bd436587171186146c42788390c5a3c441d981b9143e27f42088301079a25ea54dcaab15361e443c6852105ea1c5a54dc75d15661d3c3a18a9b0eea239c45e8e6b0bba3f6e535893d8bce24f254dc83511823a647c08a9a9f2f205c1594f878e861e440d783b907293e0623285749cd7020c04086cb0d9a1b8c39d87931cd63c8e1dc89fc9e3f0f5c207429185221b6a78cc6430cd53c4603f808107ae0ecc1f789fc9e1b0cac1da4ed983d20a7274cc0830102390274bc5e9127939e647488be9cd701fc04083b49cb714642a980ca9c5f020c04086e30df638ba720c6350d9938be3658aaa9c4b1d9c3ca486380c2218c42f92370f9200349774dfd810614344374de9810a039406548eb87560faa423d27b09d520fe0798f98907711fc9728072900b06ac07992e88fff192436c47fd8ffa443c25491088ffb1274251910a8ff315a42ed479f835a041c0b7455f8baa201223cc5690bf2176a1f4c101034a05ba1f3c4350b3a12ea1cac16f02e6043c2ed43778f7a024a162c2a703c24232002c00506ee42c491a8e5b266243a491a8e5b072a0b1406792691e0d0b161ca92351cb6409c1628f0700660f9c7e592bb247a4154877836905ba097484781df0462435c3fd43e7a46a4c12162c42701e201fc94987fd058a44f4877908f1f963f8c16e81df006e03f41b5879e872b48d478f8e5a86ef0014786837707ce035c0679081072a0fa49348f108837069c20f81d887d347a41cac3951dd249a486c439585ae078c1ca926923ae3b6495d923d07d23c621cad04d1e460b5c3ff839508f10f9e00290f50abe0ddc7868005083620ec05082d703c609a471781c70ff2385495d83e71cf11fe61348e4088370b5c0f1841b04d21fe22afc55f107742d4002455f800a389400283771076069c2af483b907e0ddc05080cd1e1a00142138847207e38543fe883a907f0ddc002883f01be44d241dc2d703c639e41d5836b107520fe1bb8f0d000a23ac6f4883f20c937a66f490e51cd537a61348e9701aa49a46f448eba3c2211e42388eb028a09a474c48eb84d23852423c2691bf920fe1348e2e8abf03348944377800a23ac1bb855f2101202e328930a8abf054c2af826b22f9157e2af90648d1f1a2c347874c8be3158c2f043e787560a1c405883f07cd0dde475800506ee40bc86e81a71f52052c81e43e58ab2221c2c94377800a23ac786837707ca17c407887fc8be3001478688eb06ee0f9442390dd031e069c0d5911d05ae078c030808107564be489c85f11fb5211e86e81a7108e09ac86d8ffa90774c3414343e585ae078c20f83e48fc7194c3a643e5884e20ec88e437781e21f8c7c081a706ee107c0e843778fc63e040d380f1223a07440f183e506ed1f8e07884270ffa109c07881d1031e069c0d591db05ae078c03080811f0e3ce43f18f968be303f42f84f819f023f6a86ec0f103a10f960f182d707560a1c405883f033610241f28369265e4bda7c0c1431f013a7606281d091d7001486e8e6b04d63a7220dce2f032237f49278141083623aa8d9c54306491fe67c087f920c9456e17383248fc70eac07e836b0be317c43f1503f9e1a00148e384c521ca40fa7e8c7690f1920ee1d5883b1fa1444e3008626a1cb09b413480f124ae4394938915aa1cb0b5c0f183ab22260a1c204880923664a148725113a2264be441e5271883e1ff2712c2691c4944d674b8269226949ae220843f0e9949a61639292a4bf020416c83ab2511497691d92eea10341941359080872b078c1d58395265d496e28b848ea4b315842ba5257858e4a3a85ad0b51cd5494622d807891d739e44758dfca49f37f40bc8e2ea4971c143c6505582f64154078913ca46b09a487452318a4612528ddc4b5091d46c6282886ea313039c925515580ce06cc065514f8ece18043c8437786ee3c4289ec1a7225144ee0da8136a253)))) (q (q (ReplayFast.packedGroup 6 0x133273fc3a5235138d6035806700ca3a9470d85871d210e7603380651c360e744e181491cfe107471a53a58d7e27229d1ce6f0292383a7a9c7d51ea637dc0338065274305047074f5380ce1f540328e2a8fab1f540a3814d1e691f567a981431f5d04c611c87d502614e7e05f80b103a539fe03380651c360dac73f539d939607244de539b90420d429ccca350392282a836c36b20d94e5e03580690e021a729cac06900ce0ff419f8396a72701ac03380651fb239a40a39062a72301ac034938f8c821a6a443c757110e483a4e4c0c3016227229c6c06900ce0fcc1c6538b85a2216a3ccc79925dd47fe0cc819b23fd47f68fe840ea7131d1c3a581f8a70f0a8c9c2c3cd05394e0e216849b08f94e060ef937f85be4bba8d3c531234e21f2022c04501c601e29bec01d004600a40178579a31e15e29bdc525091d4de632486e0a6ef1da43c748758baa488a378c4d70de2227c43a53758b9a059a9b9c1a305c20faa9b8c19901fa04c29b7c05f03421f329b6c0e501394dae2b59369888a1d329b3c2d704713b3e76786f0a6cb11ac029866ea6c707249afcaaf0ef133be677874f1eeb1804332914f1e224c347ba8627247a0e0c2b085a30aea12cc345874c99df1d443a987550e9e32846ce935f1b0e17f43c8878d07ae0ff4371870919de36842b187370e6617742ed815d09a60ec499186c6a6c31524317535f8ea6179c5a2535d908e13e29adc1cf0a9218b29acc09909f14d5e26986c6a6ab151c317535380ce04e401280caa6a3239c4558658a69f1c049a6c7650f194d2e2b0876f0e99470e26691c309a14d263b1839f0f014d1e31a8658a68b1da41f98790a68715a42ed90b50b59484e9a188af0cb61ccc39d877524260d4a9a1c82511da0d4c9a0c7370ee94cfe2b186250bba0fa4906533d835248d299dc3a50efd4cd627284faa01f190480753318ede168a840c63521021b1a231c6e50c761b1a229c45308c600c2997c08b0112398a987c8a7119d419631a865b13e74194459498f88be133248ac98f122a179c4f9525da4ba01ca4f9d33313e54a068768f17055244128cfd1f10b21263e00291a9131e405699a85e712a5403e35186689f9b0f5c416c76510593e8e1eb878e9e97022c04385de9e8310cc91f49c98e4615524c7c005131e3d0448693331392057c0458085002e022404390211dca09fc15589db202a0f3c7d94f41931e3d2c2f38005131e3d047a5933314c64ccc7d1930f0b8216e451888d7148d3e8e999932f07ae3dd4523933111ca46527bac5610c021d9c2d34f4b8eaa022c04283cf121213ec22484651272080c9674f458dc61e4a7a0c5e9266617944964f2b863e1cc24f7c2210cd5263e999896f0bce240a4abc8e710424742002d32f000a263c1e8895d266625bc1d08957010e240c4f7811b02be3cac0968f1112d5282632d89bb915e20924c7c3a5141226ec3aa898f11ce1dd24c7c9bb122a20841d0898f1e730ca408d835093df009400b83a1024100161d28a09265e00144dd87550116009400b80890742263c1948121122a046c1a8881f23e24ccc4f98f1113de16e409685590b223ccc79c85cd26753bb628686f51d9f227c3e64dfd9bfa4a02002c423000929c68f69294800b009400b83a102420e94504932f011602240438a71121a24243aa83311d9e3bb413f83ab128e023c49c8203252a207c414882b11e20dbc1b6919f025a08ac4998925000a11e42e5892c9ddb009400b812101123bb47a78f3302923dd2776c0891dda3eb40a290569ddb05040a78fcc9d9f022c04480871d9e023c4a3827f1f4a3d140a0900c9d9f24241528017004e021c114893904063d0480481411f4529c60128017074204849978085010e3bb4538933b201e3b3c0a08edc94e30e840af93331342057c012801702423bb413f82a501160214044802714e2023c08d822914d2080c7a5817b1d65403e15482ab030a403c12e9008a67702140438eaf05520aac7a3825d1e814ce604580850a8e13e299bc6350cb54c7e04580870bfa177a776c089263e3bb40bd817f1e9d3bb698f808501123adc0bc8eec94e329c44a35331866220ac93e83b102be291c8fbc75b23ed2826504933112a6057c99aca7b2667022c04385f0a663254c9989333010a009400b8089010e0e8409089b502363abc7a082ab1e894cce0428025002e0224043825d074204844da811b1d5e3d1c1548f44a6630f444c3532f8172009409b532d92a6179c53d532b8cfa1d32992c27f076a1b24991c8c110694c7e0428089010e3b8c80681851e891eb61b787ad0ee929c60af8a70a63b022c04490f8a6331d541b787770f5b1eb447853158aaa13e2989c08b010e15a42f053118a8218ba987c089010e40c487583ab223d4c36300862aa6171bec396530983ea07dc3a6530780c2077c3cb51bb886a46ea982c50d086619d42415303a1b213aa97fc0830a1621ba97ec6150be94bee0d783c302dd4be607892f78352032a979c0f125db06ac06552e98a4a124a972c2e3056e4b6e0f4829aa49f06a492752d583520b9c20f8406a5a7012403c52cf8cc24b368cb8774a517019c94552c58c6a197a961ce790d914b0638f92bf8f5223b295acaaf23214a9e2b085a8a54b3b1c0a58eaca54721dc009528b80d61302944c5250f1949ee07980e51d8949c616882d51ed9) (q (ReplayFast.packedGroup 6 0xe740e8458d8ed24e522c4c8670d3a4e64549806b00d2162425084a31e8e3d9c542897f1e6629243a9877311ce23b445587a90cc61d9434f86e30e021c74546458980ca16247b08ea68b13219c34e9399152637fc03380651ec23a9470c89050ae63d9c5428f33149216242c689d50ee601ac03488e71156198c34f874d0e120c9c54488d90c6a119453f4f6788ee3d727adc6750e393d1e24e84a1092e030c058806922d6459c8678f471eb61552433c867018602fc0358f6122ea15d42b093d690cf01ac03288671ec23a3c9cf93b890cf1a746ff9399152611240358f61225a12b4433886b104223b41b0877313461cdc1a84f618d3a4e647b08a929ec7239c41091f89ec316d47aed3c914913d568b884ab22ed37fe032806b1bfe37ec0338e039e6e052c7c74dff9bfe128c7d08dff0946127434e84971c063d5406180b100d215544e481d71f0a3d947adc6750d562a127aac4a309423e72701cdff094612847cf8f9d00ce189479d81471ead37fe78880651c06125c6ff93a71c0137fe03280671bda37fc6f781491c013d3e3b98f31912a23926ffc6251c02127c6ff4663889218c4331865914fd1a7603286130d3a3d3c70086131e613d3e30993e89e631a749cc8f3127ce01949cf8e329e9b1d1c3a085a89e631a749cc8065003e00540908361079e39bc2dd8e87929e07145154905818602fc03285750ac2158c3088ea509363a1a451c2d100b61f3491b93af04611a76451869d27be4ed424b8f31093a128c7a6877911ce23bc41088a50c4617942f48f4f13923d541aa89049eab06e403393ab028e3fa480284ed0a2219d47fb93810866135443887fa9ea3051c7e94f4f80ce051c7fe4f4d9e62128c9da8497018602c47a6855500ce3ff405f80b1028e074c8414f4d9e62228c9cc86ab156211dc9f24f47a2ce27248b64f31a7324f9c7984f438bd2253a798c06b1e6201ac03381471fe124161b089049e7f2974799c76b254d25fe24b80c30162128c8bf93970aa9228e451897e9e634e7c83b497fa7324f9c03591769147128c451939f2111228e25180670de3051c801469d8de21a742518fa090d320841aa469d8de201ac7c846998d3a1d0434c46f1a76a4e6437888690b7616bc7888a5c90d33cc44bf88a310d212b4224857b0bca158c53b497f80d6019c4bf8f369e6301ac0338f370ef223bc452897f828e188a378d3df276a125c24e84a31f3a075e06180b10aaa1c9c38c89c900d225fc7b38f8b1eee14440eb86f11f1213bc1e48ebf00fa076c79882ad04ca3d72378c0691ece19d416f8511018602c42aa87190182008421986f10d861b149c28f7083af01a47b38f8b0cea0b7c2888719018200840eb8f8908661bc436186c505463dc20ebc0691ece1c9c7bb80d91f160b7c38c80c1004213bc75f807d03ae0a6c7b882a924c64a84464497f8e4e1c6427684f31e7e25fc7ca8f3f010614240eb939f1e65075e05f80b100b6007c15283d102de075c7988f511d723df47a3803305be4982798c06700b60364168922b060e206c3de88c91d62064c756497f817e02c4034806700b6007c7b18f311ed23ad406c92710a1200cc4bf82a507a223dc0b781d70332064c805497f80d23db47b480c100420a6c36e8f6105521b144bf4f3f817e02c4034806700b60f341e481d71e663d347b18f311ed23ad406b819324e2020c284803311ee49841548f43077a3d82799c0671e663cfc0a38f5a9e67019c7998fbd1ea93cce33a82df0a220304033802108661bc436186c5053a3ccc0a38f4ea7bf4f7c9da84970186030405f80b100d601a401093e327d24514860912d227e12742aa89c9224e1c648a484ed0a220b7c33a9137086620fc37883c90d861b1415190eaa7d34e649f3c5bb0b5e4f969e48a5ca7c7451c9f0c4a322614f7e03385bd279f3f740a39066a24b127489253b5a73e4ed425593cf00d6187c83b53dd8e7a1cdc2c753db828e3cea7fdc5611ff54f6627286d8a76b16f49da53d78ac618429eac41d03b14f4e0ef938aa72f1d949cb53d1886613529e7c4a1093e4ed606180bf00ca4ed473793c90c2248349e6c3612797007c00a81209d5309ac39649d580d2019472880671c321da43c287650f123aa44ea8e7ca7931d9c95353c7930626c41018aa4a78b20841a753c38c6619624abc9570ef14f061018660a77f4eb473448239046474241dc39f2779001e008800710754ef63ae877e9ea7019c0328f52a7771aec52d53af8252049491f53ad8942129c891539d8f62490c23e49d586d627529ccd3ad275e4e649da91a9074a0e7c9ce53b580d6019475284a122e94e7605f80b103b2019c032875d0efa1abc9d593b91c3238cc9ce812d06d639f49da878b1d5229429dcc06b00ce12847f893b7828e41da9ccd3af0a524edc9d680bf0162019c8d483a5073e07649cc89bf1f6a04b43ae92a714594eb69d78529276e4eb43b093a6a76f01ac03286bf099d3e6e1948f9aa76b1d8495353b3846e0d3a9d8c9f321c93aa603580651d5219d474753af8eba1df473f80c3017e02c4033806503b21afc35d8555275a3a7c7fe814721054eb695393a6a75701a403380651ca23f1c0a3904ea75301a403380652752382c0a88f30a75301a4032814b028a37ca9d3d3a7149216f451653a78b6616dc51a52a780d6019c9534e9188b6) (ReplayFast.packedGroup 6 0x101a70bc64f09c61b621c2c08b00ce0e2c1c281f10e9a11140184e11886e15d20f3c1e704911fce3f987fa90ab014404e4853894a00fc281842d10aa214c9c14855894a00fc06a85b3089e21542984df18096130c03c49c98ea218cc9a8877491f73cc43ba41d78cea4dfa01ac06900ce125c0eb8df11efa3dfc47d84a3006a12742508fc71fd23ff480184f304d63b6c7e980cf1c222724802867504ca3efc93c92a1270138460338f7f1be2075c7be88fb094612847fe8e112002189470a4e1180ce23ec2518e111c2b05347da4e118bda388c72948fb80ce01940898e19093e126c70b8e111c3a13b470a88fb236e4a2c70d858300ce019405f801f241a29142e681711c0d46de03380651c321894805c14f1c1123ee788900b0b0623ea3fac7bf0fea082a8d2c5dd09d545b63fd8230a2cb1fec97751238b861842886c5d702e13a6e1db8e9a9eff075c0a181d7028a3dfa7cec7430e960e5a7bfc1d71efa01940a08e33084601940eb81411ca638ca7bec1d700ca3df40a181451cdd3df66f8806700ca383c2518fdc9eef4a743bc4df183ae37c40a1806b00ce05447f84f378602104a745d165094e45c2729c0bf016207426fcc7530f5f1ebc2c74df5822615f2068c18501a137ce04081e30f35034606880909be3075c032806b00ce384c0a28e8e951b1d949c84a498e8615da4bfc4650cd224163a3857a91f716bc2da9399152523de47687788f430da447a43778f660ab41bb45358f4214d2451c1df0461199e13f918a8cc7198c73484a92245198e251849b1ccd0e763a9877683af0e742f6928b00d2019c032890503ae394c33388a30a1e198c47b8e651d3e386472880e105a2162c47d826526de391491b81df04620dac73e8627017e02c49ea897e91ef17b494584970c4e4e9a451c06b00ca17b494580671d1a3a3c70986150b0a189c524466780d6019c3338f7700d617b40338ff10c4e4e7c9db46679ca617b4945806900ce143c2c484a30942437c7fe911704ca06842c580d9215623ec03781df271611c445141d780ce23dc3338a8d0946075c9e68f3a83af0e74546890511ee199c0eb84a30bda02fc05893cd028e388c0e88f56951b199c0358067151a4f3479b4a8d91ee199c035814b1be1075e2f6928b00d62a340eb8df1a79a3e3a0ebc4971be217b49458a8d003e005424e8e8b03ad37c62f6928b151a01a4032801f002a3e848db8274951b125c9d3466791ee0e742f6928b092e030c058806b00ce4f8c333855513922a342518fd90b0a402a546c5ed251601ac0348067225a3f7486091490b1619d43558a508ccf23dc03593e3120a0e742f6928b00d2019c032805b151a3e0c8968fdd2182440c287849d0342162c16880d9224e23ec315886f04e21eec3338e4d1efa3c5415288c8951b01ac03384a31f3923de033806511ee37c47078e6f151a02fc058801f002a3e2c0e84df1a79a23de482839d0bda4a2c24b806b00d2019c032805b1bea37ec6fb8ded1be6380428781a10b160b4424d8e051bf23dfc506900b0a8e296c27983030602377447b8265007a37c2805c497018602c42aa8a490e3216ec9dd8a5c9eff4a2c9d38e23884618aa482c065120a388c6fb826b1c09388e4828e2309463e841358f829c4701ac7bf826b1f2124161ce8e23120a394a711c5ed092e030c05f80b100d6388c9e693e30e4e15543158fbd884a0742711d3cd0bda4a2c24b80c3018202c4035806700ca39a4707858b1ce61c9c2aa862b234a24841e6933f07d227ac522815f1c453e760a58fd89ca701ac7298f9d09463e7e250913e9f3b44b47cac4ab2255198e03285890cc6127c7504f33a55e024a738d165095245da6ffc49d094645aa2c4c4a30b1125fe2f6928b00ce01947198e9f1c3218642c58a48920b0be4035806504d62414462897f1ce23a324bfc4a31d41241633185891ce1198e0328ea68b1312848bf439d9bfe16241ce8f330942128c331890522fe09ac89f490589460304058806b003e0054482897f27c61c9c7c483251f170f3c0904f89803e0054990497f80ce09ac4bf4663873a3ccc25184a11bfe198c9e6913e8cc737fc2c4839d1e66128c24e8067120a198c83881471fd13e160f1885a8cc737fc2c4839d1e66128c48280670cc625fe37890888cc737fc1ce8f330946019c00f80150cc63a2c7ee46639bfe16241ce8f3309462414331814720b9198e6ff8589073a3ccc25189050cc64eaa482c625279a4512331c39d1e66198c27982a51209198e1ce8f33094637fc4bf890508ca3df43318f15055a42627bec01500420d941144f6d93761982482c4a3120a051c779490585a20364251806700b600cc04987bf250a4f3c0a38265208e077c482812904613cce6ff839d00d6019c7998f6d1eef12ac7b8c14b1fdd3db603593cd22593da616b92629e6716246ff8f330c4a198c9c94f6795760c045154f618e121ffa7a3c27d23153cce03593cd225d39c60358f5504d64434255910e873b37fc1ce93cd1ca701ac0328e691cde127c736439d8b120e7403380650c4a198c7078e6f151b0524715486790ce3a4a4eac49b1cc1241616881df055a24124bfc0b1002a0272482c8f7012611d43df928525dd219e24d8e888d3b1d5493a91f88cc74f346ff439d80ca39c40328ea51c6a4a2c0348e53017e02c431585c114ba))) (q (ReplayFast.packedGroup 6 0x15f29e0c203259e4f04a57c73713e551d63a385749b8b3714a3a80231b8a5266a5785e9293152be6d485e716b1522608d940c9b8b2acc6e2545f9e722e5a6ebcf391979313e57485e9189d3716a5785630bba008c905934f28b25224a5b83cd0dc61d3c3b3945f1b8a315c6308c2b18b630e431994909b8b158c2ba84491b8a374c5f58dd719925356101946b137643926e2cdc50bd22d9c4e48b60a8c717a457f4dc59b9236fc4e48dc4a8bf1d04232945e9c2317a45b74023a9aa008ca3184eb08863842a6ac023295f158c2ee875d296d008ea579475295e008ca6754d38eda5346326874ca99f53346d685e716b953362f294cb8bd22d4a011c023295e51d4a4b54c988ce13f2a4bd497297f2b8c2f38c3ea92f1794a34c5e915c1008e1e48023295e51d4a348635269e0f34a4b85e5159252fc5a65497959652fc5ab5469a95e51d40119469292d531e58e85e5163d52a619f934aa92f2d2c2f28b54804752bc0119475879a525a011c0230c6a52bc9a79459079a179c2f48bcd194a51d46d34023a95e0f3401154978a8e18b4a5494968047179c2f4934f28d236bc69a8da50ea2151c011862d0a42525aa53d1ed114e0d4ca53865ea98b11242bd54c3a32e1dcaa5fc751297d530608991f8a97f080c8cc54bd9a8e17a459454bb8ac63e02a5cc647042619aaa5bc3b90f2152d632086a10cd152ce2df8778a9631dac3a654afa8b6158c90694ad8aea119c0905487a90e4b12a55c243072d52a628a8626a94f1124089857aa94b314c2f48aeca9472b6c2f48c18a943044c906549f8eda4272a4ec56300ae014c2bd549ba3da51aa011c79300460f5ca0282f90f4f1e9c3ba52d1867e0f1a966d2cd268d008e27584370046022c3c983ff0802032c2a592d10e5952662f28b4ea92f13ac423801d26d93d3e1948f4ea8cb090ca325469a8c251a4275549188ee16d4a48549582d610042ee87430f215246a488776a92722d4472549191da22ec33b4f1f83723c7aa47c203291b18cc3a89198a9170ca43ac8894a9131e4c3c6874307721772908c3d7242150ce37194330e59521e4dd8354a90b1ad439854838eda0e4a94cd2992321520619080caa8ff0c7c396547d8a8e18b2a3dc5470e514b9e19092e6a8f3150c354872891a31d8c35d88d0a8ef1d743c6547584061d648cc54738ea21dd2a38c52928df1b8c396546d840651ae194834ea6d3110c9b454698a2a148435a8728a8cf148406554658eda4e52a31c5150a421aec3944445888a194aa30c445086e517e35a8668a8bb1904350866aa8b715c40b685dca8b30ff4a2bc7690f21515618b8730a8a700d451a529986524a62a28c443021e46f4275544f89da14542ba85650ac613aaa26c5b50ee54cc699884c0a8971d9c3a65449a3a20d441948c6ca88f1dac34f54458ef2239c41091d106a20ca4638540da81a1ddaa21c4eb0a2a13f2a20c1c3164150fe2df85c11ad550f61cd838ca8770404090543987d218aa95ac3d9256950de01a8a40941700d45054a3d806a28f2a17c11323a115162a280ca8047008ca1754358ad600c2a19c2f908254ac69588776a8631d543ba542f818613aaa16c44509d5509e1fe9426a857151ca08542986161cb247dc63b0ea223eaa13c7690f294d4629082ef26a150963b2869ea84707dc0f4866aa7071b8c9c15351854600bc27544638ea24d4423154218e8e1d042d1500f88ba403aa0fc1ad020e05c2a0ec1fb0cdd506e0798554a8334a643bc54178a82189a9b5d36b09d5505635b93f4a82747b41aa5411862e1cb2a07cf770825503643488e6a81715b43a65409a3f2501e8748412a53b4a743ba54058a7a14843964f5589123d52a01cf0d03e64a52a00c4770ced4ffe352866a9ec73d8c8c853fd88d2089433753fb8a861acc22e84caa7f3069406553f78d6a19aa4cac03513294fd610e8670a7e7087433553f185de1cba9f7c03512394fb63588698a7d71ad433853e985de1caa0f7c1ef05d60a8a9f3c0b501660a8c015816ea7cb1d743c8537f8d7a432273cc6351cf21b328d3c0db234d4d8e2df9362a4bf066c92f52fd8a0a4bf2475c2d911d549e63a4937e918b14a4462441b81e2106a738c03d24f137ce0308df29bff37fc7385375833a4dd29f1c0d501214be617392f885030b6414048df81be237a46ec1a311b9236e03188da9eff14047bf40d1807603429efc1a702713dd63b38f74907f06ac41f48c9819e232243ac1b110e93a6e1768e9a8abf06c42af50fb8da643ea403c2eb100d4f5e03e8081128a24047cb8936a79f1aac35e848ea79b4ee44fc53bb84d209bc39740078cea001a9dcc07f01023c329dbc527276b0bbc06553a784060aca7cbce9904063e5c4615395867e0e3a9c9c8a70cb54cc6998923ca7170fbc3c7538587e64dda9c1c3d726ed4e063b3878ea6ff0f1c1e690faa6df03fc7885367a4d6496a9a8ce790eed4cfe3a4869aa6431c8495f8778a54f036400347998a420bbc36a8716800f001c3cc52a183c64d9a7aac7670ad2181c2d14e8b8c0e4362462c4a11d1516262c48ea1118a3a9a2c4c5891ea949c63b7859d072521d60878874a4c7077c16e8230a4c3158c2ee51b78362435a84ec74d08723fa632680309fa310d47fa4f7f885e13527bec68526f5131607784c500f13cc60f7909c9c47069c92a4e1b9fa2) (q (ReplayFast.packedGroup 6 0x4f7e07f93dea75f017c9d74eed81063bb28ffc19123fd3fe633a8ff903ad501ea0391d0abeb192c24655f382364742af8c04700f157be38e92bf232957b63b287150f1d578e9a78701105a1a84781872a93af275caf1862aabd71b8c38e52918c0a18b2664c0f32521275e66495e30f2206a44eb95eb03a1275e66495e313ae1e42af5c0f30c4d57a60e795de99931d94660875d199251cc476886b0e8657a4663875d19921d9c64f8765198215d422485b92bc6189c294854d230a3242af1d5e315fd57a63ae8cc92bd2320c3a7874303721dd447388f11042213c79b8b97079a0f4c6388bfd240e4742557caaf0ee910461808410abc717f4af155e98ece327c3ae8cc90b722bfc3a783c9079e31c45fe95e58656485e08d92169cd70fa42bd49db8e0a39aa4ebcaff039e276c4eb95df0c0657943a185e71956579e26e85daabcb2bfc1f789d713b6073caef8603039a1e3429083950bbe578e2f38caaabc30ba497955df87ee0fd406555dd8bfa18b24f7c64113dd3e0e7c18e6f02863f72aedc6db100e1a7aaecc085011613eaaebc08701161782aeacdff1d4d574e85a925b09e9574609985a92b5e169aad1c391049a0e5a397d59d2b451c0e18787030e5d573e3b6824329b94936322924cab9b21142f055cb84fe41aaa84c46b2a1157262df85c1146d571e3a487410721571611e81f8ab8716e42e08a2e8d231a443a655c18eda1a6aadfc647042a19aaa11d423054556de37c8703054556161a19222888f15ac22355158ede54521c0c3810e994e8637f95b70e590abe13f82aea1b317e486c47d58faa38ac9d08df6a8170a9c20650e788b24df2848c6f90db53c3e3b5940a9e13201cac248458116211277ecefd21ce3c3c15590949dfb3bf415382ad1e113bf677e82a9212156f631d95bb84fe1b32ac2c6992b0a166aadcc2e3053d56de17182e90db556d613f83aeab6706b409c53e3807e4f8a9edc1e905413d5e0d68107026d38060d79222908b10dc01848439c2a3d5c9ed8e008de71bcc42288429c2b56c470a8e18ab6305040a18e32a9d353a465255a585da0a8a95cd5a517093de61c9838f036604e2475c0fb1ef24ae447555af8a46123a378d0890de23a9aad6c27f056556ae3b6959d0e9953d62df94f4ab530e4cad3c10b0e995696608827f18c1568e3b7940aab431b7c37f829aab3f0cec19e8030ab3b0d041a18030ab3743fc8af83ab208156663b7856d06861d32acbc74b071d565608181050e99564e05b80c703b156461a1838eab1f0cac1948c6aab1b04242d4525f83c6497aac5cbbf0b6e2ee2ac4c1b90c5d561e29184ceaad755ac27c55858ed61a5a7b6cf6d069d560e2d4913b0b455606641812d1a5955fe24e8156aafb00d44b3557b847a0e4aabcc435092155de31a86c6aaeb09e49698272aae7153426754818a82132272dd34f105a1aaca4083ff1cb552069a78701105a180c39783ff290155c61fe9376aadf11244e454018dca5002ab6c6bb0ef93c7678e90a0aad7147c423521f8ebe487aab4d23921c9559e1ff87070f1d55962a4853b0195558e2dc8d8aaac31124266555f88aa15d2a57d4af0cb555763b5874d1fd3192c7f452f588b64bd2aadc5652a99556622494deaaaf17b43c95555825a3f7247bc8f70cb54b162a18f2aa33f467c47249f393e64b12aa9c301231a187c2095535914e47b41aa834f02261ceca9a857aaaa31d4c3aa8c96aa9f155ca62554d88aa15eaaa5c211043e00c2242c76d0486192c242869aaa93204442451398ad644e2954d2a90a61551e380934f0e563c0c39448f7915e23daaa2c2a72a653d3e3aa8f4ea8f31c04a3c45518642154439755438ee6465c99b5541839238cc0a18fb4aa7f134c7205519916622ac42788cd081a546438f53b386524eca11bc203065215643ad823728d54b2604592c8a937080ca4d48b986521d6c45c533b8d764ceaa9ec86d116154ee26984f6aa7318cc46c5537a61e4d1aa9ac4490cbd54ce31a86c8a827080ca0982b2aa63205c459552f84064192a96c30125c74b8c390552b86024634a94c88f0819549e31d8be2a1d3480487483508fb320843ec55258d7e4ef22a2c52126d213aa29cc5390a89228635d90968027228400955238d7e425aa90d26b0929223e3d4884c911b223444788e911821dd439986c8aa3f4e043088792aa3b042c09d551b8eca1e3aa8cc6e307ae1f6aa8bc56b289548962699224aa2b15ac3a6551389a6112427a51e78ab217bc8f3551186021c7aa86c76b2a194ab60f0879d10124ab2336c6410cd9543e3b6950d89121a6aa85c76729c544d63209134aa131ad41118670aa0f0c043d352c3a5861dd2a82c22b2a070ca43aa836ca62b021404580af017a4c52a80c647042619baa7fc5b1184553f631d86e50d9153ee3aa875317e553e62de85b3184553de2df85b9186553d62dc85c11aad53ce1a28347006153c63bb87550ea631e27b3cf67130553be296918ca887510c27d54ed86021032a75c2e3053953a62ac8c98a9cf1adc84b54e581921842a71c3ef0f2153863b682430c821a9434b52098aae1cf490454df8aae15d2a6ec69b0d2e14942465209a41215eaa09d41310251dfe357877ea9b70f5c3c954d9860214b499054d7a51e132a84ec76521394f068cc88e70e764f12909c2032426044c9e094b78892) (ReplayFast.packedGroup 6 0x578c39455e18a4e5782b24c7670c1e1e42b23c5270a3e1ffab22c6270aea15948dc4cd58eca1c2434b4bb39766354413f8cd4ac830174b205643865a0d42b20c05f00c6384a0e5c619039558fea3b8f030fb558f62b08f110aea01548e9563b9e2258e602a8574a123192484845338a0e14cab1bc7fb0f7a39c2b1ac101020a1772b19c54709e958c637c87feab2f1d0cacb502b810201fc81540078a22001ab17c0cf00e558b60ca80df0f9d58ae38b85270f2158a617782a2ac4f145c24956258d6a3c62417d18b07b220bab11c39b048609cab10d5df0f21587e39e8592ac3b189c079862aac370e6c21453a393961c823fac03d055a1fd47384f51a746054c0a38fdc9c1b38340a98f509c1b38340a48e64ac3300ac0905617ab2a0482b0ac1af07860e523f7c7ef110614c2b09c5770ace04e2b08c5c302e10c1615482cf0609389e98490349c0f381c71381471f55381e0a981491c0d0ec619883b0ac1f06c40b75165836a04f2894c08100fe3b8a0f0c1e1054e44a23c1c2d722c91d8e3b1839f0f0558365ab81c916450aee94f82bb03f156ce08395b2ac1704f409d80b3003201e2b04c51d087a1252b03c86308fe581600796018022216aafec1c903862c6a400c49f10014ffe32093feab7b144c37b554180be01841b851659be64592a57c2cb008a09c29eac5fd0bb94f0607f813aa74b06cc09e538da71a4e6639994aea71b4f043ba530f80ae08a2963c703080d4afe3a587450b4d4a9e38e922da61e19628a2d18f0ae944be2aa84df09f543a62b685a8a10f0384282922c908b015c42247f98c0e1fe2802c4ed0ae93d7e33a913095130b4495347c7834a05bc00f8de885031f1c140453381c214ca53bc05d258d27ae284843308f9279614f829b03ee1b624dec1a11ebd26de35c8f189313190c36d49118df61caa47fc91110911ede37d86da8c2f185c4cc87b714ba24bc2df877911ce20844c4861711fe26624c4d1d113d616347b189c291ff046c49047b78c2e00d4a918a2c8c2f076c497806b00ce23fc3db9399212e46a42f687910f1a262430b8989273224bc7a18619025a019c9d28ffc931302fc05893d48f6f24bc2d988ff025a23fc1b48035016201a40338065002a38647e38fdd074e10244c4826504d63efc7e9803705a2036403987b7103a0c1415282ad013a3b6a4c4c067200523fe49780c3017e02c44c485ed0c224e644db81d900ce01942d98e150ac626f42c688ff2416265247fc8ff0b6600d47fc920b13c926f61d389bd0392419a4dbc989017e030c3088035132222144df499187364e324c4ca77125e16cc05f80b1136e2a244c4934513223f7e0ec81c91e8526de0ed8fdf29c64d144db4fdf925e16cc05f80b100ce019400f801503b204844214f4380d6019c8024a89925e16cc54481db017e02c4035806700ca3d0c7ef81d91c2a3fe451581c9200b3ed42c590769ff31d4c90c4fdf80ce01949a2879113c210743a98e1524313d0e9f283d71e860e941cf89bc9e870cac49780bf0162019c032840921d20764aa04e358226413253bc1db125e02fc05880670b6629dc71a9001028e421c0ec841d0f213a1e035806927d90a4632482908c2f16142c186171f612a4e2f2892e94ef01ac0338fdf228a161c897493b828e421a0edc75d125e076c49d85b10ece57f249dcf43125d076e3a1893b03b64e6447fd20b286d076e49d85ed03b61d749458a5c83b71d7449d892f286e1d942f78a770bda1d0c0ed858b2009076e49d88ff125e01ac74381db20ed2a260358067225a162c7ee4a8587b257ea4a1c22f0cf124ee3b488ff016202fc0ec8771074e007c00a81211ea524a628881df1ff1244641895fa91ff2a4c542892f018602fcb0089290c222a241e4874f0eca1ddc47388bd0e86178426984e507a217a4488893b128656f447f4929925e1d0c95f85e50bd224a2b00c92f0b6257f601a8a8d145957ee19583b0a8a7044c9cfc45b0af54afe54485dca00b2ac406180c100d2019c7e38675200a400c35e8a1f0e2d3d7624e916895271d7401a8a41151b1d0c9054a89817e007c1e4816e950b2a143b088d7286d2a163b58035150a235c51d4a858e8615d446b8449006a11944e48a3894ff1af413a492f925e3d7251ac76700d6019c2b486070b5927d62a184ce93974afc3ba492f80d224bc542806b28a62a4c01a8a350d621a644e58a7f0ea601943848a892ac24b324e5c92f150a1a9454649a38c861174334492f925e4e7c4fa945315264654473882107360e644d180b1017e07644e5892f00ca284c8e895fc9427050c0a08e3693eb272ca298a930ea601a4033806504f20e3417c83d7271a1e9c50949cbabf6272ca298a930ea600d451a86b914fe58044fa89a2ac070cac44a560180d2019c1cc83370ed20e4a4fad45315261dd447388ab0c66196422488e50b1a27d4affc8210656482444a55fb825a24ba9e5ce470cea39a29cfc12d1395465e8729197243524beafd94531526019c2dc939f1f6a4f2c1d08a13038224baafec58d13e94f2ea298a930b720194033939f2796210aafdd4531526019c2dc8fdca3c347840395453a12e1afca29436d86620f641b653fb80d601949fd55f98d524e5aafbc2ef26124e1a94dc1df2536498a381c6ab0e0512163588484a58b1af496253518daa4d42738c0d31ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x42408385130a2214347648ec11d864764b0446938eca1a4a348c1071d5e066c15b8eb5015200ac34846938ce63b340838eaf03360adc75a810b021202a4015874d0c921a469c38eb71f0a1a060848107005a007c01296fd0a26141c2888ec91d8a3b0429c91d91fe90adeb6982b6859b136c1d496e2856f042c084802b04925bf409e876b0e9a1a0476540a9859a0adc3488ecd005602a4349870904911a4e05496f71d720b4cb6646918d2202a215bc0a9056e3b34348c2d52df10ade05482cd01f200ac15b851b0a4a149c2908ec51d823b24761869104920da4b6a86931d5a162c4de91c513d51a4e01580a9059a1a44124810b07160e1c75e95f72e211a4638982b781520b3400f802500565bf406582b705463adc1678eb92dce0c8438b42b7804a0b3400f96fd019602a40168019005653cc15b868d04921c5c19083fd2dae3ae2346c68d0d210ade0168025003e0064a7983a901520b3407c802b021615c40878ead09d63abc76182b70ce61a4c760831911b65ba218cc3cd1e620f1a15bc24907fa4e1c96840a99d6a0b7416b8ebd1d6e0edc75a82d11d725bf401282cd01525b846ee82dd1d7a007c97c8eb101960b5c75b82df1d9a00ac15190350632101c1a1971b02165c1a054ceb505be3b342908ec30a4a3b0421985271d920b5c75b82d11d720b7475e80a9014a0b3407c802b0e1e0a7415182b707520f0c7598eaf03be4dd43f0879d006e5bfab8dc7870da61d32b8cc78d0e821b62b8bc89d0bed4c0e29086d12605238602e86150a0a5c3443788e0a567065c95957158072469ab89c4b91fe95c4616c8eb69003140c40043818686042c1c056eb8dc611b4b758698a6fb10d49be570f803a01e2b86c0db2dfd5c2e75f91bb1d951bf624c86fcae131c942aa5707828e3ab2b82d309054540b615184eb075240b2b81d2a51bb95c0606c96fead9b5b3475e56fdadfa5bfe3e98ddc90c3227443056fd9d8e4a940a981a71d615bee2c58480adf33ae4b7bc2531d755bd606d8a76ade71b6c22156f18a4a125283fc0f120fd5bbe280842f09ad5bb625e8ecaadd709ac75d41318756059a005c00b001a04c2b74c78b1d91569e08495a6a47748ec03956e78d0e3b2a959c50525655b96762927b01de3ac46ee81531d8d0c1e38d8306849b3aec1268eb2adc71b0c15156c1ad823acab70c06501da032ab6fc19505a621bab6ecff509723b2a8edc43923b55b6e0da81388fa71f4c76556d981b601cab6bc2d31d795b5624f8ec6ada70df475d56d18b063b1ab67c51f08855b361bc8ebaad9701843e7885b10ee004426d4f8581023e12b64c6750a22217c942847f2d8f00440eb56c5854e231ab61c2d110b64f4c0f18eb31d363adab60c2631d75220644f8880a64f06cc09b80191d8e127c2518ec51bba1314765526989463b1a20ec18f2d823ac49938107027a3abc0ce819b1d923af420e9268ad8306447ab8eaea657075c76047d384de3aea0b1d3710fa6058a341c6832655459e25a8f7c9f77032c4ed924b0a321cb2742cfbb1d0a12848b34fbb8932127474f4fafa8e6524c76b4f2d83ce09ea715d0671c56052c7d74ed78c6619ea769c14b02a2054c79642ab9da60aac1538ed69da73b4c1548fbaad7f06942ee56bd8b421d32b5dc569143d41b6301924aa0a33edc8369050ad7304340b756b781de57c2a04c11b28115ad625084991d1152c62b094b0ad6718d49d9c75527655ac61218278ad5f022c04486dea32346448f9918a946f28dc9998a30946f179499c8a36ad5b1194aec56ab83f64ffab54c45f24b124e653485e712715a9e2249258a6f3150c3944f41811602249bc4e3b8e8e482a6f1c559291537862848f409bbf378471d8ddf054e378a71dc2a9055638eab52c0bb01722454203533f8e8a4cfa797c12d1e5d5a8e044808707fa4b42b16c541099d4b86432962c9c731db471c4e5587925a1a71cc2430d361d241c7400587360f2400248db91b64b849ba4de19bc238e41568e548d2b1d943248694869300bc0168348ab6f090c18b86ab04ea011416587310e5603bcadb801b00f124162328905150d53463b294d0ad431d4cb4e569f805a15bcb07c5e12c1e176ab4ed4c3268d5a5eb4b969b99e25a662f48b0aad2f179c2f28b0ca98f531c2f485e71a6517ee26e85fb0bb55a56044808b011d5a4e3238215150d5a46303919282330cbc08c8350ad1f1ac42cd5531856a54c432f568d89a655dab45c0eb25a55a261158270ad0f0f4448a56858a42176a9e2c8ab278a1cec32e41e583be07941a7568383be08d293ac75524ea51aab40c73b069d48e635e83172191444e91c86589993453c3329113261a0fd41fb8cc8acff18cca45567d8eaa2abab3dc60d249559e6383872aacef578439456758eda0e5ab39c32b2ce309fc1da566f8c921b6a961c63b0dca4b0ab36c8b5103d59ae32496698e121b6ab33c8252bc60d42b2fc6352cbe1dd2b32c1b70c21174e2f1879f0b59110e22185d309d5598e47388e5259a2254410966188924822b2fc8e711ca5976966965b889257fab2cc38f072606ccad4934b0271595e4768774acab158c2bb96538bc246dc2ed50a3881a3e8e3718fa28d2b1c2434a4e439c86128c85156518d5e425ab27c6a50c82489ab26c7092709592e07581d2abc7044c788472f8e5e00c2350c7010d42) (ReplayFast.packedGroup 6 0x1fc01681311d92144c0088ddd059a3b0415b86732dda123a15bd701056d0b36b808675056f4f4cb604011814201840838eaf00fe02a43e4885f0f9a48dcb7e82b71d8219d40eb88f500220da4241857f02790ade05081071d5e01fc05480ad0192042c084802d056e125c4798eca856f1f1453b867300725c2a098c02d0262141c2888ec51d821674b6e4131ae025bfc0508061020e3abc03f80a90f9202b4064802d02623b0493496c88263167424a848d0ce6125c3e240a1815a032405a81071d5e042c08480a9005a007c01280a1033a066c7648ebd0c7a1f4c1788ecd1bba3ad415b8ec124d2001a056c1071d5e042c084802d015a0c247608131033a3b2415bc59d083904c6012801f2dfa02b4065841b1d6249ec1668ecd20fe3ae428380cd02623af415b8eb5020e3abc03f84b92d85106e1668ecd0d02041c75781910972106c76182cd1d9a009400f96fd015a032c06682b71d6a018403f80a901f200b401587cb0f9a492444f8f850dee3adc361902c89730c24760841b1d8602b40838eaf00fe0424054802d0ce658242478ecb23b246ec25c84bd1d8e3b2475f8ec511c23772184c2cd1d9a009400f96fd015a032c06681311d7a0adc75a81071d5e02a433a85110611106e1668ecd004a007cb7e80ad019603340988ebd056e3ad40838eaf0152143420d8ec10cea0c2626b8eb103220c2226bc0cd0fa649ecb6a80071bb9106e056810b021200b420d841d892a1d943a6867f1d95106e1668ecd0a1a009400f96fd015a032c06682b71d6a01840838eaf00fe0424054857f23b23b240ce85cd2e2e1f2a184c07f11ea581c1b49326859b009400f96fd015a032c06681311d7a0adc75a8061020e3abc03f810b021202a407c802d00561e1c3c5874d1d9206741668ec30a164bfc2e687cb0f9a1f3c40c9249113a48dc43b93750bee0ea42bf841b05463adc7c291590ce60da438b84070e32102418883091d71106e361864909b65bc42198ec0859b1b448d240ad856e3ad420d82cd1d6e13fc03081071d5e01fc05480ad1d82148c28e85251d923b0c766819d0b9a1b143e7887709b102b60568ec5056e3ad420d82cd1d6e13fc03081071d5e01fc054841d1d9a149c2908ec91d8606742e692de883b078c27f81071d5e02a40eb867510063e14432819d0a723b24219851f1d8502b620d82cd1d6e13fc05b81311d7a0adc75a81071d5e02a40128517015a14647608ecd1d9219d40ce8f84883704c475e82b71d6a041c757810b2e1a1a447628ecd0a2e146428a8ec11d92178c76186750b9a1f4c6ee80d901ae3ae47588ec709465bac6b1853f08350b360988ebd059a3aec1bd841c859b13fc15b8eb500c2041c757807f01521f2c3e687c90f9e492491b885f10ee0b3476684d70a3a14547608ec50cea5b1c29cc4ff2daa11fa26bc1071d5e01fc05484ff056e3ad403087cb24921f3c43b82cd1d9a1f2442f80b701f200640158ec309ae0a8c1d493751d92148c28c8ec11d8a19d421992cb08fe377424b807889af3b0c27f807f015201843e788770d8613642e68ec90a463b0421984d689b313fc26c42cd89fe03e401585250a4e14847608ec91d8617349ba8433059904c615b8eb500c2041c757807f015203e4015819b0a721a443d09249026213fc29285270a421f3c7608ec91d8621dc2e6937508660eac34984da82631e8492485390d22041c757819b056e3ad403f810b021202a401581310ce61a3c76088db1d6e4e1c2d086c30daa3b24761850f0b9a5b2a46dc19b015203e401681e307563e147b481670a121fec2e18ec324ca13ac36182868b434e1c36988608263009400f96fd01961e8492485390d22041c757819b056e3ad4085810901f200b401588db0b423ab47618ff5270e46e475b85c302613ab601685390b421a440838eaf03360adc75a81090216009400f96fd0196236c3d0924901f200ac75693871d6e0eac2e581669d5b018436187850e9a1b4c75645a18a721a440838eaf00fe02a40cd82b71d6a018401681090216009400f96fd0196236c3e788770f42492407c802b1d92471476185cd26ea0eac75b93870da61b0c3a684db08663b042d096f0a38b3abc8d28ff580c21b0c36a8eada4be3ada46dc8db1d92143c2858ec11d8626f6b7893032d79236e46e8ec10a063b1446d85091d85236e2a588da91bb1674b7847a18a721a440838eaf03360adc75a806100fe042c08480a9003e0094b7e87cb09fe032c3d08ec911ba140c2808ec11d861674347960891bb14e40838eaf033601fc05482b71d6a018434887cb004a007cb7e84ff2dca032a46dc7170da221863c2874c8f431414b724691803e0094b7e80cd2e1a032c28d8ec48a73041c75782b71d6a007c01296fd1d9a14e4066970d01963b1428b85190a2a3b047648ec30b9a5b4434846938d864e1c75b4691a60a218446e45399d9a041c757819b056e3ad4030807f01521a4c46d87cb0f92227442f86910afe14e476086752c02120a29cc57f020e3abc0cd802d003e0094b7e859d1d923b1c97e8ec50a72496a348c1071d5e01fc054819b056e3ad403088db0f9e21dc3e6889f005a1e8476486910cea3b04765960909225c4c76184b51d8a17347bf8ebe8d2302a4ade86c30d211e8646d802d24623b048b282b71d6a19d40838eaf00fe02a40cd87a091b7)) (q (ReplayFast.packedGroup 6 0x492631e87471535490602f805d02b148ee2698a52a44716c41ce51d990161b7a8e5c9bd0ca647ac00d81209edb0cac7b651c58ac61394b29857aa3631394b294fbd81e23ef22f1c6430c7a093499a81e9009e0afc2f151a5abbe59244ed51678eca180c389878ca14f11743384fc98ea249da758c51f1d613ee604682ab1f720ab47e4507fa4d61232839c2f11f253a7605a8e9ca0cb1abc41d505f8df64e1282dc0eb2679414e3b28790a05b429c3c84ff583660bc42034f85a7824aecb2481368a17142c9374f8385d6140c9ce4de1810637827b7c27f29f93da60829434875f1b2499183ae9ea304040d281708fb3046c0aa87d923f13cd693584909d9b1bec9c04ecba9861982764c02f05360a841778e169d8f139487c4ec58ca218f2761c1b710593b0637d878e9d7f0e6c1c84ebd87b20704b3e4ebb861e59e21d6c6ff07593ade233857a9d6b070408d940694c70c543aa8ca514c64ddc18a87511b4e298c3aa8ca50ea635fc7598d5f270a34cc1eb85c126be07045a44a4784fa0eba522c1c126bd0c563a98a630cca0c546188755192e1d3c3c787511b061e3430283fd04860f4c1cc8337072605dc5df8ce7027200acad480ff206a19246c28b3b04fe40840c08f6e862b298c33287530ea2360c3aa8c9729c23604121874f0f1e0fcc692878d0c0a291c52286030806032c1eb8eb51aaa1ac403b9213271a2efc0fd831504e93ad62e0935f03822cea759c4891c1f090c9f64df78ef205543d588ee9bbb448487683ab206533be2a3873094c71b8c6fb8ddd0e2a1c4c3808cef1c1e36a47598a630eaa32943a98d7f125e1cdc399840507e6032c6998eb505f20c045e684ff1b4a02641e98c3f20ca07ec165827d0d922304b334eb58eaa32941f98d3307ae54a438f4eb39bee37743808cef1c1e36a437187331d663ad438f88cd117a1b241e58cf104fe0f4c5e64eb587a62f341e783011a653ace6ee87151bee1c046778e0f14c624bc38987531afe59240658da90dc61cdc61f8eb51a663adc38e871f0a520be41808bcd013213fc6d28eb31d730b2c1e6935109f13ade3a98d7f0e6e1ea4b334eb5987e1d4c6bf87372cce1ccc46086c9079233c413f83d117993ace0fd90649d6310dc2754ead8ac2168a707c7550e9e383c7569551191618048a784890982168c0d9856d026d3ab67ba87150e26383c3a98a45148e3554756878b080a58740654ead8e9e1e443028753148a291c2a7862f1bd2482c22d844309ed38ae1f9914e9c1f1d4c7078f751b09383e7ba8e0f0e261c543a98755192e29145238d2507e64d1430280cb1c56073c21480f501ce4d72715c7530eaa0e6c64b4e0f8dc61d4c7078e2b229e339c7568eaf8b821de2756c8ed0f521c7c18083cd177d38ae3a987551eea325c1fe8ce688230c04208888f0e3d383e38a86e30ea61d543a78e0f0a521c7446a884f1c563ab478f930c9d5b325c5228a47080a5592715c791229e18145228a472ac9383e38987150dc61d4c31386010c0a291452380cb0b821d4c399877911ce22f436386c909a609fc9ac8bbe9bbb1d4c3a88ddc9bef1d4c3a887091bbb369c7ba8d8299df33bc6d549bd805a007409048f5811601a4179946691c3022c28f92ec91bb150427e48db8362488a44fc33f2b09118622d84fc80b3118402c48779f0621dc79a81511c1d21de0a581451bed218e3a1874b0721206674284a71d1d1f7e31992a68fa73d4471547cf88925a723e2c32b040659cc13f93a702fe0d4a3d0c329242d1c962b08f808def41cc1a746c58dca1c72349c03724b9114e14c845322011a4695581648d0300c432882990c7b139436f45f783820c0482d905f0d8a414a2f1c09d016a03a48ee829c8b4313d427d853f81d2027229cc7490e820e3a28ec38d272a4b443b795b289ff08749ff44db8a0a068c43744d985ea4bda26bc10102e112e617487250649125606f91b08907137c3ff441d8c3217d220dc87d0a610c2601c84a72db10bae25096d8859b5a0c01b923a856f140c24c91ca849b190c33740118fa6377400896fd254a3c4409c4131886a459a056c6d52c5102a643196050905004600887d32e0502861b58230802302a407c802d020e04240858eaf00fe02b405080111d9a0ba417a82ef05e63ae475e8eb71d6a5c041d58061049a04c476088dd1d9226f476193750a164902098c0ad00223b341798eb502620bbc75b80b505d23ae476582f51d7a456475d8369020e3abc1d597012dfa04f41328eb303c21024205914f03b23ac2098c0ad00223b341798eb500c2041c75782f51d7a0bbc75b83ab03c60ba475c97010142032403f80a901f200b43fd928524ca1f7c3e4828702ce14243618130849b02b40088ecd05e63ad41778eb703c60ba475c970105ea3af406481071d5e042c08480a90ce61a3c76088db256e4bba008c0ad00223ae417182e51d6e3ad412687fb056e19cc7b442b7849a1fec05680111d720b9475a82e31d6e078c99580ad00223ae408382e702121b8c064802d092a4764712424d820e3abc05680111d720b9c75e82e31d6e0eac1728eb503c6028406480a901f200b493287df050e059c36186c50263170c2758ec28023004475a81071d5e02b41788ebd05d63adc1d580b52dfa04c4204840b03a23ac2098d70103c20932008d701014202b406481071d5e) (q (ReplayFast.packedGroup 6 0x2bb41e68b1706560f4459486310c6a2dbc93487090db63d1c58156e7965207245ae56e5851e19440fc56d396ba0f440e48b28a8a32dac224846527862d92806d00d1eea5144b6994ceadc70e7c57b56d387a65b4c25a45f9862e087435a96250bf21caab1ec5e7188d12d625a9316ab7f17a462654c38bce310225ac5611e224964a6195bf137a12d4ad74c03982e2b6c0af8c02ab7f1d842b0963c8bf3087435a93f5290a56fc2fc56d3a8a23dd480696d3299d58f6b1e85a6ada71abc98b56c98ece10d4306848ea8a35b4caf196c923a220a44788eaf201a51442f488d70bca2cb2b6ecb550bce3692a28d6d32d920cacaf18f75201a158490a8a630bce5142b6bcb2f0bce357ab6ac6a924054e6e20992b110921cdc9cd56d39eea40341e99496ada31aac90156cdab3a00c4328934aa4d31c249bb92692cdd23fe47f840ead97044c7fd56c9a01a0f347ba96968bf313cc2fc56c79606179c65756c3835240b2b60cbf50bce2b5a6f6c1491bd95af604282caa443145c91056bb84b20e5ab4fc02502415a0e0d68120ad0307047698deeacf733ec2f38b16acf304cc088567781d64ca2b33cb050bce3342b1dcb290bce34f2b17c5e715e15876ad78f4c8e1b1c343ff560780d6133c5055605841e086c018560183525922afbd61d03a218aa449c40f1092212c41088e9112557362f48af0ab7b04447f44faf8ea23ebaad8c5e9161d47be68285e9162d40361e6954687630f641d84f599eb2284c7db4fa5ad7247bc0b74e21a01a3e940a38e20ab530e7c8a655859896555657281c518354fce32186b727e555460e481c11619551e2b486071d161d9c3cf85a6aa53026c09054e3835e40b2a69c25703de0b2aa61c7612c7a16a2a4fc2dd05b242ba9f3d3e705952d669ba8d4303822d62a4acb1903922cba9fac6b527e94a263a2874b2e0918363069288a8cf1d243a2874b261207bcb148696a8a3482c59747af8ea615642f787ae89b303cc26c4f8581fe3e12050c2dd014150d628796faa8531384b4f430581a60c1276bc7511dad3e660d58f9893df1a944f75203a40620b29e8c50927a14aee07a92baa0b7019482d46fd8a061bf218ac61306293fd61c38ff4897303d425c4cd58c923352917c643245d509e019962e8aa31af42a854158ece59ea894c07d225106b62b0963a82ef06b40bb53bf868656a29dac753292123ae0cd88eaa4074e5caa35163828a56c28b0c60b29293f461a094d280471b0c01145d98bb25142796c59b1fa213e2292c6d90dbe14949da4e8d9e5a09e2742c0532405219689d8e25027511fe090805512f50ade0ef81d71006219433a8511056e449c8b08f151d0a125c23f84331d1945860ef81d7248e1ec401e82eb1cde451cb1b826d22053a160ef81d71006219433a82b7224e3a14746c4f1226d3a160ef81d71006219433a92cb008a39ba741c5d723713a0617786d51db1206640c8e850946127c24d8e829033206474084a9094a3a32740d16109563a0240cc81922c544ae9df912aa80f1d043a48f34a7db150422e84f4a73b4d3c839882ca6eb070c0e48b24a6b30bf4375871ea67b1b8ca70533b87b23182995c46528294c6e0968df6a5ff239c41883b08b5b15842d652c18eba4cea94ec7012709467e304924a9de3134477884ce9d5b05742f04cc990ca0ada627c39d189d091612281f898c30cc48fb4c5f827203fc98d4c5ba33e1dca622c24104861c5a574c38f0722507c18c439d873a17f462285e715d1315e8c68f370a52562261cd2c10ee930ae24c9304983f117435c93f4981f1ae48534bfd848650f24d6c4890ed63ab24d5c62712f613b452945a58256049c91f439d873a26ac4d6961d0c56189c29485a5183e4d1466481cd17fa30e40968c5707ae0fd41f784d90a9e303ca3b8c2b066231842e0931898af317c9f2879318c21b8caf745a58c4e14a41ce85a50c4e18acb0e89ab135a136462b947718c1315e4d689ab2c3a18ac31384d90f1a1d3c94e8c5689b3146c26c4c579e3e18aa4e5c5b92aa9169662f93e50f221e4c630874f0dc6272a1cec39d1565110e2b289bd2a990e762a3839d0c0218bc2d28c38873b4cac394872d25fe31844d589ad073a239c45586b5062e1aac62b8c5b0c661964224963309fa147c221857b24524b9a995c527265516964d689ab0b4a4bfc63085b50d7a30aa998c46529694cae317932b09ea110c2ba532b935626b423385fd035655ac6f4936d0e0e50a2993c0e72ad54c163198676a6070264ab552ff935626b42a3862f0d7616921cec601073a30e297ec6050c060c443c589db039e10a240cc81922dd4bde3a5833f068205bcae652ed8ea22724224947311ce57fc47252df84064ec24ddc65b13760d4a95dc51b2e114ade3b585a8a1b3182c2ef85db035e1d0c3ca46e18196182438785df0bb60e543a1874729c6509c3ca90ef0dc13ee63b48f789dab192432682a28bf30b2c1e696288b4b59dc39842ab9f720aac76a44798ac64ccc78885f921b211e4b1d8101251610dc27685a50c5248f43cf9331067e527c85a52ab889211949a38b64a54f16a407f95828fb304b43ec52a5853207e21a9c32b06a549ee8258fc1028e391a93bc2f104911e0e0f18782a4df0e8c8d4526987ae291a92fc33111b1497630396ba9397272c38e525b840622ac41096810cb5) (ReplayFast.packedGroup 6 0xc047068f369f13288425f8f890af9502e17c9170a59f076c01a940b259e28e4a4094750cd1502e0ed80352816520635e86b51471502e3e780bf0162502c5509417925e07642df81c92111502e01a846514712a8603580652ae5185e01a806b00ca28fc55086b9131d076e30b81daa7f70f64a05918aa7df16e40e0931aa59f01ac03286bd0999076ea3988f1109e55bc3e780bf0162019c032801f002a076c4ca920183a24fbc090811b2d02210a0edca0d0ee2076c1d34617aade28341b0857c83b74b3c035806900ce24bc0ed86170b521d2c1cb83d724021f3a967c06b00ca52028b8c7510dca30e2748c1131209394e9678a98952701ac0328e9094ff11244bd4a3580d2019453f4a2b8b163f4a512d04f06d63ed2510c06b00ca116c2644a1d81ae03649584a198ab21642507c8e90ee9283603380651ca61f4a4eace5f13aa3992505c15d27a91f3e50587cf144a57e450e8a0d0f9e2894505806b00ca1af45078a19144255bc2654a218f9e45c45124a0f8f9e28949fd8a0a941b548c51547cfa82e1f3c51a86011526283a3e7ca0b2a4628ac50687530eea23b43d487cf0eca2874b808a1900d6019435c845d245e132c5108f5b8a521b123e7ca0b2a4628ac50687530eea23b43d4806b00d20194b8387cf143a5c0450c86b92c0e438c8bb85291eb55c065059523145601ac03289c908921324b8097098a8224ba3e7ca0b2a4628ac035806900ca5bf4358938f144213343e78a18ae0f282ca9185b914555c0e22f922ea82f505cb80d7010bca283ab80c88514155bfe300928aadfb01ac03496fb8c921c24a125417925e505c50556b5a7b21d1c50f51718a86282a3e2c8a9116649f440b88290f893d763a98755138523164628ea11eba45c2462c8c52d6a3a4ab7cc1c7256203640ad56f786620cac5fb56f18bda1652373c6e70a561c72b76c7672d9216a2b75c4052c9146968d295df27014fe61fe8ec09dd3021c9fc488180fa020c77446f5ac8a220437a44818a22120237ac50705aa1c6c37a56e98ede16a47a6874b0e5d54568b7871b221d3c1e040807d01063c1a397d5150e5d44462c3858522215b4e3a6966d8ae215bc0185647a2921c6c88155bd8e8e56f288ac03b22295916283871b0a6d587631781ab0c4d13663c8862b09b2189a41dc6b7107557163ba88e7117a30e415386c883c31d4437294732586523461c88ed03c21ea4070871ca5871d44961466f8c8619baa66c5b912ad52ae08d89568aa7154c39654519b4611dc6ec4283847a09c20f1c1e305ae0a0a691cd151a463fe4609417182e20f1aa17c80724660e3a9dbc089276d23e603f88f8878306bc1e096b8a60f02cc0638554a4d3371452951afac3a46ba91cc38724ed2ede360914696ef2edc5c58b770fb22b127a3c78f2bc21e4278fc081059e1f226aec57f29ea16cc6b942b7a292426489f912d056e43024a9c2031f9125362a388ff8e6213e40738854916353d46ae85bd1b25215627c885509e9221eb2386108cdf08743374809851e1944ae242f18bfa1e42055c8ff16ca22c41e98aed079a2c5c195894d12a20f44594900d168e0a9417883172472151c398872d16721aac3718b6b0eae18cc23b9305116e22ac410883111b20d3c2ab85590ab615749048201040e2d4c3ce8449110e1f8440493472bf641ac0b280ab0505225e27287fe85e32dc447f8b6505e22dac31983d315da3d1c10388b10c260f3458b832b12a240345a389531e3e116ca288b39115211dc44b4f1f9162253c27e84f5058202644bd85750c4e18bcb22874711c21c4436d495396d6184c19589510a822ce423b88971152207ca2888cb9bea474244bc757116a225433d85590ab6157498385ea85e33d1c0fd88b1129e254c80691670eca50bc46588a9116622bc455927d109e233444b85290a821524390871d05f21b8c9a6878f05e2181491a84f30595225e1e88b29112e414c78f862c912f459c1e98aed079a2c5c195894f12a640345a386050bfa2d4c2ac88970eb62c0c934935d0132032ca38c4032bd950be3b288ff16ca22c44a78953201a0f341e886310c6a2dbc384934d0f1e1b6c30282c105da559420384fd0486116c796869e919722c48b388ff16ca0f4c576894f12a60f3458b900d168e50bc29485410a92196422482f10dc61c5438e80cb119a232c30295ff20a61d6c2028b0285e31d948b3934d0f1e18142ba80cb0e8e1d2c178907f0d3d50be458916711fe2d9432c844909fa13d416085750e8e158c2b2966909d54fd62ba857d2557159c0904f4791fe2d941e98aed079a2c5c19592952762209440f8b6b115e49f47a3865aa30b159ca9448ff88ca0f3458b83d315da40345a384ff043a307c9fa8b6b150e24141268b3916e21d5c318811316de4744b36940091873e043a38a86916322c4a5d94ce9163533c1e88b29079a2c5ca1788c311662d942b188b107ae0f64581876926ee1e44371860b11fe2dbcabb84d30bc21e7cb5c94ab1f4923fe8e2870928a122c61e696d307a22ca458b83d315da22c40ae88fe9163158c54d8b6f255625ea443cb6b16ca2c5c1eb83d916061da49bb8ec10f221b8c5b7860b260a3e9445b85e1117a5a322f7c5af0ab217bc443486d88ee1d5c45488b1116a21b49829471230950be4148b5d079a2c5c1e994cd241a50bc5764f4787a6)))) (q (q (ReplayFast.packedGroup 6 0x5ca010c0ff02710056ad38138800f005400383a50069007e31d9400802b001c00a83a100ce01943e98021017e02c4b7f81d2802b005400f81211e2200860108035802a007c311812108490086060800707363d740108427002a007c3118121062600d44e1431380ce019401a892113321e8408d84ce806b16e401a40c1802a007c31181210042001c1898067129e29744d8811b01821094135839b286e429c4f093c71e5d1096033806510ed0306010800704ba10947a9406b885a113a034c5b9263500d6003806700ca21dc21388428043030401a862300ca01a413a806b099a008422e8639261d00d60608623000e01a4032827504f207ec1cd8035286e26544df92992792185a060c6230b6614a4003806b00ce019400f8015097e253c4d8812110ee046c1cd8265006a50dc28489e1018228d479c8ab1157620943d4871d0cea380c6fd44bf8c4616cc00f80150242163425f857c8b6728842d9463987a2001a2d9c5b3286e163678886230c2e001c01a8995145a16344c889be8b1b1d4c01a858c8c470f3c00346178b8216e451645b3800e007c00a8f8a8b1b1e8448e450980d24ea47b544cf9da637b470442ab9bbe3bf40a582aa86c729243be42198dca54420edc033234d030e041807f1f51016e3a5857a800f00d43e780c30162076c2c683630432001c51d80c100b614a42aa96ff145a1d4c9d18301099d001e3e78a0d006a076c2c6836304321afc13286b11562016c29493c914a21d4c8ca85b9274623b447782fd06061ea4452871d000e14242d9400780d6019c03280071d1e162c70c400780d601a4033800721aa3fc4852812d0599001e0348067000e162c7e345b380d601a40328ea521c2001c8ba45098a521f3c2f697090392188a10cca3f0d622ab2060c6af0d62290202dca0d006a076c1b1850904d6030c06080bf016201ac033877100b616cc30b92b7251615a4b7e86012592086230bc6b1145916ce9e48a508a131a9435c8a3a80b70d8c3b8858d0a1216cc30b836300d6019426484490d621d4c3ba88ed0f52239c45581db006a01ac034806700ca20e454c8e530b72196438f871d0c7218dc070805b1d1e394470c850302564f4a02dc06b00ce016c01b96d923c21ec4093924311a63fc230bc50906c628343a9877511e2213c135806b00ca185c26484490b7251d4a8a86e30f9e1dd447388311156076c01a806900ce019402d8e8710722a644bc8e53155219641e686310e7618e431b86db13f624a413e83b51ca23f1c50e80fd006e478230bc3630ee216342d9c6c12dfa28f2284c3630ea6076c2d98a0d06c609ac3ba88f1109e51d428445b380d601942648449259a1ac454c4509806a133e4b383d3131d0d8e2c681db006a01ac034806700ca1c8434c86e32dfa1d949c8869b1e9a0d8c28484cf147e28b451e8a390b721d4caa1900321c63a9c61c812d01b20b32284c36300d6019c03487210b1a1d9434d8f4d2dfa4e4434c86e3006a019429485090c2e16cc42d8a2d14ae292c266871d089254da42dc5292bdd16ce01a80bf016228fc52d85b30b7249cc7a146178a12019c0329181200e052c75545b383721f3c0e4862b125d1426294836300d6019c03487210b1a1d9434d8f4d2dfa1a64371933f006a01943c5967510b6142451f84cd0892185a284c06b00ce01a434d8f4d267e59d47ae86990dc600d403285090b665584516485b9eba2ad42848a568c2f01ac03380690e4216343b2869b1e9a0d8c99f96751eba16cc96686168b6701ac03380690d363d3499f96751eba4e4434c86e30a124b3452545098b721ddc47687a90e390d8e035806700d21c840ed87650d363d3484b8699267e283401a87cf0162019452088fd14ba133426784ed0b66260c49d8f990f16210c9d59675074e27841b1812d1f7e3f947fb8ff11f6a077c1f083df0a12071c42d493b817e02c40338065200225d475281d91275260e3e780bf016225d47ef892e92eb425c032806b006a58b452045b38b665c22390c1db006a28ec032806b099e425c2a08ab10f9e02fc05894168b1b076c01a806b00ca16349cb89f51475163601a86ab0d7a28ea10cc0bf0162076449781db006a1f3c0e482190b7e16cc79f421980d601949d58e3320ee41f482e85091511076e5499097152625d40ed80350f9e0304058806700ca29045528219130607244978aa1064a3d9c706421980ca01ac50680351482133c29484cd089218cc034872104ea07ec10c83a713623db42c68a048e430be418b8abb245a1c824c1caa50c66019403580351482133c06080b100d2260c8d9827493072a944c1806500d600d452084cf099a11243e781fb0cbe22cc4278f370a862aea549c7cf03b63e2454981c1129d2a4e0ed8f8924022a4a704c06700ca3b4c70481451bdd480650680bf016201ac0338065003e00540e890550242116c46b8399099229744f08541025a24bc2d98fb49f131afc549c1db141a50dc1d1898f932a1f3c05f80b100ce019400f8015240125d60ed89750d721adca1b497580d601944c781db212e50da0edca0d006a1d440ed92cf0c2e1dd4478884f12ea28e45498f8904ba0874a3a957c9f1301a40328f1904ea502c51e4a93941a099401a88c3147125d654986b90ea2076c9678617141a1dd4478884f152609aca3a8f8912e951d63e7806700ca) (q (ReplayFast.packedGroup 6 0x355c3a992b10fba486461342cd83aa2ce4a4a8d21246a1de4844906711e21b04132825904de213c3399047209e38cc8f182cc85e30bc41ee83db234b179c6b343db87ba3dd417883db0bce3f7a1eec563241a4f542fe943887b73dd417883dd07a6179c4258c251ad246cc1ed8d54909748342fe963508fd12fe2f38c25295646ca1eec2f103820bc42f383dd06023cdc971884b0a5223a43138779097d0f762f38b9d234a1da41ee42f19eea2c1c59c8b37165616e48ca875311da239447887a91056213c99d8af30ed20bc494e8617176e2b1459683d30ab2090c56e89570656044c44a85770c621d2cb2c5051a54613522d5c8f1109e070479b840f17720f5c2fe85630bf64f5437094590f22414c3c987171eae2e2c2d58e9d05e6414297bc1c11e6d4bae94e92ea9433286459652f396721de4478884f1e6e4bae1e68ac49a432cc46908b18a5cf1b8c2d952cf802a0e32964cb330c66596c4e452b7881a41ac17c827d295d4a76180928baa224e0c20652678bd235ca690cb39165e1de49b185e511ce0f5c59688bd24ba181c5298b35137e389248dcb310bd235aa25fc5fd1ad110466ba8b311ab230a41edc7532bc90bc63b482f10ed20f6c2f383dd83820f741eb87910f1e17f43718d691ace12fc5dc83d3295630921eec1c126be34844118d69185e16cc1e986e308210f6e7ba86130ed22ce459b891f12362cac3bc875311da239447887a923e2213c8f1926707ae0f741ed87910f1e17b42fe86e3165a1c742ac858f0a064682933c77911ca47c4473883110423dd4595875326be0e6456e832b2bf6499c0ae924f165a49ce2b193d4a49f15642e4859085e32c1c6728a4523660f5c1785235965e3e64595522d8bd23462900caf30bd232328ffcb070bd233728fec4d323b709fc720411182223adc01851d995e6179c64551b3960e179c66d51a5973a2eb45628bbd1d7a2e2a8c7cb190bce345a8bac07904e9451659885e71ac119f6343867d2cb1386e3c981a91c3543be0d3813ca1c302dc06381d0a1a30caca97441f883e3a9284ec3f32d4a2aa283ec7170f25401e6728f4724fd3eee1948fbaa00330bc2dc8c229fef35d42dc8d589fd311247f2d2091e9d3f7e6b485b91aa93eee5dc92df1ac53e6e1018f372a6a212a39fc63307b21cfa26cc75d09b251da7ccc3d9039247f46304f8b89ca3d827c4cc2724262eea7b6c23f27113dae4e4969d1aed3d1e7a38c2e9ed31b047aec2771eba09ca7b3c27704e6012c7aec0ed00f10d261a4907e9ea72a243174f4784062ef26bec4d90f193486690935f1af910469af841117793576a0a8d5c861b0c741864ead839e18ba54cd34f0c0a2a622bcc4d31d59001e00385789e87001c9db4ee9800e3ba279fc0072dd13cbe00396d29e07001cb364ec7800e56f226cc00709b11cbe003872e9d57001cb664e85800e3a12752c0071e8d3a1e00396048a4b001c2924e5b800e4bda729c00725f9382600392e69c07001c8ec4453800e114a470c00711c137ee0038f689bd3001c7f44ddf800e55721d6c0070759357600391a496ef001c8ed4845800e211255dc0071f752ad600395aa927b001c49e430d800e0c32350c0070d412ac6003963e955b001c8a24aa9800e577a552c0072bd1276e00389da9543001caf04a99800e396a549c0072b3d2a26003956494bb001cace4a5b800e552a52bc00729e52946003909c9497001c9794a49800e48d2520c00725f10c2e003830a947f001c6f44805800e201251ec0071e0528ee00392ea8623001c1884217800e085a065c0070195153e003854e8063001c0184a39800e463a51ac2610e5928b61fe914e9443071479b491d800e1d74300891c941b193ca8b4a05ab660e42370c5fd143d07ce0f9946c89cf001c37d931d09ca3b1c27389fb21b20a2c18591f50dc127ee37d84e51d8e4f644f2874105da3b024fac59b0d3d139e00380c9016e031c27347cf8df617f42d987cf26021d0c3b487b721de4f52411c1c10236208a4f0c6330eae55a239fc33118c21d6c39f45df86f64e921cac3950bbd270e37195768fbb0c041e98bba82cb0cc41d883d9263247fc20780fd02fa05943ee85ea937f1b8cb4649b1800e1d948b396209357001c99c85470c0a0c2c39686fb2606276a4ccc7450e920cec76090350f6d26566b6929d191926462a38ab30c5e55ac072936d10aa00748dc4983800e4ce42a386fb0e5a260c302860325cd263e32495da93071bec31693010f1a1da492749798a8e1beca08497587b23e6a4b3c59b2bb5253e9098bb8927714a4046953a925f090c66a4929800e1bec3948911263a5c6436c8f0312431d04760491d89b2199247ec7650e121e3a469c7490f161b6a458c09709f12296026857a911f223c1e18a9a911f13943c586dc9017287c3a3880a90b72334a88480b89ca18f4b0a85de8f9f17f43a387410bb61b442d9472195ba080c5984681975a2ddc0e08ac4868f001c54d816d0d010ce61a3833902411a6e3ae86168c73001c40546238bfa26aa30bc0070bfa4c7c26c85b285231c2414845b38bfa1e322c6c3b70db9139e27386e08a130ffc267c7110f1d12fe79b888f2a21109e6ae88b0884b139450f85df0ae205ba189c5fd0c55030630385a6817f1c249a640b18bfa3462033c007010a00c48c7955e80cb434409040358786) (ReplayFast.packedGroup 6 0xcc459c8b37079e30bc7a383db105a35e431985e71ad2158c2fe94a7260220ccb398d7a87b730bc1e883d7200d0e7605883c9110e02c4166839d0b660da482f83d1079e0f6c2f48cdd177626546138d6f0c66080c3e2865a87b70b3405883d107e60f3c416905f166a2b1459987210ea20f6caa145b38b660e7444380b1059a254c1e8884b23fe17a45dd8d5f2dee3234613891b0406158c0ae95350fba3a2c2f088bf12ce134c8ed8d6e92a702c4443884b1ae116ce2f385b292370cc45dd8c2704061f747e6927e8b670e742d947dd977635b44a98c268b671794597439d910e02c4166891b10961f741ce93451ace26aa1cec2cd1376279c1988a37073a0cc4101834f1f92207c93e89830eca1c0441685b307ae572c6b249839aee358cb39856314150e761ce8983184928de1e88f7512ce28dc19882031f922c1c6b149678df61d9432489672c612c1e2b185fd27aa4c040ae83d724fd28de2738c2493cf0f7464549bb87a20f745dc47dd859a02c43ee933913551f76443884b01620f447ba89bb13ce1f742f38add16561c8459a85592d651f7648d8f75109602c41e889bb13ce0cc42f382cd0df62b7459587210ab24ecc7e486310fba2cca4f3c5e715e526ee2f38ac4930709fc2b185fd27aa294c0ae84d3076a4c8c720491b81620f444438b9d079e3014101891b19b617f49a2927518c9246e6028f7519b2279c16680b107a2221c2e185591306246c4d5d345270a0e6c7294983973a080c37d905f18ca0ca49d98fc90c621f74670491b99b22e7466d8c0519c631942ac82032d65221e48d884b1852337c5988f751ab21d4c1958ff7242d212e1e780b08f9f4d3c76188868d3718cc97646938c0626aa058c6930162499c34d80b10d261f3c2f483cd1f1235aa3e7c3cb0d3702c434992670d2602c40ea85e90bce47fc68c8d5f0382551c2138d5720ce483408983611ff2309a058c693059a179c058869b1ad20f2c25f469b859a02c41e686930bce3dd430983cb097e35845dc8c2514c63f7c1019488897f1f3c2fe926881631a4c2f382cd016235d46b487cf0ac617f46bd93d514a651f42698e9d07d2386c2bd86e30823112484040b18d263dd416680b107a625e420884bf1a2a333460985b90236348a25fc5e71eea12fc6118cd91aaa208c1ec85fd07ae515c64444bf8382151c2dc875325620be43968701097e3dac2b195dd089239ac9ea44119fee104466f40b18d26179c7ba8613059a1a6c4258d1f1a3634545d68ccd1a2e09fc2dc80b1269e294c68e84d31cf2486a425c6930d36179c7ba82cd1306212c6aa85470ac617f4aee93d5269e0fa46ad956f0af5212e0e085e70b721d4c8ca92b111ce23c417c88bd109e103c1eb882d0a8e1cb43718f6b089213f4b1984d32aee338c6b292b50bfa212c64849838d2607042f38f75059a3fdc6b08cdf256a151c4c185630bfa577464793d5269e06943b48fa4929f1bec394484b8ed21e44a3e840524a91a4e166869316722cc458c8b2f0bca2cb42b1936307ae20b4599926d13911b8613f95328d270b3451b8f750d262ce45988b1915ba2cac37083cd15322b14a478b328dc34654472882b11ce20843a98add16620b345839295267607ec3908af3158a56dc964469b93060b32349cf7516722c64595919511ce239441888bd10561a4c579933b07962c1a349c3d307961da45628b31059a2c1c4c18b3504fe54cc72086e326ee16cc1eb8b2d0b960eca166c2cd1cfe1a6c166894f1f361a4c2f48d7307a23e22349c2cd0d361a4c4a78f9b0bce212c6178d690792158c1e886e119ca3d1c6bd8635023626ea425cf750bce212c3aa8c251fbe1e824a7c3cf05991a4e34d82cd079e1a4c1e88fbb0bd23e246b946938d264d141e785fd1f76179c6b48c2507a2253a7ddc3cf1f372ce46b8cadd07a2484c5624693a4021a4c8ec4d678bfa28c259bc15d02be49cc6b447dd9ec21d944b3473fac561e3a34dc2cd166217a42f38d6b1ac21a4e1e483dc859b0b3458c85e90bce34643118d168b572cdc2f485e71ae2188c6b342cd8d261f7434985ab059a246c39f91450bd2179c1e68c271776357c0e0869a8e7f2cbca4a926f15ba17941e68b2d158a1a6e2b18f9a8d270b342d586930e7e1a6c8d49097228a1abc1cf85e723b230941e68fbaa28b49bc2d5473f966e49bc56e83cd158a0c04101951921ca594459946938b561a6c8a245ab859a16ac349891b0e7e17a46b983cd1f111cfe1e582cc8d27075459b949507b6419c84486c104ca0964135826f0ce6411c827905d1c660b440ef83030d2516ae1668a190e7e4694166873f0b5628668b085fd2bed16ae2f38f75059a3f7c6b48779079a16aa39fcf7516722cdc5958753232a16e447688e511e21ea48f8884f25e64bac0dc8af30c5604b42f685fd14310b361668b19245a0f748c742cd859a46a41cf92a30e7e0b343ae9651246a46cc2b1920d08fe56540808a9b239548d65838af3096a48d2951d26f05991cfe166926f07ba46a439f839f236746cc2f391d9184a34861ec882297e357cc5f8473f87ba3dd48d48b0716622cac5968559073e5944579873f16650bc651c8576859b0bc416687dd9ae217a459b42cd85e20b3421383db0bd2179caa38d5e87b72ce42df8b2e859b0bc48ff82cd0bd2179c6af81c1241a044caa38d7323fe))) (q (ReplayFast.packedGroup 6 0xf2c15850a3adba17942f48b4a8f8b1d2caa68a92888f2f742f48ad08563111c26880b10eca0ac42e08c950f8a428cb178c7aa147428c2f38abf15ea24ec8ca50a3862a2e3c49d87729feb2bec2f38ca68f8b1d942688447056202c42e086730f8932562b185fd27aa538c3c847c58c2e32543e28b250bce34e23e2c7550ee623c442788e51056239c41887c512762e9a64ac6170eaa1dcc4738c9513ce18d4b4e84490aea155c92f9666992b1d543b988e51056239c4188c61127627d656085e7174124ee478884f11da1ea418090a32a2124364fa8b0e856302c42e082b12666158c977920c8563531cb4b94990ef2239c47688e51156204441888bd0f5220ac63091ff10ca18d49a3827f0602463422486cd12760ac2223c3cf0796111a2d6cac51e21111e26880b11eea4ea47ba85c1121a3dd42e08561192a1d2419e8a9309163fd42d684552852111cb4b84d30ef2239c45e8e4104fe219655f85e9172116b62458f750eca1d543b9969d11ce239422488bd1056111c26995770dc61a7c11588650b5a181ca63836d2d2d3fd68ff83712852531c8f28ebd159921967fa886495270cec5628eb715254ecea318cb4a7571584a5894d106ce192c56253979eea4e5c9d4d54729314e5e7ba9397121b4ccc48694c72d2e47941ec936312e54e5e2b08359192904460b9811086b30cec19e83591d6e55340184c958ac252c4a688c94a72304b4b0f91f68f8b1d54630919107b20db43e2840ca71f5b0c3c843a187421db419b824307e60e3a4e7d429152513461e584d0912b534456244d18d622254263c54108b6221426384d123aa4a3c27b490d921a17a44e752efa852047c5628a9329a131868f283b107b24ad40be8c61158d225635888950912482c82a87430e8e1d2c08f92ef042208fc0fc919d0d2d4bbe442920b0aca159c51c91bd01725a943089052912b1db419b824307320e3c1c981b32cb2193444a8139135b009464a48959d661e2c4d6463fa686272a16ec11705b9156e2df956286e32c3c2f48cfc85bb20ac09691f706e2077c16e92ef0ff61e6c31f855b11294c6e3b2931aa7130cc4b385383864a3a329abc12d0b254d0e09d93c10ace15da993c5e719594c8e65b85e9160116062c0836ea63f2c045b68ad3164e199c58a531b8e2a1a5a98cc33107694c0e1f79052a5fb146428d878ca5f3044c82a52f396b6179c6d552ed8ea61d5464d52eb8ea61d5465052c988b6482c82a88850aca159ca94944288a304840188451000d183e3079192a58f46cc41488f10eee4a7e3aa8751197546ce94a946b18d943260b585e09e4715347ba86271e4618148d950a78a86429c22e90c9253e13f2951c4012c9132763a88c9c8ed7150c46b845b25ea09e627e960929ad079e18f827b04f2079c179872a89131dac2448561254e3c42729c1cd1ca51bd607086f4a4ff014c0185267905a4d3c0db854d15324b1a79fc54308b64bd44428f3ea46b11943384c9d8ea61d5464e522d8a8e119467784fd253e19c26e8cafd1a1717a46594be59ba232fc5f28d0b23ca353290dc5e91a7d47fe57d85e9196136fe6df85e916c147d68a7860126b62aa28f2c27f2321470e06294e4a367180c0e880771de14696ad9889f913e0e5a8c7c80508514516320938f086a5372840c27b06f209d2803c769072e090439f4ff78c0e4d0a7efc56d1bbd3f6e201870726ed3ab622c8eac9f9317a46284fbb8442230a7d2c46522013e6e2b28f898ace3d1a7b5d1c30aca15d27a3c223042600c279fd1d5098d1cbe29d862c8c8b19143238ac488af115c3974ead8c8211ac66f4e79a1c218b2735c5270c4d394e2ff862c9c1f190cacc42e3853a0b8c9f84ddf8ede57426bdc1c12c1935e62f48d409aef152c29e80ca9aeb1da420286050f2135c6a3d8d71129935ce0e092b09ae31b8c9ab4d6d8dc64dda6b5c8d70161359e8f595989acb14643944d618bd22b926adc5e91681355e8e5961693cb279436e4d558ac6594a691ca390e99347637c872899cb158c3a64ce3980a00c2670c0470af5337e51c8ab499b30bb476a4ccd8806032a1fcc3f907f6032a64ac7470c962b142bb4a3d947a1ca2647c5b90b823362562c11f1589281619f9395140a0c62617c6990d2e148cafa4c23a64e33ba602d6390aed2ef659e85e7110a35fa5ddc5e71afd121e2b18486975b34fc2f48b208a2f145c83f4b9d8a9e3ab40654175820205d259cc8851b0d2cde9a2852727092cce47388e508b657fa598c5bf0b723642242c48504ed2cbe0998f3e960f18046be4ac5823a00c2521c5e71b6128de2f38dae863b073c1cd831d0851282e19f83fd28b20e5c30295b302720f1c015938693eb179c67949e79642179c69a49bb8e2a1c4c0654487a93a47921f6c3ed07365192242c487090a090c3b6807500ee29741c7839308064552243c4870e26383a1d7c3d7075d26ae07f8392932b07ec089835293074efc7bc49678486543a397ca5d0e5d15ae2b58dde92a7591c89f491ba9823c42463c82b2a05221e37c8fda90971394a2747dd82fa59f231ec6490c791f1618088c68e4327d43ff45b3a6120a82166c33f036a06c418c839681630b3445080b087b7182c9f281af24c10e76308902c816302c41e4839c86470c8c8fa439d873a2ce4933839d19ca35d452180b1059a26ac1e88c95177a) (q (ReplayFast.packedGroup 6 0x2fec5f98635236746cc9da4fe595ae2bf457d869b15dd31c66278aff2bca31c2606c77117260f3405883d3074e0c5c0b28c9d0ee623944158fe523c230340fd9543258e302c61a933b183530361e687a10ee6239c18b88ef0f5623b445d88ab181a18ec901822b04e201b4022815918364d1c2a3921c82b30704522836b02b1480e8d98678981b307475e8c0ca3c347845ba91e5967e2c8499d8b0ea3c32b7c56d933b15b144de5738b7516bd3f963b988ed1176239c4108c4f226e3d8c88a8fe508ee4c148d9c54728dd35e65ab8b4123ce2d32512c1d51af235ec512935e96b72c9c0e48b5a97272e4c89cc21d11852e4e0b287710d820f4c5c9513796c23ce46274fe582362d9a32bd2990892195c7f2511582362d0a65fccbf197632f400f8c9a96ab2d540e094411a7d42762248491087e15d26a6cd4d003e34a2615c6e518561b121fdc74b15250b361fd82cc92cf1ac44b34b078ece2c1a7f4c3ef21391a4e2fe86929f07035488a40e181c25912765d6c92af11ebe2d887ae80170294005441d8a0a107272dc51f2de5200606f88008397037c0e54035835e00d26fbc54709f918363b3860c910301fc44045a580be16926f0c0612535375e02e91e09b730d0c72d4d7380c637826a1c4a11f05114e04484528f431d543d0400b8146002a06ec0dd2dbd12560cb8494883b065c20e4cb78b6a5a820e5c1970395007e3ab801e99574f0409d85670af51fce65e9213172d0b76020882b0652550416e420b8fe6082a601c4a7231918de22586370cb12d5659081c916a9059615881650d621dc45c9c3a7228d2cc65428af1038631f2542c1c1144f072457c44c7a9460aee0e081c915c505961588771074e19cc0b284c703aa451c83386ab0d4a02c43bc88e711560aec11f8bff12b247fa263d64f144e05943398a850d56131c3bc88e7117a2ffc5988c9b15f61d4c90b873b1ae1131e1588165144e53ec3b988e7117a2a143558b3113522a642634b318c6a35c2542ca2702ca02c415886730ef223c44278a8517fe256465f8b9318fe4bdc57d49598ef223c442788ed0f52239c45e88ab24264cdc9a38e9904022e645c48abf12b22e34103844b0dce478c52281c102362cc25ffc77911ce208447287551ec651ac5ba811b008220ac1949541167e4f5c16e4b758ef2239c41088ab0c6a3fa49a34a858ef223c442794fb17ca2a145bf8ae518b24bdc60d4a858ef223c442788e711564d1c2248b75022615ec8268743150a179c0c38b7b188e3cdc60b4be597de2ffc5b992f715ad2dd63bc88e711564cdc31a8765150a179c5f28c2116ea305c97395c497cb29140e083d700d21e442fe8c30950b2af456d893b15d508fe3bc88e7104208fa513c2b1189e05943bc88e71042593c11fc23f2426375c5b0423fa8be2b420b2c4ff05621dc41d383cd02ca0754833877911ce239447888ab104220c4415884f047e044c90682bb144e2a14528d4b7268d289e9ba8d8f196a340499d8d428577289c627423f8ee21de447388ab074e07548338a51144e3d8c4ab8aef0bd231aa0b2c4ff0ee20f3415883a70ef2239c4558821047e044c4de8a5102ca3d8c4ab944915de4d1c22485e712f631a20b2c77911e2213c47388310c2653ec1ee916702ea13ac81891371806172c603816517e908fe15884ff079a1de4478884f11ca20ac473883110421dc41d382bb17ca1d9464a823f150b46cc0fd890d1fea279c54291910756541495b423f8ef2239c4559337268e07ec224823e97cb0ac43bc8a5111ca20ac4eb811b16862c9499d8b12847f08fc2bd42bb856213fc1e6877911ce22ac3b883a7189e53ec15d8c0b17f22b9475e8c1a8577550c9a381fb089215ec826823fabb21d1c3a585652886026c0228007047e0aec1384b31a73637dc16985a49523530c5724a51a88a313a513d585268e280e53f949693bf313c7b18c831ae62bfa4d6c6a50cd9254e1358e0c9297007404d805528851a662f38d85195601a40e08d388aa308fc0fc44d18bce2c4a1acc74b06b10e4e3b284d085630f4c158433d8ae62942158c9ef067a0ac419b83990eda090c1c7839303661aac380934f1fb61a649388523185e15449a9464b8e96159c2b28a5b06cd131e35587010eca20b49a7939d2d4a499c617433d867a0ac21d0d5b904e50cf61e5882d0d565a9490142b1867a0e8419e83370eda0e64121838f072606cc15889530eda0cdc1cc8243071e0e4cb2c864b07ae04cc9778f75144e4d8c548435d8aba48fa19ec3cf067a0ac41ae83cb25d61dd447388310eca3254263894b0bce4c7a4a5cdb91a7632b467c91e517a9131e2e080b10d62131a268cde91a450d76158833d07962cc4975877311ca20ac473883106ba17a498f435d9b22351465b933b1a050cf64a5848901620ac47ba85610b820cf41e5835d0ef247cc268931f152617a42f394291b550d767ba931527550cf67ba8489016217042b082b103f608441e58be5135a0cf41ae857b0892211476587f90eaa32b42f28cb6935b52c431888f69297122405885c107964e5a268ca271296277c1e58ebd14050ac615883990486134419b8765071e10141c989539f72005401589ac89a33dd415884d10162170419b91390732090c3b2839302660e3c20183f325de02bc05e83250aaa55d433e8952a5df296c9d542b1879e) (ReplayFast.packedGroup 6 0x44dc8f080b10b2a18ec3b988e711e2213c47291f111da22ec5fd844d0a8e11dc9da867b0dc61cb417c8321081a21541b596f10045165659f8b7515bd11365b18ad324b62baa102c205166904fe7dd813e858b2a1cb56864512090a065e392f71b4108366cd8d5126760f2c6874205a3e220ac5b38b43025a11dc2ca8593272217b439c83d71e8a4ed209fc165040a04fc1068d0b0bd247fc2f389c914fe3292106c0b103aa2bd457e8afb15e2289c4e48477213a41da09fc0b1040a0b140b28c9d0ee623948f888e7027e083490d88ab268e11244bd94c6841b2c7c2f98b211636479c4e48a7f163904fe10282c503aa0d2c5c98165193a1dcc478884f11ce22ac37489bf13862d5484490670826103c12c826f04ca413c7199047045a0dac01b820d0fea3ed43f88ef3027604f409f844d250e006405990130502415a4e1d34714a217a422481130bce25ec9f78d7e937f07546bd908920ce09649a18a248dd332743b988e510561ba41e591e48dd31dcc47388ab268e11244bd877311ca20ac473883118c20f2cb4b45f396822d7c6bc8a7f196d0b163b881d51726059464e877311e2213c5ac908920ce1b04132826b04b209bc38c904720ba413c71980d9058a415c2268fb52b02103c1b593b2889b04ec09e802b018a0a72102cb9302ca32743b988e7117a22ac10289d7089a17cc63b8c7f190231e431a934708ee524422486e31bee58cc2a38d710e5a01142cd826b225517ce64e877313ae17cc478884f11ce22f445585e70dd202c431d89bf1936151c0e09433276926fe9a384490382104c17c85472c6626fc39646e9997632a49a385470ac6112427e857b252657722f9cc9d0ee6239c45e8abf15fa2bec4e485470796112457791fd09e9113664e877311da1ea445d88e711561dc436080b1197e4d1c1ae844d190230ac642444d993a1dcc47688bb0f52239c4559347089a112431b88bd1d324cdc478884f0bce17146158ca1195a11dc52285630bf6413476b8493278237840938ff28b8b2e5497b8cc286bb2c0457a801f15f908165c98165040a1ba405885c506ba32743b988e523e220ac2f98d491a5218ec23b949113ce4e4437185fd29b517ce64e877311ce22f44559347089217cc3b988e711564d1c2248635117a179c1e58a2324be155c2bd811f1bee58cc04e84d301ce270c2a94a23999e33442a38df72c6611dc82680450b362c622f9c3cb2c662ecca9f45c5816232743b988e711ca20ac47787ab11e2213c1ae85c5144618ec75e8a4507ae0f2c67585f31219288e64e877311ce239441588ef0f5623c4427835d0b8a22f441888ab266e18dc2f38c6114452c661b0912a94473a6431d81c1148a104c92083e107be300c1eb83cb173e2e842f9d3b50bfa3d122e2c8310b8a2f8c33383cb1a0d171638c88bd106222ac99b8c610b8a0bfe0e08a45082649041f083df05fe0a9c7208eed2a6517161e58ba486bb32743b988e523e220ac2e28b1916422c8c58d863506b9171664e877311ce288c058877311ca47c441588e70c76184c4188c6116d211dc09693b5272216542c986ed07c217142f988990bd52da61e58b08944720c4567866707962c42374c613193a1dcc47688bb01621ba45b48ba91a9a004e31d877311ca47c441588ed0f5222ec47388bd11564cdc9a38e990c6e11346158a231a5e2ed42f38477025a52440ff93910b2a164c37681a30be615740094ba981621dc43608c9d0ee623bc3d588e7115635246959347025a179c2248d370ac64f542fd904d027e124c089957f1fe52da60588c9d0ee6239441588e7106231845b48c9d0ee6239c2f380b10ee21b04478884f11de1eac47687a9117622f445581c1148a104c92083e107be2ea46068db11b2e158c9ea85fb08ee04b409f84931fe53036478884f11da22ec00f8f3717852ea699b93471d3218dc6158ba918070bfc1538e412a66143496c4ba987962ea25b4cc9d0ee6239441588e7106231842f388f1109e23bc3d588ed0f5222ac0e08b6917c63cdc6e64b69a68e11245b481130796413467a4b6980d2056c5e28c031b391ba664e877311ce22f43748ac316422c8c5938f6f03c11ba664e877311da1ba45b48bfb8f5222ec372801f2a222b1a5b4c63b0ee623948f8882b168a0d7623b812d276a4e441ae85948dd31dcc478884f11ca47c447687a9159e2da45a08b5f231a5444180812d196e1264371840d0b2a0f5caab42059726059464e877311ca47c410286e91a3e34b46a88d4b2b0211dc4e485950b2611242f685571bee51f4949857a8dd332743b986e9193a1dcc47291f11d7a07041e580b11a1e342467689c908ee04b40348449174f164c08985570af51ba6472882b164a2d0c99d83cb162508165c98165193a1dcc478884f0162081437489419d7a07041e58ba71e6e3442374c8e523e220ac47688bb1a5a35446a5958108ee1654982939106bb17b437194da840b1dcc478884f11ca47c447687a911ce22ac5928b6d128225145b38b4316c22b4479b935923c618cca468477025a4ed431b81ff040a06f42c986e906b92e4e5c985f902ca32743b988e711561dc41e983a717f607548338b5916aa131c31a9347089225ec6068a85298d3036a6f8f4e97f70f4c5c9831702ca32741e680b1181a31c47f28bf3193a579490b8c6f18ce1cec8d94bf397f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc0f080230026059464e877311ce22ac9a38449025608fe2a0857509ea5b3c313412b993a1dcc47388ab266e23c442788ed0f5222f46e883d310ca2a1410c8413054e390426992f5264501ce0f080230026125c0b28c9d0ee623c442788ef0f5623b445d88e7104201cc5fc8afb13a2326c65d81c1148a046cb7c83330826056c1aa815505a600dc0958a7680e71dc41d381e10046004c24b8165193a1dcc478884f11ce22ac99b9347008611242ba857d228e159c09092c90d7a011c0268be51cde3c549098a1d1e6601ca116cad70bd22fda0f0c02302ca32743b988e71156320c63f934708922bc44bd85e718f506ee5e1866719d5008e0098023022b1ae40b2845f1ed619c413191468047004c0b28c9d004608fc08a81c7037622144f341bb8ee6239c455934708924cdc02188bd1d3223b445d833305fe18ec24b88ef0f5615d42be93430aae044c92f81e103762c9c0968280838f2c6c2f388851a49045611681650026008c11f8c9d022a071c3b988ed0f521dc49a1844d08f60e9c31f447ba68604b40e080691f6a062c0c08e9d21c20f2c76d87c71f5511365668219025a2d8c140c6bd200504563b988ed0f520a041ef811485031dcc473882111564d1c32b828087bf1af43b5428191564d1c224863b0aea25ec2ab925f05020cd656f85e718610a064559347089225ec5b485e70796339a11fc22d0026059464e823f189e0a041ef83351a950f7e011844d07be2c92226c165193a004c1168281047e0cd462743df939211242be897b02261a6219ad343193a1dcc478884f025a18fc80186bd04d625045b68fd306022b42140c77311e2213c5a18d2d05021af42f48f231b1d06fe61a8f39167d06ee096806902ae06ec0df8a76838f32740e343338c761bb423d8676838f1dcc47388ab266e4d1c0218449117a3a6424b85750afa155c08981c711f50bfe31d86ef128508b61e992c9002508362688cf68047004c0b28c9d0ee6239441588e71042083411683d300462c8c2f388851a6d008e3b988e7115622f447787ab11e2213c17f88e510560ccc1e5802286671dcc47388ab266e18d49a38043089220e424b877311ce15d42be8557022623640e3c33506661dcc47787ab11ca47c409680690b26055c0e3842d1bad0bfe5e28d2b168236540e093371e6e0bfa116c771074e18fc5a087a1186d08365b38f39041a313a09fc9d7196904565e182191b2d008e6ca933b1a0d004e0b28c9d0ee623b445d88e710421dc45c9813f074e004c0118115045a31dc5f78b89190231e408d9213003e0d5463f8c8503f60d7623293ea845b059409f8b93002632743b988ed11761dc41d3802311e2213c4738821045a2e2c5f881c118ca3cdc90091d9097e324a116c165027e2e4c0098c9d0ee623b445d8771074e008c08a822d06ba1ad48a3435d8ee20e9c2f48c9d0ee6239c478884f11de1eac47688bb10420704522841305f20b4c1ae81190236485c1aa96f902b6055439d81fb00da067c138822b07be19ec23b8475138a494a1efcb95242632ea1aecbf317ed08b60b28c9d0ee623b445d8b93027e1dc41d380130046239c08a88f1109e20844728be50b8a18ec116846524122364b018327065a119432a8c9d0ee623c442788ef0f5623b43d488e710421f9c0e08a450236104c1eb835502b60be43fa81fb00da0634543827102ba501c18c93ad18e646345c3422d993a1dcc47688bb12b232fa08ac771074e32743b988ef0f5623b445d88e71042313c6608c83193e324408d9217038211dc1aa89df02b61cec33d81fb05f201b4b444023993a2afc56b8af515fa2bfc579835d242611dc31d8afb0cf619dc35a8f5f249a1242009cb93027e059464e877311da22ec011844d0026045416e8c13045a17a435a922d183108b660a8c1d003e308208ac13f00461dc41d3811503aa070483341158026059464e8773172604fc01181150d02131c478884f11ce208479c81c11e6e30b208ac01300462e4c09f8165193a1134263811482b3061c79b41158ee623c442788e523e223b445d88e710423ce40e08465022a056479b8c3b08ee04b45d3806882b32de400f8b82822b317479b8b808027008c5c9813f02ca327422681150bd2179c3d08c1b183a304c0098c19182e12fc1ea41158162059464e877311ce2e4c09f8023089a1dc41d388ab022a07544e18b5520cd04560118b93027e059464e877311ce208422688f1109e23bc3d588bd115616542f985470c761dcc47388f1109e23bc3d588ed117622f40e08a4508260f841ef82f924061cb4116815906d61b8c06c806f02aa1b1c33b81151ae517ce3b883a7176d16562ca87191e722e0462a82ff266d16565ff8b8125ee3172226cc4f047e0b7694c8f63040b07ec7484023827e2e4c0b28c9d0ee62394102802315b62b0c94c8f63065254bc0fd8113120a2c82011c165193a1dcc4728b93027e1dc41d3820505ba23b4011844d03aa451c83386b5292a2fec5ad444d8046059464e877311ca04fc10282dd0c76165456e8465089916560118165193a1dcc472813f040a2e4c16e863b11da2fec232844d15d6131e35a922c889b239c41088e52412522a011c165193a1dcc4728771027e0e9c102802303aa419c5aa8b75098d0b7641c8ae716824a6416e8f628047059464e877311ca04fc1028b931056) (ReplayFast.packedGroup 6 0x39cc83481471fc12fc65b885e71b792fbe7e2858897cb1b045794be3815e02e40e94bb19762169a5cbcb971e4d2f7684284a120f12ef67ac814d028e3cf25ddc8672ba92ed65b285e71b652e7e5cf8e1c8ad71924787856b00612ece32494b0974b2e945d984a9094a3a825d9ce89095645a25d8c0c720dd2ea67fe92571c312e9e73291170942443a5d2d16b22fe129c7534a13942638725cfcfff094e3faa5cbc4ab09423c825c1cb1917052e5624f8e128ebf1d7c5b74b7996f2391a5c9ca4301612c965db8427964a109a5c5cb2b08512c96a7a8b24971343040a58fc08cc7198c3bf4b879c96126c72440cfadea29dc0678f12970744b47cf8e6e96f342ec25090be96eb0bbc14d4b6d8db61b74045863896d3391485584a121492d660e789da96732ce4727849f1c952ce625184ab21a52cc65988e50966b394486a84a121bd2cc6867849d21a92cae05a80c503a5219e6ff8866964f4f847394a43a256290c8928e6c964b16f42db8d9296332c64736849f1cd12c662518f9495ff460c88d871b22fd2bce7399141094244c256ed0f525d251da560d3a5150b45943c8477f8efe449a528cd9303862d1a521d3ad0932399a513c08b09ed289617487168eff39bc24e912c8ebf179c6dd43a38ebe0e8c3bf4a239c12521250ec93d14ba4d2a50cd4930ee9270e4e1890493bf151c349862c93875ab423290e72886013c0039693013a02dc07484eb23bd250e9aa8547128626feb0e925492b322ac45e93472a2655da49cd3331271250e2a3956b156525062f5885109a9121612186b1090924963b48243269e1c043558c2e923718c4a0e48fb83f60aca3f9c6231fe91dae949936101391bbe179878e8ddb2be42f38ca48dd307ec9c64699860648fa340c1fb120919c60be83b0818315a43b380c0844b24142329693044a001a32bc5e915d519168a3913f0e4e440a31fd355252637da16dce992aee390416d92ac8b8b24ec56685e7179d16565218b6286df58f4575412f87c204bc1b7448987b20ec40bc967c866b382439641bb8376362c2dd8d58842f18d488941bb8b6a02c2009c0130376085c2dc85c1193e324492c84892d52112466089c9197908fe22d823e842f085c00985bf0b8206ec7ba88d71add085e00985bf0b7206ec6968d8f0b8a33b45a18a190bce36120ddc0130376085c39285c10b722bd4644845f12f6179c64b4217802616fc2e085b903760cd47ba8216866b17042dc8af51912179c4428c96842f32c464c8c8d09124964ab78cb2838f49d40fd88c2837706ec39280130b7217040e385c50eaa1dd447388210ee2085c6478b2b1e720f2c800421780260cd42dc81bb038e1d543ba88f1109e239c4108e9708be044c2ba897b23f21d1c0828565207e165431f82170382179c79b8b38842f249410b82c48c7f2efc2f9c5e7158d165656f8c3b25ee2de225fcbbb1679071e0dd80130b7e17042dc84bf1eea345422f897b037f34942f38b1a8377004c2e08d6b002606fc3aa81c70eea239c2e085b9066a06ec2ca80b0837720c41e581ba8b2b16543aa92cd089208fa2cac0130b7e17042dc8d6b00262ef4a7a41bf8b2a3dd400985b9037d16562ca8012838f004c2e085b90eaa1dd447388ab038e4964224934711ae346a0e3c1c71a290cd61e980130b8216e43aa87710eea239c41083350e4a307c8008f3916550cd63aa877511ce208445581bf24b23c442248113268e47e49648c28837f1d543ba88e7104206fc96684490afa25ec08991f9066917163aa877511ca20ac19883d906de0524b3e45958b7e1d543ba88e7104222ac2ca85611e2215d4089844923f24d1c62545958b7e16e43aa877511ce208445594f71b1647e40898a50897f349cb548d1888f7556446c447988923e1a226c1c317610cce32094b0827f07045ad4073a3723712009c013027e01cc641877911e2213c1998cc715fe070479b900d172d0cce09f807319061de4478884f06661ad457f81c108260be467793b2866704fc0398013197a0ccc3f98c4f05623304b5389c880e7004c392813f00e6004c3bc88e71156496422493471fea235c23c4073889a3eec09f833300e61de4478884f166211ec4328f37264511ee2268333027e004c039877911ce23c445588bd1662213c8ff8865268e4cdc2b0841308920a9c2bd8e41023e134c27d84f50a960272226c333027e07540098771074e1de447787ab089a2cc483486b90d4a48042328ffb20c2044c4de95d320c612740ad444da3fe2194909822c8667403400942e585a6421a0b2c5e917b904fe0098f75027e059417242ff885a350a172c13f0eaa1dcc47388211156004c5928f39189e0ac46a8925908924f0c7dd8d4a83c347aca25416596b24ad40b28b130bd234020b2c3cb0eaa04fc3b988e71042004c48d8c4e827f04fc7dd813f0026593c7ba87550ee6239c41096a903c2525cb6591f8827f004c7ba801302ca0ac409f88d703c2428a140c5e9158107863b38ff71eae3a2a0b2c01302ca04fc0f08ae5148a17a41eb914f189507863aa877311ce208448d41658eaa1dcc4738821027e246c60d413f8eaa1dcc47388ab2d4e4d1a095c2e504910456801813d2782582c0d380239f423a9c0a690888027004c08a802280e7573463e4023804601cc57f85e9027d01ce011801300e6116c4bd8ff480e7)) (q (ReplayFast.packedGroup 6 0x13a4701443b80d2093c3b48fdb0df64c747608405087635dc51a443b80d24c7414a824f066e38bc08f811d0d89093e1e583cf002601a437d843b146a087c108931d13f628e412783650ece4e042bd8e2709da43e221dc069079e004c98e86fb052a0f2c4cc8367023e04745b68639100e1b6468784df1eba10ec70483210e4e323c30787712c12109c15b443b8e5a5adc138432592421eda127c6fb0a8e14f412787b70e823b04b32878c849f4b6c81a80c50c224c02034c29500d20cdc34f8325049e110410885ad1eea10ea220c069049e1dc47ba8295064a2eb421dc8d72b91093e14a8069066e1da4192824f12ca084410f843b2cb21d342b38a391902570c22d886688771da48f58653087611044338f7892cb093c0348295066e1da4717811f023a3de411e85c4849f0f3c03482950ed20cdc4b28211043e2d1401280af01723de40e8813904a2093c5f94965864a01a414a83371c5e047c08e86c50112022cae18e3b0dbd24fe3b4840304820e3a47bc4e52c1d219e127825110ce1334058432580d20cdc14a83250d3f1db412182b10c92596207acc8501ea09ea2e2ca930ca600c43a685732bb116560e48ce6864b0f2c0348769066e0f3c34f832503f6084410f8903127e28e43a6863111ee279c2ca85c50ef1240e2b18ce512061114b294903a666339482691eb16ed0c960348769052a0cdc34f942f079e300c04280af01760c9439f83d71dfa2594522890298070a540348771175b38bc08e811f0ed20cdc5498ac5047a3ee446b8f68952711549b485a094db057c81d469f8d3e2a4c0fd8bad127f24e48cb893f0bce29b25d6c0691526087c1088295168b0cdc3628a39023a15da580c7530ea2365234fca93043e01a43b483370d3e04749064a9380d20a5419b8e2f023e0474362808901161b7c31889390ef2239c455865908925762362c7690c721d34b2c823d14711a7e9998cc28d2f18c463344638d8a489423146718c6619e2261c4490a5247721fdc7472bad01a61e583cf00260fec0df80690b8202c422d905511ba047c3b541bf8eca1c24324934d2a362a4c33286050d2e1a7c20386b10b360bb47314069879e004c1fd86cb1eea327433883fb079e0a547ba8c9d0eee239c00986cb168a044c0ba93c106ca130cb3381bf193e31ec58e8069025a05f47d344c39eea004c3658c9d0eee23c442788e510561dc460184c31a222eb49938b0089870f641b6840d04560be413982710d82130c94788dc98071b2c4fa8bad19f22c562f38b14975b23c442788ed0f52315a549c7090eca02fc839878e88f30ec4663918a87f70f3c00983cb08f21c247a087ff1766385c1fd4479879e1dc41e58a93052a075423c87670ac2235c360906916aa0f3c0ea9069298e35eca4689c903f611246448c85025607c413b4a93879e004c1e58af886b3158c60193330eca19245498ce4852b0f3c1cc801306b20f2c1cc931d0df60f3c1b0857d0aee119c3a1856714722db4760878d052a3e4a23ccc9d08f21dd21acc3cb06b20d8482a8a0d8b8202c21accced07320f3c1ac8b5506e247fc95a8bac86b333b41e7839900260d643ff8a0d15f31394b2a4a0d993a1ddc23cc8f1109e239441588ed0f52531cb4b84790bd2179c25f933b194911e623c85e51592554c5a84479897e4cec57c43598026235c2b0931506b21de4506944b11ce18c432888ab158a11e432c4ced879e0e640098f7506c21b2c3ff8c9d168a19c64f3877711ca20ac4738831121a3fd48f2867125692d165a28c9d2cce06fca7888e7193e34dc63d86331392553c92f4c9f8bce15645918ced15e11ffe3b287090ffe327cb47898e968b32743bb88f1109e2d144fa8d150bce4bdc67c4d15962a34545884b45993a1ddc478884f11ca20ac6888b450bce070479b92b519592d16472882b193a2d145808afd1a2b24ec4e4874329892d161ec933b2a0e2d12688cd110bce070495a8b8e9a232afc99d8ac69a1f1af49bc4d0b8df634262a38ea928f533de3b28c9e99db18cc92f4ce783822b2a667c1c903822d72665c4492389331e13e815d2491318663096e68b5b1584aaf85ac998718e46724cc198c22ca265fc54308c132f622493c2996b015402688dc994317a46e54c9f8c921b6c4038696977b2b1422a8aac94272ef45098e04972f2e5c6f54c2995aa179c5eb4c15a16a30a40178c1499332cfc23b8b5e991357646444c938e8615ea648d259084d31966488c652621324603b8227191f58740e8862e8d1b1a341394aad823e2ab2646d2210925138e2718030886f10dc2768eb11cf213aa63cd1c718f1016e02d83669913192c2bd4c85a51e5adc27e4c83a25e13f207ad189064a03d427e4c81a4d646f4a904c7f9e963c0c2ee4c79ad6e18ba63bc6330cee437432d4c738c9e138e76484e2982b193c60a4c7185d20c92637cc6f093e12ac74a4c6f9d46128c8b94c1f8d56307c37c91fa825709ec095827698cf1b7c5ba86d8946b28d43944c659d3a468c138827b0d620922630c1c30382351a61dcccb025a368a616cfc30946382a609c0c518261b047464c2ba2ba39f425091529853123c9bd90b50192279260fc6ab21221924b1886f91e113056ad086d8980700b46014c13818a02cc1924c0d914e1cec32d4c0389d2583a5ffc251228d138e27186de97f7370c2f48b6497e7) (q (ReplayFast.packedGroup 6 0x5644b6d838c8bbf181c9a245d387361d043a483f3127e1cfa2d9d389025a493a2b4c45f0ad1169e303950a8ad31a8c3364553839a2d622a8c5510b7653fa2a7d5950aed0b5e2b6854e83bb0b5c0ee4551986616d4613454f8ece5634a2541df855a3c820ebc1df2c6e075a267c6f90d5247ea265c8c5099602c221bc75318b50f9649e8f2e87bf19fc7a643dd8ed2565c2ef8396873b0e743a643a3899e0a821cec1f914710e66384898887271014666438fa16a4dec36e43678c921c821b2c3ff052e41ea1b0c4df01950d7e14b80ca83db07b43f1435b8e221c3c065435987ea57b219ed25d06790d5e3aa83310f590cf63b385690c0e5a443c882f50e2e183429085d286770a2c00943358226047a189c54f0c5d0b162ac9538842308446518757198908463ac875b1b3d047e81789c280d3435c8db8068823b1acc8534111959617945644069818a031c1fb907c80b70f2c02d83a30222016c1d183d300d24834034856300b61d9416285b32666047408f89cf04210b16034835900b501a65bb82c506260cdc02d824329061e7c939806906260f3c02d876d066e0b14121838f290606cc4f783d313063de401087470c62192466c8025003238bc2bd81fb089210dc3b68243071e520c0d9893f22ce5b448aa822101ce02349b6928f2d6219f4b3d963b066a0cec32f88b3102e56b4614433b96ca37542fb8be6866b374c5f58ddb060254c2189c05b07a61ffc3b283cf192a0c4c034963b17e230a4180875f2cf609fc41796c68423016c6f4876507261d341088f6c85171c24b3780bf2a360a2c4b242c586ae016c16294290ac648349998894858b2ddc1af82c486271d94355934f105a1c043029073080e30bc2a68702858b016c1cc8765079e32541cc805b0eca06bc1e987ff12422b04034932d058a15f42ba8aad0e8e1542162c05b08ce0b1408e833c858b15dc763855114710a0e97985e90bca2d4202dd26f00b5088654484f880b70f2c02d41f19aee1cc207acad50bd22f8202dc3d301ea0d8402d822103e20cdc49f96eb282a09ec3b4934b023e0d9454982c50ca6009c141427b8df64c746bb833480b703d40f894150ece0d841ef85610442047408f836506b6016c54993cf2b05088678881f1879e01a41b080f503e20f7c10fc42703aa2a14a5e41f181ea0f3c18983cf0a8e264464786fb0642154a07ac3d300d20e740f88221042203d43b48337043e2be4481421f80d2533c03481f10442087c0fd836101ea0cdc3b483cf04f606bc05886c11e6a0cec1ee836708920d9464443dd96e2344c6de945114d90d9e33088ab119a22cc427963b18520f94945433b9a1a2d946e78db31b32057c23b903a83e30b1403480f506c240545d640f581ea0446034839c80b7016c08f8f5d03e21bba02dc05b06ce3d9c19d86ee81eb03d4088821116ee50a49998ac5241904461e7806901ea3eec1b08bff02223554b04888503aa02c4360842707ba29448bb411196ee03d67dd8361079e03d4108821f04f61b04088899928521b2c2fe8563158a294c2fd857b09da3204aee427b84f64152088c0f504223eec1b083cf0d82169c4cc8bbd0c961f140884999815e02ec96993828b4f02cc9698c128223556c09e811087cb0c0461440f59f760d840348b6d023e09ec80a80f484f7116c3b588dc81eb2db4058811f1ed21b041e780f52af231e45de8c1304f6162411d8a3b2bed03d664280f5047604aa1b0c3d306c10f76360842721110d861af806906c20e767ba9547299d0d861e7839907ba0f7c1b0857d0aee483423387430b4e0f940ea8427073a01e442143e59a1626421eec3dd06c241521eec2c500d20f3c36083e507ba0754213899887cb01a4a6783cf00d20e6416280b107ca1b0461d8bf118520c041b083cf0aee3dec6468743193d30ee1cc9343079e01a416280b107ca1b040898577191a1d0c61d8c9f190d0f9669885b707c930ee61d8dd91b4611dc7f94c8798520c046434c9f84d216242a484b922b61e3a643d11b028a3f5a640ce9d0e2e386a1f2cd4f190e354c6988cd71a7a1d64319812d08ee0cc41f243138c2e17f418987432d7e57da63bd5871de13196057807897cb2f940584c0388ee31da175c6fb05d63b025ffd1e906cd2dde03494ce96db0f3c1b3805b0e8a0cec63286ef0d823d9a5a2d15b0fb50e7605980b707392a16667906694a3294466084771af507862b681e094b732845b846ef849249dc377499998c242224b2c605080d171689d85c492434674919878e90eb06a43c846c59c0221d43ca44cf853640d426745df8ada16642e2d28d0f21169e2ef8a84835f05cc0d781b10f2101a61e98068887700c46fd80ff0b4d0bae7c9878c8563510c026853f013a13d405b942c80d33eec0344037806e0baa127c2d905ae432a034c069049e0ac414ac6f91e825b42127c3cb0876093c19b8069052a171414180270052194c9a542838ede0cdc7ed94152dd6551c6b3936b019638246bb84f909ea4a3c04b84550062296c14145c580d210ec127829507be2484a7a9339066e1da46ba906d0d8a382411e8cef0b8a09447174921849e0a5421d83370ed21b1411e85c517fe38ba2e2c11f023a1712433cd7513b51b163b48fb923d6260a266c4cd177602c234fc3ad0db516b639682570e51138e31c84e287f70fecb5744418062) (ReplayFast.packedGroup 6 0x20ac1af822d06ae5a5c1ec836d23161a6cb6287a686af078c0219213002604bc3aa877511ce0d7c116882111ca0f5419d8357111e2c421abc69d07b20d5c0a0967c845b010c5618b05298e0cec116435f8eaa1dd4473883109ca3d841af84791622332c4e4435f960a08b634d8b2283c704bc3aa804300d21dd4478884f11da1ea400981e3045a0d7c1b785e7292e305c1e68c5716f50d7e47687a911ce22ac36584e51ec23f241628449278656fa162c4e523ba4cd4aec852901d21c7437196b521b21b74304835e845b078c0978755008601a43ba88f1109e23b43d4801315b62bac1169497079a315c55e422d95d61b2c27283cd1ec22af4462918d098627220f1c043025e004c0f187550eea239c418822d0bce301c60b83d90fba0ec2116c7550eea239c41886cb0bd2302423c8c1883c704bc3aa80690086004c56d8aeb15b21dd41ec88e72a0e20c455e8479292e0cec7ba82c4825f04bc90981e3045a154c1e685e7171d154e909804300261b2c1e68864845b0f3455f41e3825e010c0f1822d0aa6179c3768c6906761a6c6544553808604bc0f1822d00261b2c2728f610bd231ac34d8cb2845b010c57785530dda0cec11645538086004c2728f61045b1a6c57e41e380860f52097c04300265b04365822c80d301a41e6804300260adc03482a50d86154c80687cf193a15742fe877511ce20843078569065247e42f4877511ca20ac47388310bca2c2c59d918b07620db409781e301f61a422b4c04300260adc3e78c9d0bfa1dd447285e915de2bd457b8afd0ab215a2307c04300260adc2a994c68bfb3274021958f298e1dd490a88e711ca20c42fe860f091233c4674889519fd183e5a48b57112a2cf22fecc6b196653a42b4c6332c0515760218013056e01a42a9900d0f9e32742ae877511ce17a4162455d987e2fdc5718c1918121d540af877523e60ec22a9c9df0d26151c98092d52615112e93a86ec852b18cc9da41119a6e1a6c66840bf8a8e1be4a0840698086004c14a82b707aa02fc225850d022201a43ba44e78df6343a088c0430026139c28688e50086004c15b8a0b0bd20442286c6fb1d9a505430783ff04f5139e55e85e916f9112e0218013052a0adc22540bf817e1f3c41686ef1765112e9099496856f1bec27393d90e8e1d043598ec0852b010c0098655052a0adc22d863f0af90ade37d85470e5a51ec12b893f1c2e02c42488a351a1209b458c82b680d301a4a7d43118d563472140c6fb26f107fe3848cf68087016c02141658a82116c31385750afa18bcb67929309ed010e1e883c903fe010c90981650eaa21920b2c16503fe010c909965f05022e8a0ffc3c9008607fc3aa822c83ff059402181ff0eea4b34a4b88e70892158c45e857b1c82134cb2941ff83fe17a42b48b7c83ff2b6413f8abc80870f4402140698ea61d544f78b8c80870f2402181650c6a01a43aa83292cc61dd2034c04302ca245490986550d8608fc0588f750aa62e342f38cb7171e07fc224806883ff1b0c188899080870f240b28f7529f61dd447388bd1d3223b43d486550d8608fc05892cd089618d48cc80430892184c48a86970a1a179c364806906de301c5bd8c31133a1b9c13f925f03fe39042ae905080d3158c2fe904d27aa4d6c4d880688d930c44b198c0716f6134cadd450d917a18d456c8abd15be09fc92f85590d92390428689408d2f2b5c5f68b730bce09fc5fa8e410bfa48ea2a9cabf21a22bba188c5470aa60c4223dd2c5016105961e8847b131e1a5c90981650f591a5e90983c91386497427286971ec222bc64e9656931f11ec62783c9131e53ec3ba88e711561a5ca4b498fa4ba525a23dc47b131e275c7ba921315a21f8c5e3498fa4261b2c7ba83c90caa27d49c6869b0ffe1e942f38bd088f7313c1e486cb1eea39544c794fb0eea11ec473498f817e1c243b283591ec2459c302898f173a166a23dd4fb058a179c6038bf518860cc44e4863308f50b1656c8ad715c22b9c56f833105891a5e2b184e5238a583c224802b0d2e1962505cbdb17222f0444a8bcc93df080c9cc45538aa65772428c85125ad1eb6627921315a10c462a38e5326720c8c396885509ba0c42376c6ed0bd21eb24e7c5e916a1270e4d685e50bce2b2a4d6cbcd0bd22b224cccbdf0bd22b4a3d6c5e515ed0d161a287ac92cb40341ea493f8df619921adcd750ed20d6c3c693770c063332497c7690e1224bc12186b106cd24f63b493f89207046ca6648d38c922ad2462cae718ba2e045108c4c913f19244b3428b85220a2a44ac6331bc5223e31989c92cc2522a443d04d19e120f635588868ba70fcc3b49345105e4e141cd87110482174c967482f8736090c5fe95912db5202e18f86ab2c451f8e2dc87a08f8b1c2433242d785ae04da3d6c651254919360168fde848b1934122475f8e8e396a3adc5652abd1d665168a0a8a97152c6114067809a019a390c0df25651c0e2048d7a8ddf0efc4694065809a0192359c88f10151aa612894d28ad309fc604446ba5c211f222cc5690eda517432086a5048626b4a70914508d6566422c80af18e245d233fd3330ac625ec7e88eac8cfb4f7cb6d862a8cdb1d4c3a88a548cc308f4952465f8ab2580a325c177113d116623584591439183681890eb107a447a122c341048917de78881ad0ac226f46ef8120871b)))) (q (q (ReplayFast.packedGroup 6 0x2ea259ac497166a0644abc84912c4e00b409d8b9e966b3fc487793c12c1641e47c8814d1d252c9660c8c5106022df2591cc1d0392313258cc5c11ad653da57ec01b2c312bce5798afd1c62127c7194afd8942128c8414af3a0ea38b4255907695df12ac251915095d72ce459a4ad1a28639d42509132943b016cb4a8257143a5a5422b4a1dad2a016c1e482571c1e11a4b4a805b04ae383c00d802f14392b3e0188a5d2af51bce1f983d11c560e6c02d83c904ae009c012808b017204e4ae38c668a270b8428986f326e52a165428576959706dc5244ac58c862a1a549c6b7262d275e1cd89d6945f2a4c6ac8a2f12812ac60e09408955b1ad47d2485ba4b6216a549c65501612a162b387470afa119c0f148f596d2390c255849f1c7d23768b38d7528e2032a3afc01718c90dce1b983a68593116c90585410c5e08fc82a88dd0e96189cb0e8cb509ea0f5407282c9058228e43af88f52dc929b652b83c694874b9439549f3905e443a381d60d0e06070c6a0413f96b6070c09f8d44935706cc01048f38292052c71b45978b2e41fa451c59711e519360f4805b04510d261a4848c8bfb080c19589f28ad7150423041038ac23014081805b02423c42081cf110ac2301446b864d1972016c6298b5d1e72209445781030e4a15d49b7802b0892370c2bf8a97268e37242b585fd23565652326c05b18a615842ba84491e22044c3928dc3180a1d6c46b8a9714ba228c3268bb31b92521c101900d17c1228e02d8561295a3c42431c68525d1210e88c882fa2223f542c18fce8f5b06a40d593e48eff210c769877f22c6402a3bfced31bda37ba28bcba50a2e2eea322ce77093e39ea2aece5d21ee12748794493a0e241dc24e8e32861b43d424996271cf10b46ac9941a848320fc6be41918926124405b970e81b321dc0d3961280c3090410f877129ea430418687ad0ed215740588e6f218201848a38b250e323f6c3e7912d0efe1284322913f05f20b4406c872304e21e348a4930f100a144433a82a520ce20e40c8922a861b451c1b4804504da099c78a9103213209561688254843f1eb4058824104ae0c343b4821f07422b74029804700aa09c452192bb15610c36120830c874326f40908a5d13550906120824307421dc4a7a8b25228e096c737876901621f3c89684a1227e1c8c31fc63f26ed0e8612b83a111a2087a3e7d0f525d21e32228c0ff0fa5107e36b82ca8743090c59293bd048646a43604391a7b60e821c6c76907e60e349a24257928201d212ad637114501d612a825700ea0e6c3b483f30aba114420f834301fe0e4220fc07505e208f4186c38b0aed095e12a839b0ed20fcc9a2838d166e1f3c20f830d04ae06d45f947cf87361da41f99345071a090459b84290356201451f846087171d0c3e7425587361da42e9938507e64d1459b80b1071a20bc249838b04ae095495d8af287170e6c3b483c907a20fcc9a2838d100e09044178b37092602c42e98429235a06ac402964b14860e2c43183911b72015475b438bab6649241c54a5580560064114438b8716221a0c8c19303223f74ad9903094a701e46f88ce094a31d4ca264a3b85ea1caa337c74727fa28e222bc20f0c8619bc9fe8456945b3a1c165469786861a5a21fd0f52c12124421f85da84f31ae413c4a21ac12589cabc84f484f3403c2a093ed08ba09e2505c77311da1ea42314a058d6a52e4a84924d006127d6090920c93df35dc27c49d78d6a26c67ed831f07e64d148c78730932b3fec4ca93fe931f1a94320924d2b9d11a663980311e8e11a41264983917a3dbc62749418eb6230c7c48f80927f070459e48c58a8e4d72359c76d0d6503de04c80f6916f35dca0284f6915b26f49be46c9945a1b2244ac15f1891223e0af95fa826b04d40d588631fc5221e00a91eb02711eb63b6855d04861d6c3d68a3900621bbc2bb4867966e18449a2420f8682083a432c0b709be14ec42a4809a0aa32d42a947dd8406300a3e7c7470e96260a377c34301fe1bba3d6c019180a1d2c7bc46f98406436a34fc8b7115a25644678f5a8c9f166c79684fa8bfb193c8d743618ed217f2107c20f10110a5e34f83ad052e0d8436c45d39c564e141f98b371aea0c7443385d301951bbe12194828dcf014c11446cb8bd217942d88b3a8d931da41fe8a048d67520c07f8f788cc30cfc33046978ada59e2348ced503de570231fc4051aed104626984108c1f1bec9858ec10f1a06dc6bb45fbabae17ec06545fd87fa4e522b4c0892d7915760158341047a3de22a9d20b25564152261c05b08b6482c82a918511b90d7e273801286af08a40f48fb28503158c116c6092bcd078e70b86db053200c2097ccbd0ae9010e02d804282230a0405840698406270a021c043002601a409781e3022208b419dc11b0d390b16aad85631d6e0d1a116c3290eaa1dd490988e711da22ac3d483cd15a608b456489c31eea2b1c2ac88d90c662b3c384966b076e546a116c4e5058a3d8422493c3159d044611681e3025e1d5402180130eea1a7490988e711ca044c4188357022212242f3969713ea0cec2bb8cf50aae59fa088d2130086179ca638baf067604421abc7550eea239c418869d0226170c36584e51ec20d5c24485e919fe55bc44343578bd2334c34d8d40845b078c09787550086004c3618775242649d447388e51062) (q (ReplayFast.packedGroup 6 0x64c06687ee806b2e0485f80152186002406680b301c6039c0728e472166412c02e8619006a00e485b842908160b4c0e587eb09b618a450a403982120e0c09b403581ca038c93d4021825a2bc200ad0c1006a412c01080090e921d140598149002a3f0201ac02100121d243a280b301d6391c00a8b88804300d4075904b004242ec2ce8037a18205247e04021804242e40718f01007e2e0485f857f0dfa217443887bd012500d62bf802121722e0485f8e47006a42ec01c82fe806b16745c44021970242fc01085070a062e7c8634021a182008400480351c8e054c5c4815120960e0c91e8f64806b00243a2874b03262e0485f80ed01d642cc8258621006a16a421a84b72b5e19cc3c586f5218d00d600487450e960e0c084859d2b05008600480b7016a02bc85b8a331e02008482580eb1496391c85982d3218200d40cd819f20363f040a88f571eca0cfc1f440359c8e00cc03e8193019a29da010d0b7020e391c02590c1020e391c07690b305a628cc780807d0afe00240c98b81217e02cc057814f02923d947e0859d20de42ec52e8063085611aa004d0c10012391c0108f0101ca054c82540218012391c8608035170242fc059803721722e240a888531eca42ec2ce8020806f02bc05b8035016a03448258a4b0012391c8608b81217e02cc5c481511eca008407f859f0b3a166421c8e85006e42ea068c1310013430401a8193170242fc06680b301c603ac780904b0c42034485c8009030a05ec7b2901b171a135c85e85c30a0221447bf400981c63c045c090bf01a242e400490bb218203ac82580ed216600d40c993e30f86220c29990c7218a052425e88630b3a3f02068c009217600d405b8435096e123445190c480132e0485f850301d6412c0718f01218200d40c980b3100221f443d885f10e21ef40688f650126002423e857f0b0e00847e0409381c63c04075904b01a23d9406680b30122024c0bd85c301bb135c80d4037a166422c01b92af1ce1024e06680b301a202449e88ba4806b2e0485f90c3006a01de30a90c0806b430c01a90bb00ee3c04049904b015b03ac252409380fa018c5c090bf0a0a064c06680dd01262e0485f85050326041c72380ed21660b4c16790b7215e14d443e887b10be21c43de80ad217a10cc4f5850b09aa162c80d85c31f820f0c0bb40ad819a02d436a8e71211607a476c80ad054a0f0c34480948127431c04990b301da391c078904b00c6064c5c090bf016603840cb88df10f2226420e927b029a15fc5b94197812642cc078904b01da391c5c090bf0a0a064c06686eb0836064c059885f090250d42bf8fc1029a2dca070d04b00fa2e0485f85050326033406ec49525ad024e03e8063170242fc2828193019a0b5438d80e10e4221ec43c904b0f7a21bc26d88f901d6068485b901b1c8e3f04019809280ef00d485d80632186064c5c090bf01ce0394859904b00ee42f404180dd218e0b5438d872081bb038c7238b81217e430c0c9819701ba42e20cbc5052e29037685e843301ca412c0cb80e72166018c5c090bf0a0a064c06680dd215e3c7c42f847d0b06430206ec051217a039482580e72166038c7238b81217e037401b82bf0862193201bce47006e422a06ec4330106018c5c090bf0a0a064c06680b7016602d43d887b92486037444192cb08fa42dc29b86730afe162c38c87171f821e1c369801480ef01dc3dc888303262e0485f850503b501de0718e4717022db485f4035970242fc861850500ee00d485e83e71e02038c723853510fa4a0c5b6c4f116ed0f9e8618b81217e14141f387c3110614d21f3d0c300ee00d485e843d015e0f9c72380ed01d642cc82582d5059e431c85786d523aa39c4068908b1eca58d40f4927e8d174a0ca13468982f6406a01acb81217e141429a887d10f64a0c43887bd006a42cc07880ed0d1104c60838e46806b064c5c090bf05a60b5416790b7218e42bc0988f011ce2422c0f480352172015ca138e4701d61a2c5b6904a806b3dfc2e185cd006a406a345c0b7015e10d425b8031091e472434595948263038c72390c5218e2e0485f813116ef0c2485c407780ee3c04519c0e301ca1a265bb8e468a6b064c5c090bf03b703342984077970242fc8618505032601dc82580eb03b6391a252ce4707cf00cc5c090bf0a0a064c8d34077a186065c03e8b81217e14140c980cd234206e40c98b8100ba391c03b86291465064e3448b81217e43042558e4701da42cc24f90bb218a129485c8131218e0b54283849701d6412c31080e31e0201f438d80cd07ce3f0402f81930a692e967b28b8d21791a265c090bf2182129485c849f217602dc86291bb0d1204c43c64b9fa18a04c485d4b8d82f6406c080910c970303bc72380f316ef412c083c1532181024e083809305524bec8574b7380423d925b6c0d11ec92dae8258e4724f605348378f6494e31d74a3b8f930f1d18761578a711025186e30e861f0c36503a30ed3210c3a4b8a5a2cc71168907663d681d896d338240f84b65aad639e49ae4a4994923d0c3c74b5d94ba466a5abcb6b16ae2dac2f386231b6d2d6e2b188f6888305b42204b599aba1bec1914b578bd2371a577cbef174919166158aef0c892ce679b8b7e966b0da40968b3503223fc413790ef27823a3c83b814d1f1d064624b81912af21244b13802d0276) (ReplayFast.packedGroup 6 0x239c410805b1812048c66e8477003e34043218a1d150e334c0fd821d069e0d545d1873d1e6e05042c9416da9ce048a0b5c12319ba16dc3928ce88247337467e805b181205ac68285c1008605b4669877911ce23bc3d588210ed22c34aa881d5023629140aa835107ae048c8449067064e5aea0b6c16b1a0a016c67e8c0924260f445d1416b99fa4d24b288cff00b63024ac790970d7e33740b592df201a2e8a0b5ccff18d633a48d4815188ee16dc59a414f8dc236ea0a6cc4916a63ce4657407381aa01ca09ed3350ac641340328a9a8073014c01c413b8c4a4e3a09bc10b005a3df42d1413189824afc3429366821b3bd4777858b1da1042623b8b34820f03541ea40e798de45e206ec5110cea3b3a06dca431311035615b805107960f3406a803d01ba041c74196cf01b61aac08481ed01ce527432641098e8a121a06dc0dd020e01441e683cb01aa00f474180db01ce121a06dc1e901b5041e06e83cd2666041c47f853d01c1041e06e83cd01aa4ccc02883cb04c209442b1949d090e43242f0864d0772041c39182f71aed041e3c28a3481bb0f2c93440d581aa3d2ca2d8a0481ab0f3402882130d6a036c2b186b5249a014411195d714ae28140b685e1078e13740db8e0914762da2028c3cd00a20adc9fb86b527d654243a387490e82191c06d95d707ca05b4a2d85e1078e137427681b71445014606a805109ca0fec9248ec50dba11040b586ff075a35dc4584051879a03740288ebb22c223fc9998d7680a3037408384f509f201441e585630bc205b44fa410781ba0354393872322c24ccc2b18d770bc20ffc0b682f7047604163ad8ce281bb03541e5808b09ba13846e285d701ce037400d8a6d0f1606dc704872d07fe35da073cdc50e8a1e241e340dd81ba022cb6840dd888a0f2c6e296cf09c2022c3a680dd14ad03863058ebb16d10376233897a81ab035427284e101c20374b6783bb0d56039c3a693090ca5039e06a84e509ba0374073878510961cb2073c0890c163822070c3cd01aa139406d829303ee07d404480dd2d9e182c6bb88610e5103761e58dc481b70a74a7593e881ab0ef42f840d1839e07341ac91670195033e18f84290e621cac1fb82f50f0e03bc55d40ada59a313a04ac6f3189d024e53f9346812332d482a40778cae314403b861706dd01de3a1876900863e0462c406b826e04240f04065809a50ea02bc3fd067e05c2024cfdb0c7e1cb201fc751143219e201ec02f003a08a200ad3cb1ce90026012802b165d0006004904b002a391c5c490c102a23d949ef8001034e03fc0e883cf2d0500d602d82570279005600a90bf044e00d47b2804700b600e609081050ae900d600a90bf044e37d2019c05b0aa500560008009209600e400a803303a1005600a8035008a130c94740358012412c0d38034806700e430980332176140c00a85290012412c00081cd007a391c5bc80db007e4a4c9b68f65003201440a1853121723f0443e842d0272217c2bf847c807f0004004904b00720734994403da6524a3a01cc0332176018c00a8009209600040e981d5031e06940d581a90812406c86190b700fe00e49479093054a0b9485940398012412c00081d3034e3f040ea80151c8e050c7b283d1252500ce00a8033008a12dc02d80650af900de2a9804480670054004904b00ee3d94949803507a2388a00ac033002a00d65c48e46802b005485c800100964942019c0330012412c0d38fbc8067005485c8001006637c48624033802a42e402d8e4704e2015c8608b8902a2474c7b240159e0203540008015092e126425390bb1c8e4314133807904da422c00e90b3055a39c47be87c1218e207416a8306802b3c042248529002a00d45138e47007e002482580330612469c3d987bd0bd24f8a01ac0151c8e42cc780868b0f7e21cc43e88c91ce214cc15282a92116431c85781e91d020bbc14e90bd0d865bba00acf01002a0074024908b218a00fc01a826d216639c43df87c310ae220c29990c71efa01ac85d4035897a430442990ba8067141c28290c71542430a00ac05b08924fd2004c03700123d940a790c08013041c7238001008e01e422d80ff24b226ac09d95970ae9000605780b300121d1401c904b00023c040718e47029a2dac7b28337009a0e82000c015218600e48258b81217e18642828193019a01f4298887b10f221fc3de87ed006a072c0488001007a00cc24a908b1c8e097c85982fb012900d60498f650072412c01a80b302f60372049cb81217e00548618039209618642828193019a00ec0c292a9012100e601c8f6501d601de7238151218100e601a801521863d4480d819d001200e40f580b3016a02dc51f8f0100fa03ac723803301e242cc5c090bf002a430c2828193284e033c3d982d3059e1ef485b90af077e0a6c15288c8807302cc05a80b7147e3c040758e47006603c48598193019a422c1bb9426806b0054004874b0bba0024059810d02de0cfc01a8f0101c603945b54035801200d408680b302de0f148578081078242dca4f80152186068c01c8e4701d6412c0c28f65008e0ce201ccb81217e00548618505032600ccb7a4035970242fc00a90c300ee00e482580351e02005405690c2807300240598093216e00e401b4093802a430c5c090bf0126072c20590b301da04c2049c01521862e0485f86190a0a))) (q (ReplayFast.packedGroup 6 0x1894afb80b91d0d06ae0d5812b1c9a0f4474e90e103aa0f4c02993f504a6189411395f7035208fc1e895f707a6014c09080250586087446284d9061213646ba905305263a32129c3d302560f4487081ab137a13ac72684f883570f4431181d482570f4474e90e103aa0f341e982f702564ccc93085ff149628fc165920d054600ac23f412b82560f4c17f412b83560f440ea83070c4a57dc0d4812b128608fc1e895f704a602e423284d90611094e1e895f7044e09dc05c84d905f504ae1e895f70172089c1e683d303de1aa4165825308ce35f43a18577024200ac6ba905302550c1e0d583d116ca07520d5c3d11d3a438451f81ab03aa026c18384f30c4d0c2682986c0860f0f4c9fa42ff8afa252c9fa42fb9aea0a4a17bcee90f8e03c49f3406980b6076a01cc0390caa01a417b85b505f50bde03485c1047e28ba01cc2f705fe0c1c01c8b3e860f179c01c8d8085ff01a42da803905f708fc058403980b600e217bc62300d301a42dd85b10d962214517406985ee12fc02d87530b6a0144b6b905502261dd490a88e7065620840a0835503f6230c85183cd00d10bde3b88885084d0bd68e8814085cb110c15842dd80b6014216bc60510ea4a420e1c9db01961e3c173872c804357f40e1802085ab158495342cf8b2a113456142b7a3523c442b092591f0a5bb215ad29502810aa6b81801282f357ec0bc91d0849f4cdc627417f8c025804a1082d70981058e3fe89d481fb0a4c8a34037809a00da01dd1470afe0da40438089010a410487f8f290076400c1bd915f01fa3e840bf88ea81fb451c2bf803b2006022487f837d06f6093c043959b010a3ca41b48fed21c642b43da91d680770214794808921fe021c8208025228e0da49b887d124ca00ec7d080fd06f2457cacd82d923ae455c85640fd810e41049b887d7246e022487f915921c500ee1b4808720824dc43eb92370fa21ef407e808b22fa0214794808921fe451c0bf803b1f06058c8bf959b06f2438c6f992a1086610bc3399177096645aa0b6c77102d900e6232811f0072230a14dd1070a9a549490f826918ee189a149c05b074d0a0604d8099191e13cc9fa400980320022130d31d16b108ee807898e826b06a409a42258ca21982087c743021d087e06a89fa84331ad47954211ad5a08920fad6ad128107ae64e821083b701dc63141cf8e16120a0e6c04d0ed5072e07f867c836f1d2c1ee41938ed21d620bdc4ff08b1043e08786c482e3146c73540db81b63c62028c12f07a20142097c0ad189a06dc0bd8171189602b4626812f0c6a313c7c594be825f05c4625812f03261de447388ab140619620dbc171189606dc0218c52836f02b4b288c4c833702b462689a52da1064e2e08c2682e302b40cd40e188ee41e2056c0ad02e231440709496815b314c3a8817118a2306402889a50326312c319804328e61da47ed88e711e222f442783cd033a313c0568449292e0a048268d5509a61b1c371804926ee0696202830a833b3b04908860e832717e4028417180a226940b88c4b031f5a4c232866f0ae905c60c7812f184e30640c988a9115e49f445a88ed02e251cc6294171828219cc25a9497186605c400f8bf708f2313a0c9ca032785063e1e68050825f2214a4b405180a2314c0979523184d04be24b8193033a2c940c78c4d00a2314c3ae91a9212e04bc61987cf08ee16dc135910e825f064c628818f189a06745928c1900a2314ca8c856129ce04bc625419d80a2314c1d280512352314a0c9c05118a61aec028909718a5063e028965118a505ee8328c5280a32df40d28c4d0326312c0bd8c4f033a063ca4681fb00a2525a0c7cc51258645c4153948c82f7064c62580430ed22df40d28c4d0ea21dc40bd8c51031e1dd449d8c1882f7064c62580430ed2069462689a50df624f47ed937713ca1e34202851f1392032ca4b844902f5064e0c9949708ca178a0c9c1a5189a1d445be8c4f032630643ba949711da1ea410c810718a1064e0db819318a106de5be8c4f034a3134961827f079205020c9cc4f15c60694626875116fa04741e4819311ce1dcc3928550832722f4418863b0ea205040c996f704fe0ed446c86cd02ba057c2ab84d30bc230fa0d2d64f1896010cb2781b7034a20b41fe819c836f192412189a52df606dc497848b2cd223f481a801b00563aaa0dbc3fd11f906966288b7d2c9e069460c82bb16323ddc79b41a5ac9e0fb40ce41a18e1253820ced4971896313c31a8b7d028209fc2b1819d117e1b342698d550ff215ec61984490ea602b20cecc4f114e024a0cdd64f1899065e50e8c4e832705041e8875116fa064c628877511ce28744c14193934a275a0c7c655031e5934626418f9896525c1e48ccb1392314a0bdd1dd01d24cd2070c75d134a03548cf86bb11a24b0407083db205905c63b889a502db20ec1cf8763043d05660ac820306020ad40b6818b06a905b6410884903123cda0acc203102620548f6884d02b20d520b5c6e11f4656d20a0c123110a5a5a091c16d1a0a05ac091805b1812050416e8c6a8283048cb27812319fe050468186b502da34140b587510ee6239c410923503f6016c6048355022625fa0a0c16d1a0a05ac091814119d21d443b988ed0f5227dc23284632a02340422b8e0f08d105060b68d0502d61d443b988f1109e23948f888ed1176) (q (ReplayFast.packedGroup 6 0x1d746be85ed04b609c41e682dd9226179c4f8427180fe020c9dc8135106e044c44885770aae174408d892a84b709c42f4862304b60f340a0427184b60f34489425b84b6016c124890684b717a402d862300a20926a50813483db016c483419b80b6066a0f3c9450bd22a2a0d3c951034e17a43118a94834f069c4a841d38cea3b9a083c07d0102041a071c07b019601fc0409129204228fc071837b1c4106ce1d8898a820f2aacaa48f36820b39fc1e8898503662ae40838aa700fe020c03e8081079e0f244d98a072ce620d440a88c1020a0acc48d86cc834f179c53c410783662ae408383d11309041e0d381068367041c1e8898500fa02041e48a07277220d440a93a7154e041447d824c834f01f40408f96826b29ac9dc410780b626ca082c07d01024e9c2328aa681df28443118a1480d7484c06780ef0ef223c442788ed0f52036402d806b15b6525c152805b2aa6041c03b40ef819e016c03586550b6216ec05888d715bd036606794b300864e1402d86e3019e484c47388ab117a1dc406c81db11da1ea438f80ef079201ac2f28af915c103be6279545049d036602180cf24264e14371805b00d6417c62785bf0ef2239c45e86e107922b62067c05b24260142035d2130bd20b7201ac3c90069011e1f88b8a806b00d482f8035008e1af435a80b1063e01ac41e83d1182a033cb43857704922bf42288104819f1584a8e86630ae621da035c06b1be20b62035c0ef2615011e41e831f0e62079c11382d8806b00d40678047036607b403580d917c615840f6857b0d6a1aac0f68d67165615843b791cd237604d40e98a3f01e63adcaad84f908322d741c28ace80d7033c35e86ab006a17dc99c8256806b5a1c0678047036607b435586b510ee069c035803483db07b4124c6ab0d6a0c7c1e88afd0dce09c412482f3252e2caa0f6c6ab0d7a075c2fb825683af005cb4f41b3808e033c35586b5063e0f4421481b315fa1b9c13892390fa506ce3ea81b303ae0e1c1c1838904e2221c01e856103d9075e0d9806b2749011e06786ab0d7a1ad418f830703ae10a412d91cb2be2011cb0b87870645096e022825b044e48349ae425b808a1d7c27e84c500360bea0ebc307019e096c00086bd008a099c960831f01d637c403c801d279e13f46fb8c910e463c5484c912d2206075c8a44307819e1af4022875f063e032405b80c71be222da067c3d1019e0c1c1858309004e005cb43822910150c2e10c822729690c26b6880ce860f033c18f96b12d0e5b42067c0cf03ce0c161e8831f07e60c1c4d840cfa58a1d7c182968b019d0c1602283d106120c7c20491051e2e43b4182881b0f7a39c484d43099e620e4217ac5e9120d0a7617a805084eb01541a391b082f722546084133806e0482081cf1100b65a0c2b08575006f116c02d803700561194806930e806f15b40998343003200ac3b7805b21d217dc5d986ef073e0e6c0bd91bf0d1e09d41138269006e01e49dd900d016a0a747ba80b102063bf457f8998820716f42e0810284eb0d0c02d85f702661dbc874856d005a009400c802b0876148c1218397237e09d452082858de223cc1424307810a02240438ddd2502258217fc3f3073638e217dc57d00960bc216cc57d008e4fd2161c4bb0a4648c435691b4857b3ec40a98e12850b38740a98fb684ef0b544de848f2b5e15845d8427391b613020c8c12d08ee16dc0c88ff127823e3a129c5e900a108ce35b8d8a83472cc45c384a909464332066c0f107a2075480683d321c203940668e9d0f5a4ca451f80af044103c61e9900d07a2438407280cd0f5a068c1e8900d07a6438407280cd03563a749948a3f01e603c48d483d3212e1d7427e805502425654132841e83470f4480683d321c2039406681ab0aee15f41b187430e961e043d69329015e119c51c826504b25b9207ec4ab17290396456848c819b06ac06683d112f20752066d139035603947b083d103aa184c74e90e1201a0a9405886c101fa13e41608a3f019a0b5a07ec3d103aa0f4c31295f7034635d41138293164e03f20d1d3f5013613ea072d13904ee094c07283d1035607543098e9d21c2403415280b103461da4066823305260af415c8272834706ac1e88e9d21c207541e682c30daa386c3c7862520b61622066c6c30e821da436d90ef05261e1c3c29131224243b48a58fe100c60b64040850f0346162c2fa889b113a49943e58285019a3ba46ee42c387a6110c1e881d5011606ac74e90e105ee0b0c17d81a92cee2a242c442fb8f1e1b442a7427781ca022c0d583d11d3a43840ea87430aca159c13b82c305ef290475242c3811628b451f84ef05ad09de3a1808b051e1b5451c878f08ce416c266425381ca1a540d540e587a207540d580e50daa094c13b82c304860a2a161c3d103aa50ac3604277a01a0f440ea81ab0daa0b0413b82b904e20a4c1618d090d810b0e3b6836684ef03ac529825b1be21d0c1b38df70d81039612980e5008a09b416540e584ee094c04583d11d3a0b0c16580e509e2238417b825917250bde1e882c305963a748708a3f035209c4a2b829285870f440d590e114820c5c47e86c084ef094c1e881d50c4a13bcafb82cb03520c5c184425387a65a2c10d826504a613b49fa4253970602c20d5c12b07a207540d585770aca159c1298c8f015e3a1a129c3d103aa) (ReplayFast.packedGroup 6 0x25420480130ed2016c03f80830102013c54f8337067e0ff418d86e30d9a002c3ca8739040a299a027c105012a1024009804f013e0cfc89a80a3014e029419f876906324e1c1cb81b700565b6c82940a7820a02542048013067e44d4052855700f61a84445881100fe020c03e8081014e17b42ea85d114e62aac4b6828d0cdd029e08280950812515c00940a5867e0f1c2af9052813f041404a84090026020c040809f226a53849ff86a50446084cb1490fd0bb240aa051d1350c821da40648715048e4c6ca1287950d46165a04fc09f0d4a519a04fc105012a1024009834300f6020c040809f06ea4ffc3528f47267e10f487e409f8102027a027c105012a1024009876900b61dc404083fd0806013c89a970506e6027e35290ec809f190403d8f9b150d002e00488e7117a041404a840900261da404180810ac6339489a86310d9a2a7a004c105012a102400987750ef21d4401c8839026a002c004833f020a013cb5480ee809f0ccca1f400b9eaa19fca1f4009820a025420480130eea1d4441c804f0486041404a840900261de401c87750ea21d4c1b480830102027c0bb800923aa3f2c00590b0813f041404a840900260da400680a500fe020c03e80811dc6409c80c84f123aa13bc11c9023204a40a46648802809f041404a840900261da40f7804f013e0314201864a813f05dc0f782a3251200ac7008396809f07bc0278105012a102400987750ea220e43bc803906d2027c14f8ed5014647549a8944681470a940068003014a01fc0419017203a082c11c409f820a025420480130eea1d4441c877900721d4c1b4809f014e028c052807f0106032420187151c4a043c80e800b1f5202a42ce9036809f041404a840900261dd43a888390ef200e43b4804f03d207bc9ed92452c52569415f80c50192192c440810fa3aa50b4a23404f820a025420480130eea1d4441c8779007201ec0418081032e05dc004848b23aa43f478383df0d0a013c0878ab4801305dc0048272832f01fc040902104ca40aa09ac1050ef200e403d8b0681df16fc5404095820a02543ba8105032e03bc03f808301021cd43aa8751107204d40d3805b133e4e149a2964d0dc617b41248c4e834f016c4c54135820a1d4441c87530eaa1cd40cb80ef00fe020c0408135034e271c4e289b926060fbc2f693810ba21b8c384888d13b1069e09a81050ea220e407783ed01de069c0828735032e01fc041808113e227fc9c293450dc617b4124c88d0ba1069e08287512c9a20e209ac1050ea220e404a80ef034e04d43bc95e32c9a00e2102c5ed0ba1069e9dc883323da04143a888390ea61d5402189c5132a27420cbc105012a07b40cb80ef0b4e04140d38043012a593c8ca8a4c832f016c0cb862305e9065e08281a70086065c12489f8832f069c08282050eaa02540cb420580fe02044dc8135040a500a0d3c105012a03bc0d3964d03db1dd43a88838834f177c01c8778832f1dd4082409581de239c0cb81a700b620c41e881ed117a20c4408810500fa02040218e9904b601ac9d38094866f4f344d341a78792069a10cd46100e5069e47381a70432280403d89d68613257c408807d010223ea10cc05b11ce20c49dc81050ee2076c2638218853718ec367421991ce20c49dc82f4834f20c4410807f0102016c0d393b92632262a0d3c05b01060204500898d137251ac0fd86b527d6086475d9625284613b487e419781de065c1e881050086239c45e883100fe02040d394fd063620e4371829b13a225dc9c48765271627e214dc8bd010253f441c83cf2d56208440883070536256a183c07d01020aca0d3c1050086239c410881100fa02040d389d9153e260402d8c4f23f2081415941a7820a010c0d3897712b6190c54388e7104207ec1e7829ba8d625520d3c1a700b60a6a0d3c1050086239c418881100fa02049dc82b303f62b140d3429b820a010c473881100fa02044d388fb1589065e08288e7117a03bc0cb8e99053601ac909805b01290a6e07788e710620f4412d4271989e4ee44ff425b8792257c9dc83cf12a9065e02d88e704b609c40cb88e704b620c49dc83c9143a27fa138c8bd020a0204961831b267a20e212dc83100b607b64d393b9034f0f244fc40ef922e17a42f380ee820b069c082805b04b6258c4c9808100fa07b408d941303ea286a0d3c25b04e2069c02d8954834f09c40f6825b034e01fc03e81c1023606343f491ed1e724d244ad4271853609c402d830705eb0bd4028430783da070413881a700fe01f408d818d0fd247b479c85e9151e23444e6429b853607b2138c27103da069c03f807d0102070408d8107282606343f491ed1e720c1c46884c713a10c1e4ee883b154509c602d81ed034e09c446889af05370704083427180b607b40d3898b0382041c4d786bb262e266c14d812d132e16dc35d811483db07b41388309060e2522184c1a704e2041448b825b120201ec03f808300fa0204555880f11120c24495875d1eea35f4491830b8bda27f2184c62304e10c1e12d8901034e01f404084c70d4e24dc41c93a7040618cc9c9881284e30c244958105122e24c41a5825b120201f4040888507aa247c06a89491556205c46a94ee84b7096c138830712560c262f28930860f09c412d85e70bd22982138c05b04b609c4179c99f0bce241a138c07b034e))))) (q (q (q (ReplayFast.packedGroup 6 0x20c6d98a69012a2d2c2e985e91b49025604a8ca706521d5434e87750226239441591f11e2236042dc812d23ee0f5c3c885ed0b22155c9cf40958e861d3c3b48ca70652514c90a40838106010c657832917ae080ca3693b1104a207c5ab88c124fa1d9435880951b7605ac1e48cfa812b1d943848cd50f1e59bc1f788068107020c4b7921314f5020e9c286e307360f240418bd719f6080c1959295276220945ab88c12c9a053a041d38d242607ec5d0848500ff1a6c5e8407d80f6016c62489a1184a01f41e88b7b00fe310402180d9010338ac12b407f80b611749178ae10bd208fc028407d80b6309460b807d06022dec02d84c3292d01f603d805b184a312403e87550ea61d445318bf51862310c75986e30e3e233c47494b280fb000c02d807b18921dd4478884f274630e42838c17133a104c20680df032a0b8430f91a080f7548ca7380b0809f1824b428792807f548c14940118c461da4a2c8fdb1aea1b240c9906d019609642a5400f8df61ad406d400b96562012004c53f09e9000e00781050006239c00587750ea220e4004892f020a000c473800b0eea1d4441c80090022227c0584011820a000c4738eae801f041400188e700161dd43a8883903420022005c00311ce0414a18800b079a256c00889cd001e025408381c51215004631189c70bce242a007c00f014a003c4ee800311ce002408284c7139a488c4e2801107ae3b32008c00f0006277400486b5012a212420682f91221003e00781048017041400589b9001f000c47394308017000c47381052862000c4738009020a01fc040805b1316500c0fd87750ef21d4c3a889c510721f144e680430b7627444db89c08007016c00583cd1062025403f800f000606cc4c64003801e000c4188105277250c44dc400f8016000c41881050eea1d4c00793b9201a27b2007c1031335002e02d80110016000c418881100120414007803f12aa4ee4a39895f0eea20e43aa87530c92256ca548968807f025403e8081155626bc1018aa2801f20440074011902200243218a8703f6016c007c307000620840828955001b4d041a7400b800604140f6800300b60034082800b00d64cc454085e9126d00360048105012a102426383d5001a003c41c9091099e0eec0588bb314a22932007d473020900360048105127a010a005c9710bd22402001c05b0016000c0088811012a01f40408955155626bc06a82f280170f34001c05b007e00444188009012a01ec03f8081131a0ec41da898b064e1da4001800b0c862a1c9fe874d042a28e2001c07f010220c404a83b307620ed439b873b0022262c0828009233222ac32c900d13360a9447688bb001e0034001892f041220e43f887f7248e2164931867b08ee113a01fc01110622044004809500fe01f4040805b12aa263455583b1076626bc4c583d70ed23b02008c8311022002403e808106964ee4008803f12be4e9c19b864306122a1a01fc011069620c4004803f03f6013c5628336809f00440048105115601ec021820f009e112423384551472234c9e18838809f002441893b9238a0b7201fc831020a0d2c4108355069e044c39d87370422466419b4011879a0d2c004807d0102004401f846708ca0d5c32684f11e160994782403f904200440fd8df506a9004600483cd0022119c126804f09ca204403e8081007d013e233881100fa020427d804d209a00fe01f93a712da179c480403f94ce179c49b40118eb601ec4108095009e0f3441893b91116204445580090d8601fc041807d0102027c39d873d065200fc14c8a39014624140038449068e029c008834d0cba3bec76f897714ce1b541e18aab0ba23bfc2898ef8814f01ec004803f0532001c03f8083077a13c47a4834d202d028e03d8009009e00fc14c8031065201fc041810101fe028c949928f014e40447f380c2814f002436b8a872b2a1da405240a380f6002414c80310202025420481050ee201fc03e88811dca1b5436b82931dd6337caca94a910720dfcb0481d31dc100fe194873b001201ec05180a9014e44a4080863900622a1c01f80a48153002403d807f0106020481386df020218e2053c00900f6137c278824d014a00fc0188101013a48a41e380b501c50296053810481470ca439d810500f6241405180a509e2001c01f80a780862742052c0830102423c1a68f72814701f40408ef7069a004201fc105001201ec01583450ca209140f1822b10721b8c01f409f879a2084408800900f60d440898905013e1d1c51c8299044a002404a810500fa0204021897715561edc551409f9042481c1a8404f8e960c9c1a881132ab63adc52b400b80b60cda004c009020a002c74c88bf11d2229c3bc93472d4e00e2005c105012a1024009807f0106016c0528a8b0c4604d453788e71062222c7ba827114b20c2ca2c4009820a025420480130106020402d800911ce20c445e800b1072013c1fe809e809f002c41c800911ce22f4418805b01060204027809f814609c2027c04f001620e400488e7117a2044082809500fa020404f8aab25860f344c040a58bd2251204fc09f0106020455b80a38c761b3204fc105012a102400984c726ee1b8c0f3808301020a6a027c00b1072002447388bd1062016c08280950812004c0418081153e0cdc31d83fd1ada1b3a005c00911ce22f44458831020a) (q (ReplayFast.packedGroup 6 0x199498b837b0262189a02ece7f00fa017402d808100e23dd461885b713421d746be860323521df460b809f16f60c0404a85290c5e0bdc3ad82c304de2e9a04ac05b182e2dec1808f7513421d746be860518be46a43be80952a5606e41eb862f0fb612e41378e0c813f020402e807100b6305c03e849715c2070404a8529019a18ba04acf7500b626843ae8d7d0c0a317c03e8c310b6e46a43be8c1725c60c0cb28839f04ca09645fa80d9166901c602d949680bb46a41d2839f00fa125c02e9651056d017602e839f00fa01c43ae8ac10102125cb288add0186025404f8ca50212369a04fc4970a5a072404f8477195204b47fe82d11f69027e8b782d120ed02566bf85e9167501c62db85bd1afd01761cf809500da020403e875d092e1df47ba93432ca2099412c826b15ba030c05285691afa017425584a302960af44068fee80bb000c03e849715ba030c052856900e20174036875d013e0bf406d90a51fe243541008143028e3e3c83b8f51101a40e4a8a916f0332039c29587c90f164a14050864481b7000c17e807d00e201bc24e84a101b2325c6c18329276211d423887df040219d49d78fc681b3000c03e847308ee32a40968fbf1f8e3ff49e98241037a3ed2061cd2518f6054469b40a5892e0294255958b02a654b2052c09f06022efc5c7810917a1027e036910f1c1a12849714095873e1d7489e83a501021d7403e8497212e594412c826b056e2b0456e80951b06325c69283292762081c100809f014a30b470980fd0cea126c3ef40a5829205148fc8825104222bc42493c3081e11241b581a2813f000cb208e191d1e39447328125025211d4238822f0d3102562db8e191d1e04b423b8ca8810346a41cf80811b5601f42de91a9092e32b4b288db5056e04246c34081a12e46a403e8f751b0e16dc1cf86af195a04246da407d812a01f40408dbd2a4616aa040c081014a02c435e80a50221020605280b10d7a029479f80b080fb027c04080c308f61ad423d923500b6309423d8a310d42358c3a881fb24ea322c82f807c8187020404f811d08f502d61cd83048103027c04089cf1b55020605a805b14ea020205ac05b188e010c65681c71b61027e061805b01b202c404f854300fe268460b8c412daa0d7c62187691fb651cc47388f1109e067462789590dc6343a03fc54311ae4b74b6a807f19e62c0419592f9242901fe02d854325ba0b2403596d525ea32fc46b969b016a0b1c03f40b5a616501401c84eb12ae044caad409f80b602d402d8c4719f229d480682c91b0e027c6d540d98186016c0528c4719f216ac195900f1b6a1d4490a87750226239c41086812529030e1e6805b018602c405a84e700261da41fe96a326ee515c38282cd1c124dfa061c0a50b562d44b8185e902ca36aa052c11d098e029205acc4717aa484c6d84095812a44e403d40a59abe17a4596407d8eea239c410833506a901ee04a807b07a202c403e83cd00b6150496e82c880fb01f4851409f8b624be47fc407d80fa0f34b4b407d808601f404f8a630eea239c472900d0d36369c4978da9014718d4b2e409f80fa02c404f92f912ad027e2d885e9201a2cea03dc09507a201ec6b4809514f60f3402d82c9299d025603d8095013e35a469e80a32e06403c6dd8b570dca2d5c6dd80a50c7602d445e86c709a64fb205ac0a517ae0c04424840d07ae453c13c40a78dee461a052d4cb1b59028e03d8d3d00fa36cc5eb815916a5027e04a80a300fa027c90980a7016a1b8c06180a51a69030e35c8c0f0186268c00940c38d721da419f83fd2b46030ca0f83c6818743ec177874d1db2042c22940b5aae2484c00986c3055234d465380a980061d54180921314ca0ea493a87a70d3a1dd461c93a303fa0b841f088e711e2141c408884f1e6e037c3e692bd050e2aac0c28b4a814f345c18080b100fa029437180a70eea1e9c47883d7109e4ddc79b8c8b0d3a061c59640a78eaa1d4464594e11ac5029618080a51871027e04a80a300fa2ee40548bcf181e088c10981fb014e1dd4473882106aa044c4b7809e8153025405180431772029c3ba88ed117625bc3b4833f07fa26b45838d7526ee1b8c0549395072e469409c92d121f60e02054c22b048619c45e840a78eaa1d4c3a88b8f177e2f4419f83fd12ce227c1218eb324f2507cb3a40a380f601f405180a9014e2f5c6d98cfb1a7a080c195830112ea18749d88caf1b762d5c44f892e815301ec03e80a3014e02a49098d35060229a469a805b0c360b246d240a9979e2e8405480430d36235c4978bd081532f4c31a88d700722efc3bc87531665029e60781fb014e2f5c67d8d3d06021874b818dba814f07ec05480a7174102a6054970319a20c0400987690c36298c49d8774815307ec053d295105223c4b8187792d5200e2051cbb91a2e028c66d40a58c36298a051c07d06023ad4596409580fa01ec02d80831ad202c41e48cdb012a07ec5438465120a110c32182b0812b0cac596834f105217a44788a630ee9020e1e48083012a2f5c67d8b53181e07ec0518825103e205493e97031b7609fcb3981830565028e53d81fb0426088c1a98113013f117c003409581061ae460781fb0e3249d404a8769166e0fcc9c2839b143a06bc490912121da311481988e30001025604a882911e2112c18a8774812b4a5493a8c688107) (ReplayFast.packedGroup 6 0x2f0c2f380a88297050c34e81132ab619cc82a80b10922052623b85b522ed05160bc8aae82870da402180130eaa1dd4473883102861a740898145153a2d7c2448d07058a28da0a2c36900261a74089875500861dd447388312cd63e2c13e918b121a1c249978a8482871d541b4877500b6010c5728c5504a61d944d48013051606fc54c8b7f127601da076c5e903363702068c563058a110c13a813c816b166c2928649280d02c60fa80b08117076cac28b39183501d602d86fb1d820bac3c682ed21f213944b291c2809f1bec2a3929705ae0c840e14047a2ce51c46ba862311ba2a2404c8847044100ee8c893fb03ba0db2013c027002e08a201bd17d230217348204029a3ea18048a784190e5d00160fa8004803b2a1c482800b88ca0b92004c7910a4e1e3a002c0050012016c46b845b2bb201d2002c005079200240a7800b0e1e1c441e889150a8258745ce400b87a2053c1e48915000a00244329311154a2a343c74005809e002c0a18005003a2cdc9c28a250ed20fcc39f800b0736011a00ed2c50011002e11f8008800b002411f804f000a0fcc0a14005a0a600140da860517fa053a002c7650f1e013c1ac80090d6200144dd800b0086428c068831280170c740a540058d621d943c78713105a39540028c450a7254341c6400987a2013c004804300524a7c3ba8ff511ca47c4473800b00b602c42e08f75003a2d2c59f8c990ab24d5a00ec8211e722a42005c04f028600261f99345011600ec01b80090016586a004cb37005205143b880ed003a02d421e8f25001213da076c14500522cdc3b8848f016b02c41cd83c9060a44c48a0849f176d00de9c282e9011600ec9a283f30ed200a40278037003600ac0178341063e1cfc0a48eab10cd00de0458029028a1dc41e48037016a2cdc00e848f270a0ba495d83f30ed21cfc0a8928f009603b4641415188422f9201bd38505d2022c95d803b268a0fcc59b87690052051402781af16ea02d439f8c7309c60e3c52e814910ce5b8434b8037099505260da8ebe8077022c0a280b1009e02e401688670b7600ea045c3f30ed200a40a285d3011602ec4a686f30e7d00a60a881490ba605240a88e2b22ce0514014848d05fd05261e481530e120f440a880b1122a013c021805b22ce3fd43aa91f500721dcc47388e510422a448f8814882a7010c1e881510eca0514027805b269a1e3c33283d707de30bc97681ff045600e47fa877311ca231c5484151809e050c0a2804f02974d141f98bfd239e0bfa0a2c0b1009e10240a2835902960da41f993852c9a1a1ca1e839b07da0f44a0f8001053e1704306414f809e050a0a5c04f0086428c72a814522ce010c02d80b1009e47d42e0877911ce23941e4882123e20f443ff8a91029351240a5883125da170408d8afb159a2d2c5b085b3167d05163b886c10162013c02d8145073609bc021929f0b821dcc473883102922fe46208ae507920f4420a8c0b16fe0cc40af83b5271209f41928c4e8293010c94f877311ce20840a483c9029731b479c8b0e829322f4418882100864a7c02791d107a21054211811b15f62b345af8b4b02922d8413f93890c76497c2e786cc8293098498091651c29051602d8771006a1b020a1c043214503063c783231551013ea509333009e181c1e494bb0c46016c03a804325da156c3bb88e710420a74a248d60809f013c1e480c10f220fdc21240c1809e1d0c50f404f87a2013c93080c10dc61e4c3c683230e8608b47f440c1809e4d3c9a283c9008652ec311815d0f3e030401c929f0ee6239c45e88310ac6176c8ff8dbf06e2134c0a2404f87924d1402194bb0c46158c2ee815d0bb6134c0a186e3009e0d6419e8c9d00721dcc47391ff1b7e0dc441888bd028b4e24a9386c682874d1402194bb0c460f248c9879325da00e41eb877323fe4bfc1b8404fa9760f2402d85630bba013c1fb839509ba1c5c0a18a5502dd050e1e483f70bba5ae420b84150d061a32027d0530f221c5c3a1804e82731cac3c78a3d0f1904d615a805082531c9c3918048824b182ca2b411da6ee06943964107823a188c083411d9ab63632084c57f0211044608580cb13b61cac173878e821f06c41e3410b8e0a359492540e3818a03241fa87072a3d03663ba87790ea61d44071803900b603640858c37021e30d2085c77901c600e4497810a821f23f432483991d362a1a085c77901c600e406c8775160219b43a88753118600340c78bc481b303643ba875301c61de401c805b0ea224bc61b40d98ef2038c01c892f24261de407180390eea1d443a987370e6619b45e2820f01b20d4441288af0cb211244bd81079b06179c5a040d9822615f406c857681c71c943bc88d71419037e0ca850701be0fac047c84101c500b64b9806b150500360fd800d10260a94047827d056602340f487690c865a54111802d1e8e29743a683a302160ff4ad1402d8ed200b49b4843909f500b60169695067e11a2047c08f054a1da432196950426088c083866904ca09441b093bf08d1041e42283431a4500368f688e900190376077916c8007000c06e41058006169207ec0031bc103be001879a81cf000c3cb40e380061f3206dc0030f3903662338a388187180c52440a59aaa4132050c75d2ada017204fc7570fb902561018a0928d50206761934e80e31d748a6914f0c02))) (q (ReplayFast.packedGroup 6 0x2c3098a63002a016c60b877711e2213c2638c471e6e08445bd401d8016184c007805b1892298c2e08015182e1ddc478884f001a070400e803b180d012600a805b182e002c1e68b7b1e6e311c67792970d561b8c14a8c428077005402d8c1700160f345bd8f37188e131c008401d80b6003400a8c170382002c309800f1892298c2e0877711de1eac0ad806f02aa23c4427840f07ae239c45e88ab07520f645fa914f1aea4ddc61881730dc6049c0fa8c410c6e0a5400e8c4307561e0c121901e803b016c005914f18620a54a998c4311fa313a006c00b0c26003c5a98a6300b617043bb88e710422b840068f1124b206b4089813300390036005800d0c26003c5a98a6300b617043bb88e71156249c570803b04762d2c92d8ac9271a18dc100820700920f345854049a43217ac08b80e6801b003c5a985c100922cec5a98b4d00760da423b800b0c26298c3bb88ed1176239c410805b15c200345a582951f5e0b7c0f282310f461fea006c03b00b62b8400584c716a2007c5a78643150e08740068ac88077016c570803b008101260058613001e2d4c531805b0b821ddc473882115c2125c78885f7022600768fc8af6801f003c00e80a116950076549800f167616dc00a800b092e59441868b4d08ee44b459a96e2801f003c00e8f112ca2012200ec00f092e016cb28801d00934d243ae811b0efa55b435b805d194e36040c88dae803b1d84ad48276801f4d2402d801d186216dc5fa812d2686003c7ee956d0ef6400a007c05b001e016c00e8c3117ea04b42db84970229007602d93170ec255b4007c6b700ba3102005c00b03ea0284851400b802a531c0078dad003a07d400a801301b223944738da914c6016c028800b1b4a004496686352cb6050200ec00f1b5a298c5a4805b00a200540058aad0df6010400880d926ee050447383d7104220c40a2400fa99e003c00e80492d2d00760058aad001e016c005807b2d320f3410c8465023e1684029801c80f7003cb4c8049802a0044005400f80b651a4005804903f6533c94a882911e20ea400a80d90026003c0204049a99e230c2f480410752002c00a892d169601ac5648103062e2cec03e807f124a01245a686e30529010600a80030086329a005c283002a531c02d9497001601042f48b0b065601f4296807b16a616ec3bc89572832239c47688e5022607ec3d4918d120a2b245a5900d00861a6c59d8b4d0ea624bc0518b4e80f7002c02085e9161602845a5883b15ee3e643928b3a8083002c02d8051169205040208da500f6040c6bf805d120636b203dc0411b4a010c02e8dac8083002c6d580151a66016c0288b4902823484652811b1d6a0a741808829179a23c406c932b1b59002e00a805b0016010403d8d3300a236ac5588301079a2f3203dc5e90015010602086ec8017010400a8b1d15ee2d245a8800b16a61d5450788cf079a2b24a77807c801701ec02d805d16961adc1e6897f0016489a03dc015163a2d445a4807d00ba14b45a593f315920724a964057867e2ba2020c041299e028441d90a280830f341d4807d01b223c442788ed0f520da400a94c70506270c8c695111e6e53b4a7785070a5e0b840ca83eb14be023a00ace7f000a0052014d2c50161005600a94cf14f6174a00ac0051cfe00546d98caf00b631241e88bd706525354a36952f16ae207c6dd876524fa1c243c783d707de33ec523966a802b00540028e7f07a2016c5a9814d104a2304b27844316ae11945eb8caf14f6312403e80830bd2574c1e48dad19f600a47b78d89195636ec0968477220209341328fd88077071c57b40159cfe00ec00a8dbd008636c200ac015008200ec0218ca706762d2a020c03b002a39fc6d983d1008239fc5eb8203195e0ca47ba8d89195e016c0a68825103e22bc41590e523ee3f345ab40419cfe533a01dce7f000a36f426394ce802b016c73f8c471892010c620805b098e525a008c0150ed224f41fe9457059a5a8c9bb89db0e0a20b47ed833f01aa35dc9ae8545012e13d422a803b0022184201dd6a3067e0784a54805703ee00c200ac00300260f3402180d5194e1bec4e9850d2da2139c64d8cbb016216d423b85590f5e37e465885ed10ca151c94b8793148218b2001c05b00060da40218b21002a34a43f18c1a802b0da402180030076016c60d400386d2010c00987550ee2016c3ba88f1109e000c8068f75002a022c01dd5e30d3900563b3805b263a3b340ce83ff12c9000e3aa83690086004c0a1877511e2213c02d807b0df6000c57285e9015a151c94b82f92b12104a001c369002601ec98e86fb0d3a044c00189290272253c2768c9280070da400981430ce601ec34e811309ce2884058927500821d54021877511ca20ac194954111e2213c47388310d86000c2a381bb00760054ad88122802b4c7437d8a8480074c7437d871900b61b0c98585ad05f209b4135830f062e0c84000840d08260054568819d07aa08bc1eb83e106d6035c0018741052e1e4c0da8fd880f7050c3b8867300f61b0405492f90d3902a60a186730ee201ec36083690086016c61a845b06d21dc41498cab139501ee1b480430286016c0548ae50292125c02d8077110a179c03d4149808630d433980b114420522054c75506d2010c009877511ce20c4361869d0226052c6cb8b3f149e122467583cd058a) (q (ReplayFast.packedGroup 6 0x11dc3b485c9035e40ea045c0d90eb623b43d480310136022c00585e5299204bc047c54906b5022e27288f709f21d1c29495eb27b1003e00c84e51e06003c11080990bf501c61e68011800a0042035c7530cbd01a62b19333209a556c75b844914ba01c432c401180b600441ea402d81b2239c410805b29420a72008c655002201ac034808f005a022c4e1408f8bca002c999808b80b60342034c01100d6111c008806b1386010c06c88e71156024a008c7710caa010c06c805b0c463dd4008876907fa002ca2c878f0bda1b8c2f380690016179c56385b9011501a602d88e724b601a449d8ada8117010c06c800b0bce23c442788e523e223b43d48ac715862b4c55e87530ab210dc8f1871d0e3e4e34003858f05fa081c10080b10a0611bc082408580220f52041c623002901fe5fd8623176901ee137908880e318c46724053a942474201fc07b011e020c84b91a9007e1d7404280712a4602c4ab686af073e09ac050805d00a60244074807e80a72fa45cc8053179102160428071aa461994300909723521d740388627026204dc2e24085811e425c0519097014200fc73f87190a922d142a080b123521d749a49651158201fc042895d12fa014c4b54085811e39fc01f86230eba016c12084d90c0a2a243bf81cd137a022a03fc08f02c6020c3ae8091012e021403f84d881470174050d5230d5e2b7204bc0970142028c153909f09464282051d0f109461572050c097095212742ae82a72149025e0508097054e397424d8e58814338f41538e568123058c04880a11c7a0ab46f240a1812e0ab46f5849b1bcd025e71f849b1c89024604884a9093a077c85240919e3a128c84f82ad1e35023e84b826f2351022e02d83d50a12510a01fc03f010742a48d4405d90321324058403f807e46a41359096807f15a402e875d059600fc6be807f8c0a030a01fd1a9212e09bc1cf803f2a4602c43578569123a136487a8549103101f63ae805b15ba41941a4407ba3520e7c01f405d9cfe016c140404d937e18ba01fd097235239fc311875d04d6099402687ad007e04ec81686031d3a29c451f8eb91cfe00fc02cc05b07a900fe0268e7f235200fc02d96511d961eb40e880f302fe425c132826f016223d48708e9d147e09aca73862300160f3402c85e70f4a01742db8109174e2e5c1568abe80bb2cfc57a94d5158d01662f38adf15ae2b9c029c5b70211013673f91a900b6594484b826f04b20994135875d29ce18bc27985490a7618ac986860514920b2c1ea804d22ca1dfa026c05b00aa01341b28d56809b075c7a94033963617a42f38d270c46002a003d52300b601640038033009a010c029405988b615d482a93f50e8e4d92026c059006741542b5804d0065016644294ce8093412480485cd2089001e02d845b000e00649fa400780b6415422d800702420134230944f09f5001e02e80d911ce208422d95d900b601242a0813d00f6002c10783cd0bca016c22d829d026a044c0fd800705f6026c02c407b80ba01242a0970308b6016c09e807a809301f422d95d923ba002c02e80d911ce208402d880900fe083c1e680070226012203fc05b08b620248ee970300f6017203ec45b08c25c0c02e80910136477403dc00b0bca428c06789c280df1d2c4528a5c80bb01bc02d845b101204f402e406f910a08fc02ec763299d014e44290a28093179414e403b83ea010c01d87f3007647fa020c5bb29b100ee0028002803b1bec3c640158bce002a007c5ff02d231fa006c5bd0161002e03e803b001e0054024900d1b1201040068d3d0382125c02d80531b7a01746dd807b01ca002c5ab86c100de11dc372917b1d3a1c5a005c05d002a003c01d8049001a34f453d801d001601fc67d882307b2011c657407f879a012203dc00f00760104029805b08860054024900d1b12003469e81c1092e438403d849100dd01ee8b3800a80df125c037405d801e00ec0208053009200548068d89001a34f40e08a7b092e017405b80c721c2073c05a806f96ae1b04070405d801e00ec0208053002a0124005900d1b1216dc0068d3d14f6007424b805b01ca0f3467d882300ba0f642a4835b195d01760e0811b092e4744411882707ae1eac47e80cd02b61b045ee40538092002c24b80cd13bd0126007803b008236cc00680151a7a070400e811b00b6002c5eb820306aa209441088af1092439479b8b571b7a110c355854728f6253468e817109d50106006800f002a00ec69e81c1003a046c00584c71b7a230c0fd83551042212479b821d17ad00ee006801d0236002c3098a630b8200ec02081c1281a224c95887770f42579490b82d311ce23bc196832f0fce1eac0aa87f5033e06343f281668083002c3098a63002a34d42638d3b281a07ec9ff8a8708ca34dc3218a0b1a7100ee2e0800b0c26298c006801d0236005402180d92432239c47788ab0fce208492d88690f560464b2182070076070466883cd175d00ee920815b02aa00ec31b80da80771efc3f088c9031a06640b3401d80b6003c62485c1001a005460b81c10016184c531877711e2213c01d805b001e31242e0800d002a305c0e0801d0226014c62080410016184c53192b105f21ddc478884f1e2230c40c580490302103c1eb89a1092e35d49bb81730dc6033414a8edd1886026446e4049802a016c02483d480a7) (ReplayFast.packedGroup 6 0x461e405f8002351a026c00116e1012e0008ad4808f0004608404580023002021c00117c101060008986807b000465c403b80022eaa01cc00118e900de0008b9a804f0004594402380022c5a00cc0011795005e0008b84802b0004576401380022d1a002c0011605000e00080031b9200040418b6e80073844000c01300020d740028013002e016c0424001800200ec003805b0026005400186ab0bee005c263803d0922099c1328037016100560098001098e005c02d80268007000401d805b002e004c0028cef28f6151c47f83d5064209741258e810a420fe428e4001800a00040fa800323fe00040fa81fb01b2239c00a8113241a428a00ac821000a0004009871900b60d540768ae4802707d401d80050002004c1d4801700322c8449a8acd002a2d8a00cc0050002179c0058023003217a43118d3e8033000400c85e90c463702011c5e70016005c00085e90c462f6200cc03b000e02c400983a90002010400a862314f9004e01d81f501b223c442788ed0f52005c00280010026002c4f385e7159a4a745b14013800e02c400c862315f2004a00cc017000a00042f48b21159a01045b14017800e00ec0818017043a006405885c10ee2008c8a3826704a20e2c2bb8f8d0d6628845db80378a8e2e0a011c017000e02c42e0821b00b609941318039000e033200cc0b1000217040028b5503aa419c1329088802f001c05885c1003200ec003810300460234327801700760da400380b11706162447a825904d62bac12a8ba6802f006496e8017227200ec0038103000a016c000807901d618bc5aa807b00c1008e00c801700760364476886b000e02c402d803727ea1124257846d00462e5c794826f1e2900de00c803b000e040c03680230162193c5cb402380b6005c9fa8019079a44e40028001009a13c401b4019a272006402180228033005c00c913900020f342768037acaa428a011c03b002e44e400380b10206170400c82270ee215242a380370356008c46e86c080470a140e58022806f005c3ad803b000e00641139139016217041e684ed2caa002c0028771041e0bc451c803101fe040446986c1050a20fc01b401980b64fd200bc75b227200ec00381030162001402d8001002e0064233809b180a170416c84fd09f615f432787430e96145c28a80f10cc6124c12c826b16aa28b42a481cb0c562b2c7ce4043800224e201cc02323a60a12016c4ed207900962b1800a802700140168012802b0da406c88ed11e21ea44279511231a3cdca7682e101bd00461c98125019500060388087000e02c400a804301b223948f888e7117a20844558011054a000431b938d040e00949a38449008a040c82680a5241200e408984d306a21cdc19782db00be018c2c989e8808b009402180d911ce00544559347089200044108e3523a1009602180d911ce208400a802523a2044c4558069000100960008087000e2c4c2f486230245000600a804301b2239c000800b010e22ac47285e50bce009403586590892576402180150022021c081869b167a011c5a040258016179c00886350c6652644a3804716cd0006000800b010e001c05880150086036447291f111ce22f441088ab06d20044152810300720094089817510d2081c1008045268e18dc22485e706a248244878b09065e0b6c07785c70b961fec90793dd046a2c4424e82431c3d0116043820c804b010c06c88e7010e002c45580452ab601dc0088043010e15ecaec94430e861d1c3a58567013600c411e82c107390006043804301b2239c41080150002044c8e8800b000e0d2c4558025008b11249a384d0804b110c022944280030004012802b05f50006036800b010e001c058801500860364476886b11ce22ac044844900964d1c9e2808b020600e42578015040e021c00380b100860044268823d068207ec06c88e71062208447291d1000207e4318806b2229000611e846d06d209f41448f0d20d603ec0af8b4308ee11bc5b380fd0d2209bc000408b8086001c058808701b223b443581032ab600e401884b10a524b72044c089000e0112044c0872ab6510a03bc1fb00ed021e00a86e900220f3400280150696010c0818087000e19543b88089015e02e405d80bd265e1d7c0eb81d126a61b045094089802a0d2c22180050086040c04380070162036447687a911ce22ac1b48089003203e42b388d301162be40058b15271a18dc2f3820704022c24582890f16224d6423b80dd1f5d022e02180890ace0d0c02180d911ce208400a91d1022615ec22488ab0cb218c43b4874c811300541a584430086004410780d911ce20845ad80310136119ca6488cb0086023cb4b40878086004418b8569010d01de9c6801480df0a3c76240158086036447388ab00b600546279347089257640218015000a022400580d911ce22ac02d824f03f6313c0089347089219543b8900d0ed2001c03b80471aea221c095844313be510c36082c700de011484090068113010c06c88e71156016c00a8093189d00560218011002a0c5c98e80879fb61da430740778bca04ba00ac05b00ee021c04489092492005203bc05b00ee00140218011041e036447388ab00e22594045801901221394781965300d31da4034409180320364038875b11ca47c432a87710016179c003856715be02c446985b50ab22b9c3608a21241e)))) (q (q (ReplayFast.packedGroup 6 0x4c005800f006100de00d8036801300248914043805641d201ace331c6200d4716404180023c443b08103000e0b5492c96511d9500f601d83d4802b0064005401380260054005403b9cfe000201cc519224500de25680b0806b127c058402f893a02c2016c4a1016100ae25180b0805312a405840278a5a02c2011c49b0161007e25580b0803b16dc058401b88ee02c2005c5e100150066272800a802b13a400540138ade002a007c571001500161198062800700fc0ec400183ea000400d800f00460014001805b002a0caca97807b0095003e0418018800b016c00d80050032003c00580290025003e221932f027a2d6c27288970c7a119c015870d001e2dd2009c0052c9e000400e805b0036004c2f3804d002a007c1e887fe803f179c0028019004e007c145804a8053004c4978004803b006c0028019017e307a00dc05b00360f24002932f003a593c00080d10016179c0268015004e007c148804a803f080c42d86e32cde09f48c380a7181a204a00ec019003600142a383108037016c00c80830006004c0028019002a07d400086350c460f34005809b28e2090c0c940139eea0062002c01b011a0064002805b0c463dd400585e70096008c00980150eae156419581f50df20002002c1f500323dd400080070162006c046801900b6188c00585e70096004c00a85590406027c4f086e3065255c4002401b8036002c2f3807a8037188c00c400f80de003c018401980f2158c00c8f810001006600c8011003640341e6807b000e023404780b100f217a4031801d15f2000a00ec01f0dca1a7a00dc019011a016c0448079010a080c00d90e48033593c0008019010a01e47c5800300b6022431a82030cb6006e459882929420d5200cc0791f16000c02d8089079a021cb2780010c6a25ec2248659116620a40294017a41a002a008c011002e035401440118022016c1cd80348023006400e8723005a02c400d801103ea1da4035804f00b60f541fe833f28b20b34450802f04de09641cb81d50122221c2ce8af2805f1da400d83fd01aa015a00ec01100b64ddc9c283fd07a9006e008805b127a417c1ea401180224c7400d8019025200bc00e931d0df64c2c08e82b90a3e43e2008c011005f1da400d40118022006e1e68016802300a4450801b233e006435a800126663f6c00c81290022047405980990dc613f420889ee80532284014402d8d7a006200dc0190d76000a00cc019002e234400d8029809e01e200dc019002e1da48cf9333002202cc7048019002e4ccc00880b31fb607c2008c769233e3f6c0084019803200a4a2a4019809e00a44a780190eba016c394878524d201e200cc0370052253c035805b2ace006c3a4810b0e620c84016928f04d2097c902866b003200bcb70402d80521cc4190810b0e5200dc4a7806b00b61df40168ef1254604440fa8018805f00e4305935c803700a44a7801b05c6042c39892dd0642382401c8401021d006e01487310642006c014894f013a016c017807309f100e63c687910802276a01bc029129e1da4b5183fd28b200241668e090e6100b657780b08053425c014804f22c201e2014c04f00520324383956707fe1d9c3c980d50c2100a66bb83cd2d464c74035805b03ea425c00cc08d000600040208077012a01c200bc8a1002e000c00c821f0032005c001931d0df6013c014831f28fe038c4f2860f09da4232014c0590033005c001804f07a20c5c488930b00ea1d0c3a0802d0ae9005e02f805b0032005c023804506621b0c0458039122a01ac046863b005250543b380810c0e016c023806b011a18ec06080150dc6024c992402980b6017c00c8047008a0cc4361808b009e014401c806b011a18ec0308029016217bc23b85af0016158c21f90f7233a0a84a3f802b289e583a014d2c50071006601c802900be00ec01b80a100d6023431d804b009e010c035808d007a112492c80190bde01fa01ec1f50002196445988291e7100ee0fa8001014254ba01cc05f009e00e40fa8001007601a401b85fd089200f42f2807e80d300e401d81f500be01ac046804f0e320214000809700d2000431d80a30016526c04b820304fe0cac4098833117e4e9c15793892b6a54cc8ed80d302c20f8c6fe40a384060cac2b194a7106622fc9c4857923b5025e0f986668077016c02780888073017c02d806b011a011c01d803903ea000201cc039012b18ec04a405f862e017c9bf80b080bf403403581eb0bf2013c03d8097010e017c2f4803c80bf016c0278089000201ac046863b066201ec1e8804f0146522c45c8217103e20cc22483510bd2017c71a83d9111e002a051c00100d6023403d831707a2013c2ab863b066217a402f83d924da1964454886d10561602050c32b065200e204bc5e900c502063c687910dc60eba035c82d010251e404b82e72da20c7c035931301aa2494203406bada2013c00586a70bca01aa04bc70125e1013e31180970df6151c02787410db24e8426f827b0c0a4a440d48792809f4c74836804e8137004c00282370095025e5598693132101fe4bd800a8003000403f4093800205ea048c00118c1023e0008a5a811b00045ab408b80024ae2044c0012949021e00091ee810b000407a407b800202aa03cc001299d01de00089b480e300044f1406b80022a5a034c0011451018e0008d9280c3) (q (ReplayFast.packedGroup 5 0x26031805b001a01a4004803501ee00f2000c06f0001001603a805f0082001c510802b001201742248004801301ac008803f260e00b2002c0070022021403e806b007e018c0208017000a4c1c86b800900250016003807d010a005c01580411442016c031805d08ce15cc6ab943b002a018c003801100fa021400b805b00560104510805d08ce585c318803f00b201ac5608009018a01fc3718005003e01dc01b808300e619643ab8559004e22a4b018140802f01ac008803f00c6010400b857d0aee002423387470e9602e406280b3018e4c1c51c81f900fe1c5c3cc828f10a9015e0328056810b099402b407d84b2015a038c9f3108620bc5154043803e010a037c7130a4601ba014ce29208e00a4821401ba78618cc45488ab116a233433b9511003600ca01bc03300e224fa017c0372a7a4f0a015c26f00ad008e0158023005e399201ac26b00ad00be017910e805b01040318009002e435c0094023804600a4730402b9cbe4424015910a803f00d400f802d20ed01161db806c801b00fc02c400580ba0104224803f00ea017c03e8045001a007400287df020d01f601f807d003a00346c8407d807e011674f804500563dc2022cffd028e016484140439c62010c841403b80760112004c03b0011000603e8000810700ec381408180760b3a001c0010076000a03fc03b14e2000203dc03b164501e601d955480ef00ec5aa4075aca20002039c03b027d01c601d95fc80df51dc000406da7ca0002035d349000101a63be800080cb1dec00040638eba0002019c03b0065018601d8c20807f00fc000405fa12e000202cc03b03a9015e8d4800080a70104510404f80022b7400d9076809b00043ae92fc80971afc00040478d6e0002022c3cd059d0086000800b008a0084499805b02da46a43ae9097158209bc4a94021800239fc167800b00b6008415d91a9212e539c132826b16aa080c84a4045808a071401040458016000473f81c1142e00cc02d805102da046c63e9343025a3f4c79d8fdd04d2011a005c0011cfe016c02282cf0602002c02080330042285c028816d023631f49a191f9025a209c79d87ab02ae01b4023c17d0312381c0328eda804317a4005c041000239fc58f805b123205b42f280011cfe008402d9343004a005c60285750242040430f800b09da3ff2022c0011cfe07540209067073e01141808033008e2bc409693431f69011e000805b20ce0e7c73f85e918fa1f640284045800239fc0ea9067073e01040228ac7157e04b47da875d15810116000805b20ce0e7c02085e9178201443ec8b90801340b400491c1224500c6357800080270094802800a801f) (ReplayFast.packedGroup 3 0x10402d8005137a001c00083cd180a585c0238d570aea0024361844900b2014c0359343010a00d401586dd0dc60034021804909e6003e02c82ab0be601c40868e710f764a1c88e90571f5a161482c400d807e00c400880470002010403b803700e6020c01d87570035002600080090f161632004c00114da43ec3c7400780b6001457e8031008e015c0128c051aae50ec00c800e800b00fc001c04100d64d0c01580590efd000602d803d2272001c000802b00bd000602d80010082001401f805129f200440048003001a01742248075008601ec03c81c900660184013802e800301040008a20801b004401f804d0aa9))) (q (ReplayFast.packedGroup 2 0x104003803f00b200c4029806b2686021401a8011005601740119307289e13bc01c86c3001a0edc0058037001e00a2005c059003a3bf40058081009e2fa2006c05d260e00e40364009800a016c57e80090ace15cc03384fa801300041e6805b000a26f4018804700ae3014b0b8d570012011402b8031007e) (q (ReplayFast.packedGroup 1 0x16c002803f000e0004080943b2c220154983805c800300fc02c803100a60044015804100020f34004800b09da010c01b8073003a0082005c001079a) (ReplayFast.packedGroup 0 0x17c025803f0002016c0eb8002800300c402980110056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37428 : (runProg 6 (evenMask 217) (s37428,get4 s37428 0) p37428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h118 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s37428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7287 u108 108),(R u1 Z3 1)⟩,⟨Z873,Z4411,Z873,Z873⟩,⟨(R u127 Z1595 127),Z5325,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2433 127),(R Z6744 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3694,(R Z7477 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4651,Z1044,Z1044⟩,⟨Z1790,Z5438,Z1790,Z1790⟩,⟨Z2643,Z6856,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z418 65),(R Z4055 u78 78),(R Z7691 u28 28),(R u65 Z418 65)⟩,⟨Z1197,(R Z4963 u78 78),Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z5568,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2856 127),(R Z6961 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u46 Z659 46),Z4239,(R (R Z7849 u52 52) u108 108),(R u46 Z659 46)⟩,⟨Z1377,Z5203,Z1377,Z1377⟩,⟨Z2193,Z5790,Z2193,Z2193⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7131 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7333 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z4454,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u94 Z1643 94),Z5349,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2472,Z6767,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),Z3757,(R Z7542 u108 108),(R u7 Z304 7)⟩,⟨Z1074,Z4682,Z1074,Z1074⟩,⟨Z1825,Z5478,Z1825,Z1825⟩,⟨Z2693,(R Z6876 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4086 u78 78),(R (R Z7739 u28 28) u52 52),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1227 84),(R Z4985 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2019 71),Z5595,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7018 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4284,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1431 84),Z5227,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2235,Z5811,Z2235,Z2235⟩,⟨Z3326,(R (R Z7168 u52 52) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R (R Z7393 u52 52) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z4506,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1701 65),Z5391,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6800,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3806,(R (R Z7593 u28 28) u108 108),(R u71 Z328 71)⟩,⟨(R u94 Z1110 94),(R Z4923 u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1857,Z5499,Z1857,Z1857⟩,⟨Z2713,Z6894,Z2713,Z2713⟩⟩,⟨⟨(R u12 Z547 12),(R Z4105 u78 78),(R (R Z7761 u28 28) u52 52),(R u12 Z547 12)⟩,⟨(R u121 Z1276 121),(R Z5024 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u102 Z2067 102),Z5633,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2955 121),Z7054,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z770 12),Z4323,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1485,Z5278,Z1485,Z1485⟩,⟨(R u12 Z2262 12),Z5840,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3378,(R Z7217 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R Z7445 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),Z4623,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u106 Z1753 106),Z5413,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6832,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3841,(R Z7627 u108 108),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z4944 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1902 102),Z5527,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2771 u125 125),Z6919,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z615,Z4200,Z7798,Z615⟩,⟨(R u94 Z1326 94),(R Z5043 u78 78),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5681,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3047 121),Z7095,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4362,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1559,Z5296,Z1559,Z1559⟩,⟨(R (R Z2346 u110 110) u125 125),Z6719,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3445,(R (R Z7255 u28 28) u52 52),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7293,(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4416,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1606,Z5333,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6749,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R (R Z7484 u52 52) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,Z4658,Z1050,Z1050⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨Z2647,(R Z6861 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z427 65),(R Z4060 u78 78),Z7705,(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z4970 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),Z5573,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),(R Z6978 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u46 Z667 46),Z4254,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨Z2204,Z5794,Z2204,Z2204⟩,⟨(R u127 Z3256 127),Z7146,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7338,(R u65 Z30 65)⟩,⟨Z915,Z4461,Z915,Z915⟩,⟨(R Z1657 u128 128),Z5357,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6779,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z312 7),Z3775,(R Z7555 u52 52),(R u7 Z312 7)⟩,⟨Z1079,Z4694,Z1079,Z1079⟩,⟨Z1833,Z5483,Z1833,Z1833⟩,⟨Z2698,(R Z6880 u108 108),Z2698,Z2698⟩⟩,⟨⟨(R u12 Z499 12),(R Z4090 u78 78),(R Z7748 u28 28),(R u12 Z499 12)⟩,⟨(R u57 Z1239 57),(R Z4989 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5619,Z2030,Z2030⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7032 u52 52) u108 108),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4292,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1447,Z5232,Z1447,Z1447⟩,⟨(R Z2239 u108 108),Z5819,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,Z7182,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7408,(R u65 Z64 65)⟩,⟨Z969,Z4594,Z969,Z969⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6810,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3825,Z7599,(R u71 Z332 71)⟩,⟨(R u94 Z1119 94),(R Z4929 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z1866 u108 108),Z5504,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6898,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4111 u78 78),(R (R Z7765 u28 28) u108 108),(R u12 Z553 12)⟩,⟨Z1282,(R Z5029 u78 78),Z1282,Z1282⟩,⟨(R u102 Z2071 102),Z5638,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z777 12),Z4340,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5282,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u46 Z2299 46),Z5848,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,Z7227,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R (R Z7451 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z4628,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1757 102),Z5423,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6841 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3860,(R Z7646 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z4948 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1914,Z5552,Z1914,Z1914⟩,⟨Z2831,Z6926,Z2831,Z2831⟩⟩,⟨⟨Z638,Z4219,(R Z7810 u52 52),Z638⟩,⟨Z1341,(R Z5048 u78 78),Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z5685,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7101,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z843 65),Z4385,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1578 u63 63),Z5304,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6725,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3454,(R Z7268 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z7301,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z4439,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5338,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2449,Z6756,Z2449,Z2449⟩⟩,⟨⟨(R Z269 u38 38),Z3739,(R Z7508 u108 108),(R Z269 u38 38)⟩,⟨Z1058,Z4664,Z1058,Z1058⟩,⟨Z1815,Z5450,Z1815,Z1815⟩,⟨Z2657,Z6866,Z2657,Z2657⟩⟩,⟨⟨Z436,(R Z4066 u78 78),Z7715,Z436⟩,⟨Z1217,(R Z4974 u78 78),Z1217,Z1217⟩,⟨(R u7 Z1996 7),Z5581,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2866 127),(R Z6995 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4262,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7156 u52 52),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7358 u28 28) u108 108),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z4484,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1668 1),Z5382,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6788,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3782,Z7572,(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4702,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1844 u52 52),Z5488,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u84 Z2702 84),Z6886,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z519,(R Z4095 u78 78),(R (R Z7752 u28 28) u52 52),Z519⟩,⟨(R u57 Z1248 57),(R Z4996 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u38 38),Z5623,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7040,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4306,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5240,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2248,Z5825,Z2248,Z2248⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7421 u52 52),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),Z4602,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u106 Z1740 106),Z5400,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2551 121),(R Z6814 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3829,Z7612,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z4933 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1870 u108 108),Z5513,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2757,Z6902,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z561 12),(R Z4115 u78 78),Z7777,(R u12 Z561 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5033 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2075,Z5643,Z2075,Z2075⟩,⟨(R u57 Z3020 57),Z7071,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4347,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5287,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2321 u61 61),Z5857,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3663,(R Z7464 u108 108),(R u12 Z159 12)⟩,⟨(R u84 Z1017 84),Z4636,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,Z5427,Z1768,Z1768⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6845 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z3864,Z7660,(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z4953 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1957 102),Z5559,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2848,Z6940,Z2848,Z2848⟩⟩,⟨⟨(R Z647 u78 78),Z4227,(R Z7825 u52 52),(R Z647 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5054 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z5690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z851 65),Z4391,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1584,Z5315,Z1584,Z1584⟩,⟨Z2412,Z6734,Z2412,Z2412⟩,⟨Z3488,(R Z7274 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7320,(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z4446,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u94 Z1635 94),Z5345,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2463,(R Z6760 u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u102 Z289 102),Z3750,(R (R Z7527 u28 28) u108 108),(R u102 Z289 102)⟩,⟨Z1067,Z4674,Z1067,Z1067⟩,⟨Z1819,Z5474,Z1819,Z1819⟩,⟨Z2662,(R Z6870 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z446,(R Z4072 u78 78),(R Z7727 u108 108),Z446⟩,⟨Z1222,(R Z4979 u78 78),Z1222,Z1222⟩,⟨(R u71 Z2012 71),Z5591,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z716 7),Z4278,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1422 84),Z5219,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2228,Z5805,Z2228,Z2228⟩,⟨Z3318,(R Z7161 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R Z7379 u108 108),(R u1 Z39 1)⟩,⟨Z943,Z4490,Z943,Z943⟩,⟨(R u65 Z1694 65),Z5386,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z6794,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3787,(R Z7589 u28 28),(R u71 Z324 71)⟩,⟨(R u94 Z1104 94),Z4715,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1850,Z5492,Z1850,Z1850⟩,⟨(R u84 Z2708 84),Z6890,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4100 u78 78),(R Z7756 u28 28),(R Z541 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5000 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2057 102),Z5628,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2945 57),Z7047,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z758,Z4315,Z758,Z758⟩,⟨(R u94 Z1476 94),Z5250,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u12 Z2252 12),Z5832,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3359,Z7203,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z7431,Z87⟩,⟨(R u84 Z1005 84),Z4607,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 Z1746 106),Z5405,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6822,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R Z7619 u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z4938 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1895 u38 38),Z5523,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6911,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4193,Z7784,(R (R u12 Z571 12) u28 28)⟩,⟨Z1317,(R Z5038 u78 78),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z5674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7080 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z809 u76 76),Z4355,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1554,Z5292,Z1554,Z1554⟩,⟨Z2339,Z5866,Z2339,Z2339⟩,⟨Z3433,(R Z7250 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3689,(R Z7472 u52 52),(R Z189 u76 76)⟩,⟨(R u84 Z1021 84),Z4643,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1777,Z5434,Z1777,Z1777⟩,⟨(R Z2635 u52 52),Z6850,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z387,Z3881,Z7673,Z387⟩,⟨Z1182,(R Z4959 u78 78),Z1182,Z1182⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5563,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2852,Z6950,Z2852,Z2852⟩⟩,⟨⟨Z653,Z4234,(R Z7829 u108 108),Z653⟩,⟨Z1372,Z5199,Z1372,Z1372⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5700,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7122,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z859,Z4399,Z859,Z859⟩,⟨Z1590,Z5321,Z1590,Z1590⟩,⟨Z2428,Z6740,Z2428,Z2428⟩,⟨Z3498,Z7280,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R (R Z7288 u52 52) u108 108),(R u1 Z4 1)⟩,⟨Z882,Z4412,Z882,Z882⟩,⟨(R u127 Z1597 127),Z5327,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),Z6745,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3696,(R Z7479 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4652,Z1046,Z1046⟩,⟨Z1791,Z5439,Z1791,Z1791⟩,⟨Z2644,Z6858,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z421 65),(R Z4056 u78 78),(R (R Z7693 u28 28) u108 108),(R u65 Z421 65)⟩,⟨Z1202,(R Z4964 u78 78),Z1202,Z1202⟩,⟨(R u7 Z1984 7),Z5569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z6965,Z2858,Z2858⟩⟩,⟨⟨(R u46 Z661 46),Z4246,(R (R Z7851 u52 52) u108 108),(R u46 Z661 46)⟩,⟨Z1379,Z5205,Z1379,Z1379⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7133 u28 28) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7335,(R u65 Z27 65)⟩,⟨(R u84 Z906 84),Z4457,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u94 Z1644 94),Z5354,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2479 u64 64),(R Z6769 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3760,Z7547,(R u7 Z308 7)⟩,⟨Z1075,Z4683,Z1075,Z1075⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨Z2695,Z6877,Z2695,Z2695⟩⟩,⟨⟨Z493,(R Z4087 u78 78),(R Z7741 u28 28),Z493⟩,⟨Z1228,(R Z4986 u78 78),Z1228,Z1228⟩,⟨(R u71 Z2021 71),Z5596,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2910,(R Z7023 u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z725 7),Z4286,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1435 84),Z5228,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2236 u108 108),Z5814,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3327,Z7174,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3612,Z7403,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z4508,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),Z5392,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6801,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3809,(R Z7594 u28 28),(R u71 Z329 71)⟩,⟨(R u94 Z1113 94),(R Z4924 u78 78),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1860,Z5500,Z1860,Z1860⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z548 12),(R Z4106 u78 78),(R Z7762 u28 28),(R u12 Z548 12)⟩,⟨(R u121 Z1277 121),(R Z5025 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u102 Z2068 102),Z5634,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2956 121),Z7055,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z771 12),Z4334,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1487,Z5279,Z1487,Z1487⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R Z7446 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),Z4624,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1754,Z5415,Z1754,Z1754⟩,⟨Z2589,Z6833,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z361 71),Z3854,(R (R Z7628 u52 52) u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z4945 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1903 102),Z5528,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨Z620,Z4203,(R Z7799 u108 108),Z620⟩,⟨Z1328,(R Z5044 u78 78),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5682,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3048 121),Z7096,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4364,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1564,Z5298,Z1564,Z1564⟩,⟨(R Z2347 u125 125),Z6720,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z7259,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,Z7294,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z4422,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1614,Z5334,Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6751,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z4659,Z1053,Z1053⟩,⟨Z1805,Z5446,Z1805,Z1805⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),(R Z4063 u78 78),(R Z7708 u108 108),(R u65 Z428 65)⟩,⟨Z1212,(R Z4971 u78 78),Z1212,Z1212⟩,⟨(R u7 Z1992 7),Z5574,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z6980 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u46 Z670 46),Z4255,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1387,Z5210,Z1387,Z1387⟩,⟨Z2207,Z5796,Z2207,Z2207⟩,⟨(R u127 Z3257 127),Z7151,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7341 u52 52),(R u65 Z31 65)⟩,⟨Z917,Z4462,Z917,Z917⟩,⟨Z1659,Z5359,Z1659,Z1659⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6783 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R Z7557 u108 108),(R u7 Z314 7)⟩,⟨Z1082,Z4695,Z1082,Z1082⟩,⟨Z1836,Z5484,Z1836,Z1836⟩,⟨(R u84 Z2699 84),(R Z6881 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4091 u78 78),(R Z7749 u28 28),(R u12 Z500 12)⟩,⟨(R u57 Z1242 57),(R Z4993 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,Z5620,Z2036,Z2036⟩,⟨(R (R Z2926 u118 118) u128 128),Z7037,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4298,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1461,Z5233,Z1461,Z1461⟩,⟨(R Z2240 u108 108),Z5820,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3337,(R Z7184 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7413 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),Z4598,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1715,Z5397,Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3826,(R Z7601 u108 108),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R Z4930 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1867,Z5506,Z1867,Z1867⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6899 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4112 u78 78),(R (R Z7766 u28 28) u52 52),(R u12 Z555 12)⟩,⟨Z1288,(R Z5030 u78 78),Z1288,Z1288⟩,⟨(R u102 Z2072 102),Z5639,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2963 121),Z7068,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z782,Z4342,Z782,Z782⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5283,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u46 Z2304 46),Z5850,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z7232,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3656,Z7455,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1014 84),Z4631,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u106 Z1758 106),Z5424,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6842 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3861,(R (R Z7648 u28 28) u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z4949 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1923,Z5553,Z1923,Z1923⟩,⟨Z2832,Z6931,Z2832,Z2832⟩⟩,⟨⟨Z641,Z4220,(R (R Z7813 u52 52) u108 108),Z641⟩,⟨Z1358,(R Z5049 u78 78),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z7103 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4386,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),Z5308,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6727 u108 108),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3469,(R Z7270 u52 52),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7303 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z4442,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5340,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6757,Z2454,Z2454⟩⟩,⟨⟨(R Z270 u38 38),Z3741,Z7516,(R Z270 u38 38)⟩,⟨Z1060,Z4666,Z1060,Z1060⟩,⟨Z1816,Z5451,Z1816,Z1816⟩,⟨Z2658,(R Z6867 u52 52),Z2658,Z2658⟩⟩,⟨⟨Z440,(R Z4067 u78 78),(R Z7719 u108 108),Z440⟩,⟨(R u84 Z1219 84),(R Z4975 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),Z5584,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2868 127),(R Z6996 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4263,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2213,Z5800,Z2213,Z2213⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7158,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7360 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4485,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),Z5383,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z6789 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3783,(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4703,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1845,Z5489,Z1845,Z1845⟩,⟨Z2704,Z6887,Z2704,Z2704⟩⟩,⟨⟨Z535,(R Z4096 u78 78),(R Z7753 u28 28),Z535⟩,⟨(R u57 Z1250 57),(R Z4997 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2053 u38 38),Z5625,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2939 57),Z7041,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4307,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5242,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2249 12),Z5826,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7423,(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z4603,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z5401,Z1741,Z1741⟩,⟨Z2556,Z6815,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z337 7),Z3830,Z7613,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z4934 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5514,Z1871,Z1871⟩,⟨Z2758,Z6903,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z564 12),(R Z4116 u78 78),(R Z7778 u108 108),(R u12 Z564 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5034 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2076,Z5645,Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z7072 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4348,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5288,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2332,Z5858,Z2332,Z2332⟩,⟨Z3425,(R Z7244 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,Z7468,(R Z164 u20 20)⟩,⟨(R u84 Z1018 84),Z4639,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,Z5428,Z1770,Z1770⟩,⟨Z2613,(R (R Z6846 u28 28) u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z3866,(R Z7663 u108 108),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z4954 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1963 102),Z5560,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2849 u63 63),(R Z6942 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z649 u78 78),Z4228,Z7826,(R Z649 u78 78)⟩,⟨Z1368,Z5193,Z1368,Z1368⟩,⟨(R u106 Z2171 106),Z5691,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7112,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z4392,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1586 127),Z5318,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2425 u63 63),Z6735,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3489,(R Z7276 u52 52),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R Z7322 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z4447,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1637,Z5346,Z1637,Z1637⟩,⟨(R u46 Z2465 46),Z6761,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u102 Z292 102),Z3752,(R (R Z7529 u28 28) u52 52),(R u102 Z292 102)⟩,⟨Z1070,Z4675,Z1070,Z1070⟩,⟨Z1820,Z5475,Z1820,Z1820⟩,⟨Z2663,Z6871,Z2663,Z2663⟩⟩,⟨⟨(R u12 Z452 12),(R Z4073 u78 78),(R (R Z7728 u52 52) u108 108),(R u12 Z452 12)⟩,⟨Z1224,(R Z4982 u78 78),Z1224,Z1224⟩,⟨(R u71 Z2013 71),Z5592,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7009,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z719 7),Z4279,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1425 84),Z5220,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3608,(R Z7381 u52 52),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z4494,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1695 65),Z5387,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3789,(R Z7590 u28 28),(R u71 Z325 71)⟩,⟨Z1105,Z4722,Z1105,Z1105⟩,⟨Z1851,Z5494,Z1851,Z1851⟩,⟨(R u84 Z2710 84),(R Z6891 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4102 u78 78),(R (R Z7757 u28 28) u52 52),(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5021 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2058 102),Z5629,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2946 57),(R Z7049 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z759 12),Z4316,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u94 Z1478 94),Z5251,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2259,Z5833,Z2259,Z2259⟩,⟨Z3372,Z7204,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7438,Z88⟩,⟨(R u84 Z1006 84),Z4610,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5408,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6823,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3837,Z7620,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z4939 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1897,Z5524,Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6913 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4195,(R Z7785 u52 52),(R (R u12 Z572 12) u28 28)⟩,⟨(R u94 Z1320 94),(R Z5039 u78 78),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u57 Z2097 57),Z5675,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),Z7081,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4356,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1555,Z5293,Z1555,Z1555⟩,⟨(R (R Z2342 u110 110) u125 125),Z5869,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3437,(R Z7251 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z194,Z3690,Z7474,Z194⟩,⟨(R u84 Z1022 84),Z4644,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨(R Z2637 u52 52),Z6851,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3939,(R Z7674 u108 108),(R u1 Z392 1)⟩,⟨Z1184,(R Z4960 u78 78),Z1184,Z1184⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5564,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u127 Z2853 127),Z6953,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z654,Z4235,(R Z7832 u52 52),Z654⟩,⟨Z1373,Z5200,Z1373,Z1373⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5703,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3106,(R Z7126 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z864,Z4402,Z864,Z864⟩,⟨Z1591,Z5322,Z1591,Z1591⟩,⟨Z2429,Z6741,Z2429,Z2429⟩,⟨Z3500,(R Z7281 u52 52),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7289 u108 108),(R u1 Z5 1)⟩,⟨Z883,Z4414,Z883,Z883⟩,⟨(R u127 Z1598 127),Z5328,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),(R Z6746 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3716,(R Z7481 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z4654,Z1047,Z1047⟩,⟨Z1794,Z5440,Z1794,Z1794⟩,⟨Z2645,(R Z6859 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),(R Z4058 u78 78),(R (R Z7695 u28 28) u52 52),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z4966 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),Z5570,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2859 127),(R Z6972 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z663,Z4247,Z663,Z663⟩,⟨Z1381,Z5206,Z1381,Z1381⟩,⟨Z2196,Z5792,Z2196,Z2196⟩,⟨(R u127 Z3254 127),(R Z7136 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,Z7336,(R u65 Z28 65)⟩,⟨Z909,Z4458,Z909,Z909⟩,⟨(R u94 Z1646 94),Z5355,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2489,Z6773,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z309 7),Z3762,(R Z7548 u108 108),(R u7 Z309 7)⟩,⟨Z1076,Z4686,Z1076,Z1076⟩,⟨Z1829,Z5481,Z1829,Z1829⟩,⟨(R u84 Z2696 84),(R Z6878 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4088 u78 78),(R Z7743 u28 28),(R u12 Z496 12)⟩,⟨Z1232,(R Z4987 u78 78),Z1232,Z1232⟩,⟨(R u71 Z2022 71),Z5617,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z7025 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z733 71),Z4288,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1438 84),Z5230,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2237 u108 108),Z5817,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,Z7176,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7405,(R u65 Z62 65)⟩,⟨Z958,Z4590,Z958,Z958⟩,⟨(R u65 Z1704 65),Z5393,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6802 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3823,(R (R Z7595 u28 28) u52 52),(R u71 Z330 71)⟩,⟨Z1114,(R Z4925 u78 78),Z1114,Z1114⟩,⟨Z1863,Z5501,Z1863,Z1863⟩,⟨Z2735,Z6896,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z550 12),(R Z4107 u78 78),(R (R Z7763 u28 28) u108 108),(R u12 Z550 12)⟩,⟨(R u121 Z1279 121),(R Z5026 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u102 Z2069 102),Z5635,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2957 121),Z7056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z774,Z4335,Z774,Z774⟩,⟨Z1490,Z5280,Z1490,Z1490⟩,⟨(R u46 Z2296 46),Z5843,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3382,Z7221,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R Z7447 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1011 84),Z4625,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5419,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2596,(R Z6835 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z362 71),Z3858,Z7637,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4946 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1905 102),Z5530,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2826,(R Z6922 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z621,Z4204,(R Z7801 u52 52),Z621⟩,⟨(R u94 Z1331 94),(R Z5045 u78 78),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5683,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7097 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z825 1),Z4374,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1574,Z5300,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6723,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3447,(R Z7261 u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,Z7295,(R u1 Z13 1)⟩,⟨(R Z888 u20 20),Z4434,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5335,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2444 127),Z6753,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z247,Z3737,Z7495,Z247⟩,⟨Z1054,Z4662,Z1054,Z1054⟩,⟨Z1813,Z5447,Z1813,Z1813⟩,⟨Z2652,Z6864,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),(R Z4064 u78 78),Z7713,(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z4972 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1993 7),Z5575,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6986,Z2864,Z2864⟩⟩,⟨⟨(R Z673 u30 30),Z4259,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2209,Z5797,Z2209,Z2209⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7152,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7347,(R u65 Z32 65)⟩,⟨Z932,Z4478,Z932,Z932⟩,⟨(R u1 Z1663 1),Z5360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6786,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R (R Z7562 u52 52) u108 108),(R u7 Z317 7)⟩,⟨Z1088,Z4698,Z1088,Z1088⟩,⟨(R Z1839 u52 52),Z5485,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2700,Z6884,Z2700,Z2700⟩⟩,⟨⟨(R u12 Z503 12),(R Z4092 u78 78),(R (R Z7750 u28 28) u108 108),(R u12 Z503 12)⟩,⟨(R u57 Z1244 57),(R Z4994 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2047,Z5621,Z2047,Z2047⟩,⟨(R (R Z2928 u118 118) u128 128),Z7038,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4300,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1464,Z5235,Z1464,Z1464⟩,⟨Z2241,Z5821,Z2241,Z2241⟩,⟨Z3339,Z7190,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7417,(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z4599,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1728,Z5398,Z1728,Z1728⟩,⟨(R u121 Z2548 121),Z6812,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z334,Z3827,Z7605,Z334⟩,⟨Z1129,(R Z4931 u78 78),Z1129,Z1129⟩,⟨(R Z1868 u108 108),Z5509,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6900,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4113 u78 78),Z7770,(R u12 Z557 12)⟩,⟨Z1296,(R Z5031 u78 78),Z1296,Z1296⟩,⟨Z2073,Z5640,Z2073,Z2073⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7069,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z794,Z4343,Z794,Z794⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5285,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3388,(R Z7234 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7459 u52 52),Z141⟩,⟨(R u84 Z1015 84),Z4632,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R Z2610 u122 122),(R Z6843 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3862,(R (R Z7650 u28 28) u52 52),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z4950 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1951 102),Z5555,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2837,Z6934,Z2837,Z2837⟩⟩,⟨⟨Z644,Z4223,(R Z7814 u108 108),Z644⟩,⟨(R Z1363 u28 28),(R Z5051 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),Z5688,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7106,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4387,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,Z5313,Z1580,Z1580⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3472,Z7272,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7310 u28 28),(R u65 Z19 65)⟩,⟨Z897,Z4443,Z897,Z897⟩,⟨(R u94 Z1633 94),Z5343,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2459,Z6758,Z2459,Z2459⟩⟩,⟨⟨(R Z271 u38 38),Z3742,(R Z7518 u108 108),(R Z271 u38 38)⟩,⟨Z1062,Z4667,Z1062,Z1062⟩,⟨Z1817,Z5452,Z1817,Z1817⟩,⟨Z2660,Z6868,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z441 12),(R Z4068 u78 78),(R Z7721 u52 52),(R u12 Z441 12)⟩,⟨(R u84 Z1220 84),(R Z4976 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2007 71),Z5589,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2869 127),(R (R Z6997 u28 28) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7159 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7364,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z4486,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1689 65),Z5384,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6790,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3784,Z7582,(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4710,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1847,Z5490,Z1847,Z1847⟩,⟨(R u84 Z2705 84),Z6888,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z538,(R Z4097 u78 78),(R Z7754 u28 28),Z538⟩,⟨(R u57 Z1251 57),(R Z4998 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2054 u38 38),Z5626,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4308,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5244,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,Z5829,Z2250,Z2250⟩,⟨Z3353,(R Z7198 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7428,(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z4604,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5403,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z3832,(R Z7614 u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z4935 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1893 u38 38),Z5516,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,Z6905,Z2761,Z2761⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4191,Z7782,(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5036 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2081,Z5672,Z2081,Z2081⟩,⟨(R u57 Z3022 57),Z7076,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4350,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5289,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨Z3427,Z7245,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3668,Z7469,(R u84 Z183 84)⟩,⟨(R u84 Z1019 84),Z4640,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z370 71),Z3868,Z7667,(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z4957 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5561,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R Z2850 u63 63),Z6943,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z650 u78 78),Z4230,(R Z7827 u108 108),(R Z650 u78 78)⟩,⟨Z1369,Z5195,Z1369,Z1369⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5696,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7114 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4394,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1588 127),Z5319,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2426 u63 63),Z6737,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3491,Z7278,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7326,(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z4450,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1638,Z5347,Z1638,Z1638⟩,⟨(R u46 Z2467 46),(R Z6762 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z294 u78 78),Z3754,Z7533,(R Z294 u78 78)⟩,⟨Z1072,Z4676,Z1072,Z1072⟩,⟨Z1822,Z5476,Z1822,Z1822⟩,⟨Z2664,(R Z6872 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u106 Z476 106),(R Z4074 u78 78),(R Z7735 u28 28),(R u106 Z476 106)⟩,⟨(R u84 Z1225 84),(R Z4983 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2016 71),Z5593,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7012 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4281,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1427,Z5223,Z1427,Z1427⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨Z3321,(R Z7163 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R Z7384 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z4498,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1698 65),Z5388,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z6798,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3803,(R Z7591 u28 28),(R u71 Z326 71)⟩,⟨(R u94 Z1107 94),(R Z4921 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1854,Z5495,Z1854,Z1854⟩,⟨(R u84 Z2711 84),Z6892,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4103 u78 78),(R Z7758 u28 28),(R Z544 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5022 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2059 102),Z5630,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2947 57),(R Z7051 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z764 12),Z4318,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u94 Z1481 94),Z5256,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u12 Z2260 12),Z5835,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3373,Z7209,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R Z7440 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z4614,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1750 102),Z5409,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6825 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3839,(R Z7621 u52 52),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z4940 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1899 102),Z5525,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6917,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z599,Z4196,(R Z7787 u108 108),Z599⟩,⟨Z1322,(R Z5040 u78 78),Z1322,Z1322⟩,⟨(R u57 Z2099 57),Z5678,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7087,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z811,Z4359,Z811,Z811⟩,⟨Z1556,Z5294,Z1556,Z1556⟩,⟨(R (R Z2344 u110 110) u125 125),Z6713,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3441,(R (R Z7253 u28 28) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3691,(R Z7475 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4649,Z1023,Z1023⟩,⟨Z1787,Z5436,Z1787,Z1787⟩,⟨Z2640,(R Z6852 u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u1 Z398 1),Z3967,(R Z7676 u52 52),(R u1 Z398 1)⟩,⟨Z1191,(R Z4961 u78 78),Z1191,Z1191⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5566,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z2854,(R Z6955 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u46 Z656 46),Z4236,(R (R Z7838 u52 52) u108 108),(R u46 Z656 46)⟩,⟨Z1375,Z5201,Z1375,Z1375⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5705,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7127,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z869,Z4403,Z869,Z869⟩,⟨(R u127 Z1592 127),Z5323,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2430 127),Z6742,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3501,(R Z7283 u108 108),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R Z7290 u52 52),(R u1 Z6 1)⟩,⟨Z884,Z4415,Z884,Z884⟩,⟨Z1600,Z5332,Z1600,Z1600⟩,⟨(R u127 Z2439 127),Z6748,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3722,(R Z7483 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z4655,Z1049,Z1049⟩,⟨Z1797,Z5441,Z1797,Z1797⟩,⟨Z2646,Z6860,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),(R Z4059 u78 78),Z7699,(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z4967 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),Z5572,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2860 127),Z6976,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u46 Z665 46),Z4248,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2198,Z5793,Z2198,Z2198⟩,⟨(R u127 Z3255 127),Z7139,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,Z7337,(R u65 Z29 65)⟩,⟨Z910,Z4460,Z910,Z910⟩,⟨Z1649,Z5356,Z1649,Z1649⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6775 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z3763,(R Z7553 u108 108),(R u7 Z310 7)⟩,⟨Z1077,Z4687,Z1077,Z1077⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨Z2697,(R (R Z6879 u52 52) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u12 Z497 12),(R Z4089 u78 78),(R (R Z7744 u28 28) u108 108),(R u12 Z497 12)⟩,⟨Z1235,(R Z4988 u78 78),Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z5618,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2923,(R Z7027 u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z736 71),Z4291,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1443 u76 76),Z5231,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2238 u108 108),Z5818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,(R Z7178 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7407 u108 108),(R u65 Z63 65)⟩,⟨Z961,Z4592,Z961,Z961⟩,⟨Z1706,Z5394,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3824,(R Z7596 u28 28),(R u71 Z331 71)⟩,⟨(R u94 Z1116 94),(R Z4928 u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z1865 u108 108),Z5503,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6897 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4108 u78 78),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u12 Z551 12)⟩,⟨(R u121 Z1280 121),(R Z5027 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2070 102),Z5636,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2961 121),Z7057,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z775 12),Z4339,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1499 u125 125),Z5281,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2297 46),Z5845,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3384,(R Z7223 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,(R (R Z7449 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),Z4627,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5422,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2602,(R Z6840 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R Z7639 u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z4947 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1911,Z5551,Z1911,Z1911⟩,⟨Z2828,Z6925,Z2828,Z2828⟩⟩,⟨⟨Z625,Z4206,(R Z7808 u108 108),Z625⟩,⟨(R Z1338 u122 122),(R Z5047 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5684,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7099,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z840 65),Z4376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1577 u63 63),Z5301,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6724,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3452,Z7266,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,Z7296,(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z4438,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5336,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),(R Z6754 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z268,Z3738,Z7506,Z268⟩,⟨Z1056,Z4663,Z1056,Z1056⟩,⟨Z1814,Z5448,Z1814,Z1814⟩,⟨Z2656,(R Z6865 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z431 65),(R Z4065 u78 78),(R Z7714 u108 108),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R Z4973 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1995 7),Z5577,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2865 127),(R Z6988 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z705,Z4260,Z705,Z705⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨Z2210,Z5798,Z2210,Z2210⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7154 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨Z935,Z4480,Z935,Z935⟩,⟨(R u1 Z1666 1),Z5361,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6787,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3780,(R Z7568 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4699,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1842 u52 52),Z5486,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u84 Z2701 84),Z6885,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z512,(R Z4094 u78 78),(R Z7751 u28 28),Z512⟩,⟨(R u57 Z1245 57),(R Z4995 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2049,Z5622,Z2049,Z2049⟩,⟨(R Z2929 u128 128),Z7039,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4303,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5239,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2247,Z5823,Z2247,Z2247⟩,⟨Z3341,(R Z7192 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7419 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z4600,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5399,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2550 121),Z6813,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3828,(R Z7608 u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z4932 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1869 u108 108),Z5512,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2745 u61 61),Z6901,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4114 u78 78),Z7776,(R u12 Z559 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5032 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z5641,Z2074,Z2074⟩,⟨Z3018,Z7070,Z3018,Z3018⟩⟩,⟨⟨Z804,Z4344,Z804,Z804⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5286,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2313,Z5855,Z2313,Z2313⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3661,Z7462,(R u12 Z156 12)⟩,⟨(R u84 Z1016 84),Z4635,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1767,Z5426,Z1767,Z1767⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z6844 u28 28) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3863,Z7654,(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z4952 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1954 102),Z5556,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2838,Z6939,Z2838,Z2838⟩⟩,⟨⟨(R Z646 u78 78),Z4224,(R Z7823 u108 108),(R Z646 u78 78)⟩,⟨(R Z1364 u28 28),(R Z5052 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),Z5689,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z7108 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1583 127),Z5314,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2402,Z6733,Z2402,Z2402⟩,⟨Z3475,Z7273,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7314,(R u65 Z20 65)⟩,⟨Z899,Z4444,Z899,Z899⟩,⟨(R u94 Z1634 94),Z5344,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2461,Z6759,Z2461,Z2461⟩⟩,⟨⟨(R u102 Z286 102),Z3743,(R Z7525 u28 28),(R u102 Z286 102)⟩,⟨Z1064,Z4668,Z1064,Z1064⟩,⟨Z1818,Z5473,Z1818,Z1818⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z443 12),(R Z4071 u78 78),(R Z7723 u108 108),(R u12 Z443 12)⟩,⟨(R u84 Z1221 84),(R Z4977 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2010 71),Z5590,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,(R (R Z6999 u28 28) u52 52),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z714 7),Z4267,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨Z2226,Z5804,Z2226,Z2226⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7377,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4488,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1692 65),Z5385,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R Z6791 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R Z7588 u28 28),(R u71 Z322 71)⟩,⟨Z1103,Z4711,Z1103,Z1103⟩,⟨Z1848,Z5491,Z1848,Z1848⟩,⟨(R u84 Z2707 84),Z6889,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4099 u78 78),(R (R Z7755 u28 28) u108 108),(R Z540 u76 76)⟩,⟨(R u121 Z1265 121),(R Z4999 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,Z5627,Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z7046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4314,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 Z1475 94),Z5249,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u12 Z2251 12),Z5830,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3357,(R Z7200 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7430 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),Z4606,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1744 102),Z5404,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2570,Z6821,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z339 7),Z3833,Z7618,(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z4937 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1894 u38 38),Z5519,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z6906,Z2764,Z2764⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4192,(R Z7783 u108 108),(R (R u12 Z570 12) u28 28)⟩,⟨(R u94 Z1315 94),(R Z5037 u78 78),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7078 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z808 u78 78),Z4354,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨Z2336,Z5864,Z2336,Z2336⟩,⟨Z3428,(R Z7246 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3670,(R Z7470 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),Z4642,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z6849,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z386,Z3875,(R Z7669 u108 108),Z386⟩,⟨Z1177,(R Z4958 u78 78),Z1177,Z1177⟩,⟨(R (R u102 Z1972 102) u110 110),Z5562,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z2851 u63 63),Z6947,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z651,Z4231,(R (R Z7828 u52 52) u108 108),Z651⟩,⟨Z1370,Z5196,Z1370,Z1370⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5698,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7120,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4396,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1589 127),Z5320,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),(R Z6738 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3496,(R Z7279 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7328 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z4451,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1640,Z5348,Z1640,Z1640⟩,⟨(R u46 Z2469 46),Z6766,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z302 7),Z3756,Z7539,(R u7 Z302 7)⟩,⟨Z1073,Z4679,Z1073,Z1073⟩,⟨Z1823,Z5477,Z1823,Z1823⟩,⟨Z2665,(R Z6874 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u106 Z486 106),(R Z4075 u78 78),(R (R Z7737 u28 28) u108 108),(R u106 Z486 106)⟩,⟨(R u84 Z1226 84),(R Z4984 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2018 71),Z5594,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7016,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4283,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1429 84),Z5226,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2234,Z5809,Z2234,Z2234⟩,⟨Z3325,(R Z7167 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R Z7386 u52 52),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),Z4502,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1700 65),Z5390,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z6799,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3805,(R Z7592 u28 28),(R u71 Z327 71)⟩,⟨Z1108,(R Z4922 u78 78),Z1108,Z1108⟩,⟨Z1856,Z5496,Z1856,Z1856⟩,⟨(R u84 Z2712 84),Z6893,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z545,(R Z4104 u78 78),(R (R Z7759 u28 28) u108 108),Z545⟩,⟨(R u121 Z1274 121),(R Z5023 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,Z5632,Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7052,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z769 12),Z4322,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1484,Z5277,Z1484,Z1484⟩,⟨(R u12 Z2261 12),Z5839,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3375,(R Z7211 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,Z7443,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),Z4621,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 Z1752 106),Z5412,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6831,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3840,(R Z7623 u108 108),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z4943 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1900 102),Z5526,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6918,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z609,Z4199,(R (R Z7792 u52 52) u108 108),Z609⟩,⟨(R u94 Z1325 94),(R Z5042 u78 78),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 Z2100 57),Z5680,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z7089,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4360,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1558,Z5295,Z1558,Z1558⟩,⟨(R (R Z2345 u110 110) u125 125),Z6717,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3692,Z7476,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4650,Z1032,Z1032⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨Z2642,Z6853,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z415 65),(R Z4054 u78 78),(R (R Z7683 u52 52) u108 108),(R u65 Z415 65)⟩,⟨Z1196,(R Z4962 u78 78),Z1196,Z1196⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨Z2855,Z6958,Z2855,Z2855⟩⟩,⟨⟨Z657,Z4238,(R (R Z7844 u52 52) u108 108),Z657⟩,⟨Z1376,Z5202,Z1376,Z1376⟩,⟨Z2189,Z5789,Z2189,Z2189⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7130 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z871,Z4407,Z871,Z871⟩,⟨(R u127 Z1594 127),Z5324,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2431,Z6743,Z2431,Z2431⟩,⟨Z3503,(R Z7285 u52 52),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37428 ok37428)
