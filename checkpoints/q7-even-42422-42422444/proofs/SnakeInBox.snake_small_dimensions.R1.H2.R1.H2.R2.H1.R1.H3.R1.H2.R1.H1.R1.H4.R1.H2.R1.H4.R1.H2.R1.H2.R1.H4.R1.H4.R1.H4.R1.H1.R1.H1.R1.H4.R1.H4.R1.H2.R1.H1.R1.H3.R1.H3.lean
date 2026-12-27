import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s43672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 963886874261880843) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1035951066443415604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 134702523777060) (lf 1859683) (lf 1859683))) (node (node (lf 10268844169) (lf 3244369) (lf 10268844169) (lf 10268844169)) (node (lf 15637733541) (lf 819738698689445912) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082829) (lf 8855392020763685584954) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 1103500669920936016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1026904286380720152) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 8855464092651374805076) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662138960) (lf 882806691430170636) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119307817394327) (lf 100059182432267) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155389082) (lf 981879285223211052) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930389) (lf 1103492968507588616) (lf 136904298930389) (lf 136904298930389)) (node (lf 9187586568371679461560) (lf 909828290939273254) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 1035945568885194763) (lf 15100813457) (lf 15100813457)) (node (lf 14564253893) (lf 8264979114614571089974) (lf 14564253893) (lf 14564253893)) (node (lf 55531981545509) (lf 1103500667102363686) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552835717) (lf 3277145) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 8412535036313332006936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 9150593969139103825978) (lf 7449747535) (lf 7449747535)) (node (lf 16712016101) (lf 5682272789415183171592) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235091) (lf 774702701744422923) (lf 117108257235091) (lf 117108257235091)) (node (lf 837769598262853778) (lf 1116987273641361452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 1008923972731666518) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 828752501322055700) (lf 974931) (lf 974931))) (node (node (lf 7969822186296669536392) (lf 131948911951879) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309487) (lf 918834384642424884) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853195) (lf 1103492968776024076) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 936853188446388286) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 1117015860944044043) (lf 11476983971) (lf 11476983971)) (node (lf 14564335753) (lf 9150548930943806783542) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616163) (lf 134703730999344) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 8486421091800106762264) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857723248810) (lf 738665108900970504) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 100615582834835) (lf 1026904286984699928) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 8855274919476792344620) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1117012562812010586) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019663920054450) (lf 7969741119849947774998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805797013) (lf 1026920779659116598) (lf 10805797013) (lf 10805797013)) (node (lf 5033746499) (lf 102263037575220) (lf 5033746499) (lf 5033746499)) (node (lf 15101288663) (lf 1103512760522489876) (lf 15101288663) (lf 15101288663)) (node (lf 3211529) (lf 1044953873154637912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 1117024658043895920) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 1080963974583681078) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526599) (lf 1103509464806129726) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3342703) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1117004866230616140) (lf 15101206673) (lf 15101206673)) (node (lf 69826572574799) (lf 828743704692031500) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48930482233367) (lf 954857684640038923) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639129) (lf 8486457131592242069548) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 1080990362862747750) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1071957877122252832) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 1026922978682372154) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 1117009263874179124) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 193520556769312) (lf 1103492969715548186) (lf 193520556769312) (lf 193520556769312)) (lf 3326223)))) (node (node (node (node (lf 548869) (lf 3178785) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 1026937269984591883) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 1035953265466703924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024035) (lf 1103492970386636836) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3375445) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 963853888912785432) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849485) (lf 8412679170193105797178) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361844068098150) (lf 1103512765085892696) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1369155862660497424) (lf 9150666008041444212760) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 972878683977744396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954912905) (lf 112155286732811) (lf 88520954912905) (lf 88520954912905)) (node (lf 483373) (lf 9150593961442522431532) (lf 483373) (lf 483373)) (node (lf 16711950553) (lf 1103512759717183496) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 1071957877524906022) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 1026940570868416602) (lf 15100813465) (lf 15100813465)) (node (lf 15638077639) (lf 8265060179407863906358) (lf 15638077639) (lf 15638077639)) (node (lf 13134550210374361710628) (lf 134702523826218) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 11745468587) (lf 7822257240352062128152) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 9150611983537613340730) (lf 14027448523) (lf 14027448523)) (node (lf 1974505) (lf 6272568599774962565128) (lf 1974505) (lf 1974505))) (node (node (lf 117108257235077) (lf 819738698689216523) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1026938371241181270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 1044936278552674324) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 136347495333899) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248542905) (lf 1035927976698888244) (lf 17248542905) (lf 17248542905)) (node (lf 14698504347) (lf 1103464382010146836) (lf 14698504347) (lf 14698504347)) (node (lf 3195139) (lf 909834889216999492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 1080989263955099748) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 981884782781349942) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731273252903) (lf 134706147213360) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 3288702989) (lf 7896161310237346398232) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 8412697194487219961932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974509) (lf 101164196954120) (lf 1974509) (lf 1974509))) (node (node (lf 118209782161559) (lf 1080947482513244184) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 7896125292435443646508) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650887) (lf 1026943868799320160) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1044936278686892054) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 1080963975187660854) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 1008918473160097844) (lf 14161584323) (lf 14161584323)) (node (lf 15101255839) (lf 134700241125398) (lf 15101255839) (lf 15101255839)) (lf 3326217))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 136347898544139) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 8043699252721969889338) (lf 14698504387) (lf 14698504387)) (node (lf 135805726941351) (lf 1103500669115629636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3457393) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 8486484142194890063896) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945329673) (lf 1008900883591462956) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 8043744281021662281772) (lf 1515673) (lf 1515673)) (node (lf 12691792317210438565912) (lf 1103463281693196296) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577650871) (lf 891813892295540772) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 1080966172666970123) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1026938369496236084) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101272273) (lf 134700912214048) (lf 15101272273) (lf 15101272273)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3326241) (lf 548875) (lf 548875)) (node (lf 1319071) (lf 1080980466318344203) (lf 1319071) (lf 1319071)) (node (lf 13893165251) (lf 1080990361923141684) (lf 13893165251) (lf 13893165251)) (node (lf 15369789603) (lf 1103512761596231716) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101166211170440) (lf 1035911484024455192) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 8265123232001670463546) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 6272523563778688778248) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 837764092583641132) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1117009264277127252) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 8560199054298754662412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119307280490633) (lf 117653515960331) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216672815) (lf 1026915281496997932) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150593986187843240088) (lf 1103472078054785036) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 140753864851676) (lf 1044936280029069354) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 119855828156506) (lf 2885984291) (lf 2885984291)) (node (lf 15637995657) (lf 8265096208204882935862) (lf 15637995657) (lf 15637995657)) (node (lf 128108474179749) (lf 1103496269324222506) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647179) (lf 3318163) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 8486340027006813945880) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 1035930177333149754) (lf 13893198023) (lf 13893198023)) (node (lf 16040960171) (lf 7674521149379438624776) (lf 16040960171) (lf 16040960171))) (node (node (lf 30238650343447) (lf 918817891967762443) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 819749698637578284) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 8412724223781565628506) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007251) (lf 6125039690877872898070) (lf 2007251) (lf 2007251))) (node (node (lf 12550660251) (lf 837769595309211702) (lf 12550660251) (lf 12550660251)) (node (lf 17181425848) (lf 918836583665713204) (lf 17181425848) (lf 17181425848)) (node (lf 14832853197) (lf 134700106907668) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1044943977549987910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 125352782102539) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874766004360) (lf 1008906380545622070) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 108203214782563847118798886) (lf 134704134553680) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8855392002071987912728) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 8855464088253328293964) (lf 15101206735) (lf 15101206735)) (node (lf 16175177957) (lf 1071957875511640072) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026202252887867526) (lf 83571944439832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 8486421102795223040044) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 1080987064327864416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 6125039693076896153626) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832377997) (lf 100064014286859) (lf 14832377997) (lf 14832377997)) (node (lf 15235342531) (lf 1117004865827602484) (lf 15235342531) (lf 15235342531)) (node (lf 1008926177661403294) (lf 1103496267982045206) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3260685))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 7527046284777389129752) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 8855355991966666555450) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 1103496271203270726) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 8412724187497681911832) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 8412697198885266473044) (lf 5839151171) (lf 5839151171)) (node (lf 16040911055) (lf 8781316788803793485836) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573015638421454856) (lf 1035922481355735084) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228341787) (lf 8855401020266358947884) (lf 4228341787) (lf 4228341787)) (node (lf 136903762043093) (lf 1103472077786349576) (lf 136903762043093) (lf 136903762043093)) (node (lf 206716307161192) (lf 1044936279626416164) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819112095) (lf 102263037575179) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 117656200593460) (lf 13758931077) (lf 13758931077)) (node (lf 15101206689) (lf 1103492970118201376) (lf 15101206689) (lf 15101206689)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 981902372551442443) (lf 10805780625) (lf 10805780625)) (node (lf 15503843527) (lf 131949851967540) (lf 15503843527) (lf 15503843527)) (node (lf 1859779) (lf 1103486373450989606) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3490135) (lf 11611021453) (lf 11611021453)) (node (lf 127555698213000) (lf 6863008534118911098904) (lf 127555698213000) (lf 127555698213000)) (node (lf 8707854109071898083468) (lf 981886981804605498) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 5903624711100845686792) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 1008900880973856812) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 8412724221582542372950) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1153054011731837160) (lf 7969669061156398088212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428007049) (lf 125353386082356) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325103) (lf 9150666019036560490540) (lf 12819325103) (lf 12819325103)) (node (lf 190221619183642) (lf 134702523580428) (lf 190221619183642) (lf 190221619183642)) (node (lf 17249018097) (lf 114361557975088) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 15638143173) (lf 954863185017077814) (lf 15638143173) (lf 15638143173)) (node (lf 9003056068993060733092) (lf 16443179056) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044590002182) (lf 3473761) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 7822338305145354944536) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8265096220299510841420) (lf 16040714439) (lf 16040714439)) (node (lf 16040878251) (lf 720650710391455752) (lf 16040878251) (lf 16040878251))) (node (node (lf 84023517438318590189256710) (lf 963853888912556043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 8043618180232095678508) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384979) (lf 9150612001129799385178) (lf 14564384979) (lf 14564384979)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 963870384875814966) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1026922976333217844) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 1103490770289606676) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 1044946176573243466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1117019159478976523) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 1026920779055136822) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777095) (lf 1103489673596534846) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 9150621000632472748108) (lf 14027432081) (lf 14027432081)) (node (lf 15906676909) (lf 6051198665889813790732) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768341) (lf 837764092583575563) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 7896161321232462676012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 1035953267077333092) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 828753601639006240) (lf 7986798679) (lf 7986798679))) (node (node (lf 120957017735308) (lf 954865381221548043) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042086981) (lf 1008922871206674484) (lf 55531042086981) (lf 55531042086981)) (node (lf 119861130412190) (lf 1103472078994309146) (lf 119861130412190) (lf 119861130412190)) (lf 3211535))) (node (node (node (lf 10268778629) (lf 3457357) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 8412490000317058220056) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 8043735281518988918842) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076870067985174806694) (lf 1103496271471706186) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1008889887871205400) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8855446078252865290324) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 828753600296828940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462613) (lf 1116987273641295883) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 8412697176895033917484) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 134702523547656) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 101166210220070) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302683) (lf 1035940071326973963) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 1080983764853276724) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 1103512761327796256) (lf 141302345441489) (lf 141302345441489)) (lf 3408153))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 90117) (lf 90117)) (node (lf 53328528793625) (lf 981901273039798283) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 1080987063388209204) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 1103486373316771876) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187977) (lf 3260753) (lf 1187977) (lf 1187977)) (node (lf 12416508041) (lf 837753097467363352) (lf 12416508041) (lf 12416508041)) (node (lf 121509793849541) (lf 9150539925943575281722) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642341) (lf 1103509466014089296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879504) (lf 8855473066865280729112) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138928) (lf 891813890684928012) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715094462601) (lf 102263641554996) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816283967642) (lf 8412724198492798189612) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885013) (lf 1103496267042521096) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 936849888703545382) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 1843361) (lf 1117010364392734806) (lf 1843361) (lf 1843361)) (node (lf 15637995717) (lf 8412553067204515938358) (lf 15637995717) (lf 15637995717)) (node (lf 57731139018789) (lf 1103509463195516966) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758734477) (lf 3293529) (lf 13758734477) (lf 13758734477)) (node (lf 10994520702001000833034) (lf 8855256894083166552088) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5302214727) (lf 1008908579568877626) (lf 5302214727) (lf 5302214727)) (node (lf 1908965) (lf 5903633718300100444168) (lf 1908965) (lf 1908965))) (node (node (lf 14295408787) (lf 83571943833624) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 94566456131628) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 8486529212276024311894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576584) (lf 131950455947316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309471) (lf 954863182198259764) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853147) (lf 1103496267310956556) (lf 14832853147) (lf 14832853147)) (node (lf 2105569) (lf 972881985465417790) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 123154363039840) (lf 12013854883) (lf 12013854883)) (node (lf 15638077577) (lf 963870384271835190) (lf 15638077577) (lf 15638077577)) (node (lf 57731273482279) (lf 134704133701680) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8855355973274968883224) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 954875279644983372) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723052202) (lf 7231862342004387381256) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 118207768879251) (lf 1026904284635267083) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 9150422824656682041388) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 8486529217773582450784) (lf 14430134471) (lf 14430134471)) (node (lf 2040053) (lf 891813891356016662) (lf 2040053) (lf 2040053))) (node (node (lf 10805797005) (lf 1026920777309929483) (lf 10805797005) (lf 10805797005)) (node (lf 6644359235) (lf 954875276826345524) (lf 6644359235) (lf 6644359235)) (node (lf 15101288655) (lf 1103469879702585366) (lf 15101288655) (lf 15101288655)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 1117024657037197323) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698520779) (lf 1116992771602710582) (lf 14698520779) (lf 14698520779)) (node (lf 131407143526567) (lf 1103512763341062206) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 963853891597418520) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 8265105231896812109908) (lf 16174948497) (lf 16174948497)) (node (lf 13503521126143398363182) (lf 7010429357724455305228) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945346057) (lf 963864884028997643) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 8855392013067104190508) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 1117019159881777254) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 1026922976333217803) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 116556688949300) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401054597152) (lf 1103496268250480666) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178773)))) (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 1297089471455674384) (lf 1035944471588290644) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736550504384708614) (lf 1080989262411497524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504023779) (lf 1103496268921569316) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3391829) (lf 352267) (lf 352267)) (node (lf 15637880997) (lf 981868287690702872) (lf 15637880997) (lf 15637880997)) (node (lf 130305886871693) (lf 8486466146488078221370) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257893) (lf 1103512766159634536) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 1369155862660481040) (lf 1080947481909264408) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1744981) (lf 1035944470984310868) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 1044936278015803404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349909) (lf 116557292929076) (lf 101715631349909) (lf 101715631349909)) (node (lf 434221) (lf 1008900882987483180) (lf 434221) (lf 434221)) (node (lf 15101272217) (lf 1103463281961631756) (lf 15101272217) (lf 15101272217)) (node (lf 2007277) (lf 101166478655530) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 1026940568519524363) (lf 15100813457) (lf 15100813457)) (node (lf 14027382921) (lf 8412634131997808754742) (lf 14027382921) (lf 14027382921)) (node (lf 1603336999258325028) (lf 1103486373719425066) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 3440987) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 7896044216647034552344) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1026922978078392378) (lf 14027448519) (lf 14027448519)) (node (lf 2040041) (lf 675614714117668872) (lf 2040041) (lf 2040041))) (node (node (lf 14295408773) (lf 837753097467133959) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 8264961094718503436332) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834291348) (lf 8855473100950141190230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10404224882845061103626) (lf 8456142855) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17248542881) (lf 1080963973643681844) (lf 17248542881) (lf 17248542881)) (node (lf 990912328639266970) (lf 1103469879568367636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1080989262411497483) (lf 1351717) (lf 1351717)) (node (lf 1044949476048404616) (lf 8412724203990356328502) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 61029808365639) (lf 134703329247300) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 3020201997) (lf 8265096191712208519192) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078755344) (lf 9150593979034708475980) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1941733) (lf 891813890416492552) (lf 1941733) (lf 1941733))) (node (node (lf 118209782145171) (lf 1080947480969019403) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430036119) (lf 8855473106447699329120) (lf 14430036119) (lf 14430036119)) (node (lf 8523817079) (lf 1071957876451164182) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328845) (lf 1080963973643681803) (lf 14832328845) (lf 14832328845)) (node (lf 15235326147) (lf 1026932871938015284) (lf 15235326147) (lf 15235326147)) (node (lf 14698602703) (lf 134702523662358) (lf 14698602703) (lf 14698602703)) (lf 3178765))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 774702702281457688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300482) (lf 8265060181606887161914) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407143297191) (lf 1103509465208782916) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 8855419023669752184856) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 48930482233353) (lf 1008900880973791243) (lf 48930482233353) (lf 48930482233353)) (node (lf 2039993) (lf 8265105209906579554348) (lf 2039993) (lf 2039993)) (node (lf 12691900403601495457816) (lf 1103464381204840456) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1117028512710705334) (lf 909828290805055524) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228112407) (lf 1116994971229945914) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1035945568885194804) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821465) (lf 134702523744288) (lf 17248821465) (lf 17248821465)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 1117009264881107028) (lf 15100813471) (lf 15100813471)) (node (lf 14430036163) (lf 1117019159478976564) (lf 14430036163) (lf 14430036163)) (node (lf 1892579) (lf 1103475378334548006) (lf 1892579) (lf 1892579))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 127555698213028) (lf 1080947480969248792) (lf 127555698213028) (lf 127555698213028)) (node (lf 8707854109071898132676) (lf 8412697184591615311930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016103) (lf 630578717843881992) (lf 16712016103) (lf 16712016103))) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187619) (lf 918828887084269612) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 8265123247394833252438) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507057856721) (lf 5903633724897170210836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007061) (lf 119852807651339) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823216672799) (lf 8855473077860397006892) (lf 69823216672799) (lf 69823216672799)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 210015244697710) (lf 1071957877793341482) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 8412670160794827784246) (lf 14564335813) (lf 14564335813)) (node (lf 130307497435301) (lf 1103500667370799146) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 3375457) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 8855274908481676066840) (lf 12550791339) (lf 12550791339)) (node (lf 1695947) (lf 9150666026733141884986) (lf 1695947) (lf 1695947)) (node (lf 15906660555) (lf 7969669054559328321544) (lf 15906660555) (lf 15906660555))) (node (node (lf 47830836387863) (lf 954846692946640920) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 7527109346167288709164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419557713788950) (lf 1008926171754922074) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007219) (lf 720658406972850198) (lf 2007219) (lf 2007219))) (node (node (lf 14698143899) (lf 918834388602028086) (lf 14698143899) (lf 14698143899)) (node (lf 140750240546976) (lf 954865381221548084) (lf 140750240546976) (lf 140750240546976)) (node (lf 1810651) (lf 134702523645972) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1080990363466727526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 134704671424600) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 3178857) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 9150539907251877609496) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948559) (lf 9150611993433217990732) (lf 16174948559) (lf 16174948559)) (node (lf 16175177933) (lf 5534689831825006821388) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026205551489900678) (lf 94561490010123) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 8855355984270085161004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1117015861346893920) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 828753601236353050) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832279693) (lf 918836587625283642) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 112158642372660) (lf 14161633475) (lf 14161633475)) (node (lf 123159933796510) (lf 1103500666028621846) (lf 123159933796510) (lf 123159933796510)) (lf 3293453))) (node (node (node (lf 1188959098322862084) (lf 3375437) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282355879) (lf 7822194189957278826520) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 9150503897146556252218) (lf 42336231399437) (lf 42336231399437)) (node (lf 8781695141208057757862) (lf 1103500669249847366) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 936836693155217544) (lf 3424627) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11745452199) (lf 8486511163792654336024) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 981901275455766612) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 6272586616372495335436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421438472) (lf 1035922479140667403) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638576050203) (lf 9150548925446248644652) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764505) (lf 1103473177297993736) (lf 119311441764505) (lf 119311441764505)) (node (lf 206716307161176) (lf 1071957877390688292) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1319071) (lf 1026932874287022156) (lf 1319071) (lf 1319071)) (node (lf 15369674949) (lf 1008926169741606964) (lf 15369674949) (lf 15369674949)) (node (lf 17248821409) (lf 1103496268653133856) (lf 17248821409) (lf 17248821409)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 1319065) (lf 1008923973335646294) (lf 1319065) (lf 1319065)) (node (lf 15503909063) (lf 136347898544180) (lf 15503909063) (lf 15503909063)) (node (lf 1859747) (lf 1103489671985922086) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3539287) (lf 13758505101) (lf 13758505101)) (node (lf 127555698196616) (lf 7527091320773662916632) (lf 127555698196616) (lf 127555698196616)) (node (lf 1695823) (lf 8412724206189379584058) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 666607514862911496) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981044251920580612) (lf 9060122635) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 1026915279751774252) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 8486511197877514797142) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837136) (lf 720657307461222420) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6789122479188201341064) (lf 125351036878859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325087) (lf 1080958477025542188) (lf 12819325087) (lf 12819325087)) (node (lf 190221619118106) (lf 1103486371706159116) (lf 190221619118106) (lf 190221619118106)) (node (lf 17249018081) (lf 118759604551728) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1080987064931844192) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 8265105215404137693238) (lf 14564237449) (lf 14564237449)) (node (lf 9003074083391570215076) (lf 134702925594672) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 7896125281440327368728) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 8412670172889455689804) (lf 1958095) (lf 1958095)) (node (lf 16040681643) (lf 828750301493461000) (lf 16040681643) (lf 16040681643))) (node (node (lf 84023517546404981246148614) (lf 981868287690473483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 8264979109117012951084) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384967) (lf 1026940570264436826) (lf 14564384967) (lf 14564384967)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 981884780365135883) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 1035930175722176564) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 1103496267847827476) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 126452897923174) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 8855473083357955145782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777063) (lf 1103490773108179006) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731785) (lf 3162479) (lf 2214731785) (lf 2214731785)) (node (lf 129753983254668) (lf 8412679151501408124952) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353741) (lf 1035940072937799756) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906480301) (lf 6124985642184786214924) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 918828891043889196) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8043735273822407524396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 9150666049822886068324) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647))) (node (node (lf 120956615032972) (lf 963872580610506763) (lf 120956615032972) (lf 120956615032972)) (node (lf 11953868503918561476612) (lf 1026937269984591924) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1843297) (lf 1103475377529241626) (lf 1843297) (lf 1843297)) (lf 3244303))) (node (node (node (lf 10268778629) (lf 3490125) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 8265096210403906191418) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1908841) (lf 1103500669518282826) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8486529178191163850776) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 7453232280287582666764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280507029) (lf 94566456066055) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816351084699) (lf 8486484153190006341676) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 1103486371437723656) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 855785095410728998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12819095703) (lf 1080976069815566412) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1117012562409111604) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 1103473179177041956) (lf 123709622460577) (lf 123709622460577)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 1008922873824018516) (lf 53328528744465) (lf 53328528744465)) (node (lf 56630687883331) (lf 1117015860944044084) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778806307) (lf 1103489671851704356) (lf 6778806307) (lf 6778806307))) (node (node (lf 1253513) (lf 3293521) (lf 1253513) (lf 1253513)) (node (lf 15637880999) (lf 918817891967991832) (lf 15637880999) (lf 15637880999)) (node (lf 130305886871749) (lf 954865384040333370) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551800420) (lf 1103512764549021776) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9150620972045170425880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1026937271729553492) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792661942320) (lf 909828289194442764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 119307280507017) (lf 102258474123275) (lf 119307280507017) (lf 119307280507017)) (node (lf 855786745484361882) (lf 8486511174787770613804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 1103500665089097736) (lf 14564368537) (lf 14564368537)) (node (lf 2105589) (lf 972878685722574886) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 1117010363385823243) (lf 10805780625) (lf 10805780625)) (node (lf 13356277897) (lf 8855274924974350483510) (lf 13356277897) (lf 13356277897)) (node (lf 1603338648727339076) (lf 1103512761730449446) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994520702000933650442) (lf 819738703521300504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 8486529196882861523002) (lf 7449731147) (lf 7449731147)) (node (lf 16712081641) (lf 6051207670890045292552) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268876933) (lf 83566373568523) (lf 10268876933) (lf 10268876933)) (node (lf 3557072917) (lf 6863008545114027376684) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 8855464093750886432854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 936849887495585812) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161560200) (lf 131948911951883) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 860289795624386718) (lf 1008906378532012084) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14698569931) (lf 1103500665357533196) (lf 14698569931) (lf 14698569931)) (node (lf 3162371) (lf 1044939579503476798) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 1035953267681312868) (lf 15235080355) (lf 15235080355)) (node (lf 15638143113) (lf 8265123229802647207990) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616135) (lf 134704670638128) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 3424613) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 9150503878454858579992) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502292496) (lf 8265105227498765598796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129757540335786) (lf 828753600028393480) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 100615985504407) (lf 1035911486239457304) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 837764097147093036) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 8855464099248444571744) (lf 14430134423) (lf 14430134423)) (node (lf 2007269) (lf 936849887629803542) (lf 2007269) (lf 2007269))) (node (node (lf 14832378011) (lf 1035927978913873974) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 963882476215304244) (lf 13356277955) (lf 13356277955)) (node (lf 15101288607) (lf 1103472078725873686) (lf 15101288607) (lf 15101288607)) (node (lf 3260681) (lf 1071984267011932264) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122439) (lf 3260743) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 131949851967499) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 7822338323837052616762) (lf 13893198019) (lf 13893198019)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 8265123213309972791320) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 8412679184486756958292) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584176538181550126) (lf 7231790286609372577804) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143619751945) (lf 981879285827190828) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 9150539918246993887276) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 1117024657439916144) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 828755800930730020) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128799) (lf 1035930177937129530) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 981902372551442484) (lf 14295802051) (lf 14295802051)) (node (lf 15101305049) (lf 1103472079396962336) (lf 15101305049) (lf 15101305049)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3244321) (lf 155659) (lf 155659)) (node (lf 10625756950164884619280) (lf 1035944469373550603) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504854511622) (lf 1117018059967332404) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876195) (lf 1103500666968145956) (lf 1876195) (lf 1876195))) (node (node (lf 614411) (lf 3424597) (lf 614411) (lf 614411)) (node (lf 15637717129) (lf 1008889885857579032) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 8855401027962940342330) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257893) (lf 5460866824533992112136) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1116976278928293912) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 9150666041026793046100) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419363561) (lf 1071957875780075532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119307817394325) (lf 116553870114827) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 1103464381473275916) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007261) (lf 936849888971980842) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597603) (lf 3244337) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 15638143175) (lf 918834387998048310) (lf 15638143175) (lf 15638143175)) (node (lf 1603338648727093284) (lf 1103489672254357546) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647185) (lf 3473755) (lf 647185) (lf 647185)) (node (lf 11611234467) (lf 8264979098121896673304) (lf 11611234467) (lf 11611234467)) (node (lf 1712335) (lf 8855473085556978401338) (lf 1712335) (lf 1712335)) (node (lf 16040960227) (lf 828744803935240200) (lf 16040960227) (lf 16040960227))) (node (node (lf 954846693886673028) (lf 837753102634795032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 8855256905078282829868) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 6125012669280108625942) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 9060728884) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17248493729) (lf 1116992771199516724) (lf 17248493729) (lf 17248493729)) (node (lf 15101305051) (lf 1103472078591655956) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 972885284000301124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 1117018060974129252) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874094915720) (lf 8486511180285328752694) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 134703463465030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 8412670144302153367576) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1008918475173527628) (lf 14027448525) (lf 14027448525)) (node (lf 1941709) (lf 972878683709308936) (lf 1941709) (lf 1941709))) (node (node (lf 6715326495144419672198) (lf 1116976279532273688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 1035951068054077536) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 8560172038198548529174) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 1116992772206690358) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 1035940071326974004) (lf 13624729795) (lf 13624729795)) (node (lf 14698602655) (lf 1103489670912180246) (lf 14698602655) (lf 14698602655)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 6715389545532692463640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8412634134196832010298) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 1103512763743715396) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 3506545) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 9150566928849641881624) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 963886876946251860) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 7969660049559096819724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573015638421454868) (lf 1026915282100977708) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711622809) (lf 8412679162496524402732) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987498008) (lf 1103466580228128776) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2039929) (lf 936849888569327652) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 1116994970222805003) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 1080981565829988404) (lf 14295867589) (lf 14295867589)) (node (lf 15101272225) (lf 1103489671583268896) (lf 15101272225) (lf 15101272225)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (node (lf 10805829785) (lf 1117009263874179083) (lf 10805829785) (lf 10805829785)) (node (lf 15503777987) (lf 126452293746740) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 134701314867238) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127554490237064) (lf 1116976278525083672) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854109071898132620) (lf 8855419042361449857082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016103) (lf 828739306377019400) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 954857684640104492) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 9150566962934502342742) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 141303419314385) (lf 675621311187435540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715631349897) (lf 123154362794036) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732412989545260630046) (lf 9150620983040286703660) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 50033349713947) (lf 1103475376589717516) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563640382) (lf 108863999754288) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 1026943867054456843) (lf 3422871587) (lf 3422871587)) (node (lf 15638077637) (lf 8855392018564662329398) (lf 15638077637) (lf 15638077637)) (node (lf 9003074085041039229124) (lf 1103509463463952426) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647199) (lf 3408225) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 9150422813661565763608) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 1080966173606936634) (lf 16040714443) (lf 16040714443)) (node (lf 15906463915) (lf 8781325793804024987656) (lf 15906463915) (lf 15906463915))) (node (node (lf 47832447000599) (lf 954846689523597323) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 7822257251347178405932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 8486529214475047567450) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 828750302432985110) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 954863185621057590) (lf 12550627475) (lf 12550627475)) (node (lf 17181425824) (lf 981886979388424244) (lf 17181425824) (lf 17181425824)) (node (lf 15101305045) (lf 1103486372243030036) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 1080990361923141643) (lf 11611185315) (lf 11611185315)) (node (lf 50033081278531) (lf 8855464076158700388406) (lf 50033081278531) (lf 50033081278531)) (node (lf 128108608643271) (lf 134705745166440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 3228009) (lf 2214731789) (lf 2214731789)) (node (lf 129753983303844) (lf 954846692342661144) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206733) (lf 1026932873683042380) (lf 15101206733) (lf 15101206733)) (node (lf 16175177901) (lf 5682263784414951669772) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551422750854) (lf 819749699241558060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 8855473108646722584676) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 972878684917268506) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971266199692) (lf 918836583665713163) (lf 87971266199692) (lf 87971266199692)) (node (lf 8338874188302428700867) (lf 963886874261880884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123159933730974) (lf 1103509462121775126) (lf 123159933730974) (lf 123159933730974)) (lf 3326221))) (node (node (node (lf 1188963496369373188) (lf 3391821) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503581351) (lf 7895981166252251250712) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 918836587021303866) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 1103509465343000646) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8855446045267516456984) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8412724220483030745172) (lf 6107586627) (lf 6107586627)) (node (lf 1080995317645164718) (lf 7453178237092054122508) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 88520954929301) (lf 1080958476085461003) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834533905444192282) (lf 963864886713696300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272279) (lf 1103475376321282056) (lf 15101272279) (lf 15101272279)) (node (lf 206716307046488) (lf 828755801064947750) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10671579287) (lf 1026932871938015243) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 1026940568519524404) (lf 14295801989) (lf 14295801989)) (node (lf 123709890961617) (lf 1103500666699710496) (lf 123709890961617) (lf 123709890961617)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 1008923970718318603) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 7527109351664846848054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1103490771497566246) (lf 1876069) (lf 1876069))) (node (node (lf 11610988677) (lf 3178841) (lf 11610988677) (lf 11610988677)) (node (lf 32438613270563) (lf 7822239225953552613400) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465227) (lf 8486511182484352008250) (lf 5436465227) (lf 5436465227)) (node (lf 16175145189) (lf 828743704423596040) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645083369476) (lf 126452897726475) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 1035922479140732972) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 8855446079352376918102) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586640) (lf 828750302298767380) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7969714099905612644488) (lf 126452897726516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292335) (lf 1116987274044571692) (lf 12819292335) (lf 12819292335)) (node (lf 1558295504352788506) (lf 1103489670241091596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105593) (lf 127555697705008) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 1080987063388209163) (lf 12013838499) (lf 12013838499)) (node (lf 15637979273) (lf 8486466144289054965814) (lf 15637979273) (lf 15637979273)) (node (lf 9003074085041038983332) (lf 134703328297008) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 8265060162915189489688) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 8486457149184428113996) (lf 1712209) (lf 1712209)) (node (lf 15235375275) (lf 7969714090555602108424) (lf 15235375275) (lf 15235375275))) (node (node (lf 84023517546408279848181766) (lf 1008889888475185176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 8412553061706957799468) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667287) (lf 8855473103149164445786) (lf 16577667287) (lf 16577667287)) (node (lf 1859763) (lf 7231862349700968775702) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1080966172666970164) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 1103500665894404116) (lf 1810645) (lf 1810645)) (node (lf 3383707) (lf 1044949475108126800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 126452293746699) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 1035927978309894198) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 1103496270666399806) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 8486466127796380549144) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 9150666036628746534988) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 918828887084204043) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1080989263351119972) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 891813892027105312) (lf 7986667575) (lf 7986667575))) (node (node (lf 120957017686156) (lf 981886979388424203) (lf 120957017686156) (lf 120957017686156)) (node (lf 11953940561512599404548) (lf 1035944469373550644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332287299617) (lf 134700509560858) (lf 53332287299617) (lf 53332287299617)) (lf 3260687))) (node (node (node (lf 1122437) (lf 3178833) (lf 1122437) (lf 1122437)) (node (lf 12416508069) (lf 9150359763266782461976) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920055308) (lf 8412670162993851039802) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454243941) (lf 1103509465611436106) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 8855464059666025971736) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1008922873220038740) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 828755799320117260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 94566456066059) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454634) (lf 8855419034664868462636) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043033) (lf 1103489669972656136) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360888) (lf 882806693175001126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302679) (lf 1117004865827602443) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 119855223881780) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 1103475378200330276) (lf 141302345375905) (lf 141302345375905)) (lf 3522841))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 286725) (lf 286725)) (node (lf 1297054836638023696) (lf 1026937272333533268) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12027664488512300269574) (lf 123153758814260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913024067) (lf 1103490771363348516) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 954846689523826712) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 8265105217603160948794) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361843598311524) (lf 1103509466550960216) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 1035911485635477528) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792259289136) (lf 936849886958714892) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 119309428007063) (lf 112155286732807) (lf 119309428007063) (lf 119309428007063)) (node (lf 483381) (lf 8855446056262632734764) (lf 483381) (lf 483381)) (node (lf 136903762026649) (lf 1103509461182251016) (lf 136903762026649) (lf 136903762026649)) (node (lf 2105581) (lf 1044936279760633894) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 1008926169741606923) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564335815) (lf 9150422830154240180278) (lf 14564335815) (lf 14564335815)) (node (lf 1603338648727339044) (lf 134701583302698) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 139275) (lf 3359067) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 7527109335172172431384) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 8855464078357723643962) (lf 7449731143) (lf 7449731143)) (node (lf 16712081641) (lf 6124994647185017716744) (lf 16712081641) (lf 16712081641))) (node (node (lf 14295441557) (lf 819738704125280280) (lf 14295441557) (lf 14295441557)) (node (lf 1387137825643986964) (lf 7527091331768779194412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 9150611998930776129622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 972878684514615316) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 136348502523956) (lf 1269787) (lf 1269787)) (node (lf 12819308705) (lf 1026920777309929524) (lf 12819308705) (lf 12819308705)) (node (lf 14698569883) (lf 1103509461450686476) (lf 14698569883) (lf 14698569883)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 1035953265466703883) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020804) (lf 8412697182392592056374) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029942616103) (lf 134705744511024) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 918817895323631640) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 963882478899740748) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 130857051963562) (lf 765686706665242632) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 118208171548823) (lf 1035911484024225803) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007253) (lf 972878684648833046) (lf 2007253) (lf 2007253))) (node (node (lf 10403094669) (lf 1035927976698888203) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 981896874993221684) (lf 13624713411) (lf 13624713411)) (node (lf 15101255887) (lf 1103473178237517846) (lf 15101255887) (lf 15101255887)) (lf 3293449))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 136348502573176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 7896125300132025040954) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941383) (lf 1103496271069052996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3441009) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 8412697165899917639704) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 8486466160781729382484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233365) (lf 981879282806915083) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622839) (lf 954857687458938924) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 1103458883646619656) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 101166076002340) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 1035930175722176523) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1008923970718318644) (lf 15369543875) (lf 15369543875)) (node (lf 15101305041) (lf 1103473178908606496) (lf 15101305041) (lf 15101305041)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3277089) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 1080980467862077524) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 125352782102580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 1103509463061299236) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 15637880969) (lf 1026904284635496472) (lf 15637880969) (lf 15637880969)) (node (lf 130306155323533) (lf 9150548933142830039098) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145191) (lf 6051162634893771505672) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 819749693805723692) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1080980467258097748) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 7453376395475658784780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094446217) (lf 117656804573236) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 9150611975841031946284) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 1103466580496564236) (lf 16711884953) (lf 16711884953)) (node (lf 1941725) (lf 972878685991010346) (lf 1941725) (lf 1941725)))) (node (node (node (lf 873787397950718084) (lf 3260721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 7896161326730020814902) (lf 14564253833) (lf 14564253833)) (node (lf 125909316706469) (lf 1103490771766001706) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 3490139) (lf 253963) (lf 253963)) (node (lf 12550774955) (lf 8412553050711841521688) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 9150620990736868098106) (lf 16040730831) (lf 16040730831)) (node (lf 16040960203) (lf 7305586267904576503816) (lf 16040960203) (lf 16040960203))) (node (node (lf 1237015) (lf 837753097467133963) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 8559982887014198624278) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 8456142859) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12752191648) (lf 100064014286900) (lf 12752191648) (lf 12752191648)) (node (lf 14832853205) (lf 1103473178103300116) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 972886383511928902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 125353386295396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766020744) (lf 8855446061760190873654) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 108203214782563847118798918) (lf 134703731900490) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739125901) (lf 8486457120597125791768) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 8486529206778466173004) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941677) (lf 1044936277747367944) (lf 1941677) (lf 1941677))) (node (node (lf 7895918115861830975622) (lf 1116976278524854283) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 8412634126500250615852) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 9150666047623862812768) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832378005) (lf 1116992771199516683) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1080976068271767604) (lf 14161600707) (lf 14161600707)) (node (lf 123159933796558) (lf 1103490770423824406) (lf 123159933796558) (lf 123159933796558)) (lf 3244301))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 6862963498122637312024) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 8486421110491804434490) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 1103492972668338246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 3359091) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 981868290106933272) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8265123246295321624660) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 8559955859918876213260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330573011789929414664) (lf 1026915279751708683) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 8486466138791496826924) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1103469878763061256) (lf 14564384981) (lf 14564384981)) (node (lf 1693419988264484952) (lf 972878685588357156) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805829783) (lf 102263642112058) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 1117010363385823284) (lf 15369609413) (lf 15369609413)) (node (lf 17248821457) (lf 1103490771094913056) (lf 17248821457) (lf 17248821457)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 116557293273172) (lf 123705863954585) (lf 123705863954585)) (node (lf 14430101703) (lf 1117024657037197364) (lf 14430101703) (lf 14430101703)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887797121270329483274) (lf 3424599) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044936279761125512) (lf 83571339853848) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8707854107422429315212) (lf 9150566947541339553850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908967) (lf 5534689829625983565832) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122309) (lf 3506559) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 981879282806980652) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 981902374967394390) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445818464107210014928) (lf 828744804740546580) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428072601) (lf 123151745187851) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325111) (lf 1035922480751755308) (lf 12819325111) (lf 12819325111)) (node (lf 190221619183690) (lf 134699570036748) (lf 190221619183690) (lf 190221619183690)) (node (lf 210015244697662) (lf 111063023042608) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 6644097059) (lf 1035951068658057312) (lf 6644097059) (lf 6644097059)) (node (lf 14027366537) (lf 9150539923744552026166) (lf 14027366537) (lf 14027366537)) (node (lf 9003074085041039229092) (lf 1103512761998884906) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 837753102030815256) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695943) (lf 1116994970625966138) (lf 1695943) (lf 1695943)) (node (lf 16040878283) (lf 5903651732698609958920) (lf 16040878283) (lf 16040878283))) (node (node (lf 84022336846697872777953286) (lf 963853892201398296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 7896044227642150830124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104419557713690646) (lf 8855464095949909688410) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 14698111123) (lf 954863182198259723) (lf 14698111123) (lf 14698111123)) (node (lf 17181376672) (lf 1008908577555300404) (lf 17181376672) (lf 17181376672)) (node (lf 15101305037) (lf 1103489670777962516) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 972888582535184458) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1117019160485757030) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 9150611981338590085174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 134706147819630) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 129753983303820) (lf 8043744270026546003992) (lf 129753983303820) (lf 129753983303820)) (node (lf 16174948557) (lf 8855473095452583051340) (lf 16174948557) (lf 16174948557)) (node (lf 15906676941) (lf 5903624713299868942348) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 819749693805658123) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 918828890439909420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 7231862355198526914592) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017735316) (lf 954865384644313146) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 981901273039798324) (lf 1613893) (lf 1613893)) (node (lf 123159665295518) (lf 1103512760656707606) (lf 123159665295518) (lf 123159665295518)) (lf 3162383))) (node (node (node (lf 1188963496839159814) (lf 3440973) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503646887) (lf 8264916047727113371672) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 7896161328929044070458) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9076870068535266164902) (lf 1103512763877933126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 9150593950447406153752) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 8486511196778003169364) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 828752500785184780) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 1116987274648551468) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 134699301601288) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 8781415882289246978086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095707) (lf 1035940073541779532) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 1035947767908483124) (lf 15369543813) (lf 15369543813)) (node (lf 123709890896033) (lf 1103509462792863776) (lf 123709890896033) (lf 123709890896033)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 1319057) (lf 1026938369496236043) (lf 1319057) (lf 1319057)) (node (lf 14027382981) (lf 7822257256844736544822) (lf 14027382981) (lf 14027382981)) (node (lf 57731139264581) (lf 1103496269055787046) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 13758472325) (lf 3227993) (lf 13758472325) (lf 13758472325)) (node (lf 90067113590792198824411146) (lf 8264961083723387158552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 8855446063959214129210) (lf 5436465223) (lf 5436465223)) (node (lf 16712016101) (lf 7969660047360073564168) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268876947) (lf 774702707851493400) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 1080958476085526572) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 9150593984532266614870) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 7969822190145161576596) (lf 126450682724363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292319) (lf 837769590141796404) (lf 12819292319) (lf 12819292319)) (node (lf 1558295504352788506) (lf 1103490769752735756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17248952545) (lf 130854232637488) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1117015861950873696) (lf 15235063971) (lf 15235063971)) (node (lf 15638143185) (lf 8855401025763917086774) (lf 15638143185) (lf 15638143185)) (node (lf 1892455) (lf 134703462531120) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 8412634115505134338072) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 8855392030659290234956) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723248842) (lf 6272631650169745866760) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 84023517546408279781031942) (lf 1008889885857349643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 8486340038001930223660) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 9150666044325327929434) (lf 14564384919) (lf 14564384919)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621714) (lf 1008906378532012043) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 6644342851) (lf 1116994970222805044) (lf 6644342851) (lf 6644342851)) (node (lf 1810637) (lf 1103509461987557396) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 1071971072872398928) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 1117024657037197319) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 9150666024534118629430) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 1103500668712976446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8855401009271242670104) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 1080976069211586636) (lf 16175079633) (lf 16175079633)) (node (lf 69826572574823) (lf 666609713886167052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768329) (lf 954857688062918700) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515703) (lf 8412670155297269645356) (lf 1515703) (lf 1515703)) (node (lf 66526426882073) (lf 1117018060370149476) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 972878685319921696) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 1008908577555300363) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 1080980466318344244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 193520556769360) (lf 1103486372645683226) (lf 193520556769360) (lf 193520556769360)) (lf 3293455))) (node (node (node (lf 10268844169) (lf 3211601) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 774702707247513624) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 8486457139288823463994) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 1103512764146368586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 9150611964845915668504) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 8486529211176512684116) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 101164465389580) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715631349911) (lf 100064618266676) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155454618) (lf 9150566939844758159404) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272277) (lf 1103490769484300296) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812229816) (lf 891813892429758502) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1564831) (lf 963886877550231636) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 1026943867054456884) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746396616225063072) (lf 134701180649508) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p43672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2528abc0dd09461eb28aac309202a4212864c49d00ba43228a9c05d0811454605c87d7120e21f4263514f80ba002403847e18fc202e28a2c05d2289453602e815f0271452e87588808f5b01743d6511782be445a8a4c7d701711f0e3e188f7228f20b4184507fa0fe0c228a2c0b90fae241c3df8072a10f421c1345143a02a0c228a0c00900e523c648588f10e5544c602e9130a27f0dcc1ca513da1d620b289dc15f2273036c89bc05d00ed44d62ed85cea26713542ff5131806e01ba897c15f01b60b8440e512d80ba42c284bc05d007201c240ec05d218e22c440e82670026001c84b50c780ba1f1c3f990c6a17b42f4135512b8fde200a84ec019017242743d448279162209a894c06703fa14fc0a7512583d20224892485991ee2162893c0fd21e921a64288868a24b0e540d5884f1162201a3ecc7d90171427e1b980b9213e06aa7f6c0b91fda1312891c0b909923fb67f687d6a24300d402e80db00e21f9408c511fa1da081a88ec05d01a60244038911ba1d61f3a14fc373053d4466045829e908f242c423511780ba036c0f18207026e1fbc4065115910e21443ea5113904e22c43e9506f89da159483747b98f722242888d01d0bc1443e3a58770a21b2444454c90b115123f647f88fc8fbf1f7c05c510b913222f448b488b9216222a884c35f06a9441e0f983b4a20b088c1da51038eaa1e5a880c1f7074943fe33f8fe2a1fb1234052490d921e243483147e58fca24243e050fb81e243e625780cea1ef12ec2ea50f580ce07ec1a0814ca1e702e484e88229043241c41050f18bd21542877c8f7103143b640690eb91ee1f0a874c15f040d439e02f80b9217e04fa872c52d0bb1438e1af83a4a153032c1d247a7854220843d390a8a1c3208c8618304a1bf1bec18447cd92121f3286ec6a90e31436e7e988c0a11b189c395908d1181432e04580610466432c150881721b3242441150bda17a206286bc223076d435603090caa16b014c0524815808e01240ed47b390d202e43d987e08f63205440e87a70f621efc43390b4a1a712b406750d18fb602e23d6c0b90fae1f6c3d387ad0f7e218c85ad0b500e5433e47b8862a19b20744588866a19708cc13450c987821022863c06f000a04da85bd0b70171431604883030f9a430e484882aa18312a406750bba17602e23f7c8f70fdd42fe3f790bd91ee1f6a85dc7dd201604da85cc0b90dfa42de3ef830710631ec441850b580121022859c9070fd542c6037907d817241f43df480591ba2012857d015060542b615c8302a127424c40a50ab83ce04da854c8290605429e4838814a14b0e94851c35f076d2006484880090bf241c42f50a1835a02e484fc801213b24243ec509b9012082284cc0fd02991fc63f888dd1035425e09b806f212b1fac849c9070f7d4246405908f92121f92846c90f11dd422e3d8881ca113038c1035087903a02e43d887dea10b08cc1335083820a06fa840c303017241fe414907d920e1f5a474c0bd017e0e923dbc7b711d141ee3a587951fab3f543b74fd98e963f6283cc74b20ef154c3b95075819a1752839c1ff074921163a383ed0b76148a3ddc7bb1089090e12182450e8140ce2df9032a0e31d0c2c186930ef541be28a906d91221dcc3dcc7b9120541ae82a87bd8f7a2432834c081044a068a833c14906b1419604d8498a0c71d2c3cb506191f620de48588368f7b1ef447c8772a0bf03342eb505d8ec61d0c3ce83630efd416e3a58772a0b340140175057911a145282ac7570f2d20fe487883ea0a7177c828c88b121622d2827c12703ad41362778598a0971d1c27b85730b7a049c2925049810a113a823c135066941163b085790f3a410e3a1836b0efd23ce479872a911b23fc4465041821a042c3a047fb8f721fea81fc889114f243c453503d8e861a943bd503b844617fa3dac7b510860cd281cc72b115623fc47950379112224e4878892a06b1c243c85033843e026c0ec50318eba1574817c1350a6540b63978fe6a0570bd415b50298b761b5c1fc8492a04f0f6c00c8855120e1e92812c6cd0b62118c24950238f261c04471c90d121e238a810c76f203f177c80ec8fd11fe22da80dc7450c6a1e3c291501989d6144a66bc4b719ad3fc62a58543021d336624f86ff1fe117de1e685f699af14ec7fd4ccf999e3346668867d0d063362668ccdd0cfe335a667ccd319a21a0466747838f361e0a000c00700020b841349017860a405640a89071051404e8018780a02312dc0fe854b0ba1403e00480050002127c297840702724036432900b91ba1fc232ac6550cba1d02804c1f30ba9401e063802ea00b08f411f8740a0071d842e750018976033a7ffc5b709293ff62568ffb83e617427f8c0090002101c7f884c69ff31e743c14ff78ebe1e027fac5890f053fce3a187829fe3217c7f6c90710f917de258846a8bdf17f42fb87908bcf17bc2f387908ba70f1c7f645cf8ba6032c2e74fef83e617c425685d49fdb11fc254846a9fd71d442b387729fd31cc47f3c5bf0f213f9612082b69fc71dc43138fe191f6230e48588c29fbf1cfc39b81f503ee0d5a7eec66b1f913f6e26884e1019d3f663b88fd78f2a3f5647c8fd3921e24327e8c74f0abe1dca7e7cfcf19f2155c68e4fcf8ab615846744fcd8ea21dca7e5c4fb09fa00ba7e4c24105e609ea7e3c4ef0b2d) (q (ReplayFast.packedGroup 6 0x1b12915c60d0c6948a6222819ea31b019c8c6522781a600cc038522585d64342911c5bb0f2148861b982e90ffe208490f80130549487e1b981e9035548761cd80cea43707fc80052198dea184c36252178ade13dc42252158bba1312909c3bb080d484637480cea41f03f40aa520d8f9a202a905c269002e1022904c4bb23d9481e1a8834b0e81481617086470df61b8a800c2fd2001480e30686c4a403184c33a51ff807201ba8fec7ff03593c4623a80929e1f3c3c3248f10a3f71efc03951f982320e2c04851f78bba082238ac1390033402c00c47138e2a1c4c3c851f585a21e428f9c6ff0f871f0c03951f185be1bfc8f7c7c3226d405e17086470df6405c134509b917a426a8f6c2fd0de947ae3c383b6a3d300a413151e78a22046a8f2c6ff0611478e4188308a3c30f1420e51df857202928eec63f0839476e1b781aaa3b30ea43c851d7a00a098a8eac073212645aa8e9c03700e546ce06e91b2a3a3422c3e39136a39f192486690d4a39b19248e5c3bb08114726255841ca38f1b3c16a51c583f6470e07e814ca383180c7f151bf89be1c728bec2fd22f9438616f90e1054146f636687909133226439550aba16642aa8ddc7bf226d43f607590fca37343ac89b51b782be01ba3d3c08b057608c43d343cb87960f243a051b580a20b4424880a4a3671bf425084c6904b037416f8037057608c41509153104946c63cc8ff2a35f0eac3c8519f9176177a8c9c2e1231f035c01e82c7218945b61ad814ea2cf02448a987cea2bf057c8555159870e04628abd08b0f8e01ca8aac157226d0d6e3b4835486a70d4c39c835aa19b43342045153a1d601ca03bc05d00ed453602e91668f4f0b7c3d350c5810e4312843c061210d42f603090bca29303948bd512f811a455a890c2e122a91ec603187b0853f022c14f511d81be1312865c2e30611404e046916c9feb0bb48af4cd981f24482487c0872239242e0728cd892131d0c809490783c6464a47fc1e3229923de0f1912e91eb127c8a948f3810e4562477c2e7219523ae3a18ff480e70174039407580ba01d2038c05d00e106ae04481aa84cf01841334095810e0252150c08b054106b604481ac835f02240d7440b80c6102a204c06308110246043809088b3023422c440780c6101a207c063081d1036031840c84db0184136426b80c209aa09fc05f027d04e602f81388277017c09d413d80be04f209bc05f026d115e04684568127021c0494097810e025a470c4c108ed0a9604582a488b7023422d42a381160a8a46fc743233d23760bf918e91b723fc47948cf91fe233a44bc8ff112d210e47f8842918b23fc4624875921621d23d5c8f70f55235647b88d4913f23dc44f47e791ee1f9a45ec90722911e9648387a490d7241c46d4853920e21aa424c853109120f6429883c8ffb214c3fe48bb917a22ea457c8bd115d226645e8898912322f4448487b917a21ea468c8eb11a121e64758878918f23ac46347af921e1eba466c90f1199214642888e091b3214446c48a590a22292443c851110d2176428885c916322c446f48d79162235a450c8dd1141203e46e880e8f5324243d448579212215a409c90910251cae47a872a8f5f23bc39540198f5e00623d5c7ab00311ea63d480188f4b1e9400c406f81b6017403751ad86e607a41748394a2d701848b550ab81f6017c855518383c2460a838c75f20e140f63cc903c99af17b466b47838e861e0a7fbc7431fed3fe63a18ff88c6f1d1431b4fdd80d23f7213dc06904f51dee3a1877a8a4b1d1c292414d80ce05320a9c06702a50556033815482a3019c0a8414f80ce053a31ac7450c6918f63a2863c8c731d1431c463b8e8a18ea295c7470a55149e3a385268a471d1c29145298e8e14a23bec7430ef91e063a187808eff1d0c3bf512782f2449a7e4c0691f9146ae34b8670a353203410351a782d608228d2c06703de05fc0a6406fa23e01ba84cc1ef00ce05d484c51838112460a8b3c5dd22cd468e30c802e8bdf123c2f751a180ce07bc0be814ca33f15e43b0877aa1870b8c07083029047430c411484b811207a41b982ed04660cc442582a49ffb17c47fe407781ba01da89fc82b0605212e4118909109644fa20ec06b083946762ea85d7233713fc2d550858d9e0b5a427c8b1109d2066176806103d244fc40c9084909b1e241d84819903223dc426519983d62072438c85110e1465e26b84928fff241c3ff5195810e035c163803d0121464e07b8159026d46460158400a31f01a40f78343029946360f780cea31700b42004147828e15428c4c41b0aa143ce87982a4a0ff1bfc26440b981721bf483f51878c463552134c06104d11f763ee80b8a30b15d42ff518381f206aa8c0c58b0bfd45fe25580cea2fb12e406747e991ba1fa28bdc6fd098d45e6354871ca2ef17b42a851758116439a8b9c85f0f7d455602e9154a2e30d941aa516f8dfa0c228b6c3c108b542f685e80b8a2d70b9c84250bf90c221b6484886c8faf017405c87d7120e1efc0398007210d1fae3f589072135218e05c90bf02711f6e05c87d70fb6241c47b87bf10c601c40048406a28302e43eb87db120e23dc3df88632282101a8b4c34d0749459e03b90eda1da08328b2cfef0769457e0f4808922bd458e25685d8a2c30cc440e515f81f6457619890e6a2b7136406751598066) (ReplayFast.packedGroup 6 0x21e448e52939bbe167c50689e70aa60234043852b0a4a0f5c1f692b713f222b443c847a92e716bc27c85248b3f167c47d8a5d0e961dcc4b989f90aa615842b28a39128e16dc26a822920ef1e8c2ff49738b3e244483b8a470112023404383d908f621cc4539283145a279c2b08a39252625cc36792a093cf29742cf88fb20b5247604680870a4e0f5c23d459f8b3e1b244548089011a279c51c92ab0f3e1e443a3891d2551279e2cf86c9253a22a4044808d0b3628b49498973258a0224045899f070e279c15781b91bb54a764548875011202343c4929c8b3f22a443a8089011a167c3c7878925564a7451c459f94aa22a443a8ddf011a167c51c92f7141a4adc29483d711c20fb44fc52f7a0ee291c34188a910ea29743a58089011a158494192970ede28b44fc89031176170c1eb92eda57a40922e1c88b1186189439285128b3f41dc52388751bbe0234043859f13f2170c50692e587b211ea2e1c8a9256e15fc292459fa0ee291c52a86831152230c6ef8089011a1b349728a0d256e14a41eb86250c021c942cf8a2d08c61b1435f82f70b861bd2972c8a9011202349418a2d25da0f5c97252ed811a22a40449283145a1704510855725ab13ac4458512a57713e429450778d9641dc47d88a9257628e4955874525094aee83b88fb115221d46ef92ed141a4bdc95d92d513f14bfe34d8634a5ab02340438479252e295434d92d4a5774bdc1eb808d20ee23ec45480891bbe4bb45069283145a1b2c2b08903117616c4949897301464aea97bc08d20ee23ec45480891bbe4bb45069283145a1b2c47c8fd314ba4bdc4fc92fd8e96183423192f3a5e61afa97bd07711f621d4046808708f54bb6044808d256e166c51685af07e614a2966c76906ad41e63d08718a0ef29743a5907720f228e46ef8a5d0e961dcc2b0855b141a28841f984f70a4d41e66ef92ed20f24bec50692cd25ee15944a352fb87e614aa97bcddf043a4bda83cd07914b94be63cf8790a5ef0da497ac08503494bbe3cf84df0bfd4bb697789f914ba1e3c95588ad10f24bb4046808708f60f5c91552f38dba1e4a978c4f70a494bbe36b8a5d07de48ac976c67b221d4b9626a9024a5b30fe431d52cf8ed205241ab4ddfa52a377c51692cf14720444044808d0b721e8c11187910e8e1d145068a47250613b496d88ab0aa622342ff851709aa0f644fc4ddfa52a4b3c51c85ad250a247696c89e7123a0224043899f071625cc97281b91bbe363c1cd83990b86026406752a18b5a1e8c95052eb855e0e0a950ca5d25424ba61c69062a5cf183435f52e5871a16b40dc837f0e664a12970c22307654b3e9708a0d0ac2044496192cf25c228342b085dea5c722d42ef52e1a59e29743a58127128e4b7e2b392dda03e1dca968d01d0ee54b3e9678a0d25a2156c2b38a212096251a96bc3f320354b469678a0d14ba1d2c48e8089011a4b5c3b788fb11f222a47e992b70b361e5c516838d0b5e048c095899f070e279c0dc85ab25a20dfa96bc67b097a29743a5877311f23f4c3c986dd0df22954969c6c90f421c5a95bc089011a13a427c92b6a59f12f40888a5d0e96158496d8a2d259e22d445b888b11fa14643b783d70cf64b5a967c1110ac24b6c51692d3259d4b6e044808d2506415e276905711554b4e96989e725b30e1c4cf52d7a5aa40944fc52d38b6608042b08a5d0e9606e40ec804f25a61dca96ac3d709820f6452a8a470da248aa969c11114ba1d2c48e88fb11f2222c7e985150f2e13a41c685ab06fe0404968c31d08d200ba967c5610bc14b3682d8a5ca5971e841db52c990ae21fa963c8fb0ee54b163d08790a58722d445b888b11fa14543908772a58304ac29452bf8c22183c01752bd897a177a95dc1dd0932080425e85e2a5731cb43c852b78b3a28b295ac2210426033a959c1270a494ac6277859ea55f1a0c3b752ad811202342cd52ab811202342d685b5255328b49418a0ca54f0abc360529da53a166c516529d811a021c2d785b1141a27e494b847908f6295425e83d9253a1c72952c19303ad4a8e3068636a5431e44399899f070e0e2c4f38973253f0abc1be529d8d36291a94dc87911594a662c1903ca52f02340439290a52b1b3c4b992938716267a948c4c108f14a3e826928911554a362d98790a51708041d9528991fa1dca943c4ad09ca033a942c7a30f210dd618a838f06e94a0e276859ca2030bd41bc9100a503018443390cf211643440078268a4ff03a4067527d8b6216aa93dc7cd10c149e61e09277881249d68b98072a4e712dc0f685430b4e08842e8527183e603c4869526fa1661f2a1cac2e3072949b601c926b81ba01ca934c6130d7d499e2dc81dca4cb00e42049263a2e601c2930c6db092d497e060861323d9497637c86450dc54836048920d0411496e0f2806ea4b3053c92bc36502a949560f58331026d494e0a681550a7e0692901c6cb2405494615d823121c1468e30d91a2a49f00ac0808103083a493633086670e810f462de8790879f0f441e78740a49721a4203509f81160ba484f50f381160ba41b990f2a49316dc24952478c9201d4922d09304d1490e19880f722d61fc409b524191b622ac2cb523f89da165a91ed09304cd48ee25b841ca473019c0fd80cea46f00cc23a923580e248ce88d8092a4631f2444384c8a45f07f40a6522d8d9a))) (q (ReplayFast.packedGroup 6 0x6c3a3812ca79b06e49e65423870e27aa11bc237046a1ebaa10c7af11f1507e43290cf201643440068138a83b182c31b541b8e761cd42a8467785da4582339c6770e6a19ca7a8c1e31ea150663898298a82f1d2c3c9541588c61afaa09c6db01461262a08c22f27a1503e8888774a81b0f0422b534183ce4d02a05d159230550262d78790a80f25dc4d3824f149950164818201280722ec2f05277802e001c93b540187ba4ffe42b87c0a7fb180c31253fb8f7e217c203527ba4f6024a9fcc76306c64e229fbc6d90f214fd608a8518a4cb0eec93253f3a27a0c129f5c0c7018601ac03385d727d617529f8c38d06b94fbe035806709ee15429f6c85707b54f969f280c7018601ac03385d70baa1d849f5c4ff0aa14fa676681611d594f9e0ac8eac9e3b3c740af81651e2d3c7678e815b1e691fc613687f1027d4f9606380c30af2175a9f1c79727c3467c48b53df8b6606e40eb53dda7ae40c2496c9d7130604544965037a06e144a7aec15f1eb94f6e035806927b3182c33a53d7912622ca9eac4eb27aa40dc81853d5822a28b28a7c7c510ca453c20353d38d761af4337439583ca0e529e8c2e1210d1ec63d88268a79f042c08081d6a79b0c5c1bf454183ea15040c2814ea79708bc9e4c2ef04d14f1e09685bd0a454f1620480b704d1454e8a98880a787216443753c18de2184c337516985f245a29dfc487277b0f1c23553bb81f206b2889c2e501ae4342413c5a7037d0a7e1b982bf053e06ac002801322250a7e4038805104e1f4414f80070121444e16f9112a7730e9c1be53b782ea053a9dac5a90bed4ece02b84010a42113a2a3c1090a8e05529d8c1eb027d4ebe35b8740a75b076493393ab81fe06fa9d4c35f07654e9e03380cea74b23ec4618624a74713dc9d0c7690e81472622691c908a1418639383268e471a0c39188c70c4e1c7c39387711073418419347239072240419387230ee14e7e3c39104a73b07c498d539b8e961dba9ccc7250a1e18aa9cbc36b27114e563c7939383b2075c02780a4a723118c24b53858c164e129c7c6db01460b5a9c6c3e707ee00ba8c8c01d2321239e46288e6a7171d7c9c4c79d0ef94e1e41b8326a48b491403953858d1618d277ec2c71df94d562bc9354803300644835383810a068a9c0c72b26ff2244289537d8da21e429bdc5bf09294de636e8794a6ef021434b857b083611329bac9050ee54dce2bf8522a6e31d948c4536f871e3f629b6c56326d713b428a50478eba411a9b4c4eb0ab214529b3c4f90b554d963c781d88ca7194c3a0536386da4d529b0c8c70c494d7e0199279894649e29aec75126b91ed63da8912a6b34d6419a535d866a4d6e3b993598f7624129abc03300e2446c47953558ec21dfa9a9c8db122515f63b0857d0f3a1dfa9a8d095026d092612382490e814d3e45488b50bc14d362eb80bd09cd4d2e25183c1081e42fc22d5349879213dc3458400a68f17b42eb534580c208bc3d25343894a0f04326840ea68303ec431533f8ea61e5299ec1f1019d4cee0f980cea67308ec15b53379e1600ec794490d921a23e299ac4ed0b314cce341862d1fc33f843b8533188e211bc772532f91f6222c28a5263a4c6101a996ceed02c63b4a995d10d0b314ca607880e91dd5410e3b09042a2330aec88c5327806611c40495113857e444a7bbc2e51eed4c9602a812ca22702448899118a64719ac13d5321900a1f44049531fa296131a98ec5db0989479e02191e6a6370bd406753198d9a1b0298bc0dd00e14c563e28070a627037c03847e58a221f9403853118db20292987c0f701f63b523f2c7e502354c3624780a50daa139a918d23100e14c2e01a807090c7017c431530983ce06ac8958138a60f0164017482385be0c0c4119118a60b0b7c11882bb05414c0e253864508114c060fa810502a94bde1bc902aa56f0e5c18b837ca0d70e3c83552a98b7e028c0ee5295945a4a2e444908d9fa61e4a5e0cbc107162d1252ecbb707162cea52cc38d2515295611483b6948f08042f04a398c06189a516c4eb0aaa1452466c651119a2302510c603211928362f089f99176245a4f3c88d1225271e3ce83b6928f0dac7fc459f8b6a148a2c0d2950b0228e42dc89c68b03160495b8a2d0b3e2964044808d0b3622ac456888d10f2251c50684ed13ce2974523869f14421e6452a860d0c6a0f5c1f788e113f128862cf8a590d3e237c3bd8a210e6a155431a83d70a25297695b8a2d011a02242cd88ad10f2279c4a38a0d010e271c2df92e513f1279e36486cd14aa4a5c4fc49c78b3e29644cfc7432551251e2cf8a590e8616f44f392950f21163629185878e7618d22c0d2b7145a167c52c8a5d011202342a9879d0b0228e42cd88ab115e22a444b8917116a1784100858d141a15c42c38a21128e13bc8819031071a271c1b183b28b1b154c04680890b3622a445a85e11156225c2cf8a5909da4b6c2c68579144116362a9859f14b229743aa853302b24bda2c0c59f14b24adc51685530b1a16044a38a0d25b604544cf52f78b1e251a95bc59f14b21d0c2d992952551211627c8844a55713e429152a98f3a1e42950c6c90f214a7625d86f4a52703ac2734ddf8da21c724f3c59f0f3a296248ec0eb0149167e9498ddf0b3e28344f3855312e628b4044808d0b7616d44fc8a390ab6166c51088ad09ee) (q (ReplayFast.packedGroup 6 0x4e12a72c6df0d0241ea394c7290a2940fe7e3903f1459538e47d8770a9c323ec3ba54df871a069c1bf5057a0ae48faa6ec30d06fd536e3a986df0f2553664548596a9af00bc18f94d58a061d02a69c4ed250640fc28954d18b8623eaa67c6a925a553360729150a9971ccc1bf506da0da1462a64c5610a31531e93b81a2a98b24343b954c38d1a18daa60c3f1093152fe26c80f2a97b23f4887533f8dbe4cfaa5dc1ed019d52e634e8636a96f097431d54b584ba18f2a59c25d0c6d52c647d876ea95f1a5c33954ad8ab62b22a55c369076152a610094a7871a0ed2a52c74b0ea22ebaa51c5610aaa2fbaa4cc5610ac62a529d6c5b927590a7e171829ea0d71d5c835520d81aa4832929c1fd24a54bf636692fca13f07a484f50f383d243ca8a6c0df2299431606b90c4919b19f446653a58cfe4e92a19c7532865453e06f914ea227021c889516f81ca45ba8d3c0db234d4a563aa9294a69b12b49a6525d894e4972921c1eb2485493e25c924ea29312848a4512181ba4482a30c6cf28c1025601e8094a89b0184a2653918b624e429d1c74727454c36075930c9e230364788534783e64d1a984c0fb261151b63cf91bea46f036491b546981c2432a809c4a508b5336625190129213059466c47838f0624229b9c5b526e5512e24e946ca82707e4a3453b78076512a9b1c5bf28254c8e0f793b6a2d307ec8b44541820a1502973c67d14714abe17d9322920f017c48348f381a623ca475c79b11d5400636592e6904f07e4413457d86da15f27f2c2f31fc911e643d84790d921b3c4ba4ef580a2098a4b0c21f0769255e32687b08b3b1c942ce49218d52112a45cc4bb05ee033a23dc4c10bbd11e643d86cf0f1e022404683870716256423c887310f23f4c45388b90b36259c0dc847b12c213e42d586b5256e0e044ab838d20aa25f223dd49d200211b43c3949908f64abc26085df0aaa158c2b0896312424d8c4bc447b8f1e1e1c11185ff03b203ac9ca4479a93a1b3c800808d010e11ec23c83d912c111e60468087200211e425e847b07ae4a5c957878f0f0e0224045857f0bfe14ac0e681c11dea1ad477954a1870e0e2c4ac549f924a1ee47e8549d8d9e1b2c4b754998aa64004046808707b211ec43b88c5111a525628c93978a260c949cc52af8d9e0e2c4b552ad8d021dc24bac38b12e940061c586cf0d9a25724cbc31706a9249608a936890f752549cb86cb13361e3c046808708f221dc43c88fd117221ec4cb90010aa6251c4d4855b0ace15844c88925131a049c97849478d56251a800c6c9134a1e1c2f18201076e0dac4d486830ee921ee0468087272e11e443b88fd0d96266c36489a510f6154c2c48575135226443a792ae90f721ec36489a50d96266c0468087272e11e443986cf12a63f4c43b88c5255a40044c683d929320b1437d862ca0031b3c23692ad12361e3c3c384f912e6167c02b83e50246088c9cf802f0bfe07fc30d84e109a24e54800931b293716a436353978d96266c95686c9134a023404386cd131213044cb949b10f211ec1eb83d9272e2632a4dc91510f61b244d286fd255a52662e089af1322525e3aa8792a55b525c4cb8993293226342bf87870f1e1b344c4808d010e4ab4456887908f212f481d52ada55a264aa4cd4950112023494188ad10f2021c23d83d90d96266aa4bc99301120234a4b88ad0b35525e36489a510f24a5ca4ac6cd131152462b78522a72f15fca48487b90f61b244d2487b8d96266c43d867b0cfa1a0c2c09397135121ee04386cd13121b2c4cd878f0f0e0234a4a83d9131a525c4cb82230afe17fc25e870710f611e2a4bc4c1252e1c1c43dc87b11d9525604386cd13121b2c4cd878f0f0e023423d887710f623f446288ed0c4a1c1c38f8603097a13042c089972926088c4d485ff0aa61dbaa49c695272f1d7c9cb549189f2167a3edc7db00060044931548f8c1a1b2c31b548d82be19daa45c0dd0f6152260b2803524b5521e1dd840aa4ef054c90781a4a3bf0aec86147b1a4ee1ec2183c8810dfa0b94263846d23be0c1aa42c4bb290707fc2ea54818d061a04652547f8b6a1492a3ecafd15860f64568490f8066243a413c10d104d51ee03280e7200151e62ee84c8a8ef08bc1768266a8eb185c0175473981a51c61c38ca89fab1d2c7ea8792a8df1e8438d546d877a11bc22b546b87060e92a34c4b30b521752a33c10521e95196366861908c21afa98bc035262d518e11c827aa8c30abc16a48cd8c0628e436f88cca25744ac0d751238dfe448a964c475007e036424f83bb2592484c43090cf10ae22041ed856309894b2623a803f01b215642ae83db25921312a2fc5590aba157c67d53a58e9a180c9d28770a843180c33f94210ee14f2632693c8a8bb16fc0ee545b8b7614a2a2cc4ed0a251ef63de8792a8af205c13354558b261742a29c6e70ce517e60f180e110c517d62fc85f50f2151460f58676a89f16c424a544d811608cc3d4544b81aa024aa24c5bd25e1511e08d87e7100551162398092a88718d439d8528a883192417080e12502103c008801727a150fe03580690eca19d2a1ec33111ed50ee3df8070812b0b1c04a543992021dd2a1bc329217950d61178266a8671b7c32754318e9e1dcaa17c233210d435617390d4a85b2434887542b902620aaa14c161284f078c10654258046) (ReplayFast.packedGroup 6 0x4bbab28c1112ca144ce2ba9132ac0f1454088960703ad59a62ba92eeaccf2e641278c16a30b1e8c11185b9230959962c58450acc71d54885879298831d543ab8c40acc321b443f46958ebe1e6c34a532b8eaa13bc9958792acbf03042ec46958d2a59762c4877a89bb13548c044cf89ba133c067565b8b7a1492b2ccaf10abe3462b2ac55b2ca92db61c58b6cacaf159c56656558ace2b6ab29c55b19c9594604781dcab8f086cb1a54758eca1d0430ac61528e9465e36983ed232d4e0e10d83692705185e30b95c6ac9f155c69053f191263f4c27785330f2e04bc9f8564d83720dfab25c41b0c2a19d2b24c55f15f1591e9d28c00a217442c29956458e96537c3b95621a0962a5aa6fc8fb11f222a47e994df0b3152a62779620a0c71e8447c89031fa622eca549062ac87164c2e75439a872189ab20c35f2c7d52a6a5485e089af1b4c26b9560ac7f1e841d85289a2064a2448954c58e965312b16c55b0ac22d625bfd62d16fd4a3e2ad928e95af156c2b38ad6a5e315bc978563d8ece09dc30a84150ce958ee249963988a6165ab1bc7a10769236e187875711b558d61b492caac670e3482a510da66a443482a5631971e0e2c606562f810a1132b16c38b17f558aea779458a873231ca1c562987162f62963c751258d589e27192d2ac4b15942ab8ad8ac47159ca565621a062224c47c561f8d520a52395c75d061e1caab0ed5bb08f9586e5c1838b17fd58561c69614ac332dac1c58be6ac2f2e2c1c58c06ac2b1d54277932b0f2d584e04f945ca9bb0e34a6e56118d26237ab07c36b07612de65bc8bf4ac1b2e441c58c0e941b28343cb51e980aa47a21b6c69506d9582e2aa951897270e2c5c9560987162e6a81ec7610af240f281bc3d9206e40c2b03c1a70b3158162bc8780ac070e2c5c6560188220f52affc3ed2b1957f609a875d2b0313bc82695810a6557ee25985d0a2b713348ad55f9805a1422afbd5e126694d9e2de81b926cd57d635588deab0713bcac1904c879f0f3c20e55f383ae0764af8c04f025957be06085d69faf3f5c3b9528f8e9e4a3aaf6c4bb0ba157ae0848150a7bb4f742ef55e98196139aaf3d5811f8d5796280841307a954d645a89112a6953e622994f8abc7414ca2c55e191562234a2c55358eaa54d21b6c58f06da3fe2476c8bb11d9577ead195dd80a6076aaedc3d728b1576613e8674abaf0fdc31c52a5832e4a92aeac7370b55574e1c6933eaba30da48f555cf89824b728cfc9030982467aae6c90111a21942ae5c60b2b8556160d3958492c32584067536d822a4db2adec7652b79572620d844eab8f09c433a55c58f4a21541ee55c38836545aae0c6dd282d56fe3b395bd883619d2971d2e30b2d56ee43c888eab47075cad181daab731a74adbc25f0c7956d667e856715a956ce1878751066556c632693d088bb12b422e8492ab5f12cc2eb55adab360df28cccf471f0a3b347cd8f271f460bb4198815b01ba466262ec74b0ea21d3462e55ab871629faad4c4ef2061569ead28a8d0abe2f9aad2c5670ab62a22ad1c21f01495686acd837eab3f29f42ae8b729a2b2bb42ae8d14ab3b03042e8559b863a0c7c017559987aa00baacbc37d0d721d02848c11b2122082297fc6d125fd56563a2831d0c221d02a48c4f70b7a5242ac9d2e31f8d56462c18946ab1f13dca48558d8b7a049c2c2852aaaab049caaa558b87162df241cc8390ee5562636f86810e0153ce36894f2a9cf1b5ca7355878ab63f529c5c6952715561610081d6ab0722ac44b9030a11b1d4c36f908cab03225c455557f8d4618d2abec2571f9555ee0d392b0aaf31b7438c5577838e0e02abac7670c2e1d0213cc73b0e6e09e21fdc5bb013e0fec24c4679862e4e8a13cc2790cf155ce39e837caae344443b9556f8c22095c31b556d8eca1d02ab5c1110a5155a62c28524aacf16bc27c80592acb015429455639156244c2cd94dfa9be418aab0c7a10e39557e1cd837ca6ff0e2c594501fa03e4e6a1c2c317070923269bf88c8a0cb16fc832555d87162daaaadc3d929a555661c58a78aa1b54343b755579162219aaaac21b03b9554e08a8514aa6b1e4ca9a85deaaa30e2c5c752c7861e23c4963554f87b2170aaa6c2650ce92de61c58b78aa4b09dca92554b87162e02aa4cb3116ea04d453f55478aa6113aaa2c72d0e5e19baaa1c8d710cd548ea9188c8aa83163c4a350ff8c061d3487f553f861e1d6c3d7553d8e9a2ea2a9dc561180154e634e871caa6f1d9c1ac43678f321d8c35383670ef954d625e86dd0e2d547e3a6951eaa6712f436e871aaa63155c2b08d18aa5f1b7483c552d87162d7aa95c4b5019d54a618b9527872e0dfaa92c767132d548e4488518aa434e3431a551f8cfe1dc2a8ec3d92749546e6a385551a4d54661ec9018aa2f1d9433755158e7e0dfaa89c447009a113aa88c25d05a952de1e394b6aa1f26341c389d8a18b00fc862550d91f622a47e3550b8eca19e2a84cfc715cd541e3558446a03b178480e876ea58316ec1fd92c0a5131d2c944550586be0d4a9d6c22327594b8e45492e2aa0700ac010812caa030e1c64154ff861e0c9aa7ec24b05b553ee280802ea0df045483754f9834e4a0aa7bc20f019d53d60d881d8a9e71d1496254f181e20762a77c891119153b634094eba9b652f6a5e8912a9d3140c01754e787de)))) (q (q (ReplayFast.packedGroup 6 0x27ba4c1c6dd0f7924f63b0893d134e1d8439c80c7018617541c58977070e26f44f5493d927a1d943b48739018e030c4c18a050baa0e2c4b88387137a2792502c93d0ed21d944c180c7018615bc2ea92ab07ae0fcc9d28739070e0e2c4f0896d137b06e497549839072031c06189ad133a260c2b985d525560f5c1f993a51331260e4bf89230ace3fac47c8fd329b6418c4d1493d8ed21d8441c80c70186175449e897f134e26b44c585610e7253141c6838f2c9a260a49ec0c7018614f42ea87650ed21ce441c89bd140a24f452d89c514161584a62838d071e59344f2493d8a5a1d240338065146e28ec0d1893314661584766893d1e8d28ee3a48369126625442b087bd0ee61b7c8318948946f1d24100821b146724cc50dc5612ae1281641c89bd0a7a1d2403380650046006c0ab8567025a1dcca028e9e937b031c061853d0baa1d8439c883900ce019450989bd140a253408a85631d3e508c79383a72c9928160338065043606724dec06700ca008c00d812d132b086c4b4c369034524f606d81e3040e203487587ef00e2001409c4839a7ca28fc9ed8a37107228ec34094eb148520e641c89bd00d201941af86a9053120e6035806900ca1aa441c844d052a0f5c4ca93db146e4f9451f838b274a25a412e8a3290731aa49f28a3f27b628dc3a6973f143601a403285530af615bc49e8a05052a092c4ca8115061e20e2a1cc6a900d2019414c53dbae7e286c3b293e5147e01ac034806700ca1a5ca1f93db0c02506c51985532e6228ec341943904960a52ba3c73d0e6a0d62ba2c3110f5d3b2e762864d1d9547ee01b934523f55d0e21c8528ae83037c0718170ae7f14b4b9ec0c72e77030c2eb535b861e4d6c19b57398d564fe2997d32f0edd5cde36a9078ae6b4b5447d5733a54e0abcab952a78d9e4a9ab98c06b00d21a3c33986dd0f7a290ab97c3f3270923363a988cca29f127c8a7516f85ca45bab96c1592e595c663489718ad53028cb54567f8b6659fab1ec6972c79135e35484d6a32f16ec8cb52d98dae4b62a3dc1ff28f5025606b8094a7231b349c857038db25c0a955c5af25554c8e07e9322860f20b418350bb80be42ea52ac7a314a9507e02f941ea19b193486693c8ae5b078cb70572b90361f14038800704d1498e0af914f201623fc00a800524c54d060449340ae53012c82c5727883615ec227572584ea19c2b91c6352ade4e32b90c6dd0e015c7e04281490af606829cdcf271d9a056c7a3490d921a4e6ab8ec09905b55c6e7cd8f6f1e12464c7c257198dde4b4ab8bc7370e72043ab8ac6eb25a5125604d8494adef566c017811f036a140cb7b55b981ce0292307c60f07d618d214fc0d7053d172e2d985ca9d5705940ac8eaa87ff1b441ff95b8ae270754980819aae231cf439a8356ae1f15dca0d570d90021f02b85c6690e815c261119266ae0f13b428b45cb8b56172c0fc80ceae0b13e427e81beae07184412c8636ae030cc47a556ff83da06fab7ec1dd03b203fc99256fb80ae04b2b7cc02f036a5682b7bc143021d57860df80c3005d567eaf0923e9973159c65c54d5868e1d029f3d59f17113c7678e8ebb27ce3a72a5cc3eb09f614a27c5c76529a93d9636894b89dfb3e2c77e8f64adeb3e3c7cd82bf1e115bce0ff837eade35b1c9d0519ba3365bbe25685d6a74313fc9d056ed83ea053ab75c0590c693c4601f8f10add307d4082814cadcf07dc0df56e5878e00ba968c74b25a13c7e1c5838716753c661c4838716453a7e79d8f1f1d3e057c78c56e38272003445e56e181ee04e2b6fc56115513cee75e8eb302ca3cea75ec15902b63af21e9c3d308d55b761ac835503f6053ab2fc0bd2cbd5b6ead785aaadb3070c0e381a4a2db45b41a956d78e724f6cacd56d59e8e3b347cd8f8511ee3d7a9acc74b26b2416ab69c7672d8e1d02b68c3592d9f04243a056cdad8e0d52b65c5390a7a4012b64c76929a95b1e18c96c6a1fb014c87e56c7863600ba7ebc74b1fad1ef63a587bca29b05ac8a656c5836e16aab61c7690a060c6c3a056c18b7a3f2c01781230a494be62dc92f8a0cf1da483356bf990a0e1c5f156bd81464deab5dc14906a55ae639f83548fb7018c3ed56b78b665ad60d985aaad67210c48956b18202040c3a056af834e560a620c74b18815ab618d8354ad5707cc2eb54f7843253dab54c5bf24c154463679510ad4b041c2a850f3846643cab4ec09903b152f6a5e9416a96f183436782af0d821b1425a969b2d3a1ce4b5294b72d4f0abc9c756a5ad361d140dc85b307024b1490d92090d164f6aa5bc2af0c1a1b3c36286c1096a52dc235521d87324872b51c1b107015a86367969f8b724a12b4ec38306fa06c40dc8399019e009c9c7846aad37026416b56998036009c032806b08021122b4bc01b004e0194035840108995a5625b844ead27157c56856919a1a2c242ac8d2eac4358845f84b5996b2155c2b28a7496b32d642af8a72ad1f1d94338568d83621762b45c413089d5a265b28b730ab229f2b43d22f0aa15a163a5875118c15a0e98081d6ad0319fc3418c10acff06e42d5567d858e243ab3dc24b05214fc63aa93f0acf3137c22756738e961e8c1119672acef0e2c5f1567587162eaa9d4c7a304460e5c9d456738ee60ed447c838d1fa61e5ab38c1351e8d59be275902eacdb13bc817566b8b16) (q (ReplayFast.packedGroup 6 0xafc16f830284a30e1c128579da27a0c0abcdc80f04195e6632487b0af2f0f042518408af2b2c7c78ac38716813aae0fe81529d373c547558e9aaf2720c4a344ef38116022477957918c5e5e2205cc2e50171208e11882bb10455e3e76f8ed90f4e3b72425cee31da63b5476d884b1db95e36016802b06420f2abc5c1e30fd604dabc3c1591dc15e0e04582df05764202bbec437087617fabb2c85d0fa947de07191f6ae3307bc0eb56ed820a5bb2b6bc0490259355e6a18cff0ac2355ab32c4b1079a10729e5c6472796207c46c8684ac4f4a042049597802255f600b9086aaaf555c37154c38942177aa55c6d12ec950163659404a7e3182ca61527d80be018419b51c188c649f2370c6e10f25418e07e81509fe7222c4924b538b5612cc1e3921d2b412d460a481a28f731d348e042179fe62d5410b8b530d062d3c3408b510f72406e36593848f733fcc5aa821716a61a0c3dc47bb86be0a621ffc0dd27e601ca10bcb13203619ec4ad87a1042e2d3c3a286d125fe5d9438e873b0e7a1cd426984e3070e2ccc90e9596842f2c4c7f98b552b8e29c433d895b0cfe2d4410b8b2706be09dc3b3963d05320a4c02596c7070e0d541cb8b32842f0ffc5a4813516260c3c3d082171fe62d541ff8b490e9e1eec19a838d16ae418c1da822316991eee3dd890528614e1e17d9462a0373fcc5aa901b16a219fc3dccb4f07e62d1c1eb821707fe2d2480c87b92861406e80d8747270e2c9c5ab87a127e22d2c2d792a0a7e33fcc5aa821720b623e444983ff16921d3cb3694c514e20e34a555387a0360f941fa895b0ece09dcb63938716962d5c10b83ff16923fcc5aa93f111f250c29c3c3e507ea256cb6387670e8e13e497cc6130e81406e1eb83ff16923fcc5aa901b168d419e02c918b04c5406eb9a8b56842f0ffc5a48ff316aa155c5a3855b169a16d42af8a710aa619ec4ad821716a61a0c3408b4f16a2182c1f992fb0c72406c094957c842f021426f92ef2cca113c10b8227096e033cb8c91e087ff3fcc5aa867b07fe1cd43b28b510cfe1a045a78b530da24bfc1f98b4720ce1584a368b4ca0cf3fcc5aa83ff0eca2d4433f8b4f0d022d4c3688b570e5a418c97c8b4c8ddb592cb63906687ff3fcc5aa8b130cf6256c1ff8b530d061a045a78b510e8a182c20d86750c2e09dc593830f0ea21bb408896b1271a18e4125827f064e113441e855326e91bb6b13878f0dda4bc45a346ed9fe62d541ff8b530d022d4433d841b0d062d3c305867504ee2c9c3a88b13061e1bb431c824b04fe11342a9857b0ee629c447d8115270d1bb67f98b5507fe2d4c3408b510cf6106c3418b4f0c162c4c30b874512b60fdc1f386ed2719589e5898ff316aa0ffc5a9868116a219ec3418b4f0c161d144ad93852e460fdc1f386ed8a061d04b6b962687ff0ffc7f98b550dda2d4433f8b4f0cf65df420f97818da25582bbfc49d098d5df630692feac4f0e1c59943ff9fe62d543768b510e9a19fc5a787450da2589c33d956f12b65e04538977d168e13dc1f983ff0aa2149c07e93c6aefb3fcc5aa85651fe62d5433f8b4f0da25df4bbf8b4caf030214226938d0a065e02bbfc67b28d95df67f98b5520c62d5ab13cff316aa2c4c2bd856f14e22d1c8378b4b0b664b12376cff316aa19ec4ad841b2f061cec5ab96270dda1bbcbbe85530aea5e1abbec55103fa033c2718083089d589e33d8b5708365e0c33982750cf6589c7f98b5512b65df406785c903fa506c2a9977eaefb19ecbbe578388363fcc5aa8b130cf619bc33a86dd04ca09dc5ab8b27061e5e2c5a397830f795e2e3a584f70ade154409796b3a82e5acc19b578980b2098abc3d06316993fce1b5867b0f3a3fccbc38583168d5e1e33d879d1fe65e1c2c48b4caf0f19ec3ce877d0ec22d245898763164e3fcc9ea858f14e158163b09604af0b1b2483c52898ab64a22bc1c5610aae15945a68b4914e2137cb93c0852e4d5e060a18550accb137cb325063a0c6416abbfcb4d25a612f4968d2d10bbd5df625692d2aef712cc2355777aeee29dc2b08a72aef32d945c4856314f95dde2b3856516b95a265ac9688aeeb1b7c340936eaee71b344cf48e78e02239c312577199360e3c625576f84ee1d9cbb6c6130ce15dae7e58522aed30e7c1d7576791a22452bb2c7a10d3a1c62bb1d75b071a0ec2bb0c681221d5d7e2818550aebb0e041da81ed21f55d6e99f90db25cd5d5e1b594932ead5d66335844caeaf4fe47e48292aeab0d84ba9c21b075d597602c96e4a5271204949479b8f365972ba8c6d5258956ee2aa88e12b764062b9ac5572e6a416aba7c64d0c8e3ec2a45c2e129155d36461888b0c5a0c9428b47b58eae1ed482a574ba0a2144aba4c1ed01e24302b9fc1d10f215cee0728305098e221c419570d806a03e406d81ad2e1a01c2b98c49f0a5e484ab26c0ef00ca07fc869557185e6033aab4c4a30782101aa8ac0f903c206b291ac47324691f9601a87e4a9670eec28883da9e2b05940af8f14a5471b2c35192a2a95f1b3c351860d2965501630686c0a7b704449ef52b38572024252dc6d92709290e0358069295d28fe30992a694771d543da9102946f06e4a8a44f381ee13cc2994a33894e08bc8664a0588a61afa4f7c5bd256524f6063893d2e7525561c5895493af0e1c4eb49eb8b7a049cab449bd870e) (ReplayFast.packedGroup 6 0x994148582388be1afa8bcc7850f1645e2c04c67f1605601e84a813ab0071d14bfbd68118121a04605550187b22f42a75c5a91ff5538e06f80dd1c8530de25d86be9467230c31647bb837254a2381c3710b311436aab840c864728cc0888c37300614442869823022a045c38187450f760c8ca718ada8647158408a850d0a22154c19194eb29c71d2cba694e2a9d71d14c038afa86471d141918af10e8a53ac3148afc8f7728cc0888c37300614442869823022a045c38185530e8a2b8c5809807304a2c1a381c5530e8a1d0c57f8ae10e06601c58286030f762c2431288c11fa6536c58647bb8aa61e343548e6b0f7607746fb85dd1d065fc421b95011cea361c73e962380ea228e8b995688f771aa473596230e8a1cb43a3878b0e6207ccbfb97ef09ae41e4bf8843723220bec3dd96868e071d0c57b86290e861d1457f982316125d3447287430aa62b844a68af7161a601cc04856d160a0b7445186df10621c0438198298716609e0728302b047154c3a287432932608c5f78c0d180a18a4c038c171826306c3018625211b423446058238aa61d142b28a8930462a3a519d803186e154c3a1874714662a1c5ea8be10ace2f64314980717c62f7ca758bdc9467600c61b85530e8a1d0c3a38a3315922b345699807304a2b3a519c553304e30dc3c28169305239546bc8431087a0a1c041828d1c9a392c70b8e0107620eec519921b1cad60a661b98291b0e0a241928e0eb0530a3c14583251ae1609e3a391bf13fd609619287b8aff70bf40f990faa8430abc95b46298d525fea191c6030e9a1dc4a1088fb0646230c31458078d2e601ac11c743152a609434b9822b04b1d0c54a980730474e94548582184ca0a52c0fc22f303b0b84134581b9b0e60661458d78b02b45cc03a54b390be21529ffd4b327fe01d2c07c4870801602e2a59664afe3107c2148e6aaa0312cc2439352a4f70364ab4847124f54d4e3c687450e8e0f1c9de84010b525772923c1eb2dc1442606f90969cb31aa4a36419f833a0a3c0cf4d1b8d52588a61bc5531a3619ec3a287433006601cb2b8c371c56602cbf84e2b8e8a1d0c3a38d08986f603c16e85530cf6601cb2b872d0e661e143c597fb0e3a1c6436e82f705fa0bec1be95011c5639649239109186d491e3a18563022a301272cc7450e861d1c5698a95160a2bfc5868ab50a1a180c3a9879306224d4a715ce191c5608cc72c841f086e396c6bd8169006a491aa80c7430e8e1444a808be0986f1d0c3a38c371a220e3c641580f8aa619ecc039657302a603c2a996232fee07cc3c281ff07695fde8df97f7019d60562a991bf301360242e392b4b01346fc3c687850bfe17247ed56578cf61d14b2b8565302a5fecc048afb302f1a0457e58158aca1584c08867f15e1595e33d87450e8e5ffcbfd98130cfe595c67a581399ee159c567580bb016303433e8c16b02315842b28af2b01f1d143a187471a121d0cc05949918096026bff86830cfe6022c06c5610aca2bd2684cd031a1a19f4684580b8e8a1d0cbf88115161219f457f58098aca2c0ac03d1bf0e8a1cbc39687470e62106c33786750aa209dc17d81fd0976053400e802b019e020c227844d22b6100263fcc7f070e2f72c02c3690531600e04281110aa660061b4821b03495c7e1b2971eaee35dc46a457ff8e8a1d1cbff86810d0633fabffc7450e8e5ff6680867f1a0d588e3c2878b2fe946fe396873100ce01ac2a84d1b8aa604443a187471a362fbc675811515c2021410d97fc9a370444b1185650aa61e343a28d1b237e0214bff81a5033a0d94b4157ff8e8a588c2b291bf0ac25ffc341821d2a615ffe10e8d1ca37f2b6c3418ade9a37588c2b285610cf65ffc68d97fb15b1346e33d87850f1646fc33d87450e5e1cb468c88390cfe083c10c8d1b2fde134c3779725019d5ffe2b0855302221e349779625010a5ff6bde81a5033a0d9498056238cf61d143c287470f163394341867f19d2339cbfd8ce32c461c743a389ff17aa0e1c63b96350e661e143c587190dde07c40f6837eaff71e2ca3657f98aca2b6abfbc7850f16134c38e57f589c61c72bf9c11516115fc63a18b05022a304a377c6ef21f55fbe3c2878b0e395fb63c6878509c2089c2ff57eb808652ca05cc0e501715fa636797e78c261b02372c8b10dc90f463a383d0afcb0e1c54657e38b8652c2a8bc41b0d2e545abf0c38b15195f7e12e86d90c6d5f7625d84b324d15bce0fc96f2afb71d14b9f84910db242d2becc57f08015f5e0199144afab017402f80631d5d5f4e0f381e11d455f46171918eaf3b5e7489857cf8ed205242a854098e8e5022be6c74f2041442e275875522061554885509181ee078c848576b8b7a5daa9e1c3bd08b24f0c1ee55b9808e56e2be5c0570a455f2636b863caf8f1204027891caf8b16f429457c38cfa1b7c3a99022a493136c92457c18dce49a2bdfc2f721f55ef63c681d6aaff1b2cabf4d2d9a5a2c142ac8d08af770bb413556b98e6e5ae2bdcc2e12f6f1924b1357b58eca185cb25802e92af129c4ab540180720ef423994012f67034c03957b186be09dc14957af8b7614aa900d2010de94336253822f07764332bd6c20b101e20ba9f4d3e902d6057c7a357ab80660242bd4c0fb02715e9e12482b6af4b12cc2d493bcaf47164cbd0c4b3277946de0f191b6af3f))) (q (ReplayFast.packedGroup 6 0x674c5dc17f1dc10e1605680b5070961d60c38ee080f7061403d56cda12609aa8e8c2e11dbd051625785e90bad01ee0be807b1dd60514771842b1dce129c42882fd1de101ee0c1814900ce127c24e84a11dce3ba477883cd2cca62ec3b3866b00f65b320cec1a50686067476d4385893e12742508edf1dce3ba477883852cc90676746814902ae0ca4056849b1b1606941a3833d06823b8c0a28eeb093e3b9c89b83cf0f7e18fcc5e4145829205040a291d101de06728e8c149028a019c0ab8329015a126c6c598751d1a06941a18347067a3b6c8e88ee7079e18fc20f8ee5212e1efcc5ed0a72f75474605680b70936129c77880cf05ee3b7411991d104cd62ee2508ef10102486ac5ccee106863b6a894c18122514c1e1e59306b16f01a46c5913100e23b640188239007200bc1e58ee4b1573b841a18ed2a39f0194076843b03e63b9421784411dce3bac1dd849f088a3bbcc5584bb019e0b7417b82fb1dba473c76d58b583be078c0f08ed31daa061429f8105029d62ce7768185225162c60fe814eb15f03b49948e8d315b00dcc54c0df00e5627ec4f8408b14f065477053a781da0194c548011002e0f0477498ab314e12d49d386491db60bec99d53a781da019424f840d0a5a14bc76981ef02fa5bb49d3921b1daa0bec76f8ee303d23b6c07293d0b15362a4c55cef110d63b7ac54c0ed093e629c20484070c9214bc76d8ed305f607bc25d93a6b14f03b40328867211612ecc53507f81ca41fac53c1f3019e0b7417b82fb1dba3b6c119864904d1629615d8304b1470d0c77058a18c8a60d4981989faa861a12c4ec3cf1dcd626e19f8ee0a85f022ca17589984d642f485380032875623e902988eb12f193425390cf21de1024c4ac01727914816072914385de255a428c49f2c9a3baa3e1c0a90c8e435440f88510df60b8490284a11dd6450c00382331dba0bd4b2687c31d19450e37d864705c2450c13458918df6191c1709893001e6244134589385c201843ef88b10dc56156323850930a9623e746988d85123b82c44c6fb0c8e02d40ef82e11dd621ac773806b09626234c478ee331124c6c76e90d53123207c42886e2b11f07a42d48ed4b11b1bec2fb846d098e4814c45c8b111096226775886b1dce0f34035867b03be09946c585a91daa07840f38ed71da6152c2d296653112053c0a9801d0c265b4ac44c0ed02fe0a62425ced701e6079490d8ee28a8f3bac31f82e10a1201b46c587d7093e12847738ef100d60e1476b80f324363b8ca1e8ed303fa151a284c003001e49121c2c63f03e612dc035866b1db60b843799271019e3bac0768e8d0a120e147744509811a12743eb438581da3a343358edb0c7e07cc6c585091dc6151c769838506623b94bdd909324d9151e20a841b0cc218fc035854706525eec85387bf226e01cc0ab8031029e0424b694509883603b432c81f3096e362c9a3965f0bae11442d28227070a49341a58152890b02a40f58ed30a965bb40ab817d226e3a321c2c66b1da6362cc218385276a1aec35791af10950e16c21866b1db619647778edf05c2362c236848508fe3bac07286ff235e3b8c0f5806b0cd63b6c21081f30966362c77183851daa4ed428486f322c2033c0768e8c870b3b8c3358edb084207cc6c581a73112152c28485470dce1aec76e838506e631c2c44d161084a3a32284c66100d60f1c1f883ed0836151cb6981090b4a14222a3c1550a8e041c92651619da64cb48b04221b1123b8c0f48ed50442504ac44cd8b235d4976c3e8ee090d745bc172882910d64972c42cedf05ca03944ab8edb310a621e13e8ee0b10b3b7c17286fd01ca3b6401b87c2b1070a14770588185fa612ac3ed87d1dae46940828ed503d261fe1d38ee2b0fb078476a987b86d25ba2c3cc28f1dc161de37e986ab0eb060c77058738df63b7ac38c64d0776129c20757ada1860794bd646538cae194ac37c09903b961b62b2856719e9090e2a18549048561ae07290e09e6b518c14d4ebb9ebe3aec0b18f3498b33f3462c5869973a2e2c2b08b669e27058c0b4816b1e2543a606d90e8aef35ddcbbc58678b7e124a795d8671e5611cc775586788ea11bc77458658072454e06f91532315618e0af813cb0c30eec981585f83c614bc09e5479893e51e2c2ec4a12461616e7458e750c9a388ac2cc05908014d5e0699356aeff014c3a287472efd615e237918b10fe603e4368458aeff0f1cc07518b88de5dfa00fc7450e8e007c8c5585585de1f5a918c0df2461614ec2986470c9239dac29ce250c8a3872c28c3231ad1445688a84c6aedb1b9cbb6584f90c6507c00a8406b09b144c7e987210f25612e39e86b928d561261259460a487056c92158478d921bac38c584593ce5162c21c4830b425e82ab6c4f72ad959ae20f8634a4af0874b35419d834a495c0ce584184ee0a62c1fc4c10bc560f61ec94c8b07713ac2ab8514a5df15fc977458787e6161c9b9583987e6563a760c57f28fd3a4e3ce88de9d231ce439e866e9d1f3a447608e8f05763a4a760c2bf05863b02c1bc2830ce960d676c86231dc93b1e2eb85ad0b553afe33d88de9d233a4475f82c71d8d15ce09081430ae60682c19c21b024e4aa2c18c02f037a568297ac57b25e960be17e86c0b05b12d48f65501aa022f82bf9c7430e8e305cbf98d0cb0574b9cc12c6510496) (q (ReplayFast.packedGroup 6 0x2ae0148d8b05ba61acb858ef131e609ec0558ed3020e042433140ab85ba008c0f6970b1de200a4c3598f304f61bc4067863f31ea3b9c05b80b301ea02aca0e80831d1a5f6409a815f081a3b8476b886904fa1f24c578ed8afb307b409c852d0a5e175c77685ed0bd203caa0ec1ed026e04fc296852f0bae3bb42f698eb1dad02ae16e81ed2e163bc4014986b31e609ec378865b0c7e63d477380b7015600ac00e87f5201621a43e28409081a00241e083bb0a5a14bc0398ee91dca17642eb8eed1d1a1abc2d285a923825f6413f941cb1f33bac99480ef1dae3a340af9136b1e761ac76f82e331e55b260158029255e19ac35b831b2d9163d6c3598f531e60c6cc35802b1b160bc41748ef11dba19ac35c96c9ad9263928bfc02301de45fac7ad86b00524abc778970b85ca3b7a331c6632e1561ae8e88edab0bb631c28385d8b06b12ec7785731874e3b5a13cc31904f255d2037c15f03c6001403754d589420bc4868484b90d23b942ee87eb03da362c4178ee700c6127ca3c83bb2e62484c37b86fd08123b4c2968ef10c7e1adc35d92091dba3b8c04581e5317e20241068157029e3aac770831b02125352417cee50bba20bc218884b1d1a3bc401c816b0dfa6172417c3cd096201ac2ee85530fd612f40f68eef08a21bfc83f84cb094211b477886b70bee20bc35d86af2456169476c8edd306a63943798083019d60d602586ff00d6362c2a496f1200a4abc1318edb057208ccc35484b8bba08043f584bd00d610c42118e8d1dca05ac84b87c5101e212c10654298fd612f47748f2b093a1312417c06b105e10c410084bd285120be10084bd00d620bca14c84b31e920be777824b00d610947729835105e3b8c041921a905f1bfc2ee87eb097a51a4416882f1066235440788870d0a50a4265863f1da6602c79558f5a29a3a32c74c649051e3bbac2fc0db02d601c2a46c81f214e21a43df8409001201d2a0fc2eb05410e56a0f840683db63a477587eb03da523474641ed83da3b9c8be83951db663a477581ff1dc607f4769833103e63b5c0fc930f0fd617740b0978aa39b058477647eb81be038cc7a425380e2002420441edb1f263a4775849f072a3b6c03081df03da3bb40f98ed701c607fc0fc8ee31daa4c3c17683310112434485d90cf02be3a34222843b1dde473477241edb1d23bac24f83951db614bc3f58ed704a607b40f88e8d1daa3b8c06f8ff48fd763a477581df01c617740b087eb02c20e5476d985f03fe63eac74cedf32063bbcc748e8d28563b5c1ca8edb03be0b840708441085610dc7768ee71dca19241dd962731fa207c43481fd081614bc7695905866251dac81d8e9320361e474658e9a91a036cc7458ffa12a44dac2ac2ef30a952361ca8edb03be07f40ff81f31da6523477158fd816e0e5476d864904d607f40ff8ed331f70cc4771548da91a3b5a1cac39531d307cc76b4395b1d20e540af98f983fa3b4ac7bc0e101ba63d676b942b1d190e567708283050a0e5477750df85ca437ac79d89b1dc50e560fe81ff03e63b4c1ca8ed6b1e30a1476d47f1917a20a43f858ef894e128477398ed884e3baac75c15f31d34e9c74650c7b1063bba1cad8e91de23a3406d8ee303be3b7cbce8329218e213c418839521860dbc15c8fe51dba0dcc0fc8ed4af3b3a3477182e301b6621c76c80372f3a0aec76e8fdd1f923b9c31f86bb24f23ba2c74ce8d01b63b8c76f86fb28d220b4c4390eb22623b623f8d0df1dbd1f0e03580cf26360be476e8edb1dbe022c11987f101ba1f0c9e858e781be4512c72c4b908396386c70863f1f923b7416f8edeb1c707ec0aa58e1815649e401b98c2b1bf1274c53c3bd08b1628677283bb3141623e1438edf10d63bbaa15c253274f0a0c77051cf885e3b9a129c253239e3bb240cc0e50dfe462a129d8df00ca094c77588191dba0bdc93848199db661e477793a71dce1924c6f82531dd66384772806524e2032417e8ee3314e50ac86a8ed3103e21a4a43852d02a65bb419488191da950ae198916b103e21a42979486a74f094c2158eea84a76384c6f98791dde4e9c773988f1dba3b6cc3c8eef1dbe039437f988d04660b9c7728ed9306a011415d98a52856094ac6fd8df31c310ec77698791dde10dc2128eeb274e3b9ac6fd8791dde3b6c77898df311a6372c6fd87930e63bbac6eced9306a4f2aaa1d5430d11636e29d9346b11f12e4076806505ee4cea8bec42f1dd91fc632486471dce45f4778426d83d6017c19887f121a2439c877801304d91fc6006800f0fe1405637e80e505ba0be417a8edb1dba623c76c90d5202a6292c6cc08b04664f42a66c6fd2999635ec69820cb1ab078c0f28ed3069a3b8ac5ac08b0cd63b9c031865b1dde0344c6a8e8d01de03b47758ed71dbe127c37f82df057642dc1828833110e62d4a3c8eecb1ab034401b80730f7e20849828edead9f041cb6742439b16127424f8ee91dce090cb3258d382ae057cc68c14d1da5633e16f82bb2f39633617c8d8b0052042cc6687412d921d9413d58cd80520be4331989b04f5632e42f989b1fba3f24773863f0819622e7ed988b31931284775588b85ca176c7ed8eeb0dfa1324c4586e2b18f07fc35d98c59d8e1762c61cee104fa3b62c60d88d1db15b8e440887d0fde5b8ac5fc1e505c622f2c5ec08b05d243420cec07b30ea) (ReplayFast.packedGroup 6 0x9ac778881f0dfa221c26485db0bad1ade05482f90d6d04fe4588ee303523b4c05580f5005604fc09b852d102e1074746863f265a057c2108427085a3b5c7708ee51dd63bbc01c87eb070a3b7c41186ff1db64514335833f25a6272a458c1a91da602ac07a802b03d64ec409b852d083a18fc40b8e8d265a057c2108427085a3b5c7728eeb1dde0e1401c87eb10463b7c76d86ff0cd6451496982771395208e28490bc902f50ac21791cd1dad1b8e805800326291ade01181ed019e06a476980f50056362c0f181e71dae3b54a15927302163a34332841d0a5a14ec9969807226d153e40190ef0466089e1988266835300ac1138ef10a9e06a4c7e8ee6835306a41138ef105f63b6c35b82f71dba08cc0558edf04d2192477782fd1dc63b840828ed506e663dc14588231db11ade0d482271de20bec76d81051daa0bf477182f71dba0dcc11980ab3205153e0d482271de20bec76d82f71dba0bf477181051daa18fcc8342279dbe089c76d86b71d1a01740828ed503520be477182f31dba0dccc7b854f011202ac13a98fb0fbe20c4c7b882321be61aa35bc1051daa06a41138edb05f23b8c1798edd06e663dc411827f1db119b6c7b864d2822630232ed14530aa00e477784231dc9089ec7b80ab003a00a411384a1094e63ec7758ee70c7e107c21584291dca3a3477786fb24da63743e3883111ae0c1434282b90c3a098a113c06131ee153c0d481051daa02240848107015600ac3ef88312116089c771865d1d1a50ac76b94690df61bf477784431dd519762a78061020a3b5404480ab21a206a4066802b0cba625c773465d8a96107431f87d6844f63dc06680bf05ea624476e8eef046661e49e48e8d044e3b9a2a7c1a9019a02fc0828ed50212041c055802b004602a405a81e103d23b5c771921b28560be47788e8d1db6089c4ab8ee6844f07b46c587c30a963bbc32a841c83530424083802b004607b46c5866d1db63b1c06780d103523bc41138ee90d6e3b9c2a78ed701e23b7c32e854b083a622432a8eee8cbb008c0f68ec7019e153c76b932903523bc476f86fd094203443368edb020a3b54044865d3125153e35b8ee703523bc401181ed1d8e033c068865d0a9e12847758edf0a96622c8ad84e32699197635b8ee7044e3ba408281070cb9153e0828ed503c21adc77382271dd2041c2a7865d8c7e4be22a7c66d1db601840828ed5011202ac01181ed1d8e033c06887df11621adc77382271dd206a47788109020e00ac6c5942f1dba1af4371874130e6153c777865d08391ade0d48ef1004607b476380cf01a219b476d81051daa02ac32684a70d6e3b5c0f096268d6f0344272d42b12ae3a32113c105020e089c7738ff108a607b4763810502126312113c1a91de219b476d864d31c906a601181ed1d8e033c06882271dc619b476d8061020a3b540448109020e02ac0158d8b0d6e3ba4c7990f309ca1d0435c984b1dba0ca40a5823322d6205c87790d910da434415281a9312943ce76381ed020a041c1138ee321e61534c2e58f39b1607b408281070212089c77186b71dd218fc92698e51dcd1ade35b86bb21e61d02c72c02303da3b1c06780d10cda3b6c0828ed50156128cb1381e11dae50ac3d88e8cb12b184c22d98e507823b9a879c35128d53b1ec7982271dc63b1c770834130f93b1e24d866d1db601840828ed5011202ac3ef90d12116433c25d8ef11d8e12c4773864d312a126c2044ec7820a3b5404480ab093619b476d806109763bc486890cf1dd212dc773864d07821022113c2270976089c0828ed50cda3b6c084810703da362c879863f320e3b1c76e5907815608cc1b990d53207205c86c82a49d8f1ae435d87410eca3b1cc8350f3804607b40678227286e041476a866d1db60424083802b09ca43ccc818ee8a1e700ac11398fd1dce50dc0828ed5011202ac0f4866d1db601840838109004607b406784e50fc221c41e0806103da362c22d8593320e1d0435c90f2b20f15342ec590380c21aec879d0f31db913960f68d8b31fa3b9c24f8eeb09ca128c77444e58dea139435b87410a9a175ac7ec54b31c963ae37a863f21aa55f635d8edca86f008c0f680d10fd6033c2578eea844f008c0f6822704a703443f598eb019d089e77881051daa07a43368edb00c20224055822731f6434486782530a5a152c773864d2afa103a129d8fb005648ec7738ee10cda3b6c3268061020a3b5404480ab03d2434487590cf286e3aac0ab818304a63a32a1bc66d1db619340828ed5011202ac0f49436b1f7041c08284a7094a3b9c77492f99fe25992113cef10cda3b6c0308105004607b497c87350eca1d9c0a98227093612847758fdb0bad089e76a81e9071a0224055802b003a008c01487dd101e089c25997dd0d8e1b3cad082b6844f055c0f4802303da033c2eb85db044e083476b52f98212041c6c592f88cdb628c33658f5806e4512b85d88f310a3a32336c109020e00a46c5827b2e163b9c332c6650cda1d02b85cd8b0212041c014827b0cc63bc4b8593a71d1a12b4c428eeab1e71facc75c4ad1dd55c2e6c58109020e00a413d86631de2008c0f680cf2e163a34c4780ef1dd55c2e01181ed019e03446c58109020e00a413d86631de2129c31f81051daa0224055970b0f5961ae77782811db15c2e01181ed019e078476b98852651))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac93884ad1dae033c0f180ef1d1a057c332852d0a5e3bb42f485d10b523ba404688bd0f7e63e2332c13b1dce02ac3ed46618116023476e854f8d763ba222dc64d081f4a04acb840e86e7116c7718edf06e6008c0f687ad019e19b477886611db606a40d3813b1dce3b4c015801d0a9e128c24f88511dd24ca47468ed711ee0ca435d86e28a9f116c7718edf06e6008c0f698f70f5a033c0d48ed303ce02240d3805f015603d4015801d0fb220042a78329074a0dbcacd81af021e164c332454f8112198476d81a91da6079c76f98f70a9e18fc05590bc88b73b7c3308edb03523b4c198845a8f5b19b4c1a454f8cda3bc425d8edf03523b4c3308edb0a9e0cc4771832906e619b477881a72e2e07b46c58023005600740149881074a566ca6b985d07051b8e1d2959b28d5153e76f83730cc23b6c09d8ee703523b4c01181ed08b63b8c2a7849b093e214406793291d1a23dc76b454f9dbe116c77198f70cda3bc40d48ed303ce022409d8ee7015603d401181ed21ce14b42978eed0976486c90481450d92175c9a380f30bd661e438e445b86e663dc3368ef10cc23b6c0d48ed303ce022409d8ee700be02ac01181ed0a9e1f647fa86e310da14b476e84bb019e1aec77483c108b6164cb2f454f82763b9c0d48ed3004607b424d849f019e3bac07793291d1a50f476b4373b1ee19b477886611db606a40d397171da6079c09d8ee7015603d40f680cd05fa0bdc7718edd06620dcc2a786e3035e127c2c98eeb0bb243dc28190f08cdb198476d81a91da6079c09d8ee701561934253866d1dbe63dc3d6833110963b8a336c25302763b9c25386611db619340d48ed303ce022402f80ab0fbe1f8484588690f5a3b7c33693c91d1a005c003840f026a42c23d6c13b1dce129c0d48ed303ce02ac04486611db6193485e4253804607b412946618fae069c330881703523b4c0f3808902763b9c0558e911de23b8414282831dde3a3432287aca08312b42f485d09d2302240d48ed303ce02ac02f81a70cc2205c3ee900b02763b9c07a802905f609ec19484bb2839205e09d8ee70352008c01481ed0936129c77882fb04f6033c18d810f0a0e1996281965e8cc3069c0d4813b0cca620c3304665902e3bac33282f90fae06a476981e702763b9c07a802303da12bc87d80cf1dae63e407787bf1d1a42cc0af97d8902f3b7c3eb81a91da6079c044813b1dce017c055849f2e161f7c77888310cb61fc68f28eee8faf63dc76f46658cca431a371c1a91da602240f380ab00be1f7c42791ac8ccb069c09d8ee703523b4c01181ed0cf6198417d94370cca126c24f80cf1dd64ca4c7c80ef1dae1efc76f8e8d2166457c0af83292f3919960d4813b034e19ec33082fb286e18fc0d48ed303ce022409d8ee701563b8414187ad1d191986b8b8e910cde1cec087413b83523b4c02f80ab1b161b8c40b813b1db619ac32f8ef11dde198476a808903ce1fc4371813b1db609d401181ed01a21fac06784ab1dd51986085810d0cc904ee09d81a91da60cc43308ee31dc2078cb9846619dbe198474688170dc618fc05598f70a121f5a425c2f51dbe3b74c7b942e8cc304ec0d48ed321e622c40f686e3102e06a4769942b1dae078c425917f1dd61fac31f8d8b1dc20a241478edf1db23bbca08989101123bc476a86670cc24102425c63f04ea0bd476f8edb1dba63dcc6c4817902e3a3409d81a91da6212c879cee3066222c69d38eda9097205c746849b004607b404180cf05fa3bc421598c8902f04ec19481a91da600a440b932d02be63bc7708ed71de24abc8794817902e02b489b481780da02d424d81a91da603d43df90b3214e04e429688b11dd612741c28ee910963b6c07988169163126c07a80b503523b4c3df90b3027214b40f684291dde3b7c45884e10bad22c63e388310f7e429c056849b0dc6205c76d866b21be3bc240bc6e30c7e04ec0d48ed3004607b419890d51dc64c6c76e46e383523b4c07a802b096e107429688171dd6109c2158e8d265a1b8c05a80ad0272425445846e39dbe12dc40b8eeb08563a342148eef03523b4c01181ed31ee1b8c0f181eb1dae3b8c994921b0f863bc240bc02b096e107409d832903523b4c25e87eb0a76205c746932d24e602d40f581e71dc63b5476f91011dba47c42118ee5212e1f2444392f9098e11b49da8f2aa5f31bdc37e92091de147c674687eb23e23bba939c02b096e107429d81a9102e3a3499687eb0a5a3b4c07a91cdb1fe04e2411c7c5226d205e01584b7083a14ec776852d03523b4c07a942b084a205c76b8ee503c6177409c87f5110e3b7c41794288dc700ac25b841d0a5a06a476980ab01ea208c09c86e310c5208e09d832903523b4c996815f08423b8476b8ee50072208c879cedb1fe30cc4c3f482381563f2476e808b228904ee25b81a90276402c3e288231d1a3b7c763932d084249b47724ec7b1ee44da458c427083e4cb484b8ee49097362c25096c91de1208e09d87f5110e50ac2158425085e3b5c7758ee51dda1774a14884b1dbd04fe09f80728d6f49ac09fc00704cd04ee0d48ed3005607b46c588b11dc604fc05480b503c6079c76b8ed52856042c0868e8d0d6e3b6c09d841d1046493477593291de210a43e18eee827706a476980f50a5a14ec996813a90473b7c055802b03da362c20e863f249a) (q (ReplayFast.packedGroup 6 0x1cc01c84351dc909b605590a722d60ca48d28ff11da5094ea158e8d01e212bc0f682f72f7e46340358ed31dce10fc776932d0a5e44dc8b995690a9d08860f680692ae20a0476e93051db106a62a5814e827f01747e494631dba3b6404582e9006e42c209dc6cf05b504ce214841f1dca109c746806b015607b476d91d102663bc476f829924da1efc853813b1dc604fc76b97bf1dba45ac1948331234a3b4a09fd8f7015607b40f291610a96496209dc1ed00d612ac17e80cf22b63f6c271920908364d32099c1331dd202340358edb23a23a3420f8ee5085212ac25e81ed094a04ec06780d126520a6432e8ed703ca078c0f08ee31da63b541a0987a82773bbc76d8647094a023474681ed017e1f0c7718edf053263dc936865d0f7e07ac8538ed304d60ca4c3e41339db6107c772842902663bc476f8eef1d1a63dc93687c71062437a099c3cd00d6107c7728e8d095607b476f926d0f7e429c09980cf09c663aa099ce8d083e3b9476f926d0f7e429c17e82f71dc63b7486a916b0c7e0cc4c7e8ed2821b3b5c746813b1dbe04340af80ad016a02ac0f6806900d63b6c77388f7287a128c1948ee31dd244dc3e28133074a203c9878ed506de635c2ed813e82773b5c7468edf021a057c05680b5093607b4067813b1db606a47718253065208842ed85e92f1608347768005101a43acc2f422186523b5c746810d016a126c0f68d8b0bae1754110852d1daa618c3f9884f235a3b7435c93a106763b82129ce8d02be5e72110c49b28263ba42518ee70cd6138c37a41a99dae3a3409d8edb093607b408680cf03520884a098ee909463b9c33584e323d908860f6810d261e3b5409f836f31360e920d4c1ed1fb504ee086815f015a02d405b80ab03da23dca1e8ee106523b8c1d283a906de04ec9878ed5027e176c94398d72412203c31f972a827f02d424d85d7290a14b42c9912b11fd04ee24d81ed1b160ddc0998ee909463b9cb8485d7290a150c2a485a30e821ab43c84133ae12504a086c2fb05fa3b6ca1e8ee2815700ac09d8ee706e63b54055849b0946127c7748eeb0b5211ac26a9412815706a476980ab01ea008c0f68133027e09b477886610976033c0868eeb265203bc76b8edf1d1a057c2fc410d827e09b4778866104a604cc0868edb02763b9c0d48ed3015603d41108ed703c6498c20788631d1a63a4bc34221827e09b4778866104a604cc0868edb02763b9c0d48ed300be02aca158e8d1dbe4504110886710d2422c3e486b7026244da110c13b1dce043476d802304da3bc476f942b1d1a522c3248eef0c7e06a476980ab00be04cc09f82530cc245040f58ee324121c240f684bb019e0dcc76a802b2ad2101c77483bb0b5211ac7728483044109b609f813b1dce043476d864d04a604cc0d48ed30156103c0f184e51dad04fe099810d1db604ec77381a91da602ac09f87d70cca3bc4326826d1dc60bd476f8edd202a4354775881f10d24d0cc388ee90ba63b92332c133021a3b6c0d48ed3015603d417e82f71dc63b740f5833122e904fe099810d1db60dcc76a81a91da602ac07a85a91dd202343eb813f1de20bf477181eb22b904fe1b98ed50b523ba42c98133021a3b6c09d8ee70c9a4d2a099c7d702763b9c0d48ed30a5e3bb4296810d1db6008c09981e31dae50ac3ec8e8d1de204fc9388eeb240a3b7a09fc0cd268d04ce0868edb02763b9c09f8ee302660bd417e8edf1dba3bc404582332b6104ce296866503523b4c0868edb026604d409f8ee302763b9c02f80ab21a243ac371810d1db60dcc76a81a91da6017c0558029285e3b7497b82b921023b7a371c649226e19b6c808eee826704fc771813b1dce06a4769852f1dda14b40868edb015603d401181ed02663bc433081450fb2486c85d86e31dae5e1cc7480f2827f04ec77381a91da614b40868edb00be02ac19881331de2198486890eb21de1b8c3248eef28ee04fc3368ed88dc702ac08690bd1db519b61468e8c826704cc0868edb02763b9c055864d217a19961b98ed5004607b40468ee9096616a4b2f80ce82670dcc76a81ed019a04cc0468ee90cc716a42ec4133821a3b6c0d48ed300be02ac86890ef02663bc417b916b1db904ce09d8ee701561934135410d821a0bcc76e808b01563b7cc7b81a91da6017c17c8ee303d61f84438866321a21fbc06680f503da04cc76b90e510c623fcbc382831d19198e1b98ed502763b9c2c985a919b23ba2099d42b1d1a043417d8ef106e63b5409d8ee7310a06dc7f78eea821b0dcc76a810d021606a476980ab01ea008c01481ed1b16094c09986651de2198c33084bb04f6033c19490e703c607ac76b8ee3319a08ac2eb46658cca1b8c746813b310a3b9a099c66502763b9c099970b1de104ce0d48ed30cda04cc09a825302763b9c02f80ab01ea198425d87dd20165072336c66504a60dcc76a810d021606a476980ab01ea00a46c5866d1d1a50ac76b81e30dc63bc4331866104f60ca485d46e38276623c773466d82763b9c0d48ed30a5e3bb4296866504a602ac07a80290dc619b40f18ed70fb2621477847d989764d1a3d6c4b329d51b8e1b98ed5005607b404680031dd201c425985a908d61f242e8846d110e4c72336c05f21761f84896832910d2002413d863f11e9199612983731daa04ec77381a91da6017c055802303da) (ReplayFast.packedGroup 6 0x10a421385471dde20b486f42e9815607b40ab814d067a3b820d4c1c51dce01ac76f884b1db60b8403d8e8d31ee07b424d81a905d20dcc9968ee326363b743848eeb09ca3bc420f8ee5007201c421487bf1dde429c32390d48e133b7c4258edb05c263dc03d8e8d03520ba41b98ee3038a3b9c03584a124363bc2272cedf10963b6c17098f700f63a340d482e906e63b8c0e28ee700d6486a174c1c51dce14ecc76807b1d1a02d40e28ee71dbe212c76d849d1dd21394b3241a9838a3b9c05581ed05d206a2207d26d083e3b92174c1c51dce02ac0f6819d0a9605520e2c0ab03da071405a82e9081e14b40a7819d02a907164258edb038a3bac22d8edf05c201ec74698f70f61153e19480ab03da055c09898d0830306040a7445b8c9a1c22207c2e900ce103c251854f1dd1103e0e28eeb1dbe212c76d82e131ee103c22d87098c920884778454f838a3bac0f690c1038a3bac76f884b1db60b8403d8e8d31ee255c778822105ee192476e90d5103e429c43487bf0816002493542e9838a3bac76f884b1db60b8403d8e8d31ee3b4c77082e90c7e153c77887b1225e3ba4086870930fe0cc4bdd881b214e402c3df93b1000a49aa384c1c51dd617c42968ffd0f5a16840ed454f80f63a3476f884b1db60b84c7b895685d33b4c76f884b1db60b8403d8e8d31ee01741748ef10c9a129c22d8581210e42f445e8007026a50ea174c1c51dd63b7c4258edb05c201ec74698f7044219248978ee90d763b7486a90a70f7e44dc936932d08663b920e2c4031dbe212c76d82e100f63a34c7b81ed240a0ba424f8ef10f6218fc3248eef0e123b7417b80cf00ce3b4c0e2870d011a153a386c05d117a43448a291410f7e43bc0039137026a099a0e2c1eb038a3b8a384c84b1db601ec7468edf05c2127cc7b87b10c923bbc31f92051de2100c17488511dc60bf443181c524723b4a0e2cd8b03ce078c76a8ed724121c3438481c50f21218e4258edb0466022c24f807b1d1a3b7c17098f700ba02ac0f688bd21a245043df90ef0a5a44dc1338157026a218a428c84b1db608cc045849f00f63a3476f82e131ee017405581ed10a222f486891410f7e43bc296913704ce055c1988863829e3b4a428c49f00f63a3476f884b1db60b84c7b80ab03da07ac769884f04ce207c85387bf24d644dc0048157029e14b4925484f83d63b4c194925c9097212c1798edd05f63bc476f98f731063bbc37d988724a23b62425c84b1dd601a40f690d2909701a476f81ed31063bbc06784b71dce21acc1a482f85720c1240bc2df31491fce25e8f2b077a62a43f5c7bf0faf214c22c46e3b1a63b5a336c03722ad19962a58ed283070b94868407b9dbe62343328ef100ca01ec77580ef03da060c25580cf1db222c4c3c8eef0df60b74c7b942b1dae191c1178269202e43bc15d882d1dba51a417a8ee28ccb019403d8eeb01de07b40c184ab019e63dc17b988d2f1d060e03d8eeb01de50ac76b806503da3b9c0c186651de212bc06782fb05ee0bf476d8edd1dc64354877882d23be6302332cee700f63bacc3c8eef0df6623421b98a0830703bcc3c8eef00ca07b432486451db63bc417d90f880f722c4c3c8eef0dfe02ac0f6866d1da6199435c8ee7030620cc443907f0a96055403d814e830750ac76b80ab28d23b8c770818321e91ae6170849f0c9241fc44090cf21de482a336c2e131ee61e4777942b1dae078c3368ee7093e5eda336c66d22fa1ae4a158ed703c661e477786ff31ee019404184250dc6128424e8ef11dd2486c4178ee32f262212371c2e100c2448a35cd42b1dae078c170806131ee61e4777808d0162003c77483cd096210bc776816120fe2204b7190ef0a5a4774134466da8563b5c0f198791dde07b42ed85dd1dda19b4046808901623ba476a84b30b521744296853b28823b9a336d42b1dae078cc46942b1dae177477698f730f23bbc76c822f239e127c32493d08ccb50ac76b80ab0bba62ca20ec49f23950ba67738edb09763bc4902886b0cd904fe3328eed096e01a402e81ed1dbe0ba420e854b1da64cb476390eb0d7204fc06746b98fd60be417982fb1dc63b7477881eb01165352174c3c51dca00e41e68ee90fd601cc8a986ff05d23bba332c4210a763b94b32842d00723ba47778edf0dfe454a121c24331aa0ca476f98f701563b841a1834506763b4cc5b806f26a1090e0af98aa827f19942a980ab03da3b7c770813d02ae4cb41a1814c827b09f476c87c7106202ac35c8ee3027a3b4c1a188dd027e079476b413d8f7e1ae4771827d1db21f1c41890b30182362c0f5813f06520d1419d813d0a5a14bcc4e413f81a202fc09f827b1f92090c76e932923be3b5a35cc27d1db2034419f8fc90d5b633c76e4665b186198601b865d81a201ca2fcc0ab03da14b42978ed3069a05522a3c2e131ee02ac0f690eb21de44dc35b8157265a0ca40a644e5897a63dc2a344839dca00e497c91531dd21f1c418855305c263dcb32854b06e63b8c97c830886e73b4c0f5916085d31efc429849d08463b9499898a684db183431d42219dc23bbcc788eef1dbe3b841108ed731ee1c3c170828f05163a3476c8037045e10fc776816b22621efc853826904da18fc9048ee284db05ac92d425383ca0832110c0f131ee12bc12982e91dba1efc410826d04423b6a174d42b1d1a))) (q (ReplayFast.packedGroup 6 0x43476b815f000606a406880ab03da3b7c16f82e31dba3b8c1209137026e1efc8558ed4826f0de497b81bf0b6661ba099d1d1000504360018edf05c63b8c16f8edd05ca3bc41708edb016e0034773810d0f7e632c29685f90fb23bb2086c1a91dbe000c1708edb315e630a006c00305c63b8c16f8edd05ca3bc41708edb31363f72001c13d0352034403d8e8d00060034773813326520e140868edb0a760dccc3f8ee08267000c03d81a901e63b5c0068ee70266630c09e8ed300f63a340af8edf0352034489886ad0f8e20c476f81370006003477381a901a23f247ee865f1de2437c777413780060ca409b8edb027e12f40068ee7016a04f476981a901a201ec74680f3070a207429d932c827f04f476981a900f63a349948ed711ee3b7a09bc1a900f63a34086932904863b5a086c00d1dce01ec74684a11de219ac09f400d827a3b4c0d4807b093e129c7759329021a3bc2001c00300f63a3409e8ed3001a3b840af9730801b000c09e8ed300f63a3428487c5001a203c76b800f83c643a2006c3a71dc1000e76f81a901a201ec746805d027a3b4c77181eb0006434487788bd0f7e003476d83310d6d0036006813d1da63b8c0f5807b1d1a01740d480d1000622f43df800f1dca04dc01880371db208e40d480bf017601ec74680ab04f618fc01796e5078a3ba48978ee6826f04f47698ee303d601ec746805d0352034400188bd0f7e09aa007c07b1d1a00e40ce4003801a3b8c09e8ed3035202ec055808b011a000c0078edd1dd204dc76c823b2cba3b940ce87bf214e089cc438eda833b06a4068807b1d1a02ac0f6848500e24ca43714137827a3b4c77181eb0352034403d8e8d049604dc76b9329038a3b6c1988373033a0a5421c8ee4838b06a477181371dae4ca403d8e8d00060344770828523e63bba09bc07b1d1a000c09e8ed302be496a006c13d1da63b8c0f581a901a202ec03d8e8d01560ca40e28edb04ce022c046800d1dba3ba412082691dca597476c833b26523b5c0af8136867702ac0458edd0482023477481a90176597476c80891daa00340018329027a3b4c0f580d100f63a3425e80f3026e4cb413587bf21664ec429682e98bda1eb2135c07b1d1a19740d44137826e425489842699dbe099c0068329027a3b4c0d4807b1d1a09a499491171dad09a60d480d11dc209a43e38831050a1fc2134c07b090a3a32133c13d1da607ac0d480d100f63a3402e88bd0f7e20241348267090a3b92134c13d1da607ac0d4807b1d1a4ca48748ed684cf04f476981eb00f63a340d480d1017602ac6c58ee106760d1410c98f51db1086611c9306838b04f47698ee303d606a4068807b1d1a19dc194813d1da63b8c0f581a901a201ec746932d02be3b5c9948edf033a3b942108ee70e1a000c007923d24d5067601c8485228a1efc00790a704cd04f60ce85471dbe04f476d82e1033a14b40e287bf10be429c10c845b04d2005c2054219833a14b40e287bf10be3b7c09e8edb05c201ec0d490a701563bac079849f080e005c1338329234a3b820e2c07b1d1a06a406880ab03da07148aa814c838b01ec746819d0352034405d80ab1b161da42a2866100e644dc76c803905d240149838ee4827b02ac0f6813d3146053209ec19d0a8e055c0d480d100f63a348dd819d02ae3b7c29681a901a201ec746885f1dc2061c13e95691dda3b647749131027a18fc20684a71de262d4abe419d815607b40aa98b9038a3b9c05581ed029e06a403d819d08b60864079419d9dbe0b8403d8e8d038a3b9c05581ed02aa053c0ce81a901a21ec20e2c0ab03da053cc3a80ab03da05540a7819d02ae0ca40d480d1018201ec7468d8b038a4ca476b81a51dbe0d0c1a08347067a3b6c77183cf05c2079431f9898838b01ec25e80ab03da053c0d498bb01e506a60e28ee7096e13942078eeb038a3b9c035884b1db63b7c03d8e8d03da09ac76981eb1dc64c6c90d8edd1de21bf40d4854f224106a60e28ee700f63a3476f884b1db613941358ed303d63b8c0d481ed00d6486c77887c31dde103c77586fd26363b7417098f70a121f1c41898a51dc20a2c76c426b8906103c77581a9038a3b9c76f884b1db60b8403d8e8d015607b40aa814f0652055c28487bf214e099c13580070c7e59948f08ee90fe63b92284c07b1d1a3b1c76f4483838a3b9c20d85091dc6103c77581a9038a3b9c035807b1d1a3b7c4258edb31ee07b4332853b24363bb49968ef10f8644dc7778423090519960e285478a963b9a284c4e5038a3b9c0f5866489cb103c77581a9038a3b9c0358edf10963b6c170807b1d1a63dc0f685471dba13947728039090a45143e3808d10623ba425880cf05ee45bc77844e58a8e3b740d481c51dce01ac76f884b1db60b8403d8e8d31ee01740f684e521a2023477484b1019e0bdc77887090c7e1422384c1c51dce212c76d84230b02191c777454783523b7c4258edb05c201ec74698f700ba022c86884e580f63a3476f884b1db6103c77590eb090a3b940e28ee70842151a242c0393151103e0d481c51dce01ac76f884b1db60b8403d8e8d31ee01740f684ab09ca033c17b8edd0116121486890eb081d121627281c51dce01ac25581ed019e0bf477182f71dba212c76d81e903ca213c76a8ed722d6424c24244e59de207147738edf10963b6c03d8e8d31ee) (q (ReplayFast.packedGroup 6 0x51b240ec7210a29206e20d93d88fe72e645c484c116a91eb6a2f87ad0aca159c67147f180d20beca9547d9b022604a3e1c4b326751ec63c383b08f5b517c68f945f0ac633aa386c2f1231d1c2664f838718051b8e646838717d91ade65a8387183119a63348af715a6155457046ad83f257ea33bd39b0cee3c5c0b48eac8cef058c0ae8e9c8cd319a4b128aca8cd31584a56466595722af42b08ac486af1cdc39f83568cc31e8c970465d85ca463a310c79d0761142604382df057e42da241c67d0c06239a10cc06904310cf69f48eba84d70c5c19d424187da5eba0b7c7370e721d94135824102de0cf4241850906760e2c5f945098c42154c2af89ef2fc1120e19e87370e721d940b7833b048209ac2418b770a12154c2af89ef14ed120e13587370e721d94120816f06760cf424185bd1072154c2af89ef0a460f941fa8ae52d820aac1c1837d034e5852310c4ef2c89142682d8739078713bca6f433d8eca2f9c3b287370e7205bc12087490e5a0f0c47c833d071a0df4157955c878716f43b987710aa6148c1c583f316d63464ba886831a390cf60b7826b1fa61d243ca86dd0eca0e2c51f8b6a82df1d940b78621190d05be120833d04d61d2439b863f0786142455681350abe3f4447d8903118620dc3fd816f07ae0fcc64d865d0c5a4ccc33d8c9f0dce5e1232ec24b0c7e1cdc3a4826b067a09041e18509155a04d42af8fd111f620dc48187fb02de0fd41f288f9107e16f434b865d0a4a10ec5db830f30420cda0b7d7c5022205b40b78bb701b60c3c9ad832726b20bb41178037248919761e182410a120cf455681350abe3f4448187fb10720444091816f005e01b413882948a13090439b89ea8787090419e826b0e6e0e3c20797e513de154ca62432d8fce046a120c7650e721cdc332833b0a8e1cdc39c876504d60cf412085090cca0cec33085b30cba1d2439a855709d6416c47d88f91fa6224c82a87bd0a6214cc1c783930722129c196813511e22ab41e1821b13be018c2ab905b11f6222c31f94e70812433c8689735307603441eb81110c7218d40ee8051262119863308c9a8ccb1d942e7465d8482199432e868d1a6119763b287390e6e0cec32e46658eca590a32ec2410cba1a2c330c38717fd1976120868b1935142612087651a320714b0c440d8d960ad49c6922a84831d943a4824111f61dcc3b886831f9e103467195c72c4910363a487730aae3f44ae38aca84830cf41358765081a0904284838f0cba155ca62465d8a121d9431046578d1e5cda310c38717cd14263b2826b081a0904454888b0a1218845b58c871a261cd439c82af04ce53e41c146219116142413587390aae13ac82d862116ee537c59d46218aae222c1c288a904d61ce424184eb192231ac2fcd4590b2e0f5c22996a88a131d9439c87370a120e1419d837318d5142619d8c86848322a46718b5d0bf233bc2848c7b0e7209041c6929e84831cd439c942d0d0633e436a82af048117e639c87370676151e63d8509870e2f62207c38f062a04d42af9358881b0e2c5ec840d071609ac3b2873917ce2f242ab84eb20b60dcc5f9838929be2eda206c88b0eca0e2c5f3838517b10cf63b3833d0a110e162ab9518867b1d9c1c28c4b04d6103488788fb1152222c3b28c3b0a8e30c42ab951918521d9c61886cf067a103caed8c44881f1b3c3b38765187630c4275833d081e5aa22a7c38d2859151e3b3876518761cdc4f58a9f0abe09ac39c8ba5070e3084241ca3f055e1b741be838d1fad0f3e1eb9734870b09ac206910f11f6222c3b3876518761cd4a73868b18520f3c1c28c30881b1d9c39a867b081a120c625838587e60e12241c76709061426595838b174913962de852508665f12241c7670d06313c206845b8daa1e841e8440d8cf61d9c3b28c3b04d61cd4618855720b623ec44583cf1852539c6258683081a313a207d6391889103626b8c28879f13ac2ab851307ae0f6462583858d9618d21b9c6cd067b1d9439b91c103660cf21aac389176d0d16b41819a84d7301c39b87390eca09ac1c38ca306770cecb3f433dafba175a19dd6f32b5d09ae39b87651a420cec396826b11f6222c19e834106aa35241a28c070716296c5c543559aa234cc3b28d210e9209ac6038737067623ec445838b0d062e2c1aa8cfd20de4064c1d8af907b2044410d92a919990d5660387370eca34843b38c5107162e2c69984ef0e9209ac47c830f0f5e0d1447d88370e6a5f140888123024e0e1c193815115f2328c3108135254e195c7a643459a661d94690826b180e1cdc19d88fb11160cf446183d728b233f41a28d5107e635241c586830c5a2e2c1259461068f0e1c65143458e5a0d0636492c4867b1e3c2df85bd199a33f480c83d707b24e146a4433b8aae157c67e89eb15f109ae3b28d210ece314439b826b1f9a154c2ab89ef19f909ae7e88af884d307fc2eb42678d9e0abc362424388c648b2120c6c50706114cabd42218db65af20f6c73d0e6a0d520e2c6d904ba4fc20d4c93d27d5067617e933c8307019421d96c0827f03840c1413d8f120772099c0532dc9043637a84b50d8902ae04f96f880f7117c006c6cd24d1000e055832902663b6c03d8e8d021a000c0d48edf01e60b9416f800d1de23b7477382211f92638433d866927a63ba2055c1331db604f4769807b1d1a) (ReplayFast.packedGroup 6 0x1b4c92451f18c1a55fa8f2c23f2f2138aebff8e2aa3c300ccbd951dd8b165fb28e8c4a92525473e36a82daa3971b2c91551bb8d925f02779c0871de5420e0fa9082860f038418351ad80ca5ca28d4c31b2da134563aa966c95af2b5c68a518d81ba49e275ec15d1d7913762db84dca26716dc899445d8b6211728c4c3192ae93cd679a82988d5b16a4356505980aa4162104c0d5041145fe0f397a8a2fb08541d74fad857e5eaa417c22f279243bc416881f10d2193417784a70496099420e8fad22fa3c2420483c11f6e121c417517d845e4f24177907b1f3520be7cd829101ca1bf441795b88c2b04ac0918614a2eb110c21e9362a2c30f642b097e2a2bf16f4093858525f545762ef8597097a114cc3351578d2e5c9a8aad4d10ee9454e301960b0cfa53bc42851418daa0f42827c5bd209d44c62ad97cca25f180c30495c4a0871e74821512b843e0eda891c38f29c9448634c93f8a2231e84368869b2fe93fd6b9b8ff510d544163a2937c947704d451d50fba22250c287cc4eb0e9e15843b98a1b11f623e4481888b112622ecc1d90190a6613cc2ef804303c6056408c80e30fce46a287ac45123c2113a51dc38f062a28ea879c4f913d543c636e94bca1d304a41fa85269d271a8474950e78db6028c16d50e58b12251a871c315208d21c63518870a1a70f94291503b8b7240ea863c4ed2c0d42f63d19104a1771b7c7ec50b187de1a8ca5a50af84ee5412855d6fd05b542963ca88e30e09424e3a293f6a11b157cb38508b87b25cd2843ceeb1f920df27c9cf931e1a0afc7cf4f619ec23d2c0af8ed0a0f70b1c06b90aea0c31d942a85035a2da053280bc1e51219172e2e584670b9a033a80ac5b30372568a7fac4af2c7e4b2c078819c9fe318341f792fe9fcf33b42b28ae29fbb180ca6d976728653f3636286bf1e9b0bdc37a44838dbe120a795c5bb0a453c5e2a880fd2d0d3bc609a83369ddf1a849fc4eed9eb23cfc0af8ec49dd70be413d4ee98dbe239a773c60310a13b96adc819a9dc71b347f34edb872e0c5c9674b43870e2d0a112c225076d09b6365826c96bf154c5af85610d56176cbbc855516e63b6c597814927053b6e5af86ab0bb61584bbc8697172a1d6c76d98689dc3086c1db4edb8ac21a5c5ca86a3171e0da4042867b0dbe536c3018eda9daf423451c4b5f8cf6176c35586a30d2e2d94bbc8b5f16c2021476b4edb9222244c46188cf30553b5ebbc83690c061d343dc951f0496240414888d104ca194436f98689da7127c2634ebb807e0f6cbb28092937b180438f93790d811ece121873b23811e7e2b3905a8aef018c3d941ed83da19c229cc55b2861133e29f96ec86730bf40ff8ebb03b2077407f89bd24360ce43a38785099e4b2c29c92870bfe03cc0c996d68a730bf475d81ff03b2133c96590f70372438a267c3390f0a1d1c3c589bd24360bf475d81d903ba03fc25d8539099e15dca099219092e440476d96fa8aef1e1489944cf83fe09a4b2f84cf0b52513a29cc3390f0a1e2c4de921b1d76077417e81d9097615dc29c94132432428c880457783fe0bf4b2f81b9214914e639687850e8e1e2c39880ff03fe0bf425d85c1037e0de490c93b508d6540c2bb855102f20eda19cc9bd24360bf40ff8ebb03b2077407f84bb06720e940dc83770bb252143d1879f250a1d9476985390e810ce64de921b1d7607640ee80ff09760e5c4138ed704d21e8c3cf87910ece3b4c3a08339076d3b5e75d81d903ba03fc1cb96e7137a486c3b48ed70682482492f93a106920ce4b2596f10092015414b4ed79d763b5c3d090349daf1da475d81d903ba03fc1cb96e70b52209c4de921b2412497c32c865306960c642a88ed515ca3b5a76ecc1719670e1c6594ed7adae10fc0794ed582561484acc49bd85fa07fc75d81d903ba0e3425d8ed51dae3b7487b85d703720e943b493eb0aa619ec36e89bd20f6508c4d349bd937a26b276ecebb03b2077476a87a31dba48243cf870f284a17fc0c983b69dbf13ac3a7932e9dbb3aec0ec81dd0d2e3b5276bcebb0e864f94a49879e9dab01ac0348065004e3aec0ff82fd09763b5487b85d703720e943b492010f423b74a1292c50e161b4436993b308953b5603580671d7607fc25d87a31dae3b742ec8ed52e1e50fc3cf4edd83fe0bf40dc83a51db70d841db4ed98bb206e41d24ed79d7650943cf806b00d2006c07f81ff05fa12ec76b85d903720e943b3812d25de480276bc06b00d21d94b3492008f3f1e7c9044ed5a37e15dca124ed38c2a497c024870b01e514e629c84e10bfd3b1e24f92629d7716cc2dc94849d5b059c8fb4eab82ce479a74ec1652e193a4629f8eaa9d1b0fbcbe44d8b81da4e7244fc569113a227c42f880d080e02d405682088fcb03e43f24d51b152127c9fd4d1f83b2013c0eb4d1380aa01440ed4cefa4ea55a2675c10329f5338e1b28273073a5aea66cc6d5281131163c4878f2a711e7e3cf92a095cb15ec8c442d98d8a0b6425a93be9597021434b829a95731b34a0a4a5b805a0adc17b946493df186c12147b3b0c2129c3d949df807e035499081ac92af1d543c99663252a245c0ac940291ef1b3c15782d891cf130438048dd918620dc8308626916315ecb174871ae4655bc95f938d2b6d21ae3d086d50e39218e375921090a30f64312484f8c161a2caeb484b8daa)))) (q (q (ReplayFast.packedGroup 6 0x5a643a385bd12421b3c496d285035124864ad838b274a25c2460c06500d6113c34b88c10cf611241eb8751119623ec461892112b60e2c9fe8970924301ac03490e704424e3c125828b0d7629147d78f850c9a3f0a466c0c50ea2232c47d883700d601a40328027003600949fc88cd1242112c14a82990802092c131836901460e1ca7f8f93125924863a888cb11f6154c9fc88c111861a5c21c8921140e283c505838b25ce257c125946113ad24863a888cb11f61a5c46088c300d2019400d8025124224f49b1826305220da44a0495b871625b24a0c7510716247c837902512c924f64fd89f713e64b9c1c5824b12b60e1ca3089d2924319ec41b87512a9e2484125828b29fe252408a893d12812486236806900ca008c00d829106d22504096906f070e28a44f09461202923369fc80c50ea2232c47d883700d2019435182950532092c12e836929fe0e2c4af8115123d232e03580650ee21dcc33d9546818b232c52680c50496501c4d394612845232e4d3806900ca1a8c14a825d107b0e2c4bb40c5818a0d7c4e6836900d601a403280270036009430e88c114c220f434b8a43089e112c14a93f92f12100411086bb271d23060358065004a248435493eb10d65e2241eca570eb6269c187894d28524b9c51088cb09d220f4a7f8111022a284c9fc965a818b031c062806900ce019414c8291287219ec3518697049629845268a57147223047e993f7139a299c37a88cd267d4fde03480672a0a0e34bad8a66919b1b7cb8088cca1af1e241db49498f46435a4a2c94d12922544a728944a7cb15945078a1729da4f945054937a7ee24dc2ab8932a86f156480c52bb8b5e4aea4f2c9e121fe2792a19d0a70f7e49aaa17c49f080d506e2c981aca7cb01ac033941b27c9497692e973c949f53b4527542b80d60194b3c4a538ab643ea522ca5326662912a14c6830cfa295a524d3a5149150961eb84bd09054fae03480652c3d24f649e973d0af64faaa0ec3ef23e14d86447867d26c1505634b844ca82301ac0348065089e0a5426a825d2d2d50360548070a12b42548bf53618c064d82a04d4c512a1500e326864929794fee2f693dea7f315bc2bf973ca7ef15942af89fea7e715e42c4973c8f731a043dc53ef8c0657329f4c3f323e144be303912ea7cb01ac034943f2a1619ec87853d38c0619f431253d1843e5a729e3c2b507054ece02b95dc86f71d041bd97a693731d3c3a889b8844b0da41124ee5a6023b923bdc6d707f216eca21458d8d3e0fcc2c1877b0f0e1e242c653b18b7a14aa96bc7350e6e160c96b53a78e8a5654a6b53a18e8e5ac428e9058a73758b45b5855716b93bfe9cd8f0701ca3bfa9cdc0d701b23e629c1c785076d4df61c38b34872b613c0088394a6f3169425983d2860f12841834c418e9e31029adc57f26b316d429547ad9f9614a2334c7ad0cd1149e090852687bf144402183dea6ab1d049a5c50726954d36572850129d14d2e282802ea6233f0c37e8f9aa5df078c8fb522389421bf42644f518d3e4c42798c1f30bfd2076445881c9e5b099c25a92a685cf3f3c6a78d2f0aaa3432150c23305ce0a8275bceb703c2079c7984eb79ea23cb2750d7d31d6e078c75051cd8d9e186c15686c0a1c3058c8e650a19f921b027c9c2af21093e362ab96929ecf141c0874efd81124282000c2e101ba00041ff4d8b81ba4fcc93648ef8e8e488a40ac11f03a91ece02684008d673f14ba78f8683e3069c6c5806501da4d2c0f8872f0d6616cc8d742c1894253320f8c1a700ca03b46c5934b0b4a16cc9a1819d280a07c406782f90f661b043c3878b0d9e1b2440a95a32b72062411184e707320e9c2eb935505820a4cb478263005208b4b6593c707ae3d9c47787f31dfa085cbca868309822e0a6b1cd631aca19f46af4f679f2623bc77e86f91dba0e249774efd9f3a3c2c7c68f90858356e42228431087a0a34ac790e11dfa0af41608f669a2334442b18d52a1c35de44174b8f972a2e6433e8b8e9f1b036415f90e130ee1bfc7e248ef9f7e3c1c7c68f831f323ef432382bf11dd4d2e2d993430b561cec0ce86c6a687119c2d5921b0e761b1a6c5c5b301da01946c584670b56486c39d84f90a0e2ae435f86cf102a568c0c496d6a67b40348bf533b806a036c0b28070a663022c16f90d0905f3f0c7b78fbb1f5e20bc7c2532fa42600e4c0a50bfa42242fcab4532d87b2548c42853298e721cf4338532188c6003214bc26f052d4c762608706a62b15ec5a8531187de472a987c56126d535461dd8d50a60b5b1c017861b27454bee229859aa5f312d42354e9782c23a5a977ccad274a329a970c6f324d14abe214966aa52b095412d802ea52719ac26f86f48b3f13dc2cf528798ca158463552758e7a0c6ca904cb98aca32e2939cd4f0ac63432931c60d24bf1a84bef525d927a4fba92cc71908861c6a928c10731c514c62778530a4970e3c881524997d249161c38c889887325c1c38bfa98831d443a58c42825331043ae8c6282430484094802e841307841044fdd8cfa3f72572c76515c93a760f08e9ca0d30da4834414583fe0512113c2ed044d48f60719478a4571d1cab6521981ae5e7a14fc1e9053d4846251940ca41711bcc6f50e98b0a43a2858c6db216133663d08cd89b1701946c55205893e484a900c4b731b506060f78180a3e7) (q (ReplayFast.packedGroup 6 0x1e63408c0904360d8403c86eca1031d1cab391d6a08f0d8433d808530811bb68409047181d01e613b87670cf60524376812500f2066a840c67b248a09dc3b3838719564a247d5838d0dba4ca48b8505997720e2458d50478e96411a7fac3970d020d7c7e58d590e963fd457d8567208f1ef437c92dca04b19ec2b085670ab62b3456d85bd1fb73f6c7da4d579aae412c6914ff5862e4f341bf92cf1a6a069c9478d229fb718549784fcb872e0d7ca924fbba3525b727dac2772b7d3eae2ad87bc981330241c394809f530e1c65349c58f1e148a280c50113893c06276915c9dab4c447dd4d5192be26525a9c6cf055e28fcb4d8b5294ab0da452a4ceb947e2d4e37886f312be5a8c06748ed8b7e23b2533c15921212986373907894af11a435f4a4f814616fc0ec4a4d8de21bcc06744b18de24f04258926894931d1c2de92a0948b13047a24a43897a5c8251bc1ef02a528ce01d927a946316f44b9852509fa01a2514c0c70d8d288e5118a2908e211bc7804a299f5211d47824a239e0e3ed42398faa942f0b7c7ba420f82be078c8ff406980d2076a102c205210106860d281a1041e0552115c22b0bfd006e00d93a08f5b006c3d648b9803622e2509c01b2975283e00d93549417006c9a545278036149a503c01b269927fe00d93a693f7006c98249f7803641624f9c01b2529048600d812093cb006c9a149e1803649d230ac01b0c29172e00d85ca93af006cbfd49d380363fd24e6c01b1da9103600d840c8f87006c3e149c9803633aa4e2c01b28e91bb600d86ec90c7006c43140ab803602aa4e0c01b218104ce00d81329373006c98349b5803659720cec01b0339258600d89609367006cb6949b1803660c24d6c01b257d269e00d94d69347006cbb5499d80365ed2377c01b0ddd266600d97be932b006cad6498f80362d4a4c5c01b2e9121c600d887092ff006cbae497780365be24b8c01b2ded25b600d94f692cb006cb78495f803648724adc01b2d81255600d96c692a3006c8ad494d8036566a4a2c01b2b41250600d938c927b006c9ce493780364c6a499c01b24fd24b600d92b4924f006c93849238036486a067c01b019d248600d8fda805f006c017491f80363f2a48dc0c7254d23b600d80a325524d8cb54974903b520ee341883a919b1c9442848c987b2458438f872111921892465d54f296123062b2883a912316fcbb9483d805257e241dd54f29c120e6157957304cd205600d81b926ce11a4ad047b9946e59fa2d8c5b106f247022fac4bb233916c6366846304861b0c30992088b3f4fec4b941a98e82031e00d91a2818b16c48de40c386d20eba05dc8ed11cd02e6367879080d706d440a4069adfe0772033c0fd029d0196b67814e8037006c9f98946804f154c4a3402580723542011c3bb07b5006e033801b00d20194c02401b80ce01a4032829900ce01a4032829506be092c00d89cd0046009c509925d00d6019c0328069052a092c011844d004e284c1f980252f12016e3a385b50d9e4a12013c067134e142c0d494111079008e4a689a700b612f42a993f914260454a7f883b112222ec01185df1071008e2ba89251445006e1af806700ca01a414a805b004e154c9fc80b90f4617ec2ba89b90ee623e441f801b131627fc49989b5061e529c823401b80b6135400d802327f204b405d9709014a0b442fa872d0aa615d44dc877311f620dc461805b0bf6135426f87a30496019c0358069076a17d41c6872f0e8a19d406180c513322674c018a38818b53fc08a894481734fe42a9835f097a20e405c85de818726cc4e0951d138902e645a88b7111623f43b987210ea225fc49395531369009e0d4806b00ca1134034829506be009c00d84d5017210043a286330bcd02e6a1587a300d6019422683d700d20a5412580250e8e0fcc2da9789125a47d4035806904464e7c19c867318ba291487f8a4f1491019e02d843f00ce01944ca867b00b61ee406284350d5202e40d4877111f622a444580c701861e8c11183b5071a50b42cf88c125561762460c22300ce0194011801b025a24dc74f94088b3f16e4111859f0b82254450b8a3127ca431a3dcc35f129206a2062c05b097a1aa434b86a314c2295c52697c314cd02e63a8874d0d2e271202dc0c50046006c46087b906be25fc3a888cb11f2240c7e988931176247c1b4855327f2248c09688cd10721d4448d806700ca016c4d690550f2617842ef8393298602e474d491f80d60194224844f07ae1a8c34b8999274a2672466c7510aa64fe42ba898b2cde263a3dcc06900ca0a6414894390d461a5c12589a313321ee44ce48c1818a2304034806700ca23341af950505320a441cb86a30d2e092c1c389e4919b23340348065123e4fe44da892105320a44a1c86a30d2e092c4e489c10f722712490c06900ca0da4493811512420a54435824b04ba272439189c092430a2c1c394611361247e03580650892113c1eb86a30d2e27049d289c4919b23341af8954919b01a4032801b004a0a6414886a304c52306062806b00ca233422786a300ca01ac227867b08920f5c3a888cb11f6230449083ed0b7e247c87386db04960a2c4968a33129246fca988a06923f01a4032801b004a098c14883690716257c2b2891e92430194035844f0d2e11241eb892091830194035844f0d2e11241eb88c11243) (ReplayFast.packedGroup 6 0x4fe62da939ea7b35954b2c434586d2086c1a251a3817a468a112c21b2e26066c0529301044a1e24ad14d619aba19fc6b0415182a2418c27e947e9a57349433f8d2a92d3602457e41fba98e07ec4b44f8dad4a1d02427c25f109d13763d1822909b930c67c68ce90aca2b7a54ed3d90ac2159c54e4c2f985e4fe46184c2f8ac2156c6174c5b80f2315433f8c5a940f15842ab8be68c2f1d9420d867b1162185c1f183f1005e050c50354299a02155c6925423980615845ef5411834a03f40d15409861e3092a03cc1915262fb45de840f175530ce03c8c350d0630ca9e5c2e107fd434e31193ca8a570fd402a852a82431614292858521a604829fdc41b13394fe62ab8c3aa4eb49d42b0964e83774fe40dd85aa828f15ec0a393f98e7e5bca9fbc92707694fce33f8adaa7d70ed41089048874754c41d153e58ea254f261ec74d18794f6654f856518614f363ec867f24e14f062bd968aa74f34142b28b009a9b35342b38b069a17342c2b08d4ca74354ec5ee5271b0da49c28b0c29b0532518c17d82f922c13c662de904b273d28c69d890b514610686093858513d613f40d04bc19e322f02592cb2507120e1c587539f8eca106c2b784f71e2e4bc29cecc510ac230e282ccb3d20b14e3605f80bd043e0e94b1b41478eca106c0a35355990e157c556521d99c6213490e871c95970da4565481b8eca206a61ec74f0ea230f2307c3f90c1d3b961b48ee4a69b59d45964f1587163c52772c5bd2096049c10d81dd1dca075a96ad2d5163d4d2e5d7838b16614d0e81d90fd2e112e7ea2c8bf8964b2e7c1c58b24a6531ca431193f4967b0e1c1c58b3ca63703f4c58531583fa1742988c05100aa07724b6c96d03b94c1e3ec868125a54afe14d833f05294a5633d89e187e6472a3bdc38b16e1183e2de867b0dae1decbe481230c1d18e62bf93730c7213ec27e92ce881b16f4c1c407980f219ec8e5948f04be1b2cab7860d2fbe103494a868113c24afa94ac0790cf64a5295fcb1d07ce0e2495f8bbaa52b472ca47825f0d9655bc30697df252a103458f83e707122ef495fc39712ed278695f8078881b103434080790cf60e2c1c3860d0d965f7cab792bf167e21c44f081b52a4d4afe33d86cb0c1a472c3a2876704ee4f641e292bf06be46a2982c1150aca1ca2206c0790cf61834bef929500f219ec1c5838716824adca9481b508194b561c48bbca5a7603467c856715a14b3e12f8257005d4afe33d93f12ade097c01747298ee623ec44588370e520c9a4e2c39d06a518f608196fa8c7318e431e873b13891c2605f80cd09cd183e33d860f0e8a18d439d87350e114a5694a8078a56b02141b2829aa5431d1430696c2a52b19ec1af9781218258fa4a0c67b128226b431a46e98dd24ef2293c3f30b0a149a93fcc770ab631ea93accfd0ab633b26abc7a1071a55e47eb45278cf6183c31a873b0c22149a22ec45d0bad339e1c58c1499cb355cbfc8ce4959f49d4673855f159d49d62b2855715b949c65788561159949761f2895aa48b16b43c8521b872e59028b8c01d014901e603c9171243619ec3d0924524931b2438e524586be1e8490ec9d7076d486eb208078a2e301e433d917121824b4a8dfd32306a545c61af9170a34708442d981b3272545c603c867b22c31e843d88718a2b702f4af750fb8d921b9c38b50c1873e0e748245091843e075a840c74709f21d02834c747123e26ca824c4d309c6033a823d2d5122140961eb90188747594c67a43a187420e8c0674fe7ad6a175a30ac5bd0e7618542924d3d8e76150c3374d1daf961492671c78f0f121c62384c9f70a511b8e7f383598aae157c56a4249849234842b38ae28493156cb24421589f242020f6c1ff019d01e61ac81ed00f21a0c33f82152ffe341c2b784f70ed21a0c33f85bd2b1e5a041f283f5070e256c6568249256d08561ac80790cfe1a0c0f68215160635843a5968120de0e1c69e87bb195908561af867b029215ec0428ce320d22d4410a80cf082e249c824435986b207b2115c9210456033a0f6cc0900f219fc34181ed1a56352c6b0835f25120e342ad90fb0d6f08041d741ed80f21adc341835f04ee3f2c33d86e303da1c2235bc0790d063f2c35b4af5a04a34742af8af4a04b159c2ad8ade9f530e1c64f4f678b5a17fc2e289209aaf157c2ab8acc80f3302403c4d5586c22522604c35f129101e603c8d450d02350c5ff8fcb070e326a320c1b71ecd01e603c8c0b181235543a6864115fa355c3b48fa91a025ffc2de84f70ade563c1fa83e512b60e1c12492b7194d3ea61c3906f194e1eec69b4d5780f234946ab8fa88c8301e432085610ab634048258d248c8302141b28079043635747fa8d010c824c546924641843619046ab8ca69feb0214093858530011906188874d09d63fd4097819b022228b44448fd32e8a1904a0b4ff5acc614cc32088989aaf0c5c6ab837f1aba3f6e1c692889aaf069c0dc928f1a6d302603c8c0b1f963ea258dc5bd0cf63f6a03ccff50d02302403c83598cf6184c7da407980f23fd4924963d204a09dc3b3835f0cf61d3c6ab8bb9181e0e2458d97b113e60c6cb568359071a03f49f18a0d098208049548bca83db1d9c94481ed1f55355e13b876706be19ec1c38cab0f7a53140f6c6dd071a07b2376c123005d01e67fa86810eda01e42ad90471aad))) (q (ReplayFast.packedGroup 6 0x1b3c15792a72abe29340865533a82e54cc968566997b259a454656e3871a1b74b9956df980623245ef56d38d9e5a2aaeec38b2bb95b462b396caad9f2a4c23d8a8c8de72f341ec8bdc8b93573437985c92d795b2e26092d0ad9316f427c91a303725b6a524c7a11491232e46488cb0ea23142aeecb8b16ae23245b348cd87b223325b0ca7f16622d5c5b385652bb928e63168a392742342c88788fb071623742888b60a2e35aec4af9170a9f7180ca7d56c786860a6a79bc15b1e6d281636e8a048dd3183436586c50dd25012b61c6dd1fb15b062bf962e935b1cec4d697c4ad7b24848c2553f8ed254faaaac5bd003a04ac03453ad8b7a55528b8d6e722e24eb2b5dc2230b724e4ab5ac35f05212d4610d836116a15a961cb92b7056a26c2b51c2112ed15a76adc8344ad330fdc1f38976ad2f0e2c5965075819241d2b4ac11f03ad5a4e0da95dead230e245da568f8d961d14b4f4ccd8ac23332b45d71d0b960aa416a5683870e2ce2b3cc3e712e12e7e5cf8bdeaceb2c4c1c48bb086ab0d5458c567197be4dac5fc512397a62e845d89123179959be0fc80ceacdb1d944d3566b88a659aaabec5612af9295e04c809d149a295ab35c6dd200149163d19244acd31594465565d8cf6523ab2cc68f21f557a605e95e8a9e30264a7842d9855a0b62b2ac65b2eb14f9e4a8844e94eb29d49f356538da21a6ca36559d817a5672b27c54b0891592e22f80cea787010c9e14d139a26568a44cc75d1131592645a847aac8b159cb6f4b4996962d24ad48a70999715945564cc1999633042b18ac4ac4b327c6388ca71192320263bcc771076319a9aad62526a958ce5b28b730aaa2e22b17c9210bfd546ea8d8d02ac5b1cec35f4899913256a2b12c5670ab62aaab10d049299d29d6b1085670ab629d2b10ca770abe2daa921cb4b11962d6a7c8cf911e523d247c38ecf24863e92b0fc67b239502ee05d983ea0bb160c82e50f5ad2a43d2b0ccb5f171158562e48920aa9b5664066954caaeb09bc139959899bb55d466e43d587aa00ba799cd030ac6351a78dd2bb087225ca75cc3f525753a6e74d8f1b1d72056c799553faa7e0dfaa45c5912915583e43186c087ab282c1ea4a5b818e296c0174a57818e295c01756078e6e57ee21e8522a7fb0f5c9fe55f98c061942a7cc4bb1f995206a7c849298a731543408c52a4ff49fc2ab8561190d0b4ea4082d2abdf159c6a555dd8ea2232aaedd4c30f79575e34886e72b9b184cae144958b7e118c24a85caab972b1c56a88c915f157163b993070ee14fee34b93fa986333943418c30ab7f30c4b4855b7add2075aad8c4bb0bb116ee2dd91bcab5f06e42d9850508d216aaacac61914b7296caca55ad817e030437a43d588d20f52ad0c3cd08223f32acdc3d5082210547e6553baffa34326b1c6cd245a54ec35f4d599ab2358a6b0c67d16112c163ec8b049ab3358434086831ab1566615b810ca0e70be483951bfa37e0ebaacbc447051a1122acac461245955feb6d85ce882715bc1f28413089955f62b28af8aaf71ad41c15579887610e414c4d119a222c32939d273161155d61ec8d0ca0bf032482f55738976033aab8cc5d0ee155b684c9176a43b1e8490e50bf88e642fa7bbd1e10f8e20c418492191eed557630985019f161404017554da77a3f32915c6132455338e3d08ce31a4b0edc4eb83b0881f329c6ae8afd18aa103c6925547aa520e5ca9fd6ed06a554f67c281631e7d3ecea9e86470c923ecaa9ecf7f0c8a3e22086c10d0d8154ee17b82b6aa73031c36041fb83f60ecaa98c0350066000aa95c2991dd60ec2106c0db0419549e117907b303942a606690a8aa4b07fc13480cd0749548e7e99632aa4303c4273551da7ae56a2996c6ab11d5308633e8603265918e635183f30c7119e63a7874b2c41185630a8678983f307c6108c23119230725d1cba3174a23245d05519871e4cfa466c8cd2e99542e2ab88caaa0b09843d654fb89da54fa503ca0717aa156c5ec54f9acca1122a7bc7c710620c2a9f8d2cf27e153be5438561151953ae57984c1158126b60958123135953a609189f2a9c30f5c2e154df9f920a42a6bd0490e39299e0718a66a0c7054c98090632e3153460668926a46b034c91a4fb58d2e3ed269ec7651a7923262b088c8a447039491141298e9e04a2298c7550a613eb60698faca42b038c90a4ec781b63b1aa66c68b2b95206e345881aa0771e8c81d463d8a3a18f2425c6a910954b5e34f92d6a98f1e74b075251869649424e6c51b139941ee170907a85b30b64360462186c61882284c49d30ad07de06b8508826f07dc09b4183809a060aa5dc4bb318d0b0617282c0a46b00fc91a45cb89fe172aa5ac03919dd496e01b925a8fcb05a43f254b181c262fa696c0e12f592b3e5678d2ca95b03a4bed5215893e48529a9c4b326a5529ea5385570aca2aaaa53caa90abe31daa45c6691f8151fe02b8400a8f324b40eb54778eca106c27b856f2d0d51d60428344a8c7154c2ff8668a8871a5cc1b844aa883086c035543f97be0e1c640543b87120e2c5de537da6fa2c541c48bb2a6fb0e2c9be45c78f4615d481d85c709c2257c85e42d3995a19fc6534225868a16fc11242ab8b7a15bc978958f1a3a048c1f2894d13e600bc1558383038e0b4aa1cd36b0bc2460c99a508d946e4232a15c4032a99) (q (ReplayFast.packedGroup 6 0x5bc3b5454fa21e23e47e988fb11863ea4102c6cf28c20abc10283338b7a51841578f93253e20e412d825507020c7c4da81c70f590c56268972b022e16f488788f91fa623ec461874b0262300c5e486cf062a51841578f930496096c12a93330c4e0f5c4de87ad071a55da18acc03174a443c47c883f0e962edcb72838f062a5dd436e833318020994309816f23550bfe1b4821b010a0edcc0087870222502412588dc822f045c098854f221e23e47e982efab825cca102c24b071a26f43134117840a04c4b9584d105de045c17f85670ac20e1c554411785fe443c48188bb11f220fc47d88a911161d2c30e83872c4a307c187927d08f6319455389d5022e04547f98c6911ba31dc180c24b2da50bfeb7b8c6a840b443c47c8fd311f622a4461874b02625cac26896df05de0814a3082af0d9e092cb4d933325ce189c37986010e4a26f451f8a05071a29345a681b307010bbe1b4821b0a9e0eba102c74b2abe08142b394ee840b5b7c3a5955f174608145e18bb1224643e49b78613178a1b74a8b4205a33e443a098d72b09a20c041c686e52696585c3a8877111f6240447c89030f6e20fc45d95dd1dca0bfc1c5830f2b6625ec5cd897d16ae29fc19a88e709824c742b3813129860bbc10285e28dcb153c180c83b0b7a0c04093904b2d3a4eb2180d72b09a2291c9a587510ee223ec48089030f6e22ecb0b82ff07162e6c5ab8a7f0982159c2ef42ff91862f4c4d789ab16462a5c60c931d0ace239cc1f82ff06020b14a6182030fbe4b9c3724a4790761db4b9584d1148e20545998b27168229d41c595a4964f20548878903117623e4449972b168e0e2c5a08b6108f62d245934b6194f62cb45be8d1516e12d1e40a910f120622ec47c88932e562d045a38bc717422a1468a8bc4968f5b3c23d934d17f234545f64b418b7a13dca48856f1a3a0f943d5c7ab12ed2cce2de876d1682154c599838b14ea13dc5a385229667154c2de95a709ee2ccc2914b41a21e23e444985bd16820e2c5bb8a77165634545b59491168f4e7c1eb93a517092d0688788f9112616f45d28a8d17e634545f3949116674e7c1eb9646902b16f40dc881502564ecc95d4a47948e0d542b38b3306aa443c48087b72e4659d2599c38b070e29ba538d5a7273e2a42523c355148e0e2c1c38b332d962d02523c3552cea2c94523906b1621291eb65943a90775cac2688c8528ce2d843a5910f120622ec5c3883b148e2d845c38b4714e12e1e3a5876d2ef20e2cb894a7196c229c42e74b47837216cc5144a718e9620ec88788fb11162e1c1c5924325a22d1c2e183d926da29c25a3cb6309822d1a5c3d10f11f23f4cb6f92d1282e1304a7686dd2e3a2f325a6ca8b17ae23045e3483baabe0e2c5a68b5d10762e1aaafd66917913216642946786d25d4a642c4d116c21344642876d17253216b9584d119092d865b0838b2e2d3216642835528ce0e241c396fea8cf1874b1284c1224f2ccc1c58bb0990b4b441aa4a31add2053418f837e94530dfc18f95f289a3134402d84d1217a5cac5188399145128c652a90bd071a50b4b868387190a2ada514c6cf2d420abc399872f2d36557a2cfd12728ce075a268c7a31452171cb8583d10afe167c81d965f09a25a34b5d459f8b3e06e4ad7936702562534abd4a29a17a42a4b85857f207607fc2709171126e5aec5188923036e16a40958a28ae1742f41c68a55285a5c2cb86572b94925caa9c6c6d5271a0abcb4d572bae561e84ae38e590d524924b9b84e30dba1bac43193eb071a0e6c7ec97172b960e1c642cc75118232125c9d77907160e245c9572b8d921e843548e5920f21c7436e86eb27d60e347ec95ddabba5c5a9f5c7a127d5537e3008f2c97272edc2b08bb2932b13b450247af908a15fc22e47ab856a2652302c67f0d062e4cb4041178e9615842769335261e48fca1c94590f5e03e408b83bd100618143d5540986d2021416a8acb29bd028605083f127212816a0b8a050b2d117636684f9242e0fb48e081f908b943c68788ab88caf1b9c32b50e98622502272cc6c91cb115ce34789d288271d1c27b84130ae61d9480290e9005d5ca63e080748a2f0f6428b49b38c2626ca7dac6131f695c9e36480c905ea583a915d22b25a551de33f868317265fda629c07918a548ae2a98af509ee4dc4a3b810724555c8e2b38a932b4e130447395890dba2a44b8ec6132a2d5c6660c8c1514c31b245304b4d87162d32530c69114c133366668cc2ae2f301c5f188c917a55c4ea778cb90ace59a2b87c4bd2d5b1aa443550afa15e5ab4c5842298d2e5ec20fdc22906d21e8c042858b03f541b61ec906cae1b2a5c5f188c117a55c2e1c58b60a5af48241da502f97da2eac8178a92a5270bec94943559e3e0d522ddc7470b7504a629681288b1b4b5c2c6422586d20892155c4f70555273609189cca8f316e4a3c529389724a4a284c3bd0a114d0e3d1934296372c6c78c57018eaa4f8a4f2c0c113c9277e0f089de83070f940c1516186d21aa40429160a2fb0da48be56dfadbe2f3ab7fcb191626232458a56f98ab611ea635c38718d55bde88788fb119a0e1c63d504f84ce3cb423548cd9186233233cc1570436413c8258679034e2fc43b8928f0ab6240c5fe88bb19b25bce23d8c18ade31b74ae656e5a21e24043db88e71fb22edc1c78ba4aabf) (ReplayFast.packedGroup 6 0x4bd4a3a407f80fe045c46585bb8f4616ea465c11700fe485c465497b88c2566a468c4152b41232e08b807f08bb11742e747f1923e06a23b5c0830ed51bce1c38b3e8da703fcb7d407f822e01fc36984cd843e08449c782a9019e117c26682208da7045c03f80a30b7e0764312811700fe028c2df86db0ce70b6c1d783692df91896880938e8a9f1b4c3d0902c892f293431240c3824a584a03fc54f0ce6045c36685bf0c3a030c03f821b0de61fc439786190c3646bc4bb83f1092d1fc610f82110c4a29343f883a7305a232a3f8c211043e1894468821b042228c410f8a4d0d9a16fc465846108be1fc435d8d510702027c0e0807d07e23e448cc843f0931232e36685bf245a0ad44cc8fc930ce5e2446548d184221b342df83ad237a1ccc9dc837f13321aec0e1937a80ff030c08b86cd0b7e187403f873d205a186c309908710760ea4468897b2622098a4bdc0850521234636685bf107640b41d4861b11a20a44149843d010617d422f895e91a33bd4b7e48cb85220a4c21e85f49077186c30c80ab12ee125c02b945c8beb110c24944978c36186439e86cd0b7e0df405586bd092d0bd6231967e80ff030c2fa807f073645f203fc5f506d2030c3b6854f022e01fc042876b0c4a1b745268c5d1fc20bd41c598691fb21f7e1c683ae85eb1dc448088d105e91dae04d94be85eb189436e8a4d274228e4301982480ff17d408b82f5013601fca5f42f58ce6030c2fa876b0a9e1dd447c8369022e04f431286dd149a0bd41d7838d1fb24d2c5c08b9729f62d9a3b5c54f0eea24043db88fb11160da408b813d0d9a16fc1c5876b017e030404d903300fe25b403583af01e604440929101097a59c4b9095388ed71dd447d86cd0c4a1b7452683af071a257cc168fd9095e59dca7098668beb030c08b85bf0bea0e6c0d88a288de71db4bbc838b0dcb53bc2b2856717b117d608b854f018604f42fa46258d9a4c6435f82b32c9517d636685d521ee608a09ec5bf08c62ae40dc81bb0be9030e09e80c285eb2c8c58e94ed163d04f610d82010eda153c5c98775120622ec2f083548187045c061813d06d20bd4300861b0c263174775877111f6230c31380852cf504f608b86cd05ea1b9481640c3822e0ed431280bd0136030c09e4625876a189406186e58eda153c339861318ba1dc447d81170b7e1bcc39d846323825adc0db813d013e031a312c1170a9e030c3b686250b7e118c55c82431ac622e401481f92be518965c985bf0eea23ec44588a90c4a1dd447d88a9111616fc37283890ed51bce5c987df0de62c8c58f8b0f16225dd458e47df9152222c312c38b0c491dae58a90c7162d1bce454888b07121b965d990c7176919e6b488b16827b16fc09e81d901fe5bec9c881be8ce7135c08b4625870e2ce48638b348a9f045c2df86250a9d19962df862581461b6c2d8c22314aa42aa2a7c1170a9e154c26a903a8a9f153c11187a3022e16fc3668fe90c4a1dd447d888b11520e2c33290bd071a16c4a168b67218e2e02332c7a30d9a40b417a90bc8c4b1e8c08b86cd1fd240b42a782230b7e52943b788fb111622a485e838d05ea50b42d88be3218e2ff217ac1ff074a0bd417e93188a9f045c26dc22309b61b4ca3790bd1246026c19c44d18d9e413c03482cd0d8a1b0425a83d2868f2b0c08a8cbe85df1b3ca1f8d0f1e5a0abc1778321ad36257a18ac38d10290bfe3b68cb90cc908161eb949082df59146658c7a82630da4770411789a204c408b816f040a0c5417f8ccc862b16f47fa8249273e52441eb93a51a990bfe2a9939d0ea21dc447d82ff2b96159c4608cfc840b2f4cb8b8c070cf2159c54b416f822e04c43ba88fb118605bc1028bd3070e0c5463a420582de04c4102877511f6230c18a4205ae561344098811702de08141908775120622ec23d972b09a2045c1a3820486431dd447d88c3070e32d418ac6cf28c20abc199824b2d36257ca6f8626840b1dd448188bb2de6301a0b7d72b09a21dd447d811702625c5c0b78cdf070e31d466188c30d9e5184157824b2d364b9c31388dd19b6180408a8a3f1e5a572c526895f22f905be3ba89031176232c687847b19f9045e098972b09a2045c0b783150ace156c7fa820515762a141558387154d08167fa85670b7a443c47c8fd312021edc47d88c306420e1c2a784c12b1208149aa8f191561153e55982ab15e90c862b38a931dd229c218ac131221e23ec08b88f91fa6230c1028321221e240c45d816f062a23e43a5847b022e16f4449883f1fea153c1878387154e53b46378697273e319c7d581350dba0cdc29b8265080619ca2a7c38718390c86098910f11f6240c45d816f062a23e47e9847b022e230c5d0820520d62ec218ad72b0262443c47d816f022e240c45d88f91fa6230caed8ff5062a08141c3910f11f2224c41f88fb11861d2c8748c2515660c846469289026a0e4c1c883370a6e407c80e940301c6589a190cf1929224ff46564315ae56443c47d88c30262045c47c8fd3040a2eac8358bbc82df5cac2688131022e0c542a7910f11f23f4c47d88c3040a443c47d88c30e9605bc125825b04aa4ccc1eb832082df1b3c1e885bd0e8e04ec16a809d055a247c19083d707ca060c312895b005e180421c829b052a0eb47e493cf02de1d02190c91f0b7a1d1c3b685292922048c06383210e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7414b846708d2033c017826f17090a5e2de839f15ca06dc3a3834105a648243c386c7076e28c40e08296970b1d1c2de83412256020c3c38b8497371cecba38b93adda5b6a5c3c3f1013e4e424bdc6cd12f52e160868a3105212e060958eb896fb1cec39f8fba96e35bb40fe8b3296c74aec0958123018e0f525b0c4ef24812d5e60b867d18252d0e5a18b2107122efa5a1c38b16852d360428b108187086c0614b49a08e525a5a3c317253d1a463b382770d212d0622995929673436c9e94b35980a528c5f04b338b5e2b92593c78907652c562d585d096231a5cc204ae589f25b6a53ac2772a6d29c6546847b15090a5e4b992bb1e360fd41f2843b052e00ba523c05504c528c6ab383329347293498c46918d225db24cbc6c92c1d2656a59802291df09bc12a829289a3052457284ff06ae521469e42d98d9e16f4093958d21e627ac1fa83e50e7613f448f84d105b123b604e9554904f218cb10481584ee1d9c85746d3810a15ec5a84665872e265a30bc26f0c0a581c148460580520c6413796dc8b9349744d145b18b7208748c045378d9a0fec1f487aa88c31b3423083e330cd0fa636683e908c2619a278c0a30b7e4aa436981d88963184c25844db8c261a5c258ca4d2b850e162df809f2981026e3668fff0d7e48b404d88b8868f06d41c143338476098a177c73b018e06dc8e042d3a9f21afa155d11b23c104f617a873b027908ae23083e30c32579208bd57d2b6901fe26c90648097012c72c804b00fe045cb50873100b6088c2dc861d14aa42f44a4859f0456154cb2b9371186108ae025811700fe1a0c26d8a55217a16e4367805b0b620264b4287a3257219ec11585c90962257ca03838719022acca4f8c8c84571a0c3b6861d19a25a04bfe88ef12d1045e0258e590c3a01fc02584db14aa088c2dc87a3022e154c81d84ad09c25aec0fc822b076a24dc17e839922e2209c2e081b70b5230c43638d1d018d045e26d804b00fe088c3d1867b0c0a172430981170afe40ec25684e12d7607e42ec83b5149a24dca4d41178d06185c5e78bdf1832422c5f6404b80fe19fc341867b0cca012c3d091412e6e4e3436e86e710c60844b1b838d073604c43ec88148097199403f867f0d06187402588ed0cf6086c2a986cf28120da40428ff504aa096c0d19411075e0a647e780c71dd645a48ab826723a23e4a025c11700fe199426d86832d0a1dcc47c8fd305de16f4025968118062eac60c939f17da4a24925838d06662ef2025c5bd0d065a143b988f9107e23ec41b867f05564e7c1698c4f1f52012c19942d3ad0a0e1c1698c61187e3094944838d06650b4e3b98903117623e4449883f11f620dc187804b06662acc65a8c8d2bb64a247d59031026a294c17883930bbe13c429b833701c64a04981404b8d9e0f442de867b071a0ea4ad9826505320a4c025824b04aa53fc48f81832ad50aae33f86830eda18746a58d59070e0b4c15583331fb634aa177c77311f6222c461868305de2f3c5ef8c0307b20e14a648b9f0a262fb4180939885df1dcc47c8fd311f6222c46189950c260bbc1a383d929290d1e3b988fb11161a0c561834726510bbe34182ee932b1a0c3b6861d19a2316cbfe89690ea223be08a906c822f086c03f861d0cca1b3c26d86830cf604c4a048369010a3fd43c4824b075e0a6408b9685071a0994088877311f6222c4778bcf17be60f460148ef8ee623e441f95b30e5230ca332c07f0cfe1a0c33d86650f42571c364907914c20f4492486dd0dd61f64530904927d60e341cd88159fae32c41c397188ccb01fc33f86830c3a199440a88eda45657bc4b448158cca01fc26d86830c0a5a143b988f9112623b42de939f11de2a4c6018b1f175630645f68389251256a45de838d102a2fe2477c68314625b2478a48ed80fe1a0c33d84db0c0a5a143b988fb1116184c30b8bcf17be300c58f90f907b250ec5f68b9f299206e4ae185b3234604448488a4c8ccb01fc30e84db0d0619ec7728369010a19947e7860526ee19ce833829a8ccb136c03f86831dca086cb42877311f6222c30b8bcf17be300c58f83d928762e7c9ed94c88c2f1a0cb42877311f6222c41b88c30716085c5968b6307b24e5c33944db8d9a23b43d188ef0cca23b426d807f0d9a23b43d188ef0446185c341861d2d0a44cc618899517be2fb43b984eb11f2224c817499591da01fc30e86170d9a1e8c4778223226630c434196732c1123b630b88ed132928e631194fe91db028c36682db271e0aa426683ed2d5223b423094e8899b028c36682db0b7e1334b7e499589ae185c03f8683132a4b4c90b8af4932b01fc30e86170d065a14a3b877311f2224c4ca8b1b0f5e28c45498c0317562fb4ad48bf894635a143b988f9112658241c58b60932b1a0cb42877311f23f4c47d88a90c3a51dc30986cd14622f7c58f8c1907122ef409e899517f128c634196850ee623ec44588372d2e1a0c1c5867316c6045453d461789ba086c30b8625b066189230bd5c700fe1a0caff8a311f9e185c3024a3186d201fc34196850ee623ec44588370c3a51dcaff821b0b7e045c30b8111146219cc5ef983b17d928c6619983b187d19ce34194ff0716188c28c8b628c4b16fc05181d90db618943394a298c26125a4dec1b52d2926ae2df945d03b2047cb7348cb8d9a117c2579866822f) (q (ReplayFast.packedGroup 6 0x3b247ca8cef1f2d1c367d28fc51e163e743868f7085ff0a0451182ff1f81288e51197890c623ee42388f0a990354a464087a328253a7e16387f299030d7c6404e99ac6e3a5e10f80ce9ac707547b24665872e0c5ca9f86649aa307fc49b4cdb8dba336a69ec36b0d4e274a689c36b0e861b243538d11a43a4b12130c69d18c25e0212cc26104b200ba66fd53100e131de08b8d1092cb053c4b2814c98d71d04802810b1369318663090490f42611a630c4a923964ef42d4984318c21c448824c618192472ca478059078e183436886c1128a5f7c99c4c4580c6023425190d0987f0b84a1a4c33858e0c0a5cdc0fd079627da5bec67d07b92dc60ee81d901fe5b5a59cc6910095273603c804a83ab1aa459c833300aa01444e6823b05662dc40ea92f72c6d2dc63d08211043e31da38bc4d30e2d2ce634d823b23962c4459c82b32d3207fc8244b398d3627363d089cc96233114a7949cd8476611c15b49578d921c62477c55b2a190bd659c94da83774bac39e8266813716cc366846305ea06ec398873b0bce026a417c1a71a2520562aa84eb12ad1fc620d87651e2d1cde2a2854d20091bd6320966128951ac647d88f911523f4c50246778ec21e02320c49d08de447230bc03524f1181607290b722a20ae423695b8882300e4038910901b63d6a1cfd1f51a250d5e74f8f1306ae3af40b38ea286af3c4c74b8e9886a707ac8a2434f895e1bd210cc35f016625241af8c6b06be52bc630410386be31aa059c35f129201be03780b304325b5c08180ff06be5a8c1a4c5cf052f16ccb6d4219816601bc03e821906be5ce433485910b9e394c3b3963d04ee20543028955073e283c2d98b9a84330d7cb9c80b30b2219a4037808304320a5c1ce839f019e0d2435484d713a65884824829320ce12e4acb4349ae7219a41af8591073e173c041839d019e16cc5cd9547069201e47e0828d088610c4b8d947b105d0d262e7846705a61b3c5a142979ca608544268353075d08661af9739016616443348f271ca601bc03e826f04fe08641cb8349069e45a42e78a0b0c8206a210cc66906be16447b78f9b06523e8c1d782e3231e3c240e18f5501f20dc489240b380de01f41af82192c7a25540598a7484330d7c03780830b7a086409183570e8e08542328293237e0e7c0339747073a033c03e829711de27cc2e484110966273214bc35706be01bc2de8219237e0a5c2e74465888a57ea1abc35f00de16f410c874700fa09bc48f835706920d3c1eac12303510d5e1af83af2d4630ca10cc74700fa086413782151745086648f87ad08761492037c35f162201ba059cb710b9d01beb9c835f06520d5c1ce839f00de0f5433485911f363b3405980672daa08647a340b386be3b347cd8397073a02cc7938351006a1814935913d19bd0f561af806f05321aa41488357073e30fc03380552e8e048c2de8c3323d6173c23282550c2e0f544f9446586be0a5a10ac73716f901be1ab8397073e0e74b9c835f065245a410a86690b223e6c7668f47016608640378f5e8433037472981c1039a087c0e78f551e12033c8d7808903ce00cc24d914505ca0b7c7e186b11f1d02ce7668f9b01ba119433b80b3226e1f1c13484ad097620c476a8308842b0d5c1a7834904de1d1c10a812b02461fc210ac35706be08543a3839722d20d3c1a485bd03ae30946a697c50536358c10c421586ae0e7c10a8c3383822cce59985ce842b0d5c1d5834f072e0f44367826f06be30fc14d8215186530fe78d85ce86af0d7c1d7884d06ae5ae41a9c3532dda07bcabf435786be0ebcb9c82731a7a0d5c33485911f463e6c7668f4701ba0b8c0f58465043e07047aa96a3019e0734044849b2fae3c22232cf471d9a0ca433b8f27262e03dc9a8435786be0ebc0f98c3f06be34f4b88835704e609bc42687b1075e354414d825b1d72087c09180cf08ca401a75ccc3f06be0ebc3d8884d1a7a0d5c6a8829b04b614a41f289f312aa358e32085ce9aa30a046a681cd05b530fe1af83af109a34f41ab826f187e0a6c6a686a92e221ec40e095292ae93536ba185249a7b0d7c42683af2dda07bc0a781092afd098e014801d04c5337e7c28f9b05c23b3414880dd06060ae499c8ef52de9336e03c8fd8902b0d7c40a4cd1883605248304ccd8e425d2a665c9490cd10f5646883d4996b0fcc4d6863480df01bc88b463ba452066a308c6d90c22096431d4cb1a0a64daa656c4af1f9902ee36f80ba991b16d4b604c85851a18ea640c397076131de824871698d71b44b1f87a1073a0e7c5c24c67a3e24a8c95083e7259d2716aba89c52b3131863a291f12546183436583f707ce0fbc12b887118ce31843b382772351319eb5285ce98c355d4aa69599141603241ce884d17260d4a1fec3d722b909b6aca802f259e0ff41364c4f8c1a2ae24fcc5df13f2536a61fc2632f125592619c2631dea555238bc6c910c61c5a618d34f209930967ef9704983f4d8c11083d708a6567a5a0c3ed26c65aa425e8b4085b357fc16c4533a7ae14ca60ec73f063234742e444958d9a125247bc619036a031c4f9809d11ed2ece33e8ed68c430e5c3104ba38a4a10ec294461787ca55e44f9802f0c2e0a4a5c2c6a929ad2b962b786c70b9128c62de812b27665f12363c12b07ea5f12232c46507ca580214bcb810b7a0e7c57281b7018e) (ReplayFast.packedGroup 6 0x3b14019801b1f06127c06882010b463c3411f87cf101a220491b8f7d1e2a1314104846d08e23c6e7a98f17af4a3e0278ac01b1f0603442ed959d1e2611c47c085a91ea607841034f1381a2024a785c0e701d23b147ac823f2272006c7c180f31efe039c76280e91eb23c347bc849f01a203043e387c91062221c78584c90bb651a41348f7a9e1b14b429f8ec71e7d3c2e07980e701d208fc7848f7d1ef2006c7c186ff08723e1a784c0e91eb23de40738ec500363e0c7bf849f00c6034401c926500e218fc3df87c921d6214c4438f090dee1bf47c492091ef60794c5e920b1eea1aec7c04f0980363e0c42f92050a5a03a47ac8f79093e018c068918b09923e042ed86ad1ea602240f0813f266212962528f88847f3d6411f8ec481e710b40798ef901ce0a62079c0f31ef106d625081b481e710847be801b1f0611d40478e17018210b47c3853b0dfe10bc76280f3137217b47fd986509423e047c496650b4a49324dcc01b1f0603447c391e10dfe4c7a41ec2ab11e5169e21e8f868b4700cc036820100363e0c05e90cf21d6489cc2f81571dda05947c28f2301fa019c29692051d2a3df21a8cec5315a3d8a0a5c4251d8903be00d8f8301a21324911907f0dee3e247c386592b59006e07580ef1df23b140a5922700363e2407580f11eb20d440f283391ef513669ab82bf094b1aec7ba437983ca078c7bd8f3f0a7e05121a8c7c5101e052c0788f5901a2081a0a5c0ef1d8a03c47ac80bd02ae05ac77681651f0a3c8c29f8066803703bc76280eb1df200cc0788f5901a2006c7c2814b00e208fe0ab8eed02ca14fc98d8f228297052c7bf84a71ef20b940778ec500ba03ac77c808701e23d6406887bf047e22f40f08f528297006c2138f848037034407780eb1df203c47ac801b1efa3b14019985f02961f043e690eb02d601747bc823f1ea6078491a8fad01221f948898f811eea0ae479184a700aa3dfc35e86b5255e0cca11fc7c10f9a1efc00d8f7d1ef20b940778ec500ba03ac77c8033010e03c47ac80d1047e52c445e8f7b03c63cfc04984731f0216a48418fad06f23dd211fc4a7094a3dfc7c084d92769052e3e388311ef20b9411f401b9ef20b940778ec500ba03ac77c8033010e03c47ac80d11c2e107c7bf84a702963e14c2f87bf0f8e217ca5888bd10623dec0f081e31ea63cfc00d823f98663d8a00dc10501de03c400d81a524a65bb43b4834b0e6e26e200dc105003614b42a68545080e0ee44fb401b820a03bc07880bd24ee49441a889b9079608fc802801b0b4e20f20a5c41f1efe129c7bc82e501de3b1402e80eb1df200cc04380f11eb2034405e814b0b46444c875912d2676055c77680671e45168e0788f5901de02f470b81e503c2078c7bd8f531e7e410498084cf0b46169c903817b30de4794148414b81e23d640a581e31e0f14fc79f414b883e3dfc2538f7905ca03bc762805d01d63be4019808701e23d6406880bd222643ac896933b02ae3bb47838f2302963a52783cf591d8a3bb40b291c31e4536fe6df87909e0b028c9c88caf1572473439e872f0e6a26e409d4f038e5e2ae2668c4ff19a13bde50596c5005d3b8603c942c995f06dc28391c086b725541ad46e98d363fc437491ca982721acb9b84af12be03ac7c94b95972a304c6578ee10f423bdc1cd83990daa2e1277bcb951dc21b543d08c13195e58fcb1b8ef72e6e0a2c8e781c329965cfa77bcef7172a3b843d08c13195e0abc77fc6eb12fd3bde77096ad17293bae15382d69dc33b845ca8eeb217a304c65782a7070206e483a4eeb9dc2304c6578b950d9e4a7c157873d021925464a882209dc3304c6578399172a1b3c157810d0e7a23dc1c14c13870e304a5cacb950716304a76bd84520a930c62ae8c309dab036c84d4ecd85f63f240864c638eb61d4c6314ec9a7c2525a75ecac71616130457c4eb98b525dea74fc4ad03d93a5629096fa99032a3c54b848315252d5e601867d17fd29d65478a910cfa2a4a519c5590aaa2a32511cb57181927163a693ef2a3d005e253864d291a4f2400b8007302a102241dc08b24491c3606d911f22710bfea3d8338836b1be4263414181b6037c79c40c398be012c62a40ab9016200440687ef01f645fc0d6852d2c850106a5786cb0c1a0d7c0018c67254621c410c810304ae0c6c0a08a751389000e1cb835f0cc232047e5921b256e0acc15a9529072e06c400186cd00821b344a8822b01564dea020c2190436030c41d89770d7e0d3c230400386be0e5c1d79529036a1eec640835f062e3f2c90d92b7056650841cb86210436087c0e081c3043219945098769259a0bfc001867b082e3fbc29f85452a26031c0d4878b05a5000e2968fef0006105c75c40039dfe3a7c14380031f421c3478340038a5a1fcc20b8a231dee3c1478180031d2a01046774a2394660b1c01e8a2294673dac7b48a331e413a7e7de8f0b1f3a3a7c7b84eb9850209fc7dc8f0b266e3e747d88ecf01ae33ba17fc7bb1fde01e41af821b0cca54a40e1839705fe3e847838fbd05021c367b697d11f310bfe18b821b0432508495b8397056a486c1af8c812a5206d40e081c30cca087c966807905fe06c445c42ff8a5a152c29f85452cb60bfc3d88eff0d7e031c018870d050e288c75c8fa71ee65f447864eb9a2de1bf441692d3219e3edcab48fae9447))) (q (ReplayFast.packedGroup 6 0x3cc7c281371efe108c14c41378a5e3b1a079c0251eb2041c79f81e300da03bc02e806700363e0c06884211efe127c2d18f79227243ac9988f75048e03cc04680891f023d4c085813281e7019c03680251eb210847bf85a31ef201740838f3f03c6006c7c1849f01a203bc89c90eb26623dd412380050e7e03cc7bd813f1f1252ec08581c7026d03ce03680251eb210847bf8f7900363e0c24f80ef00ba52c43df80f2820f01b4077805d004a3d64002806700363e0c06880bd24a2041cc5881551ef60c6411e8f23034a00d421080711efe1efc24f85a302663de47c0808d296108f60338005020e49447bd98b1004a3d640bd8f8503ca006c8a68f8281df009400280670e7a1ce405e8e1702ae01947764025800a019c39e8739018202f470b80ed1d8a00940ab8065268e54f2012c0251efa030405f8f79017a24cc77c80ed1d8a006c7c180ef08e23e041e3890f0417019c05f82b9058e0afc7b18f75047a01644a682b681df489c3e087cd00663c4a012c0c1017e02f44998ef901da3b1400d8f83246e02f405f80c112663be40768ec51ef20014033873d0e721cfc70b815700ca3cfca9e815b0bda3c8cace8101004a0ae416382bf1ec63dd411e89f72b5e0ada012c01b1f0611d441e400580363e0c29680ef1efa00941058ec522121efc42f90b3240a3dfc29d854b1f0a001479f420b804a03bc7be801b1f06034407380ed04163be47ac8f7f0a76152c7c28f3f0bba094c3e8834b901e509a129c01b1e223e0a012c02501da3d641058f7f0a76152c7c281611e7d082e0778f7d01ce3be401f801b1f0611d4296920510c21f3479040258a5a03bc7be801b1f063b1410580251efd082e29d854b2a7903be296801b1f0603bc05b80b5093e3dfc21184210a963e1479f84251d8a54f47c380670e7a1ce439f801b1f06034406080bd017e385c762820b1eb224cc77c8f7900661bfc87083ff01f60ae415f8f5306f63dd2105cec500363e0c2ee80f30f8a203c8d340f3a2723b12077c01b1f0603bc7c2843b1d8a03cc10f8f5881df082c033855304a63b14077816b2a7a05a47ac834b21323c8a129c55300ce1ce439f8253084a1542129c0670e721cfc1a581070a960204b4340ef841614b4033801b1f063b1410f8f5901de3cfc1a5854b1efe453c40791f703c23d4c1bb88e881df087c7ac800520161f1489c4005843e3d640f1852d00363e0c06888ff000a03ba105c52d00ce1cf439c873f00363e0c70b8f7b04163be435b8f5901da3b147bc82e304a63e141a981e903d63d4c79f854b1efe0f2c91387bf10be50bcab483b91f023ae4635846d06a10f2e0b481c11e450d4e7628033010e03448a242539ef61adc7ac8f7905c6082c77c80ed1d8a00cc04380d10a7e0d4c79f420b80363e0c07380e91d8a3d640f280f3229a3e12079c53b1e1a3dfa077c5dd02d643b4c2f406780363e0c06880f31f0a082c76280671df203a47ac85dd02d6094c20883cb01de617c7bd87c503ca5e6a208ce170942127c24e8f891efe3e042a18549275d03be12980671df203bc7be805301e63e141058ec501d23d640b5801b1f0617747bc80d11c2e0f2cc2f92310f921bdc37e86ff110e3e247c384c5241211b49a486528797094c29680ef1efa019c77c80e91eb2082c762801b1f06385c0028035006e3c8c7b183cb1efe3b1c79f854d0a8a2e6a1e5c2530a5a019c77c80e91eb2082c76280f31f0a03442a58f3f03c64382129c0671df203cc7c2820b1d8a03a47ac816b2272006c7c180671df203cc7c2820b1d8a03a47ac816b0bba03443e2880f0796094c7bd43cb8182597c13485ad20ed083634289cd0d1103be0798f8504163b140338ef901d23d640b5801b1f0617747bc8f0908221f143e4880f110e03bc05a820c80cf082c76280f31f0a006c7c180bd07963df44dc81572a7a05a49648f231efe152c03349b987963df478b8f7904163b1400d8f83244e4d5c3df87c9057e214c4438f7523663e2435d920b1f010f2e78b8f7904163b1400d8f830796489c9ab87c905720b1c15f88871ec63dd48d9805906663e2431886bb137212747c043cb9e2e082c76280f31f0a006c7c180bd1c2e055ca9e81691e46019c07e854d0a8a0f2c4fb83509e2f3de41058ec500363e0c236847108ea3e047be83c72f423c5c164890e9e2f082c76280f31f0a385c0ab953d02d23c8c02b8f1701fa031a78bc0bd00ae03f44b244cb88da11c478b420b81ce3be400d8f831e4e3df423a820b1efe03cc7c280ed1eb217747bc80d11e221f5444384cb0dfe10c47c34f2784163c2e2128f7e8417039c77c80ed1eb203cc7c2801b1f06034470b8f0b1efa0134793846d08e23e041e393792f423ae42c98f5303c2082ca8a81ad1e4603d407d81a91e7e15340bb98b0841717743ff880904153c9e00d8f83093e03b47ac80e71df203cc7c280bd242a220443f90cf0f9a4edc7918f210012101c296852f1e7e05dc0334f2181ce3c4c77c4f0b81da3d640738ef900363e0c0688475007e485443f87cd012503ce00d8f8301a203cc7bf8f0b1df23c847bc8f271efa11d401f84451f0e1bfc769887f0f9a3c4a793c43b1e433c2c77c8ec51e423de479391e09eab14b49024f278f821f3416488f286a33de47b1835122360252790cf0b1df2006c7c184751e2b55e47be45a39df2) (q (ReplayFast.packedGroup 6 0x1c2c49b8f7683b701a401e8f8302bb10fc14c4069807a3e0c220803d1f0600947ac85f11f0a00f47c18157086e3df40c18ef9004a3d640348f23088610ac7c38f7f077607047a9815d2dae03d407e8f3f03ce14bc0ed8593035a249c4018807219e20c47bc840b24323ecc17b8f7483b700f47c180251eb212b4804415d804a3d6401e8f8329224aac7fe40699f0a00f47c184371efa00947ac80050222057479f81ef276201a43c485bf0b66076c7c089c10886338c38441db9f0a060c77c815708e632e466090030efd01a601e8f8302ae10dc0888f8502ba3cfc7be81831df2076c08296e92dda199429680690b2610ac7bf9413217e3e020c1c03d1f0600947ac81cd03a23c8c0c1820b08da1204247848d1f023df41de823d1d8a11042158f8504823dfc25197eb10aa217c4cf945f080d08f60c180251eb2073479181d102ae056c0b48f3f047a3e12105c0251eb20734791820b1d8a05a47c2815703a2056c79f81830479082e0c180251eb2073401e8f8302ae001421b95b90882110c9d88f851f0e3de44e984e7033a12bc37d8f88830700947ac81cd1e4607440e1803d1f06385c2fd85fd0bde3e141cf81691d8a110c149403d807a00947ac8157039a074479181831d8a056c0b48f3f1f0a082c11ec1ef225214fc0848b930b9d083676280df0112385c10691af1ef63de417198e6841b00148da84911ec642d41678f792f063dd2105c03d004a3d640e68f2303063b140b485ed1f09060e01e80251eb2060c111820b03ef3e1c7ac8f7f093e018c7bc80e50dfe07dc7c48fb321be20cc46c820c841700f40128f59039a3c8c0e18f5301f202240c18f7f087a1aac22293b11f0a517c08e41f79ef2070c7a980890dfe07dc1d58f7b03d20b8c30241f7a8f60ec208ec063087a0a347be8f630776010c288920510c2215c84787a907be093408e4183807a00947ac8157030610bc21881cd1e463e140ae8f3f084a4ec41118ff90a9619a20c1c03d004a3d640c181cd1e45060e76281691f0a10b414c40f38432054a026c0fd1d2900f67bc803d1efa03cc21e8293009a3cfc0128f59007a3df421d8f8502ba3c8c2128f7f0a5e127c0318157087a3e1c37f8ef91c2e07047a981e703ee3dd411d81832a06082c3d9846d12160722105c1cf0c6618bcbef879103aa17cc0ced2d31ff249ca026c03d1efa03cc0ab843d1ef23e1c37f8293004a3d6421d8f85009a12f470b819d041618cc31782572fbe0fcc4a08105047a3fe4bc0823fa5a649ca11ec3ef0b72568a105cef91c2e055c0128f59007a3df4079843d05263e1c0ce8f23007607bc2128f7f093e3de437f81c908da082c0a7802903064642105cef9007a3df47bc80f3087a3e1c37f84251efe127c791803b039211b4149843b0a5a49ec7c083c7289261620e4c0d9222a024a0cec04d264603f40968737030503ce01e8f7d1df203640128f5902ae385c7628291053200ccc5480590c621f043e680f31f0a54f40b48f232646426431e87692566475a079cf15007b3be40798ec5090a00f43e0415588ea1f3c437888111e6452415f8f891eea1aecc6f8f8081e73be4079844508623e149648f7e81e73e1c77c847507ae03647bc86ff02aa3d4c0ce80f3098d067625e84a1093e12747c48f7f1f020f3475c85bf0d5e12620aac6ff08ea03640128f59000a03cc40c9149098e3e047c4849b033a3dec3e182f7053e3dd2079c87f007b1f34788402582ae0094762803d1e7e05840ac8f851e4610bc21d804908823dfc7be8f83077611140718f8701de3d4c07d80f31df211d478880d113be1f5482b81079ef2221c40c40f3807a3cfc0ab81591e460094762804902c23e1421d8f7d08823e0c2178f7f0776038c0778f5301f60224222849f03c6017c0798101800a11b40528f871ef20a4c37f8605059a285a079c0891f0e3de414986ff0c0a131c17182df10fe3dec7ba880104760b348ed902a81df03fc09681c70a163be4068c4751d7500f60128ec502ae034408296ed007a3e1c21e84451f0a059c7918049292204b201ec15701a2133c0ab80d12dd201e433d96ed03ea04140128ec5000a385c7c2867702ce3c8c02493fb025a2e540e4803d1f663074491903481a3009476281571ea6034479180f902ce3e1421d8f7d088211142178f831f0e3dfc07183bb1efe018c24f800503fa3a4403c80ef124622e47bd909f1ee903be7bf8f891f664c0c37c954281a300947628157000a385c02480fd2dae16f401e922f316241742a2949108ca0f947c3807916360d6c5ca89231f6500f62de842f084a148ca4882152bd50096100806d02d608fc7c2401b8b26512a002c03d1efa009400d8f83000a039c7bc8ef908ea3c443ea888722923e2417f83ae80cf10bc7bf4005807a3df40338005004a3d640808ec501de47fa032c1ad01f63cfa01ec0f31d8a00f421d8f84807b01940798ec501ce3be40338005004a3d64080801b1f0647dc408888701a200f41e283c71efe3e04238921481a3006c7c18065004a3d640338005020247dc40587cd0bba03cc76280e71df23de4068920d0126082c23883c71f0104060f281e31ef6494479f403d81ce3be403387390e7e385c01e803b1ec63c8c08091ac80cb00947ac800500ce1cf439c80bd1c2e055c0b080651e7d03ce0128f5900363e0c03681071e7e) (ReplayFast.packedGroup 6 0x4c8c024964e80370f5c0268f851f06008c0128e170bba04fc79f81fd00923b142248451221240442a587bf0f8a164c429920f101e1bd400d8f811ea60f34b3285a50412195477c804f12a9012607e804902ee04b209fc13f1d8a02ae04281e3009a3e147c18023004a5b5c07f91f701563d4a09fcf83009a3e142ee80e3004a44241a587c4809b3e0c0128005009a06340c88f591d8a04fc7bf8421085a3df47c391090f8e43ac4188f790dfe0554a348ef91ef6013c183818392463e2200dc4b70d5a07e47c0801b0ba104fe026818d1eb205ec79f81e303223b1402e8f8301c615ec24f81831ea602240da90d11ef2001409f82e31f12248c7bd41b59d8a00948dc41839d8a009435681f91f0246e40028c4505ba033c077c4bb1f120b947bc404d9f06008c01281b51eb2038c0268f7d03063b1421780491efe0eecb6b80ef01fa3d4c75b8f3f0156081a167d33d2409060e012804d1efa01b47ac92371df2071c7a981e1030501367ac82cf009a3cfa167c43b1d8a038c0128823101e003a0dacf83036a3df421d8f831d8a037c01281cd03823be47a98033244e1efc3e087ff0f9a024c993846d1f023a5402680f51e7e079cbd181ac836b076c762842f088a3dfc7c383bb093e073477c803f08ea3c440e481b50f9e107442c8b7c83b700940e692371df1060e01291ff1d8904de012848d08fe3be41058f8080cb00948a7813720163d648bf803d83823d4a011c0231f0a00f47c1850b00ca060c1a98f7d25560ddc7bf844906b6076c1678ef886b714bc1ad81771e7d0dde01284311d8a44243e4888706ee19047c096650bee19642368f8909424472167c02306a64aac7be818300ca3e1401e8f830a1600941678f7f08623b1488487c5114215a41bbc5dd1eb212dc7fd42cf86a63df40118f85007a3e0c2858025240a0b3c4324353830601940118f85007a3e0c285802507da14741f2843d08463b147bf83531df207347ac89eb0bba0d6c56c4353804a489c3e287c9101e221c1a9852f1e7e4c8c7ac85dd041248547a984711d723e021a9c025244e1f1445087bf2166082c2b48f810bba3d649918eb904823cfa0c1c06500463e1401e8f830a16009470b852d09ee485c0c18f7f13d604ac0919491087a0f94762914f201622842b485dd1eb207340f981c11df23d4c105917f1f023cfcbbd80c712c9076e902803f08ea26520c1c423292101960938f8700463e1401e8f83004a01940ed83f306a6060c212837721ea10641bd85dd073b5aac7ac437b95e22bdc3418b3915e90dde7fb90f483073e1c0118f85007a3e0c0128f7f06b62aec56c84c115be46c4a29818286b714bc98d8f3e86a70a6409180230cee14b401e806503b60f941f980571f0e3e147c1850b004a0014212899d1efe091c1a98f812ef6173423380cf2e2a0574a758b0286a70094ab4847110ca3be4167c8a1039a15a42ee8f58848f2afc562867f1581076e7c28f83004a3df495584470bee3e042378abd0bba3d640f984b729221742032c1db0047142c01e8f830a3614847be856f00ca11b40118ec5085e147c2328f871efe16140da841d1f6600942c1860f02ba465c25a82ce836b433c4408f7901ca1bfc769415d8202605c57f41018cfe3582011c0251c2e037c01c91090f821f2442b888700460f6c1f08f7f07720ef42168f811f0e59940da86231f123d8c927866713ed019603285211efa00f47c180250b0a15bc55d8ad908ea130477c8adf039a4b2a032c5211efa154c01e8f830a16009429685850b0601947bf83bb02022b143a7877311f620dc1238ec5007205748844247804a160c2c28ac50a423df428f851b022211947c38079150a472c54d8a39157d04062908f7d0a5a01947bf849f00c6147c28d84751df207340278f59038e3d4c04481e1048e3b142328100848f078401291fe80cb160c2c285211efa146c28580251c2e10bc2168ec51f0e037c01c91090f7e1f043e487ff10ae221c123847508de3be47c081cd009e17dc1e696651eb2071c091859313663d4c91781e100c9091e0128ac507c206d433f86831f122b043738ac282bb4fb43e0403d848e00f47c0835302ba4aac2e743539efa0ef428580250a5a563c0e98ef9007e11cc1ed885510ba217c3e49569244e0d467bf842b1d890b3e9a392ca807b00f47c2815d8882057201ec03d000a12a427382470aa64aac1e985f70a463dfc167852d0a5e4c5479f42cf83a63be47bf8f7d004a0b3c221870f1d8a3e2491384a70f7e217c90942cf8f12154c2269847039e59341d9429f8dee3dfc00280cf10c60b747c48fb3094e1432129c1cd1df1091e21a8437053109068bf8f52847b14bc105c8a3244d01a69a08f3e807b11b401e8f5900d2076e1f68f2b255613dc2e7418395ba4fcc57040698a1611042908ec51efa036c01c8025084e01c47bf87c110ae008a01ec46d0a1600941f68f7d007a11042138ec51efe00e4011885d0f9201dc7bc403da42e21147fe4025807a3e0c0128f590be2385c0028157004a3d6401e8f8303063be40348ec503b654f40f78f8502d23c8c7bc820b264603f40e08f53047a3dec14f94d11eea54844cc92171f124c9432e8f62847b00947ac80691d8a076c7c281691e460014a9e81ef0382073c84c803d1f060e744e0919b1fdd082e06986f709a6073c3d087910762)))) (q (q (ReplayFast.packedGroup 6 0x1bdc7c1801b1e4600ec24f834b1efa0d4623a81c8869710ec14ec6f71f06036400d8f230076009476292371efa489c07d87bf0f9211b423887ff110e3e0414e84211efe127c26485db0d5a5e847a985932a2a015c7ac43079d8a3d8c012967d1ef10ade14e801b2892001424390b500a60f1c20097a10b960aa4a88429d878e14b4210843b08663dfc7628f8301be06d44408f07004a453c805849f00363c8c002917f248e3d4c7bd8eb9124611b47c4917b1ef1015e00d8f2301f21efc3e087ff0f9a015c0d641ab80363c8c7a98ec501a600d402e80f9011200940028f7d246e1f947c18f850952109c2fd84e71efe10fc1dd890f244e3e1c3df87c110be1ffc3d287cd260608b402b8f8903561c441b7829d308e0adc7ba4057800a07a47bd84b3127a015a105c7c1211e0e2c08c41db83b6110476241db9efe076c3df87c510be203c01284331efa10fc7c398611f120de410541db80364cec791402380363c8c07c80251f0a076c8f380231d890a7e00d8f2308da12049db8ef884a70784120c025041707047bc41db80363c8c0f08ead1f06036c3f28f7d0ba6164c74e41d58b26174a0e0c0e1040d068e01281fd03e63cfca138f58832344248a58640831b12dc331417b811a12742378fec82ef05f4079417588563dfa09fc03930bd035683f8f78815b10dc76240ab88663e1202bcf75009b3eb47bc4023886e3df200dc949004a008c00d804d1efa015c055846d09023be401f80fb1d8a110421580491f0a3dfc79f852f015a024c3e787ef22fe504c7a940ad80360094055846d00ae120477c804d1efa00fc07d8ec508563dfc2208f850046012479f852f015a03549098f5910ca0704805824081f7489c06992328157006c02b84a9004a001427380ab1df203ec221813e81f7006c02b84a9000a139c0118e171f0e03ec7ac81cf02ea3e140bb842b00923dfc79f852f03e60a7a0bbc4a9000a139c70b941882eb1104a0c40fb8036015c254800509ce02ac77c802501f63e14220813f9d8a243c15c8f79058e0afc7b181d51ee903ee0268f7d0046006c02b84a9000a139c055813f1efe0eec0318ef901aa3e1c01f8087004a154c22680491e7e14bc0f194131ea603ec8bf93090e2a1fb43fa87cd10d20244981829d094904fe10085f70b664ed40ec4137940e2cd2055c6f70036015c254804d1efa385c02781d32f8e07340e3930d05723d6438987911ea607847c387111ef202247c480e105ca362c2bb835080cb02143344057809a3df4011805700923b1401c8f81004a019477c922701a611cc919406580ae01947c280fd02f6008caf8406580ae07f4032801b0046015c024804d0aa61134255854b0bad0196011805700923b140268f7d1f020ef400d802508523dfc25180651df2489c239820b0f7e14b44298457095a07f4a2a40659f02006c2148f7f094601347be80050046015c0248ec50072017404681cd038e3d647a980db30be07843df88bd095a07f416e80ce80af3e0400d8f3f00ca10fc21484431f0a3dfc762852f00ad019679f8f81015601947c240ab809a3df400d80250882109c7628f7f09464cbc00d84411d8a01347be852d095a083c1ce40659e7e006c032852d0a5e3dfc2158ec50aa63e040268f7d0046009491a8ef903a607340e381a30cd21e0caea878080cb3cfc7c0804d1efa006c012806508563dfcab4886110ca1f34805917f1ea607040e38f591df200fc06a944480cb3cfc7c08ec500af01347be8039004a48d477c81cd038e3d647a9909530bd013600d8023004a015c2198437083e10d47c28ec51efe013479f852f00ca3e0410595691df2219480581c7048101967628f7f1f0a3cfc29781371f0e00141e384a90802139c63081ff053d013600d843500ae008c00280fd009a11fc1e384a9018e139c2008c612e4e48e2026c01b083e3dfc21b8ec5004a3e0402681f5038e3be4105803d895a00f2026c0050046006c0ba8f591ea6078420f8f7f1f02128c21b8ec501b6009425681fd019e0b743ed803d8a5a175a00dc0231f0601347c2801b1efa015c01e85dd1eb204fc79f8f83009a3e1400d8f7d02ee3dfc29780ab087a019476240ab9e7e01347c281771efe14bc7c1801b1efa00f42ee8f59015607cc0118025000a3e1c2278189128e07340e08ccb0c7a3be47a9937101b24d0458282dd2ae63eca0bbcf8300363df401e804d1f0a17747ac80ab096e05dc29696aa81570094250849f093a12fc7c48f7f1f023de42128ec509b2094a01ec01b1efa3e0c01180ab02ea3cfc01e849f1efe108c212829882eb015c09fc0fd02ea04b201ec0ab009a3e1401e852d0a5e3dfc25b96aa807b02ac0bb8f7f027e079c01e417783e6006c7be8f83004a001421284b71d8a037c06782dd268200f209fc04d1f0a3e0c012900f02721efc44e856d027e4c4c762413f8156006c7be804d1f0a008c0128e17087a06247c38ad900f2073c31e87f106824c1a055c0231eb204fc02480ab1e7d04e642f90b3080e005409c413f9d8a3e0c7ac801b1efa055409f8ef882ab038c0128033244e1f043e287cd101e024c993820908da3c6a09fcec5009a3e147c181c71ea607848a6401b87ae01347c28f830046009400d8f59027e3cfc0aa8189128e07340e08ccb1df23d4c2968f1124de45fa0aac01b1eb23e0c0ed8ec4827f) (q (ReplayFast.packedGroup 6 0x2a404780231d8a034c29d8ec50a5a015c7be802300363c8c0128f7f19be1efc42f90b3242602d4b708f068153006c01180571e4602a400a84411d8a3df4021802501f6243c23682b9035502a6174802280af015c77c80a9002903460828180815310cc0114057878e008c00d8f23004a0adc243805300ae3b1401a84331f06037c03887c1211e02a4200850b0b0a046c07b80f91e7e5bb47a940a989664efc2d980230872001424390b52e0604cc012801b1e46015c762803508663e0c06f80710f7e4efc0db815480af10ec011403b884a3df2011c0231df200ec051801b1e463e140118ef90076121c7be85112f5e03449be403b8966006c791803b1ea603e40118ef91f0a0094002814b1efa015c05295b900423b148f387e508d61f8c054859323f9015e0a58f7d00363c8c01d8f5301f2008c77c8f85004a479c3f180571eb207440aa405780363c8c7c2803b1ea603e401291e70fce015a0aacf530036001470b81d701721f0c1548f7524420eac7bd414b896600ec0118ef90036001470b82b7216a610c0eb80b903e617cc2eb40d18076008c77c8f8500363c8c00280d10b4a16840aa814b0a223df4029898e82ab03442d085a50076006c79180050062010c4c78f7c82970dbc00d8f2300763d4c07c802502963d64a238154833b25341c14155800a1f0c068859306de006c791803b1ea603e40d781e907323dea068c36f096600ec7a980231df23e1400d8f23004a00149df8f7d008614440a58f5901a21f0a0a5c0f9288e460a068c01b1e463e140118ef909664efc7be851100860dbc01d8f5301f2009400282dd05663dd408d87e3104248840a582a31ef608b411882b912463d8ca028ef4807700ec7c18f8500463be425985a9277e3df400d8f230a22010c0688f3f03863d642ee8a6682970b741b782b3054a3dd2068c1f90b5212cc0118ef90036001408290830386034492996d9062e0e848b640d180463be40e18f590b52420c08284b3277e3df40fc8005019e00ec7c18f85008e0344236848b02960acc3d589232a71052e00d8f230a22010c1dc83cd07b63dfc08cc85911024852068c0231df2011c7c2803b1f06070c7ac85dd0b52420c08284b3277e3df400d8f230a2207e401295b92ef64ed41dc8f7f1236227c29695b08077008c77c80051c2e12042d481f91d7200ac0108619037e029436792a70bce43da011c01b011e00ec0118f5324ce504a011c03b1eb2006c79180151f0a03e40f080570fce3aac0118f7d1016174c400941a80af2034129403b9f0a006c791802500763b14069922701a23d4c3f28057002a07547be40d180763b140128f8501a23dfc91387c511421f0442b87bf10be006c79185a9002a174c7fe8f7d0a5a14441dd9213290e15ac1ef84a70cfe2712068c03b1d8a0f34130403b807610ac00a403b9f0a006c7918025002a10dc2218f7d1f0e144401d8f3f02fa3fe49d88ad300f2012c8e58acc80773dfc1dd801b1e461444031803b010e009400280f70a5e07cc0689213290e02d47d996e10e2a22e43f687f51eea215c452823107be43fc2b540d190c2423c8f34067896e17dc23685d9034607e40f981ff101620244088f531eb23dec3e68887053e48847c18f750d7613142508f88802b0054762806700363c8c06880f91ea63e0c01d8025099603ea00ac01500363c8c06880f71e7e03e47a980f502963e0c1468f87004a3de437f81f5010a5bb40a6960500f22c2200acf63002a0b1c7bc4015860e006c79180d101f23d4c07b8f3f002a019c7c180d9007602443e790cf084a02147bf96ed0a5a50ba068c01b1e4600ec01280d11d8a046491340d180ce1094033815500363c8c01d8025039211b4068811b0fc61ffc1e3801b1e463ae4bd08f530b2654549dd8f5903d207c47bd40d19f0603640a580d102aa019c1e38f7f093e072421e819d1f0e08247c18f7f093e036400d8f2300760094264888110fe1f9c3e691f8833b142c2368f85004a00142ed85dd0aaa13047ac87c31d720b740ce8f5302fa01a20e4cf831efe127c033801b1e4600ec0e4843d1f0e082637f8f7882ab03447c180d900363c8c01d80251f0211c404987cf0fce046c033802500363c8c01d8f831f0a3e0423880fb1d8a036404987d5110e1274262855524f63c2a068c0d11d8a3e0c06c801b1e4600ec047802519be0466105890e81a310ec033cf831efa3c443e787e7219e009491b8ec500363c8c01d81551f0a034428782090232019c78887cf10b2433c3e58475010e018c1a583bb240a10741ee87a50eb2093433e83131441082600d8f2301ee03e479f8f53030a1504b768f551efd034678887cf0fce036401d80d1002a046a0aacf110f9e1f9c06c851123ce0054068414b9f06036400d8f230076009414e8f8502963df42888f1101a21f3c00a832c82971bdc7c1801b1e4600ec0a58f8108e212740e4414b84120a747c28f8306a23d642ee815502950d4610483c50296098600d8f230076009491380fb08da17dc75c859300ae3d4a104c29d1f0a1bdc7c180d900363c8c01d808f004a3dfc24f81c908da11c47c083c704123d64c218eb926f25e847a985250b260984762805719bd09861e381f104c21eca104c49f00363c8c01d81c908e23e0423680250bba48f4441880f04123ae47a9434b893e0d4214ec29d00ce) (ReplayFast.packedGroup 6 0x2c7ac801303de006c70b821d0b7217c42f98153029e0054224844f042a00ac77c8d4d295a5cfc2488400807b14b40058f59002607bc0bb40139efe002c79f803d002614bc7c2804d088211140fb8f82809b04cc77c40138026008c7c08f7f2ad2008c7c083c10946603c430403d9e7e3dfc0118f8100363c8c0128ec5006a00f40339568807b3b140098f3f1efe14b42978f8500363c8c01a80231f023dfc1e084a3004a00f47c180df0fd601c201ec00b1eb217b40f996ee8027006c7918f3f00463e047bf84a300163d6401280131f0601347be84731df2018c76281f30be200f4021921300cf2194434900b0f925034b70406380363c8c07b80231f02128c0058f59004a070c2208f531f0a079c29791e702721f8a026cf3f00263e0c7bf804d1df202b40118f81004a10cc11e8f84809b3cfc0098f8300463e047bf84a300163d6400d8f23004a070c7a981e71ef210dc762803501ba02ac297807102721efa009c0231f02002c7ac847108de3be47be81c303a23d4c009803b81ca3de2009c1e71efe002c7ac80231f02004c3f78c4505ba07cc07789328027079c00d8f2300463e047bf84a300c6002c7ac80252dc214bc7c2843b1d8a00d4106400b80ce002c7c2801b1e46004c762803530be1f1440780b50481004e0118f810016128c7bf849d0209002e0098f7b03ca019c7c280231f02023400d8f2300163b1401a80db0356041a005c0131ef600ec00581ab0231002e0338f8500463e0400d8f230016018c7bf813f1f0610947be851108de013209fc06302e904660098f7b03ca008c7c0808d117a2024120410780ba41f4c2f410588563e0a026c0231f020ef400d8f23008600941ed885b0fd2046a01dc0e11ef1004e0338f850402008c7c0801b000a07fc01d84ad126e3dd40098f7d077a013476281a500ba036c09f87bf21d6214c4918f891076404c0f081e30b263d4c79f9083020a0e84917404d800a01340c1410181f23d4a026c01303fe001401d84ad126e110c7bc8f7505d63df47c386fb02ea61843229556802700ec056801b1e4600d40ff8005007612b449b8f7500ce3e14c2f87c10f9a004c0268ef880271f0484787bf1042006c791803503fe001425689371eea009487e89231d3e0ae47c482dd283e0a8c00991588077019c7c2801b1e4600940028f830bba248c7c4803b1d8a00d491886fd1ef100ee0338f851f06038c0118f8100363c8c01d8f7f02023df42378119020d04060338f851f0600144918f8901c600ec7bf80231f020f0408085a6820f11bcbf541018df24c0c8678881247900ee00289231f12008c7c08f790dfa142401d40a9a8d252c4414406781523dfc0118f8100363c8c083810100ce14b429f956903463cfa080c01b1e46041c7be804300463e040548f7f0782128c01285db0bd216242c58f8301c611bc0c884c51d8a220422290cf10b23e1c20e83dd0c7e187408091f3048d041e0118f8101523dfc1e084a300c6006c7918025000a10cc21d84391f063b147c380e3006a01c40da87bf10be10247d989231ef60794c5e8f75117207f48db8f3e80cf008c7c080a91efe128c031808d004a00147be8067095a110421f8ec51f0e036c93290971f661efc1bc88bd05ba033c0fe820f1e7d019e7be80231f0202a47bf83c1094600947c1846f00ce111476287eb2211019e7be80231f023e0c23780e31efe3e1c0338f5303f20824769888110fe433c436841d28963ecc2c995ec80cf008c7c08f83004a019c0f08883101e4222054c0231f0200942108f7d084e3e0c217842d1d8a3e1c88481070f91019e40c8f7880af3f9c2e740238046015c77c8015084e015c77c80a91eb200540ed802280af015c7bf80a91eb2052c2408f8301c6008c00d8f230a7605542178f531d8a3a742c9913500cd055629d81f90319015e0548f59029612047c180e300363c8c02b8f7d00860094031849f02aa3d4c04480f903c206bc45e87dd0fc62014a0541af8966001416e80cf03fe3dec0d5c2e31ef10556259814b09023e0c24f80a91eb2038c2458489004600940028e1703f2033c16e87910bd61ab4296853f1e7e078c1ca414b8966052c7c180a91eb2015c7be802300363c8c0aa852d0a7614fc7bf8f3f093e484c0d1d00d2e5905560548f590046006c79181551efe17dc9da8593085e3d4c74e8ec482ab008c70b81551d8a56e40d185eb0bca02e20d1c1551d8a56e415c814b1f06127c03180a91eb2038c00d8f230d5a3d4c0eb808901f207842d985d103fe3dec84f8f750d763e247bc82f1217105560a58f83093e015c7be83bb00c602a47ac80e300363c8c0218453004a442493287bf10be1ffc902875902aa176c3568f53011203e40f08909035a460c3d28fc709de0c44304903882ab00940a58f8300ae3df488487c5101e127c03180a91eb2038c00281a3019e0b740aa86631ea5055604481e11da9052e0548f590046109c0ed40a980363c8c02b8f7d0086008c0028e1701523be40a584a9090217ec21384e71efe110421f8f8703563e240aa986083571c44385973e82ab3b14012981482973e0c0a5802309664d1a0a5c0571efa00940aa87bf2212052c76241558a5a015c7be802310be481429d8f7e829714b40548ef900ae3df40118025085e3dfc0e18f53059e3c1a054c023015204ce22080148153))) (q (ReplayFast.packedGroup 6 0x180c36f94db2cc6244448988f1119e0cbcafc41c995262a34260861d150e0f646409493152106fe0568947152906d654780ad207a2a520d7c3d905e902d62b89042815b012c03c8a97221e23e47e995c1009602b454994cf21825902056ca97009606bc341876d016a443c36781a5150606d454580ad150a23248cf8a87020e56920dad10f11f23f4c47d88a9282e536ca1686dd15220dc497d9268815b443c47c8fd31e0a02b4b6141af98122a320d5d39109f24aec0e391c0816b2a540258a6b000602d20d2c0030095068e829960a83230f9c4d3418d881a0fccb0f863915121d3c5428a8d2b4e13048104183950a240c45d8183151a11ecad3840d0dc9060e54b86dd0dbe2a44345860b299a1b2c2c3863515120f3c5434181a83a2a120bbc1651e6d05d6b75863682ab0e6c1da414f9f661aca0a5c95f06f904fe36887450d3a344209ccc0718061b7c5f38135004613acb314133949a28fa08ed83f20a2249208cc4371e6904160ff8ed880d301a4365874518325a7c034860d0d9604145fc80d117be508c084905a820b01a4951825d02322fb403486cb01a22f7c3a292450209046658f8c190e9601a436580d117be4a8c3a28119248a300ca628a1b28760e3410085b32b5e4c443d5411981a21704a1140ef854e0e641c0406980d22fb40688bdf01de041687c8c0280d3302c08c8c112a3e302c0348c03020a0464608860301a22f7c47d88c310a22f3c08e856509ba2a4a08ecc0b00d2300c08280d117be0464608860311f6230c4288bcf0b6e1354454888b0b822fe45cf84ed07ae1b34b1d411998163ed40254105939a302a034c105181603445ef968111922f3c0258c112a3e23ec454888b00062ef41c48b1f183203445ef856102320f5c0348b9e823303445ef856100ce028c9c88bf8820b03445ef85611816012c03c88c90eea2f3c08283d7120622ec0688bdf0ac21b343098c1902124bb45fc410989da1ac2082c0d117be1584605804b00f24552068c0d10b7a042460592a3020a587c1f5825d259e048cb4992d4820b30640848c0b25460414601874b0d96183408c8bed1f561b74a0286bf2e5e0fcc11d84532cca23bc5b18bf8823304242068c0a821303445e78105180626844d2861d009601e40848bed0ab61d3ca188903117630647d592890bc24b74a6182f1202e130c45e88092112055c03741098096041e3b484f70b7a1d1c2b792f10d8e30741ea4105ad1e03be6058c090095034636680ef181630642dd8c0301a2012c0018079177a443c08088f912063f4c45d92d1282e17841c484bd0dba080458f83e907f6293c8e692a901fe5782080c4f9195e43c496080c681df5a3c60180d107f2587c3ba88f91fa6306407792fd17f103be1fc961f0eea23e47e988fb115226b496c90b10dae2814968941709d212f4a1686dd28b60e3436081230a6e08ec13640d58e9e0fe4b0f913111de12f4229902881a3156c90b8bec816b0e2454140ad871a02b423187b8815b2a0c1c78a8111222a54a0b80790dba43c49908a9129b6153c549409f995e118c366944f0442125404f80c714b60ac412140ab84361892038cb8705de43c2034c9831e09019e27685f880c71014303864e809b5fdc511403d813a0b5a01dcecb1da1008e01d962916ba34f4a49803d0d42008c67a403d8076524c1b5879d2c522d7469e877d00461cd492f8cf4807733ec012803b009633d201dd629295e2d72012d62916ba50842a3402399ee33f467c962916ba008ca768cfa804733dc3ce836b17b25d8c125838728c231ea00dc5850a4500562c886691d0d004e25c84af088d002e3a68c62800b0014012801b1e46008c7c0800b1eb2004c00a8ec5006a00f47be841f078a108c7c180df00e21f04847804d08da11c477c90b503a2014c0e18f5301f2046c28584012e063bdc0058f59009a11b401e8f7d0026107c7c180231f0211c477c83c500a6009400a8ec500363c8c01a80df00e21f0484781c31ea603e408d850b080252b43e4888708463e1c24e803b1f0a00140f984b70be6033c06a901105ba1554034404d804a0054762801b1e4600d4009803d1efa107c7c180df00e21f2444380231f0212742118f870412131a01ec01b1e4600547628035004a5ca400d8f2300763e142888025002a3b140118f81077a00d40058f5910ae423c1ed84731df2070c08091e680770054762801300163d640118f81004a109c2108f831efa44243df88532896164c66b40158026109401d8f85002a3e0c0118f8100363c8c7be8043077a11bc28883db10aa214c905403b885e004a00ac42b0027002c7ac80231f02006c79180251efe128c009803d002a00ec0be84371efa11047c293b10a22484c2218ac910c23e1c33b908f15a6479c03c80f5234100ee762801b1e4600d401e80231f023dfc0129622802b3e0c01d80231f0200f47bf956910d21f240058f59002a3be47c1801303de006c791802526163b140be80f3009a11bc7be843d03ed01360058f590026009400d8f2300463e0401e8f7f2ad221a43e4930b1d8a005477c90cf1102070c7a980f91f06128c04684c7041214fc7c3811d1f0900f6296800b1eb2004c0f7803d0302034408485ed069100f6296800b1eb2004c01e801d043662c201ec03d0a5a002c7ac801303de385c026821b02a65bb410a8348809b) (q (ReplayFast.packedGroup 6 0x4e608f8c050f3a082c1208c012a825ce4afa8947015a2e942a985830271082e364811f04163012120c11f29263012105c743258a1a9c1b5921c823f047c5ff876d0415047e3518745180e0d5400186cb0c1a4fa48f888712ade05d41eb83e72d320c7c120838d1806090c0428971023e0892121c0230dca5cd4a728be70a023002120d2a304ae4bfc34d83552f0252ac88884af12be5a6211ec3e7270908563b888f91fa6300c60094db180d083e60090ff04961db400d90e7041508261048b1900060e24095420980f2443c47c8fd311f622a4445876d034a1a44309820f17e6082447694170dba51948e6906884131db401180670aa604dc3728b5106c245d4268401b980a01e45e482091806301c88788fb1152082c00d94ed1802041c107821517e508265e487a10d921a44600820907b20f44011422da9da301a00dcc0500f22f9c3a7877111f23f4c6018bc92a16008c0d2820b0256301c00d8bf309de1c0c3cb42159116301403c80232a9e0f64b8381370dca0444b8f420f980a01e488789010f6e23ec601801b004608345e4954f0aa604dc66886e4841b118c9908a430441006e60394ed1802301c03c910f11f6230c309876721020c6c27c8747231216bc367835f00365a8c3168a5729f9082e60281a506a9006e3a384f9231218741eb8b630036106c0594209a74a30120fbc41b0e8e09e40fac4f715c9079e36487450c1a358c94686e883c35a6c3c793d083ab54a41cb835f0f620ebc0e182da825704ac0ea8c9a825704ac0a48ca1128e15e4a9294c6804f04ac0ea8c9b0096009c6504149809604ae09386a906aa04aca578c9a8257049c1b38ca100f204ac52e886b2e6e1b746518fd9071a43fcb1b8c9d04221bba095c127176e093c59d835f13a5049e09397391941049e0a48c9f06be049c65181e10256048c0f3949107ca27ea0f3c079297a1b7c64e818d00dd078603c8127155a16f497881e104222ccc2de92f12dda30946a685252f8a3ca47a4843b02b63b3a0f0c5bd25e2075cb768c2517463c72093c5bd06c227ac093821b184a075a0a4cc9f176e008c0f0835f029204545568ca303ce1b7c5a68c9c83cf01e47ec816f871a5d520a4c35f00f23ca40f381f502de052410d863a83eb079c0118bb70eea23ec1aa888b103a4dac39483011921078603c811103c2079e0118c8724fe3b7a0f0c023176e07841c58b3b0d9e5a2c65186d319221d2c8378aac83c3044464f8bb704961c8c6338c9a83ab52bc1aa41b580f201340d581b51729072696792a2837f29f4590811516c906d608a815c835701e46844181aa3a1782094d5e72b51003652485530afe16142c1800d16120604562856f015a2bdc23d8387156a22cc7e98ae1000604a458685cf062a1e5a0c0c5850b0615bc2bf83ed015a003457b8ae10aa606ac5768b4101ab0e2c53e400d83021614524800d03922a8c18b85530ade2b7c3a781b5037e2bf494a876f07e615fc06a851b04d62bac1e18b0a81ab4a8c2de92bb2f8a52e457584fd01aa4a3c12c882e839316140068a490aa615bc56f874f037e2bf494a876f11f620dc1f980ad061e16f4951824b07160c9c53d81110c2254120dfc5530b0a15bc0068a4915be1d3c4e6876f11f622a40c0804b2a52069c82687bb15d506062c28a49001a06020dac585036900362c2800d036b15fc9f48af1015a0e1c0d28aac801b00342c293e9015a2c041c381a5156d060e13b804a801b00341f985530e9606fc3b788f91fa606d42c291cb0d16060c306958729b61b745608ab901aa2ba20c1c56f0b0a53b456e400d801a060c025400d8aa61d2c0df876f11f23f4c47d88a9036a15bc2c28abf15b6561ca6d86dd15f600343d784532a1106fe0da874b0ade16142a986810d064a5455f8afb0d9a1ebc3098ae70ee61ac42778ada836b1d2c2a995ce831b0fcc80d41838ade161410c418195660e1c056410b95e22afc23d8afc815b042c0da8a9303022a540568a8f283a06320c0d591021706d40c08a8502162a3c0568a9521ca0722085c10b2d1e154c5438a8d128e5262085c10b21ca042c54b8e9303c1042e0da8a93152a4a8c0c1867b00f21a04b0f86cb152255bc3658871295e0fdc1f3860d0e8a060454b969f03c2206c3b2955d2cda09f4b58810b20e62134aef4183952e2a543a58181036a2a4c3b781831fa906062368181152e06fc0f085b70d2a13542c48a9103aa2a3c36b869f1d1a0fbca40828911d507560da8a93152e536c48888c31fba4f4c20183d72a0d06fe0df87611ea22a3c0da8a970d561e6c0ea41bf88da060654a80ad03022a3a0dac1bf152e079c0fa81b521ca07820fac7992ca61a6446f81e083cf06fc54b8a95015a2a3cb2981e703c106fe0df8a95015a2a3c0f8c69b13c106fe2c68583037e2a3a0f3d03d152a02b4547869b0da2594c0f38cb50dc9079e81e8a95015a2a3c34d81e713c22a1a0f3c7a1207a2a540568a8f20b61b443a2860d02124a3454541e183c207c45478a9303ce11b40c041f1815a075454a41e7950e2a245198a8d150a29c426088b513f2222c548960b20322a3c1eb901a83c32a1c5448a33151a1e840f08d131529078654480ad151e1a6c3689535111640641eb961f203e12f46ef41db8f421d0c77141d58c3a2a1c549904515121d5451984eb29265ce45488a751502) (ReplayFast.packedGroup 6 0x4d40ac8c5e82e306ac1518b95009a05c40c08d5b0c06088c2de92f11a5e0c3c6a7824307ea0a9469f8cb309f216f40dc821f131d0a96ac181290b2a2262121c529257613a444c8d3e83032e540d585bd25e20a8c33e8d270446351c2ae81772576060469c41778aba2e5433e804d07ae0fb4667983f098222d445b8875070e225c23b8ca92b52114c9b38d3882e306ac0b881770446351a0bbcb950b7a4bc46938759054615740bb852909d214cc2f041778b7a4bc469382a30aba356c5ca83ed199e13044fc8d5e82e306ac5ca867d18be16f49788159844601ba0a0c0e30546013408a81ab1c5604442de92f102a205040ac8c5b0d06314a0acc5bd25e227340ac8d2b0d02348a0acc5bd25e22734026830f0546054403c8c3d0cf6157c0ac86810ee623e4481883f0ff622ec19b817104ca01b414c83ad044646f46a1983f199d05662de92f1139a01341518159075a02e4b014159848615fc5298d4482a30564341815118b505660ac8c53026a348a0acc67f0d02314c0a8c1351a55050608882a3009a04540d58079056e16f49788c3d01c62734629830f02a201b40b48f3b0afe1dcc9ae88f9107e0cdc17681410a520ba42748643258d05060b4806d1e76108421981771e72050424f979882a3273403c92f1187a3a8c0a8855327b20a949ac4151854605c43fe937481c70a8c026811503560444100816702b205940a882b100f216f497880e312e60a9c16740e3840201e415b85bd25e230f402682a301c64aec174867f0d02314c6a28d2b1a6e52a43b942e9a57616f497882cf854627346298d431a4634d4b5781d681c71084219843b1d5e3ac424f80e3139a314c3b9830f11f24d7441f81e5066e19241769626856f16f4adb42b1840205445ca85bd05620a9cadb82010b7a2e5415182b709f24aec272842108763ac4bea8eaf01c6127c32286491d6a3a9c7e493871d363aa475286ff2f06080c6a742b7a5e2173a153c5bd25e2596c9d895eb054d0ac65ca820102a20a8c15882b727620a9e7598f4705060a9a15bc5bd25e20adc21d92bb0b9d0ade1af8f1c856316f497882012dda075a0a8c5b525e23b049ad83f50afe13f448f815100f209bc5ca98b1054f3acc7a084250c923d3a0a8c57f0b6a054475982a58f465df20d5c1ab2a763424025868119fd0a8e0ae8b0315f60a7e3418b94853b0d845a6426b8aba4f7211ac38717ee0e1c1ec8bdd07ae0e241c392ab09f2154c58e949126e6160c66c8beb00362e54129874f2b9d079e16f82312231046619280ac80c71e840f3401983ee018c3af8ab100322acc0ed8119155d076e0ed82a303ee018c3af87771562006455986032a5e07dc031876315320a8c3b08ab7155602b41878749292e244447884eb001a2aa20edc1f700c61d7c55880190d922aca031c29d1562018c55380191566076c0fb40639562006455980630dba07dc3cc86a512ad018e0fb8ab100322acc3cc82a30aa62adc03184bd0d4a40f494c8aab15522d241ec8ddf155d018e14f812b156e0a8c2a981f71d9215e45554019956e1b7c3a982a30aa60a7c095826b03ee24bc49594db1222244c48a89171116225c46787b71176239c006857915522aac51685e109d6406403184f30086598c89788f10ca208d419780188547251c0fb429fa1ca07da13cc00d0b9109ae0fb827904d61634557426b83ee09ac33d81f704f200341b591b084d72acc33e826a853b524c0fb4279853a2abc554867b03ee02b413c8ab30f321b241b38ab715320c3c3ab82a3155651b414f812a854707dc3cc8ebe853f19ec27585552a6a222c478861f203109e614e8aaf0cfa07dc135d4931561046608c81f7956a09ac55981f70d060a7a0fbc1f704f202cc55a82a304f309e447c8fd311f6222c1358ab3156e0a94a6d8ab0854b1b2c0fb8aab156a06349c28aa9294e4092135c26b10961b543d082a504f223e47e981f7156e2ad409593552a650a9655a8079053a0a8e0258aae83ef07dc14fcaaf053b52bc135c26b015909e655b910f156907de55a8279156e02b41c58a6f221e23ec14e8aa7119a2aa42de8747156a012c55b8279221e24043db805b068204ac55984c111ce562436e81f715610a76056838b14de485c26642798cfe1a0c55895d7156509b603c877084d70e2c5374119a2421a648e58799308e29841b581191621018e3ac806281f700cc07d41c183ca070206cc0d9264d098610f876a8137026c09e425986c23b6a129c069182d01ee378807a849b61b479942478c32234201fc03f0695090e194908c8483158c42883d92c5508b601b9433187d083e03c910e84170e1c095401b8412301400d8c03027252bc5ff804b06be15cc10742098036300c69e81388037006c60094930411006e1168bff0036082c48a82408037301400d804a8483301cae994c6845b04e41169263180908563a692ac84170904602801b00962ffca5781388413301400d804b04162ffa00dcc050dee04e410a8c01180e07145ff82090035085603c863f0e9a0852120c891027209049318bfe84832f24463824104862e9412388512b22008a123c79d0c021c7c39287270c063004349875f2c2241c41b68be7004602b451981352a9e210444a8337285614d2121c36320ba4e2c0118ee71801090630e86f716ae524c6004067911622a4033420b838a))))) (q (q (q (ReplayFast.packedGroup 6 0x834104808d14a108362d685c124ae0862104c01100e20d7c35489d312f9081e043801100960234080c9c31cb2298451a91611fd6250a046c7a10e8a1b44946408791f6040418d8321040e021c3a385af08f24b12043c209041a543c008804b0d9201e43d08875251a1cbc043808d070e27c487889d4811b00444d790f11311021e046808725c9083600887bb0095082610484790659081e47d88a9002202240468a49041a486c025820714550bd61c389e2841b22a4044808d041a0cec1c382f4867722a44ec838704190c86008876d149606944f4838704a50c6e18d8321066f52bc0314321934a52dc4ba431b8e8a23ec4548089011a0c6c4f487a10da2166c94689dc86370e1c3a280110eda094c47d83870f4221ec4548089011a166c946899285eb4a0c4ee420d811202341064101820223ec17a8011009623e47e98875108e0234043831b138629443a8808b13c60abc190838d1f2601440518a35252227d2190c795267e0c82045c08901160dd2190c6dd2fd2160218dd4af05eb004402582f512de527447d88a90112023418d859b12cd0c6e3a288f91fa623ec43a831b12ba4a5c922896a8637004462786dd282e25f217ac38b0022012c47d88a910ea02240468087133621ec3a28389130a5a7c09c9291131204f42cd8992841b263494189928203004418c810102933024038410186320c6c00188fb0632004403c88a910ea02240468087041a0e1c0a481f500b627c44ed812b25624a444ee810113a905261c38011115221d4044808d010e276494189dd0b660bd40a492910ac20c844ea42f5870e023404488a92506277400896a10e5e27c487888cd13a9083647d8319002201e44548089011a08344c6928313260cdcb50872f135e43c44c48d5511820bd219bc08d011222a44c69283132616cc43a8011010e006c948856113120c862e180a308c60f5c930420d91f6004403c88f91fa624043db88a910ea0224046808703ea016c4d7899100364ac494894db13262624106858085eb00443b682f481670914059431b802206944ac838712a50c66020899b070e000c4f14315822a008a189c481123908264f183871335081e9418a08814f031c13340118022439400880a7063626a4b50872f062a02c679680af8d9e0abc19040a7a17a0042028d6a10e664a7a008c05104120c4c4d4808d011201441048313145e0cec50a9283115e245c5348337129e0d244f68011144a09644e787570f261b7482a838d2e660c62008c20900a20c4c0468089145e0cec50a9283115222d4455889709da0cdc0538011016202bc2aa932b0eaa40fc2f085312b0226a4103880d219e1fbc20489070c96236a1a4c05104120c4c1c389a886770144104831314d201441048313066e253c4d48a2f011202342cd838713da22bc48b904b14922894531932b0716536c36e8979147e160219bc20900a20c4c5178089011a26a419b8a150b3622b443c838713da29245319297071627f4b538978866f04542b192da8627251caa08313066e0cec2c1893486770cdc19d8387128e02342c1857913b228043108129136d0cee4a3858313190cde19b80ad067622444c4433b928e154c04680892ab6266c2bc8eef132204a44c04337811a022494188ad10f222ac44689470aa6534c1eb88af09da1e743a1808726da0e1c49786211dc624a4498955b2522250c4a5857925fe24e4300872a8627251c189857914310c4e4c9954112760c4c501879d08f20f42189c38713ba18849ea89ba841301445208a2704120e1c09589470aa618844df8209062628742b8857d004624fc08a92da8627251c2a980892bfa163c49f405186260142197c08d010e3c3c77d43278712254a189c79d0e860c4a028c9a9064e56bc0dc838b12f20abca3092eb1de601444a6432d837216cc044808d010e022c96287331bb637846c784b305621aec075946e864f0c544d4431b93520c661c58978862b0e1c4f6431388f24a32083c73b09fa13e427d8293209e23b4017407180e2012c0838ff50431047e27c95af03720cec518894c80e301c402582b9000601e41c5811f26fa2324b3a407180960ae4001807906260e2c107811f11f6240c1c4937d0ac222a42e188bb07ae1b340388f0117690c4e025800305722f02188cdbb1b621bf46e043078f42441c74c43018f4244ac965821110c61aa4bc2420b8416006a17ac0ad070e07da0fac1f50ade52441fa83e5242e0a4c4ad41f583ea0954b6942f1817e02f45c24293805a1b3c30d82ad05dd0916122825503e9091617893a303ea0914a4896b5087a0d7c14942f1863207d2177c6c125f21b12176c42508765d7a175c3b101da248a174cdb30f210b460e890d6859f07ccab942b78f463232158c95f06fd0a9e168973e854b0e1c00c42438a063e320d5c0131e9906061f1897a82ef13bc13541718aba5c020acc38717d1038e08882a3009a04540d580e3028205640b885bd25e234bc0eb81a702ee353c6188d3f27be32ca0bbc5bd25e2075cb76817682e306ac2de92f1172a0a8c33e81d7034e5bb40b88d4702ef4d6c2bf903b086e0d5a0b8c5bd25e22e5433e8d27054630c469c92bb016605dc62b415982220a8c0268115035605042de92f1172a038c0b881810cfa349c09a815918ad06061518111009a0454071814102e206ac2de92f11a5e) (q (ReplayFast.packedGroup 6 0xf4e725841f1c9a38e406e878d0e8a1e143a3878b07a661641e38e4f0c2e5e5c17488692a061f240ab807687a738e406e8e4b08fe0f4c9af8e4e87cb0f7c725843505310f8617096cd24d50f7e1ea878d0e8a1e143a3878b1c7235e472b82e500720f7c14c8e5504721bec93683ff0f7e0ae442f8ef5148e61846cc82e91c9a0afc25584271c52394c179851102d225b456843df9af20f541408005085238e406e8e57228639321eac7851a490f4e725848d1b310c4e01c80371c09011e023831287470e8ca8d4189a412395a0bec17d086211140c48dcb1c9a394c297820e802b1d0c3a3801487a3055c6c3890f1b4d0f3e06580c10e2d0f36434833a87971d1c3a187d925a653b463b43c38e8a1d1c93880712eed0efe6b98d7f0c9a3622033c56300cd0ede1c681a722190ecec1980b2875b13b41fe945882030abca3086cf020102be05786131e59035e06b8c3283230a1472941758e8a05d40c886348743097c951431d863a4f1a015c02b10e10e7e1eb91f0873b4d8480c43958c9a00121c7c6cb190a472a1c4c1d9275607721bdc12b21c634621bccc231772324c63e8aaf0ea241ba1bbc6972b790d861b492cf010a504211bc6a913a5014696383bf20b6240c45d88f9107e1d2c01c80750f7e1f041a48857046e18241ee95b315f60e1c1c5846d071a29845578a7900a2042a153cd630dd109b602d95708493006c6088b1d07122eec0018ba9049202b42b38feb120622ec00193e504da006c09e847b1799092658e83891776000c9f2821b049209b65fb860d0d9630549f48bdd274204243b942498b6656bc4de81c883832fac12481c106d62fac3ce8743076e0e1c6459461054e3e4a124c38b16dd07065ca82491a460704025424997d60e2ca578b6e838307040208d2283832e545f5804b070e000c645411783ca0b8c0e0880f065d016e03c8775221e045c02d86e31aaa49d202dc26d00f2443c3a781170eea2fc41c58b7500b60b64124405b822e01e4887826d0e9e2fc41c5805b16e9045e03c826d0e9a443c08b824506c2339c5cb4361822e01e43ba8553221e091430a8bc0822f045c1b08c0900f21dd4136874d221e342c34b84d0822f302403c8775221e045a1a5cd4900e22e2a054c34b28ad004600880a886eb004430243718022409a1b6c0110aed0d9e00894d485830044160435b802242721aac01122890d4e00891fa86a300449a2434b80221ea21a4c0110f490cee00887e0865f00443ee432d802222f2193c01121a10c8600890b6841f083c7294269897609a2062cf0301890c6ebf38b94863300cc9e542f597ea0e1c64942c3822a1ca2152c5bd0f590a5e1c5968284870a5c6a0894717fa090c62482971a8215e42c4858f0b06345c6998aef27aa33ca121c24317f90a5e5fe954b052e52bc69d42978096090e1c380031931085610a82c3058e389a10acdfd057e37fa107c3231b6508363c283b4841307bc4cc4207a3d24c920cec2a3047e4f34126867d172902e69c4879d0ec21d0c996819d017106f60de8f9f0dfe3efa0dec6f90df63e620cec5b30b9d040e256966e81ab3394693408b815a0a940458aff015a52dc06a408b961a02b404586cf01a9022e0458b09015a0e2c1c38a7d03ee0abca308101ad36092c0468bb3172902361578cea811702b406a87a1015a5ab435498472e6e0e1c0fb82af182625fa044c6d1037256bc34d860d02ea358c0ce406780ce307c45a92bc810f1b3422f88cb0d7d004604380110112012c0d2820f13e20e1c4d740898112022c043801106320402044c0890022021c0458a4b0096083c532408b8112022c4d294af12e9022e04580110d3a2c44a5594af2546023403c961f14c2174c20f90fd0b024e1c197408d8206081a044c011010e0234136804b011602243b987710cf61a042c081bd041228ac1068369010a0e2c4b78a55146a4a3c2b08a1f1412104ca4e9408841b270c00889431fd63f442b28a35143e4fe45044209810e004404687710d0216043b986cb0e8a184c2a9887104121d9420d82428413004404680870ee24a54340858104da1dcc02581bd038a08241c589628413023404380110ee609b47e8855b0aae24d40fd8022837b0044309867b10f6266cab782f50e8a4a540ba823d130a2634b36855713210236008874b135e00443a5875113a20e1c008874d0b023f2c008874b13e1022e0088209009602340458a4b0d960044104808d0116272c3a8804b14961d140439245147a3fac3b98771129615842938a1081170044043808b042a1602045c011041a022c104804b010e06f427f8765052e4a8c305825f2b5e27fa14bc011138629443a8830f221e1dcc33d85530c264dc4ae695bd025e1b7413296b2837b0044104804b010e06f450f8fd10a72250c0fd8a34837b022c3a281bd0d9649120dec4792546095c12f8a0b047a21c44d881bd07360a5a106c08b00220824025808d010e266c43d8745248a006c4d7820d0b024a8c346825704be0c6c29c8990863721ec30586350e8a0f9cb36420d80221db4bb0825281170044104804b011a08344cd8981130a26bc008876d04a6022c42489192a3216040e2832685eb597412e8326841b0044104804b05ea52bca504209810e004403c820f135e1dc43a685811f960e1c4f84207810e00445309570811b021c0088207041e) (ReplayFast.packedGroup 6 0x504ca9081d887db08241f584e103fe24dc3c5872f0d810fae31f9208848f12b46c38429086a005c104869723da3624189837c84130824123843f1b0d0f4e6c38313850a35e2123c209048e1cbc39683d3084e10fc33a95451c8e0bec06e91d30f8e20c449383131bed0fa671f981f1c390f4e1048017087e383a104c247002e082434b8e0e8413091c10486971b0d08261e9824704121a5c73a4209806e091c1e9863f0e5e1cb41f484351c8e398433a954501ba082417d807301e21efc42f87c32f2e39f21f4c24707a6505203ac07330be01d40698de902d207346d843dd8c7e3a1c6c28e451ce610d401b80dd1cd201cc1dd87bf10be429c20484a71d12196c71083db845e4f121e9c247002e10a420d83d3159600521e9c5f104190aae155809486fb35f46bf8d71219a35ca16ece3d1c7e37fc8668e1481a703740698d9684a3037403987c110261efc41082bb046209440f34247895a005c123804505ba39ac6c38e471c1e398406e82e306fa03c42f884e708da01cc3df87c121d6217c42987cd10ae02546d391d11cfa0ef41ed83d30aa6109c73a8c45296a5e5c90881eb03d21d64ac043d38f1a1e143c58e870a220f0e0e68dbe86fb0b747238d87002e383c06e8247008a37dc03987c710620a54189ce471cc20b8c39991df2186035c71a82b91b4e0bcc7f280eb02060dfa16ec2dd041907967068d851cbe39cc6fa80dd05c6079403983550f8e129c25188311d1239ec8ef86bb1c650b7621f8429002e091c02289270be21c2423682dd1c7a38fc6bb8e45062636c40e68d9701a648cc8f0431382d24ffa16ec429002e091c022831305ba381a189c017048e011418980dd00e61f043e689270be21c242368429012a0df41e18d9e86fb005c123804505b90c4e2148017048e011416e8d7e808b0c4c6be80451ae10b7649385f10e1211b421f8247002e0b746b88e051c1a037403987c10f9a215cbf58dad01260d760e68d9085bb249c2f8870908da0b74123835d06fa0f0e2f891d103e612b43c681c323390df62368743087e005c25e87470f160b6c6ce8d671b4a0eec06e80730f82215c1ee837d172a599cb0c97c3049e306a1bec3c300960d946cc435d812a1f4c41880d6848f107c21a80171b0e391c7078e611cea037401b8209124e17c4384807308da12343e08da70f9a0252104cd87006e391c1718df703ca08242518e7d2efe5f446d342099b0e391c06e835482a71e149fb412fb0a6616a00bc3d3002e09f4396828b0e5e016420f867507be01de397878b195a1afa028c78d0f0a0bf40ff962f04d1005e12380170cf60f4c397872d00a257641e9801700a20fac3a1874704fa01dc03c8b9507c24c9407e815280ef0f4c3a180170e8a09f4026812f00a20fac03b824b0f1a1ccc3a3837d172a614c1f084af264a081c07e80ff057253c46b58dc91b9a0ac4104412f87a6005c028867b00ee092c397872d0e8604bc1ae8d7f04fa19d41f48d7287d719ec3a2874307d6038a1aec12f06ba399433d824b0e5e1cb43a1827d0cea386c1f4c15306fa0f963248b9486bb19ec125878d0e8a1d0c3a3835f07d609f4071804d06fa2e541f09325040e03fc15c94f106b90f866dc86491b5d0df671587450e8601340718c5d0e510d763998743172a614c25782b1041238fc3248e1484131d143a180dd24da1f1c418830b0cfa51c20a9c0790cf61cbc39687330e8609f433a835d172a614c25791ec80a301dc00b83d30e8a1d1c2138d851c8a39a406e926d0f8e20c40288dbd04fa081c71082b905c20c0a028ce4524da1f04847803900ba1d143a180e30c7e106c0a98dd302b603dc04580ad023601e44e6850f1542014458041539c8a1e3413e90631c420ca41f04077802e19ec1e987430e8e154c226818700ee35f40a98d690646059ca2f82231add054e6bb87450e8e09f499282071ae603f415c82e11ad605846b781cd218a359a03bc1870e8a1d1c0b1815304fa4c9410380fd057237246e382e100ed054e0c3816b02d2058c3a187471b6e36a46d5827d074e36bc0a985f10cd1054e0f781530e8a1ccc3a18747083606740268e2b172a13543238ccf1b820e1c1ec820906fa32a20a9c0792cae106c0a941878e8a1d0c3a382a30116106c4e68ce480ef061c41690eb00ee49b40b18dcc830f0374181401787a61e343a287850e8e1e2c00b84292fe2361c723803901ba061c6df827d1c460b8493587c710620da48568206830f061c123c36907a5061e00b8429084e3a1c191852d1b0e05a43a187470f1619a404580ad09c20e2c5ac8387048e529c04691c8802f0f4c3c687850f160f941f4844d1c8e39ac73a803907760fb46df80171baa061c13e83ef0f8249aa1f7ce4701ba39d43c6872f0e5a1d1c33a8e2322863a2c1f78e3523aa513419480f5234a5ba4af943ef895e3d321f6ce4701ba1d143a3827d0326081c7119325057249ac07a87c1289a1f3471a8091059a369a00bce7507d6005c13e8e22802f056c72380dd26161efc85980f7002e495474592091cc10fae397872d2bb10fa614583d287cb0f4c1458d8687bf1d143a383c708fe10021e9c3df0e8a1e2c6bc8e4b07ca0a0411c8e552f12107c726843307a618fc3228e2b1cae0fa4bbf86bb05ad0fa672982b91af238e406e872f0f16393c36282cd1b3200cc6778559121d))) (q (ReplayFast.packedGroup 6 0x14cb42804b0d0a315446a8773105a23e441f90cb2b65014e6c280171b061bfc3a287430f161a246ad88d310be35e413e8d71028a599c21082db1afe0146bbf97971b01007e33d80170f1a1e143a187470aa6113cae484192b7e0b9c79891dd04ea033a00bc7450e861d1c00b80510cf601d400f844d00a635dc6c28145052a01dcb2a841b1b121beca148d5a80ef005c028867b003e014c6bb8145052a1d143a180c51ab61bec03b8d8880a701d4028867b003e113400b87450e861d1c0298e451bfe38f4311829b052a02540628d5b01a60da40ce40d38e8603145ca87451ab24a4c36f8e48812b19ec22687450e5e1d0c3a3878b2caa105420d82750746248426a86bf0b8a5dea029c0510cf6005c14a8053002e007c02280dd00a201cc3e388d700ea19ec22687450e5e1e143a187470f16025431f96550836034c37d8e111cda188c34383a319ca135436086bf0bee0bcc10e8f6681a718fc34481830d09025600b801f008a037402880730f8e20c486f8051018a1d0c3a280530cf6007c00b8747012a034c1798fc9256a0674b0a95be81a71d0c3a28d5b0e5e1d1c3c582d51732599c0788e0519ba120436240c58e5e1e2c03c8ecd2141025602880170e86031404a80771c21031633e829e812b01443a18745009a0e1c028867b002e1d0c3a2829b00a6007c02280dd00e61efc4108075089a12ac399874703ce02541798fc900f20cfc95a8343195206740c3837f09c2058c0b58a131b85025671b807785f60d3a029c017003e011406e805100e61f1c46b883100ea3834734862300a639ec03b80c501a61bec74486bb0129034e3a287431ab6205c03c8fc91c65031631f96550d0a1bec7444053802e01d47068051003e39a4311867b280236940758053052a0bcc04ac8251c65014e3c289271d3e0ed200fc07500a2005c20f8077018a007c7068d851c8a39cc01b926b0f7e217c0298e7b07824634981863f124e3a2490481e480a75dfc23f8208803f107c03b80c50322014c04a801f01a6077c06d89271bd1034e00b80d300a2107c07587450e8e02548c8801f00a6064403b80c501ba045c01b815d046212b4081947909cd08c607587472df607340ab8def24b63a7c72d411781ba03ac02e841f018a1d1c70384a302ba00d46d696fb039a055c6f281171d3e380a069c095003e014c0c8801700a2107c03b80c501a6077c1188e071b2200cc0ae423181a6007c062803724d61f043e6815d232a367a0aec67b0e8a1d0c8c68cef0c7e38ac13d8559256a05720efc01700a201dc062867b1c7e37fc01b8cef24f214bc31f8dc92d8e09ea04ac0530322005c028841f00ee031403a867b0e8a1d0c3a3846d09aa12349f380d303be025471f8dff006e33bc93c852d05ce19f41d1409581a602547038d91094600cc1aa918d05ca0b8c31f8e112412380a04ac03724d61efc3e088530f9a02546cf84a307821162029c191002e014c236847f091a382472082ab1b41014e0c8801700a2107c03b80c50e8a1d1c11880eb2efe014c7378e091c82100401b926b07721efc3e2885f101e4c0c73f84af09ce033c2ed892d03be469c6f842318322005c03b80c501a608247048e411b42474c88d919484131e343a28747078e08220c8c077018a1e343a28747032236041e3977f08fe08261ef947f2766262c0ee40c585f603120c8c1911aee12b410480eb21fa139c06782b90bb624b46b78d2d03fe35ea104c191003e107c6bf80171ae235dc03b80510cf61d0c3a3878b05b6359c16391950f9e433cbcb95690c7e14b413d92b52d11064620f8d7f0782128c00b8d711aee11b42468d67012a1f5c3e541538c4637920a2cd710c4635f2078c2151b2e364415d8d94818b1cbc3c580f080eb109c03b80510cf6005c2f48075018a0a6a078c2f30d81031633d872d0e5e19bc3c580c5067e4282062c72f0e661e2c06286c10d7e3f94a09837e818b1cbc3c582db23a21afa03ac07705f601d203bc0510cf6005c14a407582a6248c4eb80eb0671014600b820900a2109c219843f008a39ac6c38e471cea49ac3df885f00ea14b4a4392130c7e129c9048e8a80eb014421f8d87002e391c70780dd084e39d410487430e8e17a40a285911d16450c71182f91d3e03ac1e882c71b4d01462568209002e01447438e0d086a10a473483dd00ea064471040759ce643349048e8880a3091c104801700ee0fac0628435008a08c402880f100ea217c8538251069a607c1a4c8251c2509466fd90d51bf901461a487bf10be429c0288dff1c0e37ec12880dd22860bf4708405180a20d3671f8e151c7a0eec1ed4051b03e0fa470d83bb290e102429684a700a23892118c0170412091c03b83eb018a10d40228231050a03c41a487bf10be37ac06d816b1c9a392c9329487094e14b40288e568693617c9358de881e303c449e4231846201d63df926b00e908c617c843510be09441188e2d1c5e521c1dd852d081207fc253892104d238da128ce071c0a0eeca4384090a5a129c49380511c2108c642f805d0462094471f8e3d0776521c1a4852d0a5e03d46e4834d31c503167238e0f01ba00dc06243eb80ee091c10480170852107c7238e0f008a0374062c0730f7e1f0485387cd303e388c17c8e0f1c8e3a7c07591951b4d01de1f6820907d60824a41863f0f1a1e1403b80c523a2) (q (ReplayFast.packedGroup 6 0x35cc0e691931acd016602c8d7100ba005c6c186fd1b121aec6ba80e50f4d016602e80171b061bfcc0d4051802e360c02e80510dfe024c6c3405180ba014402c80751ace02540048d7305c2005c6c180e50e8a1d1c182882b0f9a025c12a80d308da11c48c889b51b01034e3c58075002e360c02e80e500a2359c02c8095001235cc170830510561f344198887012e0b5cb9d9149093a362435d8d80812f1d143a3906708da025a04ac74505720afc1998d7480eb0144c0d8075002e360cbbf8d81093a014402e80091ae60b8407287450e8e1bfcb9d830508da20b4c2c90cf078a35fc324979681276064028407580a2016402e874505720ccc15e8d7480a3005c02e80091ae60b840308d8301ca1e343c287430e8e0a5421c84231b0a35fc24f805100ea024c296852f28c635ac0f780f281275dfc6c08d850e8e0c8cab48d69219e5bec0e381cd064e03f4750407791720b5203acd85001235c46b9805d002e1e3439687850e861d1c3c5873105b6359c163907b2ef25a2461f85ff0a5a0ca4ab6985080a3002414a842300a20efc6b98d7f002e360c21c829100ba0b8407280752efe1aec7478d75227e4364150407586ca005c6c1849f1b0a01740048d7305c201840728d81078201dc191942f1ad2433c0c5817900ea0c9a03bcd850f1a1e14398852d0a5e35ac0bf930103fa12ec2ff8b1480a3002414a84231afe35cc6b8822f00ba6074a93881f1ace21a4028405d802e390c6bb94e300ee1f1440787c10f9a1efc0048e150e86024c02e81111c72025404580d31bfe0a5401b869701b6391481d83ca81b71d1c21c842d1c7a38fc78883bb1b2e0d4407a95f081a71d1c3a1808b015a38e43a2872f04960a2c72382a3139a01e41bb8acd188233943944095832605e40c58e451b924bbc6f4405d802e390c6bb94e3012601746cb80770f821f3491b80fb01b238f423693531c81017600b8e431aee002470a94e300ba0da471c405d81261d0c0458db1006a01dc3e2880f0f82423c3df90b321d6017404a8dc928a203dc71d811b01a6036c8bf972d1bba070c6f440db9c8a1d1c3a18e390a5a16442ed9427074e37a2069c557064502566d880952dda133c29683231c89025671c8db10ffe3774bde80f901d207bc1d38e3b03d2487c1b38e2711723922049c0770f821f340ab8e39012636c40b4815b1c8a37241af8e908127055c3a287472a0602546cb80331e22024c71e846d28fd02560ab87472be2073407e8de902be372203bc7450e8e121471e91d323c201cc89b8dff1b2e00d40ab8db1040e540c051947e80eb35ac0f18d6e80a7002400b8d831c3e390c70594e30cda607a004c009002e01dc72180db00a601d415d80eb1c6101d600b807529c600243a2874300ee025474180db00a6474c3e3883104fa390c3a3878b01a60b6c16a8fc9257e0d940da8e5d1b76430c0e68df281b7005c03b8e50812b0a14728407780ea002403b809501b60374075c35f1f91037614280f101be03741b487450e861d1c15180e31b5a0734027812d1bca03f40af8dc481bb03143a28743009a1d1c1278d5b0dfe03ac1b28343036a037415140eb818a1d0c3a2804d049e356c37f86f91c920bec13d802906d21d143a1874701c657c46d840df9c8e383c15d8e3481b702541428077002e01d4a7180090f160d7c7e482d501a6391c70780db1c6903766d88dc9039a057c6f440d38e8a1d0c0628b8e812b01dc00b807529c6002404a8fc901a638e47008e2901b7474c16f87c71062609a069c077001201d400b94e3012a3f247008e39057638a204ace0123a61f1c4188e3904de09cc397878b021a025418586fd1cae12ec7a640958e5e1e2c15c80032b3101de03a8009002e09f403b8e3904fa0a0472a80c504e608e4a7186ff012a0ae4397878b021a0b346cc94f723c102563a187451ab61e343a3878b2f123bd4725849919b901de13e8239050200243c2952a80eb01d413e8d7880eb00241898d87018a1d0c3a28d77002e360c37f8d5b14be0134072878b053635c40a29667049e0b6c16a977f1f92360495f8343093a35ec6b582e303d60c82004c00907a61a5c00b809500ea002431f878b1d06036c745866b1cea112c72a827d00ed025603a8009002e0254069865f0cd63a0c74580db81b6383c13e8e5481b700dc37e82e5058a0ffa069c017012a09c403a80090c7e1d1434b8e752a8a112cbc48e0f006e49ac3df885f2f2e39f435d88251c69025600483d280ef0b6c707977f006e49ac73e9173219101d600486971c8d007e0f583268013007c004827d1c71007e00f80091aee005c721863f1bfe62b43e3827711ae01da00fc0091aee005c72180df0cf618fc37c8e490cd638fc225801f04fa37fcc5680370f8249e43e68e412efe365c35d80f10121007e71c80098c7e005c00f80090df61bfc742866b002e19ec738844b29c6014c01b91d324f21f0473c87cd2efe46546d14009803e18fc00b827700ea0b9404a827d00ee538c31f88d311b2217c3e4807323a600240298e1111ea19ac703409580ea0b9431f801f002e09dc72880951cae234c46c866b10be1f2472698a9001223d203ac63f003e005c13b8074812b18fc03b4075a9c601d403bc68900961a1203ac8d5228d014e705827d1ca1007e13b8743002e360c37f825301ca18fc1328745003e) (ReplayFast.packedGroup 6 0x19a2003d179000300041b480068003001c00080170022538c02e8009002a003c01a80730f8e20c401882950cf61a5c0198df31c16059408c4033a9c600d403987c7106200cc6f38de505c200fa019c6fd0e8a1d0c0b2808b04da23ec4618033160252247ec40338e8e1d0c04580ad0716430c7ec8ad5160e29fc77390e7158d00c614580310dfe37dc711816505c260a405640318f1a1d1439787850e861d1c6f98e8302ca1bec071808b06ee01e4025946329123f5c580400f802a001c0008017002201740048747001e0a2c0188df31b764c9407e8dd103c6057c38640318f1a1d143c287470f161bfc37e8df71b7e388c7459325040e5bf407e80991baa50f44918e60801f00540038001002e004402e8009052a1a5c01886fd29c61e1400792d71c21003e3c691d30f8a203c106859f0066003c9048df8806748246eb40318f1a37cc7058037041a167c8db8dd0802b004402e8009002e005470f80331b7600c40e68e0b2326368a019c03300ba005c00480151c3e0b84003801129c61d143a1803501c601cc74187bf0f8e0a2c3ff88311c16014c116875b074e035c72e8da30656070c6f180f903d20d4c1aa81ad0c0e115427a92408067005c00480150e5e1d0c3a38377044616443348e808063538c3a28747040e073415c80451b450056000805d00121cbc37f803106ee1a5c11180148063017400086fd0dfe001c00b801129c60024018805100e61efc3e390a7106200cc7128e1105c208bc1168329074e035c7318059320a0c446eb81f301e63a4429683231d1100cea7180730f821f340198dfb232a364c0748075069100cea7180730f8e20c43df8033007201546c88dad01d21ffc0e18dd901f201846fe807585ee0b3a030d21f074e380a02ac2e129c600fe162830280730b8403987c710621f043e680d7007100ce03987c10f9a1efc8538033232600e6048821501b21aec7044033839a3644117822d06520e9c02c40318f1a1e143c5828b1c463a2c01887bf23c201cc6d38035078500c6853828b0f1a1e143c581f3241212ec73080311b7e00d403987c7106200cc194916b1e9a38d2019c1f305c21d1410f830311720ae471a8263046648bc1138dd480631d143c287470f16081c0e682d705ee2582003c001002e017400482990d2e1e141d88e510dfa0622000c001270600043a18253002e0044a71805d00121d143c2874700620b841af8369076a0c24061838d105a0c3c87590ef23a601cc003803500726074a7f875b106a20fc19a913b1bca36ac6f69503040e13c4c2c4031a9c6387c397878506d20ed401880730f8e1f244188887061245bc05b8e250992248c90485db06ee456a018c7450e8e00c401a8039006600dc6d78e1b1b2637ec09681c7040e293c8c84001802e0044a71805d00121d143a1803f06be0da41d380c300020ae40308e1905c60c2441690eb23c201cc01a805480c31d141708309105a43ac87791d323c201cc003803500b236b46da8263066246946d44001a9c61e343c2878b061620b487590ef23a647840398007006a015400080591b5a36d414583311b7e36a41f0854b146d016684c81cd1b1a089c6cd40559b2607346d74051806a00cc01b835d1b5901160199166807f005c00894e300ba0024148800505c200fc0ab91ee807f1d0c129878d0f0a1e2c01f82e9006a0e2c9e5403f8e8a1d1c02a812d04c6073415c83191b3100466bc836900b235a40288d7d00ba00246b982e100c2005c6c180e50e8e540c0088d89094201d4236846f08ea36046b3977b1d7257c40e685931ada03d407e97d31df9004600b80450e8e1d0c00880951b0a56fc8c2823e8023005c6c180091ae6018402e80511afa011402c8d691af21cbc3968d7f2886127c01f92091ace35ec0e680111add0256004805d00b235a43a3878d0e8a1d0c3c5842d0a760a542c882070bb617b415c90ab013235bc69689231af501d6022805d001235cc17080171b06039426391e3110901663a380450e86094c02c97f3012e35e403a855300a200243a280950f7a038c6c3842d05160df204bcb0b022a343a04ac04500b25fcc03a855300121d14397872d0d2e19c46c386dd0f7a27346ae405980ea025402c407580a2005c228869700e902560cb8d7880eb014400b872f0f16361422483230a5a59941694059822201446be80171b060164236846f1b0201d434b80950892602c0cf409580a2044400b8d8300b235f42378d810f1a15ec2c586ad03ad01d600480170f1a0a64228844b276a4a9202cc009300a011400b8d6f0f1a1e143a187470d2e01646bf842d1b0a067c2ff854b05cd016602280171b0600246b9806100ba039424f8ed3002222046bd989724123622022c05d002e360c3c286ff0dfa361c6c4869725ae01446be80751ad2010c02280171b0601646c0846f077a017437f8d87001235cc0308d790516065c0bf8d711b0a35ac117851101ee0dc203ac045002e014402c8d8100ba360c6be80091ae60b8403080e51af2064c0c581791b0a35bc6b585dd03c605ea022c0171b0601446be80591b0211bc1de849d0f161e34249805d0dfe361c34b86fd1b1200246b982e101ca1e146bc828b008a35c40498d6900ea4b5a049c22f00c21d143a18747064a2f0c5e580ad2a022f34288811301520d6c5e9839329c901d66b8805d0012)))) (q (q (ReplayFast.packedGroup 6 0x1d1439687430e623a1c37d80131ce61544aa28645172a02140a88968802700440098df503e6000407687431d0e01b43a28425096e10ac06780151c56021407182a31ca605cc14487f90ffa005c40e9374802b001c397872d2e49004e00380111d12391474386fb1ba6017c172800101c2078c0098425085639a474084a1058211d41ba8da480273a1c72280071d121d0c7399545094e1914bdc8b95018a3882008c00700021d143c287430f16004c00a87192a8a110421d8011003e176c2ba85ed00620a8c01f80390df600cc01b8dec80731d143a18dc91c7e054401ac645172900ce01f80010066372c6e78dd105061ae46e340338e861d141518151006a2e543228e648063001c7458dd51c8e3a0c73a8df700be078c172922301ca127c443833a803f005400980072a8a00043c587850e321104008843b0e861d1c2c8852d006208040198e8b1baa391c7418e751cd6395402f82e501ca127c90283a7219e007c73040338e861d1c000806d0e8a1ccc0718e2b009a0a8c6ac81730ff21fdc3fe881d1fa6241445f838707161e5cae285e1171e0e3494f812a8063001caa2878b0f0a1c64000878d0e8e00c401f80391cce38f46e68ded1cca1bf424f82e500be078c019403f800e00047248e851bae395c6fc8e7701ca127c0f182832f72389201cc001007238e4141828905b900e63a1874505460b9437d803701c200d46e7864506da080c6a54037800237cc6f78deb093e0eec322828902a6627a01ac05f0df60b94000878d0e8e03840f1836d1ce21284019c37516e100c60038e8b1baa391c7418e751cd637dc17284a100be039490281e3079900562228000802710bc000400f80021114004c001051e394a003c001001e0a240008009088a1e143c584410e3a10ec217800f0332004c003878d0e8a1cbc39687430e8e510c0718e471c1e00540df80df0d760b1c24995b91b4d00560008009088a1e143c584410e3a004c3a28743001e0664397843b0e5a10bca2180e31c8e0a0c71182e11cea39ac1dd8043000e5fcc741849f01ca383c16a93630d76024c2378e7c8013004c00a83230a5a0024003800f00021d143a187470f160044045866902ce15645f08d03051e020c7078df7049e084c03b81be802b0024007803100010026003800f000219ec019800905060052004c0330cf6003c000872f0e5a60dc01a801300020214191852d0e8a1d0c00480e2806b004c019867b001e00043a2872f0e5a1e143a1878b0e3a00d433a808501c500d614180008067004c00380010856109400b80350cf61e143c5871d0e861d1c28880331a1a37fc37f8e0a806b0c8c296867b0f0a1e2c38e800700021d0c3a38e3d1cce1bfc03285b12fe500ce3a287430e8e14443118d02802f19ec3c2878b0e3a1d143a18e451c1a3a0473486ff0c46356a00ace211d0e1cbc39687431ce619d41f24013800e003c009801500021e2c01980350e8e5b5c07f80830e861ccc491801706fe073416d8b42806b00040078283000e1e34397872d0f0a1d0c3c58dbf1b7a1104217843b28860f845ca40158002066400a4033801e0a3c0004013801e00041478011002600043c6874701062dc43c582db0e8607cc49188b901e242f4bbc40138e86001c008808b0aa6003c00087450e5e1d1c3c582830066004c01a8037007236b46d886231a0609342ac946d01aa356c1bb86ff03563f346dd82d5008d00e60e68016806f00043c687850e8e1e2c6df81cd009237dc0b08dd4806700043c6872d0f0a1d0c3a3878b086e00cc6df81cd2dae01241769462806b00043a38db7039a01246f681611b9900ce000800f0506154c003878d0e8a1cbc39687850e861d1c3c58437084a1c7433a819d172a17fc0e683e0800f003c0008017032a03b436e81f300661ef400394bc80671e2c0078001002e0a2407681f311720b540ca87470e8a00cc9d389cd006a0a3c06f403594fe15945b340338f16003c0008017051203b40f988b905aa1d140198e451c1a38cc15d828f1722273474340338f16003c0008017051203b40f988b905aa12ec10087450e5e1d0c2f69347019e0d2c17d8441088a5584a0795bd1ab100c61478e86802f000417f820c802b063c6de400f80021d0c3a38e39001e005472a8017088210bc21d8e511c9a392c07286ff010a1644296920510ce433c41888811da611b423a8d992b720ae418540178002021472980151caa00043a2872d0e861d1c39886690a5a083cb6b80fd0aa24dc421597ef03390056000872d0e861d1c3988431088a394c00886690a5a154410780fd2dad00460428000801f0f547288e390dba00043c687850e861d1c3c5800f1caa10c4222843d1c9a17fc7988e531c9603b40be88b91c52004404592c91b32073414682e91c020b5415d81be80230004729872d0e8e1cc4a5e86e306b245dc024820e801f38e41ea8e5101ca18a42ed80010e8a1d0c37f800f085e10ec7268e4b093e1ae42648005110209fc8678e01083a188c31f80c51ab5003e1ea80010f1a1e1417585fe800f2934b2b4001800e00043c2878b22f21aa468d84ad001e1c62003c0010d52001c00087850f161c7438c84e300221734431401180021e2c3c291650e39001e0088001000e137c25687852d560ed2008c001000e137c3c2878b04d24372007c2fd03d900263a1874709be) (q (ReplayFast.packedGroup 6 0x2d12071c04b00b624043db80790e021b7406c81a501c21bcc071804a81c3012c06c805b12021edc03c876d164653b458e80e10e021b74071c6972edd0386604813906be130458980db80a61a5c5a68fb5291503660a4804a81131d2c3a88b30807f06e4ad78b81063a15fc4ad400d8b7a003402981070526347413c402d8b7a014c29585c9005a186c01f40138112004a06ac5970011029ea3980db181a0384b188d47181a029c045800901c607d406a8d03049a0364b8780c2814f0024071904b1a0613b410d8d5f04b2315c3ab80e5016e26f46ad9631055e1b3ca30800f26221e4c053891108a65362072c7890261038eb188c0d1a4e000c62b830f01b6002436782af1abe1d5407186dd0d86114c953860116c1038e2779497265624440d388a92c7206ea06dc0db2c61034e3d080d281b7036c06b8ca881c302a4aa840dfa7be002206ec8f704cd036e1c38c0c81b3356c66984c11abe340c06b800909da4b8c4fc8453172a184c13340d7837216cc157838103c227944af40d580ce340a069c6d5012903161c38c0e80cb1b6c2db80648187158c08a8cb0800300044d940b780020d02054c0012d41025e00081a8812b0004946409380023e2a048c00123b1020e000969e80ef0004507407580023b8a039c0012f1901c6000973e80db0004b58406b80024622032c00125090186000879080bf00043a0405d8eba3bc2029c5bb00a501662cc95850bc10156159814a80a7485c22e4051996e0e1c60d404987162cda023c1090011011608a881d0e51010e5948b0f260a29b201fc23b05dd00e6c718b26806b567ca2c8453111240047e995c08067416c62c40098012411400490e50b9d00a688189e72c1500561c68cda801300a401982f5002a090c025835f001219841c68ee0801300540198029006a0a5c0044035802a012c02d890311760d7c03c8035003600e412590e7178e23245eb81f5046e3fd456b847b17f100e60198bb5002a012c02d88fb11860d7c03c802904861d2c01b8bc71fc62324301862d17ae08d45a680b2806f0ecc26680a3043626acbaa4035802a012c02d88fb118601e40198029006a092c12a825b070e23740958111006e31a495483b30436133201bc8c90c5a31e41eb82a4806b0054025805b120622ec1af80790066439c1c3812b18d2232463c81f5046e3fd456b847b192900ce0008033006e00a400a8243034a000cb5082af28c2311c5fa8d351a624e3c1258cc90072443c47d8901106e1edca7f80351dd234da01ac03517e900e60d28d35055e1b3c33d86811a6e1e8438c886b18263bfa01bc029002a06945bc4035ab8e116c573811519e100ce5a980151f96012c5bc8029806600a401681c8806700cc00a94af006a018c5fc968f0036090c35193e923e25a645eb838d0ac243e4a728fd717ca5bc45fb4035806652bc33c4033a95e0a5c00080150d9618341d094af048600cc1c580350cf61a0494a961f2ade2dec5ad83d7047a59b4b9a8b68806b0054a57838b2d1e2ddc0198243221e4fa4a0e8b5b169615848cf4033a95e018cac540318d96086c43889bd05a201aa00acbfb070e325c000824316fe005469c81011a7e1e84ba88f9303960744b5680ef02aa412200fc7a3044640ec0aa9162802f582c4f3924a802b2dfca5b8c42802718341534011842253d2007c6dd0dbe0c6a004cb1700e22fd2003c68121750006398878b0e8e1d0c3c2872d0f1a000400380090aa602140078443085655140088001001e110c003842b2a8a1e2c3c28719010a00243a187472b7e2b3c09782831cae38e437d8e54801f0004042800f0012154c003878d0e5e1e143a187470026012400f8447002e570c20c801528c624b433440178e8e00040098049003e001c3c2878b0e36021400780090e8a1d0c00b8e491cda3a147458e570dfe595c1448d5b0c46384200bc7470002004c024801f000e1e143c5871b010a00243a28743006208fc0ce8016806300242a987470002004c0248031001e007c223878d000e1e143c5872f0bfe17040e684990bee1afa018c00f0012154c3a380010026012400f8447010a540c91d401f800202140048553000e1cb43a187470e620a3c2188697050e395c72685510061004e00080850012001c3a18747002614b400f828f08621a5c1438e571c9a00c61ca8ace803f000404280070e861d1c3c2878b0e360024009852d2b7e0c442a986690f1a3cc4041800f0e8a111c25b80cf002a038c74580179c8e1bf474140138002003c0048553000e1e343c2878b0646083c6e08db706220a24141828f1b5a36bc8698dbe801f000421e8007084a551400485530f1a1cb43c287430e8e1e2c3988085001e00462968551064601246e08db91b7e595c01a400f8002021421e8007084a55143c587850e3210dc00487430e8e56fc567812f050606f472a4009800e00043c2878b24b2003c004800700021d14397872d0e861d1c0088e87010a01247298dbd050619c407140118002004c14480108027001c000842f2a8a06143c687450f0a1d0c3a3878b1caa038c02482e880230004217843b000e004c0088e8a8027001c000842f2a8a10ec22081850e8a1d0c3a380e30506012409783111b5a461c6db4011800239d47358e0f050643347114009800e00043c2878b24b2004400480111ba639140038e890002) (ReplayFast.packedGroup 6 0x4fa40038a490056001c00f80a903ea00541cb975500dd0056003801f03ea02a400a805318823fd49ec8773120622ec0198031006e3522019c015000e007c0fa8c4101523fd49ec877311f620dc015876d0d9e0abca30969b049602340268c53028253fa018c007003e07d400a80a91fea4f6401587bd2dc6243200fc02b000e00c42bf85c7007e007a018c0070056000c7fa800700a600540188033174e03445e580ad0ea2130496f4033800e014c01880152c1a0e2c5c68a792da22d3a018c0152c3500ae01593e9000d00ae0498007002a00aca57805303ea310401880a908b64f64207877311f2240c7e9883f1176042c019804b006a0314925847b185500d600a815880670054bb8837b189500c6015800703ea0da404281a0805700ac52a94af000e091400a820b00660e1c5f48031181d00ce01594af000e091400a8c89195600c60b792888057001c1228218800f00c4a5780070062133401580350082010c00a800724e200c4a10805b120622ec00a8045024d00ae0208015000e00d4938803311f6011c0348afd00563402034c047002a001c01a92710066240c45d88fb008201a4015810a80d30054003803524e200cc48188bb004611ec65d402b911600c4015811526d6016606b8008808f00d40208015000e49c40198043120622ec105804598da11ec6534043870e00aa020c015000e00c401586d50f42025411b86a92d5a0d7cbfa84d300820e1c1bc40418daa1e84030895f076a0c1c0e88eea806b02a40184007806252bc0158387000e00c400a836904360ebc1c6803528423b84655403580620da410d83af071a435c36795c714aa0054055940904b600d4655812b194e23a48548561251253942738c8922ae329201ac21b137a031c0584007806200ac00a838706d200d46828c7d2b8e086c68083af071a001c0578cfe806b52bc018c035008201649be8369006100d6020804316ce01a40118059006a4a8c12f824b005629cc351879f11f64df441b91cb29fe50741f38111129a4054050800880870e2c015404180b2010435185612546097c12b806900561db48e583e707163c7cbbc89712735010601a875100561dcc02c83292546092c394811105860e1c12f876d0d9618340208043007207dc80a8046808700d4194802b007256aa020d41d00b100d603480590056010403c961f2cba0f5c125838b070e2c945948b31165602240218369027e011459680352d96002409e8216808b0164020965d04be095cb0f807900d2158454e8c2f2cf204aa020c059008200ac9bf80592546092c034802b07162cc45958089221e158447d80450e5229b4088803880d35a3c02cc02b002a54b4015805900d2024c2e381fb002a556400a949f16d9024e00a905880d300ac02c801527522cf202cc02b00b201a400a802b167a0e2c5c1856100664b0c47d888b26d600242d9809b016e2d3c23d8b8c80d300ac00a8111022a01a41c58a790073021410d980106d2066c2bd8225068a007401c40698056016600a8003167900ae02c968f00562f8c02c80cd00d2006c2b094af178201045d787510ee623ec481888b1176024c004839f28b1024e00d8561027a11ec5e9402b80b252bc04f937d00b2033404f806901661b2c30683a1003600ac3d5894d071a001c9448bdd17aa024c9f8402b8d9600aa059d68f00b1027e02c968f00b20334034801b01660024a5794ed04925074427809e81671d2c2b0905b11f23f4c3708903117623ec454888b002a4c3c91f945908f64f0a04fc01b013e59d4ad781b90ac2416c47c8fd325d2251204fc01b0ac25b2a02cc0cd00d200545ed8c0f01b2006c2b0905b120622ec87c8be90166016423d8bca80b315842df80590012416c48188bb0bbe12f404f40598ac2416c48188bb11f622a444580588167005400d856120b6240c45d88fb1152222cb658bcb01361b3405940d981b20054054905881b300545ed8c0f044630245d385c703f62fa40568ce51fa213ac47d88f91116224c28a8d150222037a066ce592b8e1b9419b87a10d52005460786c92f0a0f3c6ab86eb060d02ce1d6800880b34c3c276811100b1028647c8fd311fa558cb35941680ab033402a40778d9a0e1423087aa8097005463696f9191100de66a847b1ab9009e30980db00ed009630980bf01920aa44d1401581b2012c00a861d1fea02ca00ac04b01b202a400a80a1006e00940d2807900b623ec0138c7118ea53b4637822904961d2c9438bb105860a740ed4027834a0364367954f1192020c0134025802a01e406c836f004a2324054820a804b028400a802506de00dc06c876d070e094c05494ed04162f3487c8fb51789009601b838717a500560128037014232fc00a8c65070e2f0a00accc329da32f406c8b47002a28fa012c025062e036402d88fb1152230c03c92eb03aa035c0d380dd04960024229859d0c4d009602d89010f6e01e4050943f01b202a401288e7263a0b9436e84c101c223ec43a82b90d9e49a42299291218a11da070cc7f014250fca7696be814303641af823680ef028403b40db855a27ba01bc04b00b623ec461807901b2187405190e7049618b40d283d7272200da06cc04b01b20d7c18040d981b2036c0d2979481b70384025835f01b201e43b68c09034a0394071838702562cfc26080db224d039606c94ed070e))) (q (q (ReplayFast.packedGroup 6 0x17d2038c0c7005e025c1e480868077018425983ab06fe1cf461b40059ec2001401d864d1eba3d0a036c00b00a2011468f81d9008e590c06c80bd0736029411587aa80b31cfc006894c808f020c03f806100a2011c0678009097658b2028c2b307060e0439e982e808f01fc020831d008a07640eb8d1f12ee25340178383011a03f44de8d5122b6002404580e70d7a01b429e83a9067901161088e968083024c05f8008801702a402c800b055e4bac1c0873d016100f627690392669002e001803d0362069c36782af008220e4b9984530dba166c45789170f26002c068969b0265010647b80b0807b010401e82af015e0e02020c03d03620abc0998099210900f602894b7000e5a9c02280d1008e01046ac803d11ca230cc2492e6807b0abc03886cf0e021b7401e891a81cb4e140684041808e1304020406b80d60482016ca55015243944a4835f0116039485e838d03fe0e9c1cc80e90066022482a8911111600b415b96bd00f24da404f40e981ca42f41cc81ff071a43944a4835f01160e2c0258031061e1ed409a96bd0055039687280cc81af0e2c037402d84461e8c60483b50f4604c408882230b72075c05497092dd2439404580e52b720d5c2ba81110f4604c411185b903ae439404596e901525c2407295b906ae17a42a9802d01ae3964adc811103ae03341cc8105018212dc85a844b0d461a5c00380d101d2045404f825301660e72074c38b00f103963d18074805b04449ad857f005903861c5804a81bf0e2c02d40558f4201541e782b081b3164c2ea40098b560022067c467001102fe2348008813b06e400440938a0a0022046c507001101fe2d9800880cf16bc004406589fe002202ac7a12fe900b60549342804f02fc02a40258c1a0e3a00bc0d301b1003630c818080030234a57800700660004054801b002e025426097c301a20a4c36786f7001a114c93486dd004a57a40168553004e04ec565809d2932172403c4027800e006c26097c3004e0342016c017012a02a400d84c10066000400494af000e3b2423d809f116a07d4445807901665162013c01b0aa600b403c813722ae5262012c001006601fc054801b295e001c00b809509825f0c06886cf24d21bc49708a4d0132087c1c4878921460e944b0400d812a006c2608009001a07d403c80b3247e4a6c470400d8036002404f95930aba003409b401780fe000400485bf0146019400d805300f2019c045821b149e07e41c440018002025400b8463004a02a41b980270e7e5adc4a840178002025401994af000e034423196a9284a0882000d4af000e00cc23680df00fe024c2d980a90036038436e97e9239a1b3c154926908d2119c07285cb019e027c10881b31a3e075c505802f00020224091801700f1039605485b328264f42070c0a900361304236807f006652bc00380e100f202cc071809f09fe039423d88b51166222cc2640e588361d94019855329324dc4be7814301121d5c811867b11622b2c039c07313e5038e2aa8ec881c307d4879809f0116157476440df812a52bc003803301a202a400d84c12f8503768af808a81ab130404a407f80fe0236028825280ff1b3c15794b7000e5a6ca30808d0066092c5d980d08023007c164808f019a04e40198011012a03540038063031a039412980e108a611c406e4011819a00cc30980030112014c09e85bf00fe01e4004801107c60fc424b87ab076e40ca06ac01f05920b2c04780cd0006022409c80330eae035422984712376094c06f80e281ab000c07580e101d219ec34780d504a503a6001808900661d5c07484bd0982094c3d090fa81cb018c34594e704a6025426080e481c30f5c03f80b301c101fe30986cd00fe16fc008849681d7000c04493ad1e32047c045809f02520022074c613006611dc43b8873118a22347e988a70c561e4c39286dd0b2e570c004809f023e582c03c40e58c26000c044875700c606348e5825300f20f5c07195bb0dba570c04f40d5898211b438388e5118621d4454847707ae0354070d01b000d035631380b30e4a3c6408f80d481bf04e412984c1019a1b7401982530dbe034400180890eae037c1c687b901c1038e38288e30f25038630995170b9d037e30990a50dba49a4a8b8787013e04c40b8808a81bb023c80092030dba037438288e51116033415a86cb27d247c443880792d325104a4c838d0a2600cc39090a481bb0b2400f40d380a20332064c095049e026a038c31f068d014606e80510552209c06587a11aa2441a028c0dd0cae034405b87a10daa42148e380d30192032c05482d100e2074c88390a302aa0e3491c83692d5a0a24005808b097a0d5c2a9820b27c60142069c0dd016e1b544318997299e1b0c30c80d30b7e134c23540dd8f421b5417840a7836e0022003c007014d01460038050801f001c00740db800e58ca045c007011503660038edc81af001c0df40d1800e2e52066c0071685031600396668167001ca8040ab800e1fca050c007191d027e0038bee8137001c5aa4095800e2f42049c007177d02260038bac80f3001c5f0406f800e2d92034c0071731016e0038b888097001c5ce4047800e3592022c00719c1010e0038cb68083001c6a9403f800e31ca01bc007184d00d60038c828067001c60d4031800e2cba015c00716e5007e0038b20802b13e40044007800e) (ReplayFast.packedGroup 6 0xc0668021000a000c00380010016014c0068017070e0b6409580a1006e00c40bb808a800b000c066800b000a1b3c00880bf019e000c0108053002a27ac04580070002003403390630d8e0e1c00b812b0142010c018855d1d921b7400791cd055200bc02293cf014e048c087401fa0be1f0a008c01500ce0034bee8056800f002c0028007002a019c03580110015001e005800d2c8500160168021003e002c9f4800700a6034400b800500020e1c00180312f85007e01983870006010a009c75525164da2005c00b00060332005c0010056007c054800b070e04ac0218035002642c436c825d038a00c406886df01c602844fc856301161b4ca044013803e002c1c38035008602a4095802b000e00e401f803107b2120c068801301160da410d83af071a00a405087650076154c042829d15964ddca08807280770f642ef8ccd27c5004e003801f00160e1c01a8039007e0f6401580a90256158c00993f48073007c26690e701460da410d92a9075e293c07f89f30672519200fc01f019900c609584c1007d00ae00b80218006034a00bc253003e005a00ec07f00c1004e445964880230864006c40d016a07d4002c00d0199000e00686cb0106000c01e8012800700340f885bd0076004c1c5808300060014044801b034e0044c1c809e8023560c06e400d80260e2c016801b0022027c00e800d0056002c0018a49004213bc044826b01aa094a015c00b00810086772808a801b0074008802d000e04dc04f80b300f2025480c888b116a0084364800c8043006c23d8252803b00b400e4011805a004400ec05300610046008820500260e2c0168011149216f401c8003000e006c04a8253098200cc241939f01a1004601c802d0016001c010801d0096007c006802b012a094c03c878f00220444ad181a72bee0272008c01b09821464610888f01a221e4008847c804300b400986c90079007601c802d002600741008211043e136c068838b0056006c04a82530066013405d401d805a00e403e801d0116011c01083570aa6012c01c801f005a003400d809504a601e43c784c12be6077404e808f2c3a5162010c02d00720074023807d0042022c005800700260444027932528fe012c028824f01920314006802b003601e4260936519620272028cf571d86057c79e404b8026001c1c580b2808f002c001814d2dd202f49ca8046807300b48258013007200f61c5800c8073086cae840318d9a00e2015c01b293201e200fc38b002700b401584bd00c61e84009965901a1004e005805b00c6135c04d805100de017c009800707b2000c018804b0eae01642768603003e069c01e808b2ef209049c0867b061a015201ed5c700c5007e005805100de0164025800300621d5c01e830f003d018e01584bd0016017c025805900a201bc0018031015616fc03b83b7000900ae005805b00b2017c025800300621d5c028806f0056026c2df84d7000a01a40d39335115e22a448b88b50f26536c2ef86dd01a2036c5af95cc8057002c02f804b00b20144037805b0056001c031806900da0194bbc406dabc627e41eb80e480cb086c005805f00c601a4306805100b6154c5af948f0c6a0f9c1b0402b88da002c02d805900a201bc01583d92bc65de410d80652c6a01a2032c05100165de42a9861d00b6012cbe18b5f01a2051c20d84b1010211348338aca80bf002c02880590d9a026c36480ab0d96001c015806f07b201a43c784ed00b6578c5af97790436017c0d39335115622b444688790a2e594423e405f937a0c740ec8d1f2b7224749e0802e805701bc015805a80b30144005806f00b601fc01d80b70d9a1b2c04d80ab000e0164015c02b01b6068a02cc00b00761b2c003805100de1b3404d83d900fe02dc055809d000600c403280090096114c35a84770702548c439405180a24fa400340518016014c52480ab00d2014402c80d08083027400a8a310081016600597c300950146005800300a63b94045805b149202ac2de803100b201040bb8050808316f404e8041063a1bb4ad1405980b2027400a8a3080b3002c00180531dca022c02d8a49015616f40188059146213a427b826b0055016602d80310116069cac18051a73e00aa023c00b001a001406b80470f1200e4005800d00760e2c05580c30262022a023c00b01be003201cc5bf0072135c0024039801a002c06f800d00160384005800d01ae00ec0058003034e4cd4455888d07164db4018808b221a0da410d87de801b00ec0198079001a00e412985bf000a069c0d89335115e245ca6d80d104c228a201dc09d008d00e603c84ed003600cc0068253012a130400180890eae00e44fc847b25c6034445984530c263f4c97940398016000c00682530036025426080790066154c09b9499010a0da410d8039282204940638871000e5f0c06883770d2e09c401d400d803601e40058013000e00340d3809d09ae02ccafb95c7293100360058013000e00cc00d8079008e13b426b80b32a522984ae3808901a252643ab8603001a53749c0403b8c26006c03c813729321d949bb808502ea19ca006c03300f23b5c0444005aa52002c028831d008e01b406084b30076075c68f939300f609ec02c837f0122590c4e48005001a25c2002c07b000a1cd41694005811647144e4807b01a2032c038805f3102105c002814f05da)) (q (ReplayFast.packedGroup 5 0x2c004938b0f3a003c1118075000e086c1008015128e154c0028ad51d7a2b1c58385e322a622d4580888b0d3e40641eb91ca800b00040058009002e1884007821b208a28dc001879d00ea00440068007000a04d45228cc2801700040049045002e188400782230436003400380231a4231440028af88013000400b9045001200640078223000e008c001938b0c42086c00d8c3b153e313400586df0025006e000800f0446001c011938b208a086c00689470aa6006c0e08ad9001630841c58d1916d61a7c05c401b8002003c111800700464e2c10d800d000a2bcc0d78af107161a7c05c8a76803300040078223000e008c310879d00ea086c0068c29157a00146624009800241149c58019002e003c111821f128e154c00440198ea61d540e04009840228341c6801f2c8601fc04e837f0e7e0022001c001002e1884003800f0446086c1008015001a251c2a9800300462b4461a830f208a4e2c51b8ce91a0e04d42f088b72402417c94e88431e863d2c326805c8007000400a800d208a000c00c80b90ef5006600080030172000400b938b00064e2439c8621004e3cd4000800f002e000c3ce8075043600544a3843b00fa009400c8889114e006c000801727121ce400780270c4208443ce83b128d60cccbab401b834e413404e4019800213ac00689470aa6001caa9947d2031005e000973900021aac00093890ec2003405c8017070e012200bc0010172001c9be8001017200341c3800f0436003400c800516490046000800f0422088c82296ee801f271c000400d8002001c00790e52a82006c0568011002e2f0c5e98815001a4e2c5e686df1a262f3a006c001002e003caa080ad21ca006c0038bc300222f4c40a84eb130e00344a385530ef20d8c5d08135147609ac818910b1762128444a889b112e0e441c9888b11521ff445b9741065a0cbc43e8805098e50e403f93690bc2460c37c809d20c63cba00bc00121ca006c00389470aa6005400b8be317be13044fc949317b9005e00090e5002a0044aa080ad0036251c2a9879d002e008434f91cb0d960f5c00e94371112578c44984c12b522eaa010c001002e004427590e5002a5504056801b004213040159493005100ae00090e50036130400889470aa627e48a98c0e805309ac5d44021800200442759541015a439400d89470aa6302c81b8baa802f5ce400040159a260002008c0011a2600040068bed292600340e08001001a439400d800f178a13044a3855313f22fc2007c89100010036822800080170c5400d4007ab220002002c0010eba04d418789470aa61e7408a8ff30ff221040b68a590669000e3558001805a) (ReplayFast.packedGroup 2 0x836b0002000c00b86210f3a003c03a80070436080400689470aa600240058011000a30b4552811d1871004600080030016002400b8621001e086c8228a3727161e7403a8011000e00344a3855319da07046638ae3022a13046108f251e8a34a40e7838b21265522002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43672 : (runProg 6 (evenMask 217) (s43672,get4 s43672 0) p43672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h111 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s43672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,Z4555,Z758,Z758⟩,⟨Z1763,(R Z5398 u90 90),Z1763,Z1763⟩,⟨Z2507,(R Z6362 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u100 Z185 100),Z3691,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1000 84),(R Z4784 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1954,Z5548,Z1954,Z1954⟩,⟨Z2671,Z6674,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z4893 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2123 121),Z5776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6993 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z579,(R Z4255 u90 90),Z579,Z579⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5291 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2280,Z6006,Z2280,Z2280⟩,⟨Z3121,(R Z7591 u28 28),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z799 78),Z4603,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1846 100),Z5424,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2570,Z6434,Z2570,Z2570⟩⟩,⟨⟨Z292,Z3729,Z292,Z292⟩,⟨(R Z1046 u53 53),Z4807,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),Z5570,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u84 Z2707 84),Z6748,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z470,Z3983,Z470,Z470⟩,⟨(R Z1282 u90 90),(R Z5206 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,(R Z5801 u127 127),Z2177,Z2177⟩,⟨(R u57 Z2940 57),(R Z7085 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z596,(R Z4301 u90 90),Z596,Z596⟩,⟨Z1590,(R Z5316 u90 90),Z1590,Z1590⟩,⟨(R u111 Z2323 111),Z6078,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7736 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1862 100),Z5479,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2614,(R Z6510 u88 88),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),Z4854,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,Z5715,Z2044,Z2044⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6795 u88 88),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z522,Z4026,Z522,Z522⟩,⟨Z1373,Z5232,Z1373,Z1373⟩,⟨Z2224,(R Z5837 u127 127),Z2224,Z2224⟩,⟨(R (R u121 Z2964 121) u125 125),Z7223,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z679 78),Z4346,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1672 1),(R (R Z5339 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2428 111),Z6166,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3352,(R Z7764 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z4722,Z909,Z909⟩,⟨(R u117 Z1903 117),(R Z5507 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2651,Z6594,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3825,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),(R Z5752 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2833,(R Z6891 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z553,Z4215,Z553,Z553⟩,⟨(R u96 Z1426 96),Z5272,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2254,(R Z5867 u127 127),Z2254,Z2254⟩,⟨(R u121 Z3047 121),(R Z7452 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4398,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),(R Z5380 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6270,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u14 14),Z4567,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1788 u36 36),(R Z5403 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2522 57),Z6378,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4790 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1959,Z5553,Z1959,Z1959⟩,⟨(R (R Z2691 u20 20) u36 36),Z6698,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4901,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨Z2905,(R Z6997 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z583,(R Z4271 u90 90),Z583,Z583⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5296,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2285 100),Z6026,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3202 126),(R Z7596 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z803 96),Z4626,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1850 100),Z5457,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2584 u58 58),(R Z6454 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1053 117),Z4816,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z5575,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6752,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨Z2187,(R Z5806 u127 127),Z2187,Z2187⟩,⟨(R u57 Z2947 57),(R Z7135 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,(R Z4307 u90 90),Z615,Z615⟩,⟨(R u96 Z1639 96),(R Z5322 u90 90),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u111 Z2336 111),Z6102,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3319,(R Z7742 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4682,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),(R Z5487 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2623,(R Z6530 u88 88),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1090 30),Z4859,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),Z5726,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z6829 u28 28) u88 88),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,⟨Z1378,Z5259,Z1378,Z1378⟩,⟨(R u111 Z2232 111),(R Z5842 u127 127),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3018,(R Z7255 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z685 78),Z4358,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),(R Z5366 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2434 111),(R Z6190 u88 88),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z4731 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),Z5534,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2657,Z6614,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3829,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z4878,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R u117 Z2854 117),Z6895,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z561,Z4226,Z561,Z561⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5277,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2264 u36 36),Z5958,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3060 121),(R Z7524 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4411,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5384 u90 90),Z1743,Z1743⟩,⟨(R u111 Z2485 111),(R Z6306 u88 88),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4579,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1792 100),(R Z5409 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2542 121),Z6398,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3713,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4794 u90 90),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1969,Z5559,Z1969,Z1969⟩,⟨(R u84 Z2699 84),Z6719,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5194 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5788 u127 127),Z2151,Z2151⟩,⟨Z2912,Z7025,Z2912,Z2912⟩⟩,⟨⟨Z587,(R Z4279 u90 90),Z587,Z587⟩,⟨Z1571,(R Z5302 u127 127),Z1571,Z1571⟩,⟨Z2291,Z6046,Z2291,Z2291⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7650 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨(R u1 Z817 1),(R Z4646 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1854 100),Z5466,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2602,Z6474,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z310 7),Z3756,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),Z4821,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),(R Z5580 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2749 117),Z6759,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z499,Z4007,Z499,Z499⟩,⟨Z1358,(R Z5221 u127 127),Z1358,Z1358⟩,⟨(R Z2210 u47 47),Z5817,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2952 121),Z7189,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4314,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5329 u90 90),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u126 Z2382 126),(R Z6126 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,(R Z7752 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z4691 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1870 100),(R Z5493 u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2635,(R Z6550 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,⟨Z1121,Z4865,Z1121,Z1121⟩,⟨(R u100 Z2061 100),Z5740,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2809 126),(R Z6847 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z543,(R Z4046 u127 127),Z543,Z543⟩,⟨Z1386,Z5263,Z1386,Z1386⟩,⟨Z2239,(R Z5851 u127 127),Z2239,Z2239⟩,⟨(R u57 Z3022 57),Z7294,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4367 u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1701 65),(R Z5371 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2449 111),Z6214,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3376⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z947 84),Z4773,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z5539,Z1928,Z1928⟩,⟨Z2661,Z6634,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z4883,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z5762,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2863 117),Z6900,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z571 u28 28),Z4234,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u30 Z1450 30),Z5282,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2271,Z5974,Z2271,Z2271⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7529 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4419 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),(R (R Z5389 u90 90) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u111 Z2489 111),Z6326,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z795 78),Z4591,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1797 100),(R (R Z5416 u90 90) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3722,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4799,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1976,(R Z5565 u127 127),Z1976,Z1976⟩,⟨Z2703,Z6733,Z2703,Z2703⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5201 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5796,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2926 u88 88),Z7049,(R Z2926 u88 88),(R Z2926 u88 88)⟩⟩,⟨⟨Z592,(R Z4290 u90 90),Z592,Z592⟩,⟨(R u96 Z1581 96),Z5310,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6062 u28 28),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z7692 u28 28) u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1858 100),(R Z5472 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2610,(R (R Z6494 u28 28) u88 88),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z317 7),Z3761,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z4849,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2758 117),(R Z6782 u88 88),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z515,Z4015,Z515,Z515⟩,⟨Z1368,Z5227,Z1368,Z1368⟩,⟨(R u111 Z2216 111),Z5826,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2957 121),Z7197,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4334,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1659,(R Z5334 u90 90),Z1659,Z1659⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6142,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3337,(R Z7757 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4703,Z897,Z897⟩,⟨(R Z1894 u53 53),(R Z5498 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,Z6570,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z338 7),Z3800,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z5745,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2816 126),Z6887,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z547,Z4199,Z547,Z547⟩,⟨Z1391,Z5268,Z1391,Z1391⟩,⟨Z2246,(R Z5856 u127 127),Z2246,Z2246⟩,⟨(R u57 Z3032 57),(R Z7413 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4383,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1729,(R Z5375 u90 90),Z1729,Z1729⟩,⟨(R (R u111 Z2453 111) u127 127),Z6238,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3384⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3675,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z958,Z4778,Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5543,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z4888 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5771,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2884,(R Z6961 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z575,Z4247,Z575,Z575⟩,⟨Z1487,Z5286,Z1487,Z1487⟩,⟨(R u100 Z2276 100),(R Z5990 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3117,(R (R Z7578 u28 28) u88 88),Z3117,Z3117⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4535,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1755,(R Z5394 u90 90),Z1755,Z1755⟩,⟨Z2497,Z6346,Z2497,Z2497⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z765,Z4559,Z765,Z765⟩,⟨Z1765,(R Z5400 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6366,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3692,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1004 84),(R Z4785 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1955,Z5549,Z1955,Z1955⟩,⟨Z2677,Z6682,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4895,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z5777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6994 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z580,(R Z4258 u90 90),Z580,Z580⟩,⟨(R (R Z1498 u94 94) u125 125),Z5292,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),Z6010,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3123,(R Z7592 u28 28),Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u78 Z800 78) 96),Z4614,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1847 100),Z5425,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2576,Z6442,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z293 78),Z3730,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1047 u53 53),Z4810,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1990 7),(R Z5571 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6749,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u78 Z473 78),(R Z3986 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1296,(R (R Z5207 u90 90) u127 127),Z1296,Z1296⟩,⟨Z2183,Z5802,Z2183,Z2183⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z597,(R Z4302 u90 90),Z597,Z597⟩,⟨Z1591,(R Z5317 u90 90),Z1591,Z1591⟩,⟨(R u111 Z2325 111),Z6082,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7737 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z4670 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1863 100),(R Z5480 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2617,(R Z6514 u88 88),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z327 71),Z3776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z4856,Z1082,Z1082⟩,⟨Z2045,(R Z5716 u127 127),Z2045,Z2045⟩,⟨(R (R u117 Z2769 117) u125 125),Z6798,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z523,Z4027,Z523,Z523⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R u111 Z2226 111),Z5838,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4347,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1675 1),(R Z5363 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u111 Z2429 111),Z6174,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),Z4723,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1905 117),(R Z5508 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2652,Z6598,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3826,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z4875 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z5754,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2848 u53 53),Z6892,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z555,Z4219,Z555,Z555⟩,⟨(R u96 Z1427 96),Z5274,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2255,(R Z5868 u127 127),Z2255,Z2255⟩,⟨(R u121 Z3048 121),(R Z7491 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4399,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),(R (R Z5381 u90 90) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6274,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4570,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1789 u36 36),(R Z5405 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2535 121),Z6382,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),(R Z4791 u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1960,Z5554,Z1960,Z1960⟩,⟨(R u100 Z2695 100),Z6710,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4902 u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2136,(R Z5782 u127 127),Z2136,Z2136⟩,⟨Z2907,(R Z6999 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z584,(R Z4274 u90 90),Z584,Z584⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5297 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2286 100),Z6030,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3204 126),(R (R Z7633 u28 28) u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z804 96),Z4627,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1851 100),Z5458,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6458,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3737,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z4817,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z5576 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6753 u88 88),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u78 Z484 78),Z3993,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2188,Z5808,Z2188,Z2188⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4309 u90 90) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u96 Z1642 96),(R Z5324 u90 90),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2346 u125 125),Z6110,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z4683,Z864,Z864⟩,⟨(R u100 Z1867 100),Z5488,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2625,(R Z6538 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1093 30),Z4861,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2056 u36 36),Z5736,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6841 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z535,Z4039,Z535,Z535⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R u111 Z2233 111),Z5844,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3019 57),(R Z7256 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4359,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1695 65),(R Z5367 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2438 111),(R Z6194 u28 28),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z4768 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u69 69),Z5535,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2658,Z6622,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z4880,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2855 117),Z6896,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z564,Z4227,Z564,Z564⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5278,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2266 u36 36),Z5962,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3069 u127 127),(R Z7525 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4414,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5385 u90 90),Z1746,Z1746⟩,⟨(R u111 Z2486 111),(R Z6310 u28 28),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z788 78),Z4582,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1793 100),(R Z5410 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3716,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4796 u90 90),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1971,Z5560,Z1971,Z1971⟩,⟨(R u100 Z2700 100),(R Z6720 u88 88),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z444,Z3883,Z444,Z444⟩,⟨(R u57 Z1244 57),(R Z5197 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5789,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2916,Z7038,Z2916,Z2916⟩⟩,⟨⟨Z588,(R Z4283 u90 90),Z588,Z588⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7651 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),Z5467,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2605,Z6478,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),Z3758,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1064 117),Z4823,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5584,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u117 Z2751 117),Z6760,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z500,Z4010,Z500,Z500⟩,⟨(R Z1363 u28 28),Z5224,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2212 u47 47),(R Z5822 u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2953 121),(R Z7191 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4326,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5330 u90 90),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6130 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z4698,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2640,(R Z6554 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z3793,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4866,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2062 100),Z5741,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2812 126),Z6884,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z544,(R Z4191 u90 90),Z544,Z544⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2242,(R Z5852 u127 127),Z2242,Z2242⟩,⟨(R u57 Z3029 57),(R Z7322 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4378,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u111 Z2450 111) u127 127),Z6218,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3671,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z4774,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨Z2662,Z6638,Z2662,Z2662⟩⟩,⟨⟨(R Z386 u88 88),Z3837,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1167 71),Z4884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R Z5767 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2864 117),Z6920,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z572 u28 28),Z4235,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1461,Z5283,Z1461,Z1461⟩,⟨Z2272,Z5978,Z2272,Z2272⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7530 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4530,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1752 100),(R Z5390 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u111 Z2490 111),Z6330,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4594,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1799 100),(R (R Z5417 u90 90) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3724,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4802,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1977,Z5566,Z1977,Z1977⟩,⟨(R u100 Z2704 100),(R Z6737 u88 88),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3911 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5202 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5797,Z2166,Z2166⟩,⟨(R Z2928 u88 88),(R Z7071 u88 88),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z593,(R Z4291 u90 90),Z593,Z593⟩,⟨(R u96 Z1582 96),(R Z5311 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6066,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3302 126),(R (R Z7693 u28 28) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4662,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),Z5474,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2611,(R Z6498 u88 88),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z4850,Z1077,Z1077⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5711,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u117 Z2761 117),(R Z6783 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z517,Z4019,Z517,Z517⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨(R u111 Z2220 111),(R Z5827 u127 127),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2961 121),Z7198,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,Z4339,Z641,Z641⟩,⟨(R u1 Z1663 1),(R Z5335 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6150,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3339,(R Z7759 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨(R u84 Z902 84),(R Z4706 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1897 u53 53),Z5500,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2646,Z6574,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z339 7),Z3818,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4870,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2070,(R Z5746 u127 127),Z2070,Z2070⟩,⟨(R u126 Z2818 126),Z6888,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨Z1392,Z5269,Z1392,Z1392⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨(R u57 Z3033 57),Z7418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4387,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1734 u36 36),(R Z5376 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,Z3385⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3677,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z969,Z4781,Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),Z5544,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2666,Z6658,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z4889,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2885,Z6965,Z2885,Z2885⟩⟩,⟨⟨Z576,(R Z4249 u127 127),Z576,Z576⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨(R u100 Z2277 100),Z5994,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3118,(R Z7588 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z748 71),Z4542,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5395 u90 90),Z1756,Z1756⟩,⟨Z2498,Z6350,Z2498,Z2498⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z4562,Z776,Z776⟩,⟨Z1779,(R Z5401 u90 90),Z1779,Z1779⟩,⟨(R u57 Z2516 57),Z6370,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3694,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1005 84),(R Z4788 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1956,(R Z5550 u127 127),Z1956,Z1956⟩,⟨(R (R Z2689 u20 20) u36 36),Z6686,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z4896,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5778 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6995 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z581,(R Z4259 u90 90),Z581,Z581⟩,⟨(R Z1499 u125 125),Z5293,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2283 100),Z6014,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3200 126),(R Z7593 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z801 96),Z4615,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1848 100),Z5428,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6446,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z3732,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1049 u53 53),(R Z4812 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),Z5572,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 Z2709 100),Z6750,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u78 Z477 78),(R Z3987 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u30 Z1305 30),Z5208,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,Z5804,Z2185,Z2185⟩,⟨(R u57 Z2945 57),(R Z7132 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z598,(R Z4303 u90 90),Z598,Z598⟩,⟨(R Z1605 u127 127),(R Z5320 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u111 Z2332 111),Z6086,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3317,(R Z7739 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4674,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1864 100),Z5481,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2619,(R Z6518 u88 88),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z3778,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1087 30),Z4857,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2052 u36 36),Z5718,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6808 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,⟨Z1376,(R Z5234 u127 127),Z1376,Z1376⟩,⟨(R u111 Z2228 111),Z5840,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4350,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),(R Z5364 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2431 111),Z6178,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3355,(R Z7768 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4727 u127 127),Z917,Z917⟩,⟨(R u117 Z1909 117),Z5532,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2655,Z6602,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3827,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4876,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R Z2851 u53 53),Z6893,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z557,Z4222,Z557,Z557⟩,⟨(R u84 Z1428 84),Z5275,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2258,(R Z5872 u127 127),Z2258,Z2258⟩,⟨(R u121 Z3058 121),(R Z7502 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4402,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),(R Z5382 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u111 Z2481 111),Z6294,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z783 u32 32),Z4571,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1790 u36 36),(R Z5406 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6386,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4792 u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1963,Z5556,Z1963,Z1963⟩,⟨(R u84 Z2696 84),Z6713,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z4903 u127 127),Z1235,Z1235⟩,⟨Z2140,Z5786,Z2140,Z2140⟩,⟨Z2909,(R Z7000 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z585,(R Z4275 u90 90),Z585,Z585⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨Z2287,Z6034,Z2287,Z2287⟩,⟨(R u126 Z3205 126),(R Z7647 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z4631,Z811,Z811⟩,⟨(R u100 Z1852 100),(R Z5463 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6462,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3738,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1056 117),Z4819,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5578,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u117 Z2746 117),(R Z6754 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z490 u90 90),Z3994,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1353,Z5219,Z1353,Z1353⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u121 Z2949 121),Z7175,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4310 u90 90) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u96 Z1651 96),(R Z5325 u90 90),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u126 Z2377 126),Z6114,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,(R Z7744 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4686,Z873,Z873⟩,⟨(R u100 Z1868 100),Z5489,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,(R Z6542 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z3784,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z4862,Z1108,Z1108⟩,⟨(R u100 Z2057 100),(R Z5737 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6844 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z540,Z4042,Z540,Z540⟩,⟨Z1384,Z5261,Z1384,Z1384⟩,⟨(R u111 Z2234 111),(R Z5846 u127 127),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3020 57),Z7270,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4362,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z5368 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2440 111),Z6202,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z943,Z4769,Z943,Z943⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨Z2659,Z6626,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),Z3831,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z4881,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5760 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z6897,Z2857,Z2857⟩⟩,⟨⟨(R Z569 u28 28),Z4230,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1439 96),Z5279,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2267 u36 36),Z5966,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3071,(R Z7526 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z733 71),Z4415,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1749 100),(R Z5387 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u111 Z2487 111),Z6318,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z790 96),Z4583,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1794 100),(R (R Z5411 u90 90) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2547 121),(R Z6406 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3718,Z270,Z270⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4797 u90 90),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1974,Z5563,Z1974,Z1974⟩,⟨(R u84 Z2701 84),(R Z6721 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z456,Z3884,Z456,Z456⟩,⟨(R u57 Z1248 57),(R Z5198 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5794,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2921,(R Z7042 u88 88),Z2921,Z2921⟩⟩,⟨⟨Z589,(R Z4286 u90 90),Z589,Z589⟩,⟨(R Z1574 u32 32),Z5305,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2313,Z6054,Z2313,Z2313⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7690 u28 28) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4651,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1856 100),Z5470,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2607,Z6486,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z315 7),Z3759,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1067 117),Z4824,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R Z5585 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2755 117),Z6763,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,⟨(R Z1364 u28 28),Z5225,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z5823,Z2213,Z2213⟩,⟨(R u121 Z2955 121),(R Z7192 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4330,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5332 u90 90),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u126 Z2386 126),Z6134,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,(R Z7754 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z4699,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1882,Z5496,Z1882,Z1882⟩,⟨Z2642,(R Z6562 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),Z3795,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4867 u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2067 100),(R Z5742 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2813 126),Z6885,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z545,Z4194,Z545,Z545⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2243,Z5854,Z2243,Z2243⟩,⟨(R u57 Z3030 57),(R Z7358 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4379,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1706,(R Z5373 u90 90),Z1706,Z1706⟩,⟨(R (R u111 Z2451 111) u127 127),Z6226,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3672,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),Z4775,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z5541 u127 127),Z1937,Z1937⟩,⟨Z2663,Z6646,Z2663,Z2663⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R u71 Z1169 71),Z4886,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5768,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2876 u127 127),Z6926,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z573,Z4243,Z573,Z573⟩,⟨(R Z1473 u61 61),(R Z5284 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u100 Z2273 100),Z5982,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4531,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1753 100),(R Z5391 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2491,Z6334,Z2491,Z2491⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z797 78),Z4595,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1817,Z5420,Z1817,Z1817⟩,⟨Z2560,Z6422,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z290 78),Z3725,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1028,Z4803,Z1028,Z1028⟩,⟨(R u7 Z1981 7),Z5567,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u84 Z2705 84),(R Z6738 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z465 u14 14),Z3955,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5203 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z5799,Z2171,Z2171⟩,⟨(R Z2930 u88 88),(R Z7072 u28 28),(R Z2930 u88 88),(R Z2930 u88 88)⟩⟩,⟨⟨Z594,(R Z4294 u90 90),Z594,Z594⟩,⟨(R u96 Z1584 96),(R Z5312 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6070,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7695 u28 28) u88 88),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4663,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1860 100),Z5476,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2612,(R Z6502 u88 88),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),Z4852,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R u117 Z2764 117),Z6789,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z518,Z4022,Z518,Z518⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨(R u111 Z2221 111),Z5829,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2962 121),Z7207,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5337 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6154,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3341,(R Z7761 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4707 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z5502 u127 127),Z1899,Z1899⟩,⟨Z2647,Z6582,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z4871,Z1129,Z1129⟩,⟨Z2071,Z5750,Z2071,Z2071⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨Z550,Z4211,Z550,Z550⟩,⟨Z1393,Z5270,Z1393,Z1393⟩,⟨Z2249,(R Z5861 u127 127),Z2249,Z2249⟩,⟨(R u57 Z3034 57),(R Z7446 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4391,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1735 u36 36),(R Z5377 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2472,(R Z6250 u88 88),Z2472,Z2472⟩,Z3386⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3689,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z998 84),Z4782,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5545,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2667,Z6666,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z4891,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5773 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2888,(R Z6972 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z577,(R Z4251 u127 127),Z577,Z577⟩,⟨(R (R Z1495 u94 94) u125 125),Z5289,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2278,Z5998,Z2278,Z2278⟩,⟨Z3119,(R Z7589 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4547,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1757,(R (R Z5396 u90 90) u127 127),Z1757,Z1757⟩,⟨Z2500,Z6354,Z2500,Z2500⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z4566,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1787 u36 36),(R (R Z5402 u90 90) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2521 57),Z6374,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4789 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨(R (R Z2690 u20 20) u36 36),Z6694,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),(R Z4897 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6996 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z582,(R Z4269 u90 90),Z582,Z582⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5295,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2284,Z6022,Z2284,Z2284⟩,⟨(R u126 Z3201 126),(R Z7595 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,Z4623,Z802,Z802⟩,⟨(R u100 Z1849 100),Z5429,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6450 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3733,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,Z4815,Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5574,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u84 Z2710 84),Z6751,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u78 Z479 78),Z3990,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5211,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2186,Z5805,Z2186,Z2186⟩,⟨(R u57 Z2946 57),(R Z7133 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4306 u90 90),Z599,Z599⟩,⟨(R u96 Z1638 96),(R Z5321 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2334 111),Z6094,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4675,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1865 100),Z5482,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2620,(R Z6526 u88 88),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z3780,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z4858 u127 127),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z5724 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6818 u88 88),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z526,Z4031,Z526,Z526⟩,⟨Z1377,Z5258,Z1377,Z1377⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4351,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5365 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2432 111),Z6182,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z4730 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),Z5533,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2656,Z6610,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3828,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4877,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨(R u117 Z2852 117),Z6894,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z559,Z4223,Z559,Z559⟩,⟨(R u84 Z1429 84),(R Z5276 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨(R u121 Z3059 121),(R (R Z7512 u28 28) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4403,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),(R Z5383 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u111 Z2482 111),Z6298,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),Z4578,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1791,(R (R Z5407 u90 90) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z6394,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u84 Z1016 84),(R Z4793 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1966,Z5557,Z1966,Z1966⟩,⟨(R u100 Z2698 100),Z6717,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5193 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z5787 u127 127),Z2145,Z2145⟩,⟨Z2910,Z7016,Z2910,Z2910⟩⟩,⟨⟨Z586,(R Z4278 u90 90),Z586,Z586⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨(R u100 Z2288 100),Z6038,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3207 126),(R Z7648 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),Z5464,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2596,Z6466,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),Z3739,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1058 117),Z4820,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z5579,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2748 117),Z6757,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3995,Z493,Z493⟩,⟨Z1355,Z5220,Z1355,Z1355⟩,⟨Z2198,Z5814,Z2198,Z2198⟩,⟨(R u121 Z2951 121),Z7186,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R (R Z4311 u90 90) u127 127),Z625,Z625⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z5326 u90 90) u127 127),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u126 Z2380 126),Z6118,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3323,(R Z7750 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z4690 u127 127),Z882,Z882⟩,⟨(R u100 Z1869 100),Z5491,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2634,(R Z6546 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3787,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1112,Z4863,Z1112,Z1112⟩,⟨Z2058,Z5738,Z2058,Z2058⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6846 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2235,Z5850,Z2235,Z2235⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4363,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z5370 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u111 Z2448 111) u127 127),Z6206,(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,Z3375⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z4770,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨Z2660,Z6630,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),Z3833,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z4882 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,Z6899,Z2858,Z2858⟩⟩,⟨⟨(R Z570 u28 28),Z4231,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1447,Z5280,Z1447,Z1447⟩,⟨(R u100 Z2270 100),Z5970,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7527 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4418 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),(R Z5388 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u111 Z2488 111),Z6322,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R Z4586 u127 127),Z791,Z791⟩,⟨(R u100 Z1796 100),(R Z5415 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z271 u14 14),Z3719,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1020 84),(R (R Z4798 u90 90) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1975,Z5564,Z1975,Z1975⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6731,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨(R u121 Z1274 121),(R Z5200 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5795 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2925,(R Z7043 u28 28),Z2925,Z2925⟩⟩,⟨⟨Z591,(R Z4287 u90 90),Z591,Z591⟩,⟨(R u96 Z1580 96),(R Z5306 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6058 u88 88),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7691 u28 28) u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4654,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1857 100),Z5471,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2608,Z6490,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z316 7),Z3760,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1070 u69 69),(R Z4825 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5586 u127 127),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u117 Z2757 117),Z6764,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z514,Z4014,Z514,Z514⟩,⟨(R Z1365 u28 28),Z5226,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2214 u47 47),Z5825,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2956 121),Z7195,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4331,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5333 u90 90),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u126 Z2388 126),Z6138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,(R Z7755 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),Z4702,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,⟨Z2644,(R Z6566 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z337 7),Z3799,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4868,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2068 100),Z5744,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2815 126),Z6886,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z546,Z4195,Z546,Z546⟩,⟨Z1390,(R Z5267 u127 127),Z1390,Z1390⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R u57 Z3031 57),Z7403,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4382,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1712,(R Z5374 u90 90),Z1712,Z1712⟩,⟨(R (R u111 Z2452 111) u127 127),Z6230,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3674,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z4777,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5542,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2664,Z6650,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z4887,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z5769,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,(R Z6949 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z574,Z4246,Z574,Z574⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨Z2275,(R Z5986 u88 88),Z2275,Z2275⟩,⟨Z3105,Z7577,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z745 71),Z4534,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1754 100),(R Z5392 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2495,Z6342,Z2495,Z2495⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4599,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1845 100),Z5421,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2563,Z6430,Z2563,Z2563⟩⟩,⟨⟨(R u78 Z291 78),Z3727,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z5569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 Z2706 100),Z6744,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u78 Z467 78),Z3982,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1280 121),(R Z5205 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z5800,Z2175,Z2175⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z595,(R Z4295 u90 90),Z595,Z595⟩,⟨(R u96 Z1585 96),(R Z5313 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6074,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u126 Z3304 126),(R (R Z7696 u28 28) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4666,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1861 100),Z5478,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2613,(R Z6506 u88 88),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z4853,Z1079,Z1079⟩,⟨Z2032,Z5714,Z2032,Z2032⟩,⟨(R (R u117 Z2766 117) u125 125),Z6794,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,⟨Z1372,Z5230,Z1372,Z1372⟩,⟨(R u111 Z2222 111),Z5835,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z651 u69 69),Z4343,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1669 1),(R Z5338 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6162,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3351,(R Z7762 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),Z4721,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1900 117),Z5506,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,Z6586,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z341 7),Z3824,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z4873,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),(R Z5751 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2830,(R Z6890 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z551,Z4214,Z551,Z551⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5271,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2252,(R Z5862 u127 127),Z2252,Z2252⟩,⟨(R u121 Z3046 121),(R Z7449 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,Z4395,Z705,Z705⟩,⟨(R Z1736 u36 36),(R Z5379 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6258,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3690,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),(R Z4783 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,Z5546,Z1951,Z1951⟩,⟨Z2668,Z6670,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1186,Z4892,Z1186,Z1186⟩,⟨(R u121 Z2121 121),Z5774,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,(R (R Z6982 u28 28) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z578,(R Z4254 u90 90),Z578,Z578⟩,⟨(R (R Z1496 u94 94) u125 125),Z5290,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z6002,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3120,(R Z7590 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4554,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1758,(R Z5397 u90 90),Z1758,Z1758⟩,⟨Z2506,(R Z6358 u88 88),Z2506,Z2506⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43672 ok43672)
