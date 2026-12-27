import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s41304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 117653516058652) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 1080987063388209216) (lf 129207314768067) (lf 129207314768067)) (node (lf 6913024035) (lf 118759604551688) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 3342673) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 136347495333928) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 9371981942711529554020) (lf 15101206735) (lf 15101206735)) (node (lf 13355938164155175485482) (lf 7674755343157132083220) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10182981059645083369476) (lf 3506553) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 1116987273641459756) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1103469879702585366) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175194349) (lf 972878685588357156) (lf 16175194349) (lf 16175194349))) (node (node (lf 4228128799) (lf 139646432968715) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1053965465221333044) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 1103503965905731626) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 7674728344649111994430) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1144030862041055260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 195719848296484) (lf 6493920523659648335884) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647179) (lf 3490139) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 963886874261880872) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 134700912082952) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 1071957876451164182) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429642899) (lf 3489890315) (lf 14429642899) (lf 14429642899)) (node (lf 16644513974) (lf 100059853537332) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769431) (lf 134702523695130) (lf 66526963769431) (lf 66526963769431)) (node (lf 1666396739890462770) (lf 7674638259462424887334) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12819095703) (lf 1053965465221333003) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1144046255204073524) (lf 125908377182403) (lf 125908377182403)) (node (lf 105784551419033653416149022) (lf 134704671424600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 1117015860944044060) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 9371999948313946046548) (lf 1695823) (lf 1695823)) (node (lf 16577847527) (lf 828750301761896460) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 1117018059967332392) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 1103466580496564236) (lf 48933972369429) (lf 48933972369429)) (node (lf 61030076833871) (lf 8191093047033168429088) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14564139157) (lf 100059182333963) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 131948912050228) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1103503965234642976) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 8781587019075087368230) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 125351036780572) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 8486511180285328752694) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140202699579551) (lf 1103500669249847366) (lf 140202699579551) (lf 140202699579551)) (lf 3293449))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 963864884028997672) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8486511200076538052698) (lf 14966972619) (lf 14966972619)) (node (lf 1892581) (lf 828750302298767380) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 1026915279751774252) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834291348) (lf 1103466581033435156) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773485263) (lf 8191291205416773091360) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14698143899) (lf 125353386082356) (lf 14698143899) (lf 14698143899)) (node (lf 4362592289) (lf 981902372551442484) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350171) (lf 134702523793446) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783927) (lf 972881985465417790) (lf 17114783927) (lf 17114783927))) (node (node (lf 55528088969251) (lf 112155286732828) (lf 55528088969251) (lf 55528088969251)) (node (lf 1777861) (lf 1008922871206674496) (lf 1777861) (lf 1777861)) (node (lf 123710025212065) (lf 909804095508938760) (lf 123710025212065) (lf 123710025212065)) (lf 3277077)))) (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 126450682822684) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 1080989262411497536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15369789603) (lf 936856480001851400) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797112474035109892) (lf 3473749) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 9372026978707803340900) (lf 16174948557) (lf 16174948557)) (node (lf 131407411962027) (lf 7674566193072293806102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 9371900847131911159852) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 1103478675795738646) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 7674728330355460833316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375596059) (lf 1008922871206674443) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 1035953265466703924) (lf 55530505150531) (lf 55530505150531)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (node (lf 1720444884563509310) (lf 8191291225207982391364) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1144031961552699420) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 8412679184486756958292) (lf 121509793849485) (lf 121509793849485)) (node (lf 9003074083391570215076) (lf 7305577262904345001996) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 3277151) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 1144030862041055272) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586579) (lf 134701985955848) (lf 6107586579) (lf 6107586579)) (node (lf 15906676909) (lf 828750302701420570) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 9060220956) (lf 100615985488019) (lf 100615985488019)) (node (lf 12013887643) (lf 1053942375476805684) (lf 12013887643) (lf 12013887643)) (node (lf 1549304248956297302) (lf 1103496268250480666) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219))) (node (node (lf 1318945) (lf 1117021359509012586) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 1026920777310011446) (lf 15369674949) (lf 15369674949)) (node (lf 123710025195735) (lf 1103490773108179006) (lf 123710025195735) (lf 123710025195735)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1080990361923141660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 8486484176279750525014) (lf 7449747535) (lf 7449747535)) (node (lf 16577781927) (lf 7674593209172499939340) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581133446) (lf 3424615) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 1080992560946429992) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522515988) (lf 1103475376589717516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 110621361578709332567638062) (lf 7674611234566125731872) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 972878685320429716) (lf 126453166161960) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732417495893667069982) (lf 1008918473160097844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1777877) (lf 1103478676735262756) (lf 1777877) (lf 1777877)) (node (lf 8523800679) (lf 891813893100847152) (lf 8523800679) (lf 8523800679))) (node (node (lf 87650737709102135901454371) (lf 94562295316508) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14430101703) (lf 8855491097756464660534) (lf 14430101703) (lf 14430101703)) (node (lf 9371954918371161129118) (lf 1103500669518282826) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244301))) (node (node (node (lf 1188972292462395396) (lf 3195211) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739125925) (lf 1053936877918584872) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 9371981937213971415130) (lf 16040845519) (lf 16040845519)) (node (lf 16712081637) (lf 7969732111551181389844) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 1116987273641361452) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426915254343) (lf 1103475377126588436) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372026984762366017742) (lf 7674593222366639472676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143888236557) (lf 128649974415371) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1080981565829988404) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066955) (lf 1103492970520854566) (lf 122610245066955) (lf 122610245066955)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 123151745187868) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 1008923970718318656) (lf 58829979623499) (lf 58829979623499)) (node (lf 123709890896033) (lf 936831191234035720) (lf 123709890896033) (lf 123709890896033)) (lf 3277079)))) (node (node (node (node (lf 548875) (lf 3260711) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 139646432968732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1117019159478976576) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772442819) (lf 999913472794427400) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 123151745286184) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 9150666053121420951658) (lf 132505178579089) (lf 132505178579089)) (node (lf 1071986469458690218) (lf 7674584207470803320854) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 8412724198492798189612) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1103490770423824406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16174948529) (lf 8191264186018032074788) (lf 16174948529) (lf 16174948529))) (node (node (lf 86441664369572614550798358) (lf 1117009265149542484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55531042021381) (lf 1053968763756265524) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690001951) (lf 1103500667773452336) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204243271902) (lf 7969930299621600002122) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 1053962166686400540) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510062301325) (lf 9150566961834990714964) (lf 121510062301325) (lf 121510062301325)) (node (lf 65428391780423) (lf 8191020978444014092300) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1302673) (lf 3440993) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 1117010363385823272) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 134703462531080) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574827) (lf 828753601236353050) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805764245) (lf 117656804573212) (lf 10805764245) (lf 10805764245)) (node (lf 11946770586) (lf 112155286831156) (lf 11946770586) (lf 11946770586)) (node (lf 136903762043093) (lf 1103475377931894816) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293661) (lf 1144046255204073483) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1116992771199598646) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025162959) (lf 1103503967247908926) (lf 123710025162959) (lf 123710025162959)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1144042956669141020) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 127008828350631) (lf 936849886958714892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 1144050653250650152) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785989) (lf 1103489670241091596) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203907735787) (lf 7969849211738563002400) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 4295393291) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 963886874261880884) (lf 12819292335) (lf 12819292335)) (node (lf 2040025) (lf 1103490771363348516) (lf 2040025) (lf 2040025)) (node (lf 7986798647) (lf 1071957878195994672) (lf 7986798647) (lf 7986798647))) (node (node (lf 15235063971) (lf 1008900880973791260) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 963882476215304256) (lf 14027382981) (lf 14027382981)) (node (lf 53332690018385) (lf 1103503968455868496) (lf 53332690018385) (lf 53332690018385)) (lf 3211535))) (node (node (node (lf 145138219294726) (lf 3391821) (lf 145138219294726) (lf 145138219294726)) (node (lf 792728653582860428) (lf 100059182432296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 9371972933313251541088) (lf 62128917192781) (lf 62128917192781)) (node (lf 136355549855972) (lf 7674638249566820237332) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 14161240211) (lf 3424627) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 918828887084367916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 1103489670777962516) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762097385646) (lf 828759099465662500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1946378253) (lf 139646432870411) (lf 1946378253) (lf 1946378253)) (node (lf 6644359235) (lf 1026940568519524404) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253867210) (lf 1103512761730449446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 25233924184) (lf 936859785516154954) (lf 25233924184) (lf 25233924184))) (node (node (lf 125905692565667) (lf 131948911951900) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1117010363385823296) (lf 113813212455107) (lf 113813212455107)) (node (lf 1013431976446263456) (lf 936838887815544840) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035944469373550620) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 7896161338824648720460) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 195719848542276) (lf 5903624713299868942348) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 136347495432232) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 134699569741832) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177963) (lf 7674638250666331865110) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256777044239291965446) (lf 9060024331) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1103503964563554326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899))) (node (node (lf 14966595743) (lf 1117010364661170262) (lf 14966595743) (lf 14966595743)) (node (lf 11953940565910645915652) (lf 1080992560946430004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 52232909938719) (lf 134703329247300) (lf 52232909938719) (lf 52232909938719)) (node (lf 1148553160883421374) (lf 8781650092559614853200) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1026943867054456860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 8634112170965712289876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13208400238163494748198) (lf 828747003226963980) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433739) (lf 3375461) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126824) (lf 1035951066443415592) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 134705073340424) (lf 14698569875) (lf 14698569875)) (node (lf 62129856897103) (lf 8191291202118238208026) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14563942551) (lf 128649974218763) (lf 14563942551) (lf 14563942551)) (node (lf 532509) (lf 123151745286196) (lf 532509) (lf 532509)) (node (lf 15101272279) (lf 1103490771094913056) (lf 15101272279) (lf 15101272279)) (node (lf 2040053) (lf 7674737338654227218470) (lf 2040053) (lf 2040053))) (node (node (lf 1297089473536073758) (lf 4295295004) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 56630687948871) (lf 8265105215404137693238) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202833862815) (lf 1103500669115629636) (lf 140202833862815) (lf 140202833862815)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 94561490010152) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 9371981935014948159574) (lf 14027448519) (lf 14027448519)) (node (lf 135805189808295) (lf 8781650055176219508748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 954857684640104492) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1103500665357533196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 8191237162221244547104) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590831888008332066826) (lf 117657073008692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325151) (lf 1053958868151468084) (lf 17114325151) (lf 17114325151)) (node (lf 1558297154224275482) (lf 1103503965503078436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16712130775) (lf 8191291214212866113584) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013887651) (lf 1116987273641295900) (lf 12013887651) (lf 12013887651)) (node (lf 1712327) (lf 1080976068271767616) (lf 1712327) (lf 1712327)) (node (lf 1585320401457315920) (lf 1103512765488545886) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326223))) (node (node (node (lf 614411) (lf 3211601) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 123151745187880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271053890756686) (lf 9150666047623862812768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1630363545429098570) (lf 7674701299961603538964) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46731190509573) (lf 3408249) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 1008900880973955116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881991) (lf 1103500665894404116) (lf 122610110881991) (lf 122610110881991)) (node (lf 202317723713616) (lf 855785095276511268) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1946329101) (lf 123151745286155) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 1117012562409111604) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 1103490771766001706) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2007277) (lf 1071971072872398928) (lf 2007277) (lf 2007277))) (node (node (lf 1026915284114751620) (lf 1008906378532012060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 1117012562409111616) (lf 129206375243971) (lf 129206375243971)) (node (lf 7181475939) (lf 101166881308680) (lf 7181475939) (lf 7181475939)) (lf 3326235))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 119852807749660) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 1117015860944044096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504023779) (lf 130854232637448) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 139646432870440) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 8855491123045232099428) (lf 16174948559) (lf 16174948559)) (node (lf 131407546245323) (lf 7969930269934786052116) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295408787) (lf 3539321) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1144008871808335916) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1103472078725873686) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192107185) (lf 999900283352629284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6375612447) (lf 963886877550231636) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1080987063388209204) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 1103512761998884906) (lf 15101305037) (lf 15101305037)) (node (lf 69826438225983) (lf 7969930293024530235454) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 981902372551442460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369789637) (lf 828743704692031500) (lf 15369789637) (lf 15369789637))) (node (node (lf 385031) (lf 3162463) (lf 385031) (lf 385031)) (node (lf 16040583343) (lf 1008922871206674472) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 134701180551176) (lf 5704933443) (lf 5704933443)) (node (lf 16175177933) (lf 7969930271034297679894) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282224791) (lf 9328558108) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 963870381587218484) (lf 12819259563) (lf 12819259563)) (node (lf 66526963769429) (lf 1103489671180615706) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023669) (lf 7969786164642314584102) (lf 2023669) (lf 2023669))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 1144050653250650164) (lf 14295867589) (lf 14295867589)) (node (lf 105785658228184424664121374) (lf 134705074077790) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 1144037459110920220) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 16040911047) (lf 7674566187574735667212) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (node (lf 131953275027628) (lf 1144039658134208552) (lf 131953275027628) (lf 131953275027628)) (node (lf 46734814781461) (lf 1103469879031496716) (lf 46734814781461) (lf 46734814781461)) (node (lf 61030076833839) (lf 828753601639006240) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14564139169) (lf 116557292929064) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956087) (lf 136347495432244) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 1103512761327796256) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147495) (lf 936849888971980842) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 136347495235612) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9150593966940080570422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371954918371161194702) (lf 1103503967784779846) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1008900880973791272) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 16712081639) (lf 7674566191972782178324) (lf 16712081639) (lf 16712081639))) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 1035922479140732972) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 1103469879568367636) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 8781587015776552484896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14698111123) (lf 125353654517812) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1008923970718318644) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733439179) (lf 1103486373450989606) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 999903583229689918) (lf 16577781975) (lf 16577781975))) (node (node (lf 29140078370853) (lf 116553870114844) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777873) (lf 1026937269984591936) (lf 1777873) (lf 1777873)) (node (lf 123710025179345) (lf 936825693675814920) (lf 123710025179345) (lf 123710025179345)) (lf 3162391)))) (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 128649974513692) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 1117018059967332416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772475619) (lf 936857579513495560) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887797121270128132100) (lf 3490133) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243495) (lf 1026920777309929512) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 9150639029324633423974) (lf 14027432081) (lf 14027432081)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650327059) (lf 3359103) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 8412679162496524402732) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 134702523662358) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175177937) (lf 7674737337554715590692) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228112407) (lf 1008922874092453972) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1080989262411497524) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034775) (lf 1103490772168654896) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310388959) (lf 8191327254005001420868) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1008926169741606940) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 8855401042256591503444) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873558022) (lf 3318163) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 62125695688745) (lf 1008923970718318632) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 16443179016) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 7674566195271317061658) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 4295196683) (lf 118208171532435) (lf 118208171532435)) (node (lf 12752142506) (lf 1080963973643681844) (lf 12752142506) (lf 12752142506)) (node (lf 1549304248956297300) (lf 1103500666297057306) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651))) (node (node (lf 35736342749213) (lf 1117021358502264843) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295801989) (lf 1035927976698970166) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195727) (lf 1103492972131467326) (lf 123710025195727) (lf 123710025195727)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1144040757645852700) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 15503777959) (lf 7969741114352389636108) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715085) (lf 3457383) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011216) (lf 1117021358502264872) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531270608053633044) (lf 1103478675124649996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 110621361578709332299202606) (lf 7674638256163890004000) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 118759605059732) (lf 128652189450280) (lf 118759605059732) (lf 118759605059732)) (node (lf 11732696719620923834398) (lf 1026932871938015284) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 16711885013) (lf 134702523777060) (lf 16711885013) (lf 16711885013)) (node (lf 8523800663) (lf 936849889374634032) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 954857684640038940) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 9371999931821271629878) (lf 15503909063) (lf 15503909063)) (node (lf 9371954918370892693662) (lf 1103503968053215306) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260685))) (node (node (node (lf 145136138895364) (lf 3244363) (lf 145136138895364) (lf 145136138895364)) (node (lf 97318390243469) (lf 1080958476085461032) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 8855491117547673960538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974501) (lf 828753600833699860) (lf 1974501) (lf 1974501))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1144008871808237612) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1103478675661520916) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372026984762366017710) (lf 6494019616045590200356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214830107) (lf 131950455947316) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 1117010363385823284) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066907) (lf 1103496269055787046) (lf 122610245066907) (lf 122610245066907)) (node (lf 206716307161176) (lf 972885284000301124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88253503491431971867082756) (lf 125351036878876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 1026938369496236096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1013431976714764496) (lf 936836688792256520) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293463)))) (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 963886874261880860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1144040757645852736) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772442787) (lf 1071971067906097160) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 3178841) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 125351036977192) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 9372026982006338224234) (lf 16175079633) (lf 16175079633)) (node (lf 1071986469458493610) (lf 828753600967917590) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10256632915856606773254) (lf 3473791) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1103492969447112726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919390896) (lf 7969930278730879074340) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829787) (lf 1144030862041055243) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565911115702338) (lf 1080990361923141684) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 69825498701903) (lf 1103503966308384816) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204243271870) (lf 8191291228506517274698) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 1080983764853276700) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121509793800333) (lf 8412724220483030745172) (lf 121509793800333) (lf 121509793800333)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3473761) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 1144031961552699432) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 134703730999304) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929871) (lf 7674593216869081333786) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416376981) (lf 119852807454731) (lf 12416376981) (lf 12416376981)) (node (lf 104465551409306) (lf 116553870213172) (lf 104465551409306) (lf 104465551409306)) (node (lf 14564384981) (lf 134702523744288) (lf 14564384981) (lf 14564384981)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763))) (node (node (lf 1297071879269629980) (lf 1144050653250650123) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 125908377182341) (lf 1144014369366474806) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202833862871) (lf 1103490773510832196) (lf 140202833862871) (lf 140202833862871)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 1117024657037197340) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 135805726941383) (lf 972878683977744396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 3441003) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 819749693805723692) (lf 3691405331) (lf 3691405331)) (node (lf 121510330785941) (lf 1103490769752735756) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192090831) (lf 8191210140623480274976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50029859676187) (lf 9328656436) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 981901273039798324) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 1103492970386636836) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 7674701315354766327856) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 1035922479140667420) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 981896874993221696) (lf 14564253893) (lf 14564253893)) (node (lf 53332690018337) (lf 1103512764549021776) (lf 53332690018337) (lf 53332690018337)) (lf 3244303))) (node (node (node (lf 106507) (lf 3457357) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 4295393320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1513262256791076940) (lf 8855473106447699329120) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1925227) (lf 936849887495585812) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 954857684640202796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1103490770289606676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372022478413690945710) (lf 7010555471708161441828) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888187405) (lf 100059853537287) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1035947767908483124) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 1103478677137915946) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16712130745) (lf 972888582535184458) (lf 16712130745) (lf 16712130745))) (node (node (lf 125905692565637) (lf 136347495333916) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1144031961552699456) (lf 120410416455883) (lf 120410416455883)) (node (lf 1013430876934635680) (lf 999889283538255880) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1053958868151468060) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 8265096220299510841420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 195719848542244) (lf 6051198665889813790732) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 918828891648401546) (lf 3391835) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 139646432968744) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 134700106678280) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906726117) (lf 855785094336987158) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 9060024348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 9371972904725949218860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1103512760656707606) (lf 1777753) (lf 1777753)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 1053962166686400523) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 1117021358502264884) (lf 14295802051) (lf 14295802051)) (node (lf 69825364451359) (lf 134703463465030) (lf 69825364451359) (lf 69825364451359)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1035951066443415580) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132620) (lf 8855473099850629562452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911075) (lf 7305604284502109274124) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695883) (lf 3391845) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678120) (lf 1117015860944044072) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8043744303020015894674) (lf 134706147213320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 8781650062872800903194) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14564139159) (lf 136348502523932) (lf 14564139159) (lf 14564139159)) (node (lf 434221) (lf 125351036977204) (lf 434221) (lf 434221)) (node (lf 16711885015) (lf 1103492970118201376) (lf 16711885015) (lf 16711885015)) (node (lf 2007269) (lf 7674755353052736733222) (lf 2007269) (lf 2007269))) (node (node (lf 15100813471) (lf 117653515862044) (lf 15100813471) (lf 15100813471)) (node (lf 12027664488512300269574) (lf 8486466144289054965814) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140202699612375) (lf 1103503967650562116) (lf 140202699612375) (lf 140202699612375)) (lf 3211529))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 819749693805658152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 9150666042126304673878) (lf 14966989007) (lf 14966989007)) (node (lf 9076870067985174806694) (lf 7674521155976508391444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 963864884029063212) (lf 1466531) (lf 1466531)) (node (lf 9003002018649834406036) (lf 1103503963892465676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 7969903254934091546656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404368998033204142090) (lf 119852807651339) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 140200551833775) (lf 1080980466318344244) (lf 140200551833775) (lf 140200551833775)) (node (lf 1558297154224209946) (lf 1103512761596231716) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16712130743) (lf 8781587024572645507120) (lf 16712130743) (lf 16712130743))) (node (node (lf 15235113123) (lf 1144008871808172060) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 1117004865827602496) (lf 1777863) (lf 1777863)) (node (lf 1585320401457315872) (lf 666609712007053320) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178773))) (node (node (node (lf 1155211) (lf 3244369) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 125351036878888) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756684) (lf 9372063005305799114848) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1630363545429098538) (lf 7453367392674450538516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1026915279751872556) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1103503964429336596) (lf 122610110881943) (lf 122610110881943)) (node (lf 202317723713584) (lf 891813892295540772) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302559) (lf 125353654517824) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1144034160575987764) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 1103492970789290026) (lf 15101305051) (lf 15101305051)) (node (lf 2007261) (lf 999917876880851032) (lf 2007261) (lf 2007261))) (node (node (lf 125355399856260) (lf 1026920777309929500) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314784459) (lf 1144034160575987776) (lf 129207314784459) (lf 129207314784459)) (node (lf 6778806339) (lf 936845484885409800) (lf 6778806339) (lf 6778806339)) (lf 3522847))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 123151745286172) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 1035953265466703936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772459235) (lf 936853181466918920) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 100059853537320) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 9371999957110039068772) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407546245291) (lf 8191291198819703324692) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295408773) (lf 3187075) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1103473178237517846) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194321) (lf 1071957877390688292) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080595991) (lf 963886877818667092) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1117015860944044084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 134702523875376) (lf 14832804045) (lf 14832804045)) (node (lf 1720444884563640414) (lf 8191291221909447508030) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008923970718318620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 9150593979034708475980) (lf 130305886871749) (lf 130305886871749)) (node (lf 15369789605) (lf 7010429357724455305228) (lf 15369789605) (lf 15369789605))) (node (node (lf 385055) (lf 3211615) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1035944469373550632) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 134701314785288) (lf 5704933395) (lf 5704933395)) (node (lf 16175177901) (lf 8191291199919214952470) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429708439) (lf 100064618266652) (lf 14429708439) (lf 14429708439)) (node (lf 12819259547) (lf 1026920777309929524) (lf 12819259547) (lf 12819259547)) (node (lf 1549291054346977364) (lf 1103490770692259866) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007267) (lf 855785095410728998) (lf 2007267) (lf 2007267))) (node (node (lf 14966841503) (lf 1053968765702455398) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 963870381587300406) (lf 15369609413) (lf 15369609413)) (node (lf 105785658228184424395685918) (lf 134706147819630) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260675))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1080989262411497500) (lf 15772000427) (lf 15772000427)) (node (lf 5436465223) (lf 9372026969911710318676) (lf 5436465223) (lf 5436465223)) (node (lf 16040911015) (lf 7969732107153134878732) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 1053968763756265512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 1103472078054785036) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324303) (lf 7674593220167616217120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101165808402580) (lf 116553870016523) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823216672815) (lf 139646432968756) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272277) (lf 1103473179177041956) (lf 15101272277) (lf 15101272277)) (node (lf 8121147479) (lf 7969930282029413957674) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885984291) (lf 139646432772124) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 8855473083357955145782) (lf 13893165251) (lf 13893165251)) (node (lf 8265145767599913156766) (lf 1103512763877933126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 1026915279751708712) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 8855464095949909688410) (lf 14966972615) (lf 14966972615)) (node (lf 1974503) (lf 8191075026037589147668) (lf 1974503) (lf 1974503))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1053936877918650412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1103472078591655956) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773452495) (lf 8781650066171335786528) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 981871590588432522) (lf 126450682724363) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362477601) (lf 1026938369496236084) (lf 4362477601) (lf 4362477601)) (node (lf 121510733439131) (lf 1103489671985922086) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 1071961177267748926) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528357437477) (lf 117653515960348) (lf 55528357437477) (lf 55528357437477)) (node (lf 118761216065732) (lf 1117009263874179136) (lf 118761216065732) (lf 118761216065732)) (node (lf 123710025179297) (lf 936830091722391560) (lf 123710025179297) (lf 123710025179297)) (lf 3211543)))) (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 131948912050204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 1144039658134208576) (lf 1679437) (lf 1679437)) (node (lf 15504007363) (lf 936859778536783880) (lf 15504007363) (lf 15504007363))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 9150666050922397696102) (lf 132506252353741) (lf 132506252353741)) (node (lf 129207851638955) (lf 8191075027137100775446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830836371475) (lf 3383707) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 8855401020266358947884) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1103486372377247766) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177905) (lf 8191246171619522560036) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375596055) (lf 1053958868151468043) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701915) (lf 1103492971191943216) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388927) (lf 7674755370644922777670) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1026940568519524380) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 9150548947436481200212) (lf 130306155323589) (lf 130306155323589)) (node (lf 61029808365639) (lf 7674512144379207122956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187979) (lf 3342687) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 1026938369496236072) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 134702925594632) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 7674584209669826576410) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 9328656412) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752142490) (lf 1116992771199516724) (lf 12752142490) (lf 12752142490)) (node (lf 123709622509781) (lf 1103472079396962336) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023635) (lf 936849888703545382) (lf 2023635) (lf 2023635))) (node (node (lf 53328528793629) (lf 1144042957273284714) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 1053942375476887606) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202833862875) (lf 1103496270666399806) (lf 140202833862875) (lf 140202833862875)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3309887) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1080992560946429980) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 131407143526599) (lf 882806691430170636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3539303) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1144042956669141032) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 134702523580428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 110621361574202983892762670) (lf 972878685319921696) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 118759605141654) (lf 4295393287) (lf 118759605141654) (lf 118759605141654)) (node (lf 96114251527134608588390430) (lf 1117004865827602484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843417) (lf 1103486373316771876) (lf 1843417) (lf 1843417)) (node (lf 8523800631) (lf 972878686393663536) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 963864884028997660) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 9371950412022486253726) (lf 1103512764146368586) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326221))) (node (node (node (lf 1188972292462395396) (lf 3342667) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304007577765) (lf 1116987273641295912) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 2040037) (lf 7674593213570546450452) (lf 2040037) (lf 2040037))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 134702523645972) (lf 47834326425623) (lf 47834326425623)) (node (lf 8855513644349823500462) (lf 7010528450110397169700) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 131948911951883) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1144031961552699444) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 1103500667102363686) (lf 122610245001371) (lf 122610245001371)) (node (lf 25233924214) (lf 936857586492899398) (lf 25233924214) (lf 25233924214))) (node (node (lf 88255274378863047984037892) (lf 126450682724380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1035945568885194816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1013431976714764448) (lf 101166075904008) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326231)))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 981901273039798300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1080992560946430016) (lf 44535388872717) (lf 44535388872717)) (node (lf 8634112179769926238370) (lf 5534689831825006821388) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 774698310208405636) (lf 3277145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 126450682822696) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 9372063010803357253738) (lf 15101206673) (lf 15101206673)) (node (lf 1062978719843958954) (lf 7674593214670058078230) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10256777031044682629126) (lf 3506559) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 8486529189186280128556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1103496267982045206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974947) (lf 8191291207615796346916) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 1008923973604081750) (lf 10805829783) (lf 10805829783)) (node (lf 11953868503918561476612) (lf 1117019159478976564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69825498701855) (lf 1103512762401538096) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204243140798) (lf 8191327257303536304202) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597603) (lf 3391797) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1117012562409111580) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 8855446078252865290324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13208400242012121219142) (lf 6125012663782550487052) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 1117012562409111592) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134467) (lf 134704133701640) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929839) (lf 936849887898239002) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563860629) (lf 123154362794012) (lf 14563860629) (lf 14563860629)) (node (lf 532533) (lf 117653516058676) (lf 532533) (lf 532533)) (node (lf 15101272279) (lf 1103486373048336416) (lf 15101272279) (lf 15101272279)) (node (lf 1728691) (lf 7674701309857208188966) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455674396) (lf 94560953106460) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8412670172895966150788) (lf 9150503894947532996662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025162911) (lf 1103492972534120516) (lf 123710025162911) (lf 123710025162911)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1144046255204073500) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 135805726941351) (lf 7969930265536739541004) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3457387) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 94562295382060) (lf 1499315) (lf 1499315)) (node (lf 117112149942421) (lf 1103492968776024076) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090799) (lf 7674728328156437577760) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029725442067) (lf 116557292929076) (lf 50029725442067) (lf 50029725442067)) (node (lf 17114325175) (lf 1008922871206674484) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 1103496268921569316) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114800375) (lf 7674755358550294872112) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013854883) (lf 1053936877918584860) (lf 12013854883) (lf 12013854883)) (node (lf 1630405) (lf 1008918473160097856) (lf 1630405) (lf 1630405)) (node (lf 53332689952801) (lf 1103503968992739416) (lf 53332689952801) (lf 53332689952801)) (lf 3260687))) (node (node (node (lf 221195) (lf 3490125) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 116553870114856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1513271052884099148) (lf 9371981940512506298464) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 61030076801099) (lf 972878684514615316) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 963864884029161516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 1103492969312894996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 7674638258362913259556) (lf 1974385) (lf 1974385))) (node (node (lf 2214830101) (lf 116557292929088) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 1053962166686400564) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 134702523826218) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16711884985) (lf 972891881070067792) (lf 16711884985) (lf 16711884985))) (node (node (lf 94569074278532) (lf 139646432870428) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509478091) (lf 1008926169741606976) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859683) (lf 101166210138120) (lf 1859683) (lf 1859683)) (lf 3277083)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 1080980466318344220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 9150539935839179931724) (lf 114912724082885) (lf 114912724082885)) (node (lf 1603336999258325028) (lf 6124985642184786214924) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 918828891447050372) (lf 3440987) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452267) (lf 954875276826345512) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 134700240912392) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 936849887629803542) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546515) (lf 3489890311) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 8855473077860397006892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1103469879971020826) (lf 53332287348821) (lf 53332287348821)) (node (lf 811059) (lf 7674611237864660615206) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 1080983764853276683) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 1144042956669141044) (lf 15369543875) (lf 15369543875)) (node (lf 69825364418591) (lf 134703731900490) (lf 69825364418591) (lf 69825364418591)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1053965465221333020) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 9371981933915436531796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15504007367) (lf 7674539165976971395084) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 1035953265466703912) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 7453223284083444187168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416458901) (lf 139646432673803) (lf 12416458901) (lf 12416458901)) (node (lf 434205) (lf 126450682822708) (lf 434205) (lf 434205)) (node (lf 1777879) (lf 1103496268653133856) (lf 1777879) (lf 1777879)) (node (lf 2007253) (lf 7969930279830390702118) (lf 2007253) (lf 2007253))) (node (node (lf 15100813457) (lf 119852807553052) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 8634040096878999814198) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140202699612319) (lf 1103512763743715396) (lf 140202699612319) (lf 140202699612319)) (lf 3227913))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 3288702989) (lf 94562295316520) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 9372062999808240975958) (lf 16040730831) (lf 16040730831)) (node (lf 16175128805) (lf 828747003763834900) (lf 16175128805) (lf 16175128805))) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 981879282806980652) (lf 1466515) (lf 1466515)) (node (lf 9002984002601856041108) (lf 1103512759985618956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485287) (lf 8191264183819008819232) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10404368998033136959498) (lf 123154362794036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833759) (lf 1117009263874179124) (lf 140200551833759) (lf 140200551833759)) (node (lf 1558295504352788506) (lf 1103475378334548006) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114783975) (lf 891817192172601406) (lf 17114783975) (lf 17114783975))) (node (node (lf 8338730055520019054755) (lf 100059182432284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335813) (lf 1144026463994478656) (lf 14564335813) (lf 14564335813)) (node (lf 1585320401054597152) (lf 693631310173929480) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195157))) (node (node (node (lf 1269899) (lf 3260753) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 126450682724392) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 8634112179761805312100) (lf 14027448525) (lf 14027448525)) (node (lf 1630363545428901930) (lf 7674728321559367811092) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 1035922479140831276) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1103512760522489876) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792661942320) (lf 909828290805055524) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214846491) (lf 126450682822667) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1026943867054456884) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 1103496269324222506) (lf 14832853205) (lf 14832853205)) (node (lf 1941725) (lf 1071975470918910040) (lf 1941725) (lf 1941725))) (node (node (lf 1026915284114751620) (lf 112155286831132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509461699) (lf 1026943867054456896) (lf 129206509461699) (lf 129206509461699)) (node (lf 6778806307) (lf 108863999754248) (lf 6778806307) (lf 6778806307)) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3359011) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 125351036977180) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478226456714) (lf 1053967664244621376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15369789635) (lf 909834881834975240) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4228243499) (lf 963870381587218472) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 9150666049822886068324) (lf 15101206733) (lf 15101206733)) (node (lf 131407411962059) (lf 8781587009179482718228) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 116558232961156) (lf 3219847) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669463) (lf 9150539918246993887276) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1103475377260806166) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194289) (lf 7674701308757696561188) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1144037459110920244) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329612) (lf 1103486374122078256) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 1720444884563640382) (lf 8191327250706466537534) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1117010363385823260) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 8265105231896812109908) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845))) (node (node (lf 647199) (lf 3244383) (lf 647199) (lf 647199)) (node (lf 26941189365801) (lf 1117009263874179112) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 134701583253512) (lf 6107619411) (lf 6107619411)) (node (lf 15906676941) (lf 6051252716781923729434) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429905047) (lf 4295196679) (lf 14429905047) (lf 14429905047)) (node (lf 12819194011) (lf 1035927976698888244) (lf 12819194011) (lf 12819194011)) (node (lf 1549304248486510676) (lf 1103492969715548186) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2007251) (lf 882806693175001126) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 1080992562489983082) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931077) (lf 1008906378532094006) (lf 13758931077) (lf 13758931077)) (node (lf 105785658223678075989245982) (lf 1103489673596534846) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3162431) (lf 4630618117) (lf 4630618117)) (node (lf 15771984035) (lf 1144039658134208540) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (node (lf 16577781959) (lf 828753600296828940) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 1080990361923141672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522516036) (lf 1103473177566429196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 110620845065368920025317422) (lf 7969741125347505913888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757994446996) (lf 117656804573224) (lf 118757994446996) (lf 118757994446996)) (node (lf 69823216672799) (lf 981896874993221684) (lf 69823216672799) (lf 69823216672799)) (node (lf 16711885013) (lf 1103475378200330276) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 8191291210914331230250) (lf 8121147447) (lf 8121147447))) (node (node (lf 2886000675) (lf 94561490010140) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 9371981917422762115126) (lf 14430036163) (lf 14430036163)) (node (lf 9371954918371161194654) (lf 1103496271471706186) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9371972930014716657754) (lf 16040714439) (lf 16040714439)) (node (lf 2040039) (lf 7674584206371291693076) (lf 2040039) (lf 2040039))) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1080958476085526572) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1103473178103300116) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773452463) (lf 828753601907441700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 128651921014836) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1035945568885194804) (lf 1597507) (lf 1597507)) (node (lf 121510733373595) (lf 1103490771497566246) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 909834889216999492) (lf 16577650871) (lf 16577650871))) (node (node (lf 55528894308389) (lf 119852807651356) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1144030862041055296) (lf 1663051) (lf 1663051)) (node (lf 123710025113761) (lf 101165136265224) (lf 123710025113761) (lf 123710025113761)) (lf 3227927)))) (node (node (node (node (lf 286731) (lf 3227943) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 136347495432220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1080990361923141696) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007331) (lf 972891874627551240) (lf 15504007331) (lf 15504007331))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600047) (lf 117653516058664) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 9372063008604333998182) (lf 123709085556881) (lf 123709085556881)) (node (lf 1071986469458690250) (lf 7453223278585886048278) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322647) (lf 9150548925446248644652) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 1103489670912180246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057660081) (lf 8781541981979301953572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375858207) (lf 1080980466318344203) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1144039658134208564) (lf 55530505150469) (lf 55530505150469)) (node (lf 69825498701911) (lf 1103496269726875696) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 8191264204709729747014) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 1035947767908483100) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724033677) (lf 9371909876321398472788) (lf 114912724033677) (lf 114912724033677)) (node (lf 56631493189671) (lf 7969660049559096819724) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1080981565829988392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 134703328296968) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929895) (lf 7969732114849716273178) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7896026205551422750854) (lf 116557292929052) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752076954) (lf 1144014369366392884) (lf 12752076954) (lf 12752076954)) (node (lf 14564384981) (lf 1103473178908606496) (lf 14564384981) (lf 14564384981)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293663) (lf 1144042956669141003) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 1080963973643763766) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195679) (lf 1103500668712976446) (lf 123710025195679) (lf 123710025195679)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 1117021358502264860) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 131407143526567) (lf 909828289194442764) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 3359083) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1144046255204073512) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1103486371706159116) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090855) (lf 7674701306558673305632) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118759605141652) (lf 9060220980) (lf 118759605141652) (lf 118759605141652)) (node (lf 11732696719070564040734) (lf 1144026463994478644) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711950553) (lf 1103489671851704356) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 999900284157935664) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 981879282806915100) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9372026953419035902006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 1103500669920936016) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 1188972292462395396) (lf 3375437) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 1144008871808172072) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 9150612004428334268512) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040049) (lf 7674611227969055965204) (lf 2040049) (lf 2040049))) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1103486372243030036) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762365821102) (lf 7674611236765148987428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946378261) (lf 139647037456436) (lf 1946378261) (lf 1946378261)) (node (lf 5570617411) (lf 1008926169741606964) (lf 5570617411) (lf 5570617411)) (node (lf 120410684874907) (lf 1103503965637296166) (lf 120410684874907) (lf 120410684874907)) (node (lf 206716307161176) (lf 972886383511928902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88255274414891845003001860) (lf 128649974415388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 1080981565829988416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1013431976714698912) (lf 891802890870751240) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3424553) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 1008922871206674460) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920104516) (lf 1144050653250650176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3342681) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 131948912050216) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 9372063014101892137072) (lf 16174948497) (lf 16174948497)) (node (lf 1071985919098699946) (lf 828759098526138390) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256777044238822162438) (lf 3539327) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 8855464070661142249516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1103500666028621846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974931) (lf 8781587017975575740452) (lf 974931) (lf 974931))) (node (node (lf 12819112095) (lf 1053959969609433174) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 1144040757645852724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825364451415) (lf 134702926594110) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203706269886) (lf 8781623070961850581072) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 1144034160575987740) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8117504253868195217548) (lf 9150611997831264501844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13208400242012121219110) (lf 6493947545257412608012) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 3514795) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681343016) (lf 1026943867054456872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 134704670638088) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 7969930273233320935450) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416458903) (lf 123151744991243) (lf 12416458903) (lf 12416458903)) (node (lf 532525) (lf 119852807749684) (lf 532525) (lf 532525)) (node (lf 136904298930391) (lf 1103489671583268896) (lf 136904298930391) (lf 136904298930391)) (node (lf 1108019663920054450) (lf 7674728331454972461094) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10625756967207516225564) (lf 3489988636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 140202833862863) (lf 1103496271069052996) (lf 140202833862863) (lf 140202833862863)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 1144050653250650140) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 9371972927815693402198) (lf 14027448523) (lf 14027448523)) (node (lf 131407143297191) (lf 8191291194421656813580) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 936845490254913676) (lf 3506539) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1103496267310956556) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735783) (lf 7969876233336327274528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404098780955983101962) (lf 117656804573236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325167) (lf 1026937269984591924) (lf 17114325167) (lf 17114325167)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16712130791) (lf 7969930285327948841008) (lf 16712130791) (lf 16712130791))) (node (node (lf 15235080355) (lf 1080958476085461020) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 1026932871938015296) (lf 14564335815) (lf 14564335815)) (node (lf 53332287299617) (lf 1103512765085892696) (lf 53332287299617) (lf 53332287299617)) (lf 3293455))) (node (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 117653515960360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078771788) (lf 8855491120846208843872) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 61030076604459) (lf 999900282278887444) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190509587) (lf 3375481) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 981879282807078956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 1103496267847827476) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856716849) (lf 7969786163542802956324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830093) (lf 119856096297024) (lf 2214830093) (lf 2214830093)) (node (lf 14161584323) (lf 1080983764853276724) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 1103489672254357546) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1121531563521802424) (lf 999913478834339920) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125355869642914) (lf 100059853537308) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 1026940568519524416) (lf 120410282221763) (lf 120410282221763)) (node (lf 6913040483) (lf 936839987327189000) (lf 6913040483) (lf 6913040483)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1117009263874179100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 9371900864724097204300) (lf 121510062301387) (lf 121510062301387)) (node (lf 1603336999258325028) (lf 6272559594774731063308) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 3473755) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 1117004865827602472) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 134700509380616) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 972878684648833046) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159251) (lf 9060122652) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9150638997438796218412) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 1103472078994309146) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 828759099599880230) (lf 679987) (lf 679987))) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1117024657037197364) (lf 117111747289283) (lf 117111747289283)) (node (lf 105785658228184424664186958) (lf 134704134553680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 1080987063388209180) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898083468) (lf 8855491114249139077204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15504007335) (lf 8781343810401557757964) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 1080989262411497512) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 1103464381473275916) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438324327) (lf 7674584212968361459744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14563942549) (lf 9060122664) (lf 14563942549) (lf 14563942549)) (node (lf 368669) (lf 128649974513716) (lf 368669) (lf 368669)) (node (lf 16711885015) (lf 1103500666699710496) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 8191291208715307974694) (lf 2023543) (lf 2023543))) (node (node (lf 123156108132496) (lf 123151745089564) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736550504384708614) (lf 9150548930943806783542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140202699579599) (lf 1103496271203270726) (lf 140202699579599) (lf 140202699579599)) (lf 3260681))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 918828887084204072) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 16711999717) (lf 7674539170375017906196) (lf 16711999717) (lf 16711999717))) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (node (lf 3557187621) (lf 1008900880973856812) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 1103464382010146836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131407411994799) (lf 7969930276531855818784) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671579283) (lf 123151745187851) (lf 10671579283) (lf 10671579283)) (node (lf 1144019320927797406) (lf 1144030862041055284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610379350219) (lf 1103478676869480486) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783959) (lf 936853188446388286) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 4295393308) (lf 1351717) (lf 1351717)) (node (lf 1712325) (lf 963886874261880896) (lf 1712325) (lf 1712325)) (node (lf 123710025212113) (lf 882782497342062600) (lf 123710025212113) (lf 123710025212113)) (lf 3227925))) (node (node (node (lf 1400971) (lf 3293521) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 131948911951912) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 8855473108646722584676) (lf 132505178595533) (lf 132505178595533)) (node (lf 1630361895557480490) (lf 7674737328758622568468) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182981046450943836164) (lf 3473785) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 1080958476085624876) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1103466581167652886) (lf 119311441649815) (lf 119311441649815)) (node (lf 202317723467824) (lf 936849888569327652) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214846487) (lf 136348502523968) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1035951066443415604) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 1103500667370799146) (lf 14832853197) (lf 14832853197)) (node (lf 16376496348) (lf 1071978769453793374) (lf 16376496348) (lf 16376496348))) (node (node (lf 125355869642884) (lf 116553870213148) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314800843) (lf 1035951066443415616) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181492323) (lf 114361557975048) (lf 7181492323) (lf 7181492323)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p41304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424a888c85b0f711eb602d80790f5a43ca887c54d0bd5443647788c6a2170db48725071a0e202aa81ec2852079442642e8869920e21a23e7c07f05220322203c081080d01b602d80ab0f9e24143dc806d000e4372839c2bf01912b3e02d8ace9f7302ac839811490bf02ac3e787d3120a23d43dc885f159f01ac00483ba881702042054ac99f7211e2563cac715921afc567510780ca0a4c064509580e242540dc50ff830e01d487f50eb80b643aa882c5cf08f1440e19a82b6a203116c2e6481385da204a87fc0df05da424a87ec0b5059143b6876840aa1f71bd423a50f98076022a87bc31d026e0c5287ac7bd104143ce221805b06da0ef2878c05b077943be43b8474a1db00a406450eb801201aa3ecc7d9015543a602d8114a1cf038408350e58cee0fba871c2e7043943062ea90c0a1c31ef443d47a380b61e8a86fc7cf015543760ff820e91df24244778720a1b71c4416450d980b608a401f8068905b1ef441650d7a0c601c286ac22b04fe204a869c5d508f1413637a82c89027016c83d88ab102608340098007209941ee02d87c10fd641ea838d0710425212e46e884aa1a31c4416250538156414c0dc50cf84960b02866d0750fe5416600c80ab20b21e7a412c8ab1049215e47a8856a197073413a50c98e0e3ef2432c84f10c9431e38382c8901b203405550c5809e099c861c1cd03e91f463e880aa9f6f02ac7db8472a18302ac23c8fb79f6e1f3a85fc0cd058142f684a81b2a177072c83050b980b6021c03590b78f7a1f2285ac0df022542ce253858b0ab142c62c58c70a067019481950af8942131a11bc077046d208e46e8822a15b220442787cca157033413582c0a11701ec066826b21151ea63d48880a1530a4c10e481991d6206281cc0ab207201aa3d9c7b3111540ce1499032a14f3fbc2ed50a5921e226e484889a91f723f447d47d78fae02aa442c9091109428e3a5858f0f114286065906a9217243448590208fbb1f7448387baa13f1174064509d88d2172281bc0b1016e40da84dc0ab20b2207a40ec905103942662f18514a12f071c3198214901f23d4407509590021ef647a87bca12701740559073023542461ba843e8f8f241c3e3482990520ae2847cc511171423630d90438e42410c45c508b809e025283fc907103d41c6838880ea0df017c83f480d8f9e24143e247ad90ca1ea605587ad0fb11e7640688130f3a1ea43dc886320dd42263e980aa8f4702ac3e787d30f3a1e8c3dc885f20df41bc036508781560ef43e9908591ea217a841c8131156218a840c4610b9941fe0e3820ea0fb037c3d3507b80d20014089482b920e20aa83cc08108ae032283bd07301551e9e3d380aaa0eb23d43f350738fce41c647a87d28f4f1e9c3ea482f8f5220ba837c009077941b635f8ae2a0d701ec81b47e3920a1f8a834c05d20cf00fc832c06920c702ac81cd0390f71418614f806505fe087282fc8dd0fe91fa60f38c4c8f4f1e9c3f48112a0934124406505d830a044a82dc90510191fc648387f090b7241442d5059920e1f4282bc7fd036941560d980ab20a740e43fe505181620b02827c7e911ba2042826c11300d2412e3f19049920a1ee2823c7ff208b241c3ee5043921a23b27eac0811fa941063d48812a07f243c468c90911a107fe40980ab0f521f5a0fbc1f7004207fa81ec1c7041940ee15b8829815620a481cc9050f9d40de0268094a06b019414f903383960872818c065053e072c10f48e992261bec3d8c7b111d140be3a087b70f0d40b6011803503e93e8e3a08fa2a0571d043b648458e7a0e8c2c284d88f6b1ed4422502983aa075c39b50278992222c3b787b38f6624023dbc7b7121540960938318a0471d0c3b550218e821e2241ac90910691ede3db88f70edd407e06385caa03b1d043b7501b856a1bea80ccfd7006d405e2ed849f1162405644384c8a0270ad458b50118e9a1e2241ec90d1079403e2ec8885121222ba806c33515c1402e25084c8a0130b3c10482f291e323c4390488791fa221a803c7550f25401602981f8a007220c44cc90d1131400644c890d11ed3ffe06882c08f5f1ebc42082f49ffb1c8444e88fd11e12236486888c9ff700c401986149ff31a742bf83fb08693fde3c286f91feb242c48688e29fe71dac7f8c5d91fdf23ec47e88b09fdb1d341a182f29fd7127c2634fe9839e07341984fe7865a0cc403f81cd053609227f2c5090a0203ca28bc37b0a2d3f8e040845f06f6102a7f0c465034614242e24847920a211a000c009000a000422284eb077604547efc8611fbb23743f44fdb8c7a191c39b4fd98176030401b4fd7839e074439b4fd588c2102a7e9c46901913f4607384ba9f9f160c21d4fcd8e561cc42894fcb88b63f260cc85c4914724144514fc78b0610fa7e2c6ab0efd3f0e39c87550eed3f061648fbf818606fa7dec0d105913eee2398fb990b63ede48288769f6b0a5c37845178102117c20145118a2e1cb42884fb18bbe1dfa2e3c08106ea3ec22e1c5c7018a170a7d9c1990bce116c2e44fb1883a115c2014faf8eda186c7d6c8f91177242445d4fab8d563ea62c1877e9f4f0fa42ae4fa5890212540644fa38eda1e1c47b8c51921a242a61ac0f102c930ae6158c350a3e3142615c5210a4630aa7d0c7470edd3e7e25784b1006d3e760e9829904493e6e2c584a70aad) (ReplayFast.packedGroup 6 0x47ee39d81faa3f30a041b187d7109a0d228fbc413008e022a8fac04123e70ef48f8d11100d547be14b870908ba1bb28f6c56b186947ae3af8792a3d315342f8406986c6060403451e783160bb408951e58c4e0ed41f0857d09b5478e09784fb029d45fe02384150115451e34d917e9f271ee40374f8f8c26451a7c6cf8f088e11447c64f8f9f2611147c746538066039407383cf0c9b19343298736a3c31e042e651df8c2a1cda8eec58523b71cf43bf51d9845240f28ebc5b30bd50dfe1bf837d0e6d447e03b8287223d42d6824820ea09f0bb485a904f0419475614a90daa3a700fc0374e8f826e3a3a8e8c6d90f21473e14a8ffea39b12842ab51cb8b1606d2478c03b11e147267ee91c78f7e01aa8e2c1c321b2412410650db81aa436a8e1c465079d47060b481b2a37f06cc8ded173100146ee22388b6a373018c0d080c8a2a70a148a951b78ebe16cc3ca51b5807610548d9c06b216e02228d8c7c3110211e28d7c449207146b601d806aa357001403551a98e22126a8d3c69d0d2946963698692a3471a648d0c6d10d2544c614b9130a24f018c893470f8e1e1dfa8cfc289211146762a9815ca337179c0df5199846e45cc4105197807e01aa8cac6a30efd464e1af919185aa0cc27e9c1a51fa5463e37886ef0c161a528c6c52f095621128c5c5d708e546261b483baa30f1b4c06451858d3e09da8c1c84f10294606070812ea17b068403190bca2ef11a48bb4fd385463f4a8bfc6050d2945f63ef87c8a2f71a6434a5179a1c211ca8bbc78f22c145d627183cea2e71ef40355171882a02228b7c5d7036945b632183cea2d7045482782148f4b3f743d251698e161dfa218c0cf0862025a8b3c8b70fb21ee4432806f00120eea8b2c7390efd458e277811aa0af22dc82b50ef916e43ba8b0c2a30de1457e26280fea2bb225436447e18fc21e928adc373079d454e0e39152a2b3138c31583ce8feb055c3fa823a84df09bc3bf51579fae07f28aad0410f8201c28a9c81d047545461b483bca29f1d7c3c8514d90ee11ca89cc69d0efd44663c782a306bd442e3dc806aa1ff021c87cd0950f9143c63de8070a1d31ee403850e5867a021a1bcc37906ee1cda86fc189116d437603790d5a0964172869c6f72173112423a50978ebe16cc3c850958f7a01ba841c8b50bb10c6e125882a86270c4c397831aa0e3420c1de47d380ca1f4a834c05b21292036039880c9f83017c86e490d80be41c23d6c44b0f591e76030879c921305fc8344907888e434a482c07921c923f603c910a91eb0a2c87f48f380c2425a478c073217123b60688fc091d705fc89c48e180ce446246fc17f21d123760bf90d491b3111487848d580e643e2037c05b00dd01ae02d806a80e3016c038415780ea055a106c05f0419022e039808a847301dc11c415980ea05620aec07502b90efe03083be877b01841de408780e6021a1f6c07907d90eee03083ba878701841e143c180c20f020adc07502b5084602f8210842b017c10a420f80be083a109c05f0425046e02e811a822b017408a411780ba045a08cc05d0231044e02e811287d701e41f5408980e6022220bc471082d08ee03b823a87df01e41f748cf91fa23c2464c8fd1191223e47e888e908323f4420481791fa205a45ec8fd117921c648488708f4323d43d047df91ea1f7a45bc90521bd1e6e482879a90cf241446c4851920a219a0c8c851032120ee428883a9037214440d48b5916e22d2450c8b71141224645b8890911722dc4454875916e21d2465c8eb11a9231647588ca90e723ac43948bf91d622fa3d5c90d0f55072648681c8915b243446748ab921a2312427c84f11c122a642788ac912f213c44b4881909e220242cc84f10b1225645588de901722ac405485591ba22a2404c8dd1129200e46e88028f3f241c3cf4807920e21523fdc90710111c8647987208f5723b439041c9900e07220c8c7fb032100663d580188f4b1e9400c47a18f4200623cfc79f00311e6e3cd801880d3016c034514b830e0a1c1a4503d80be40f282ec0df00ba41728a4c17d229142a603290a888070204201409d80f6027204cc07b01310876032821c880b0204202440981021022112c065044908860328220843f019410f422380ca088a124c07f0491136e39e84da825f018c097409780f6025a04ac07b0129026e03d809a8c531cec31444e18e7a138226ec73d09b9136639e84d889bf1cf426f47778e721dda61ac07d1869059603e81649f3b01947ce50bd8546427a034d0bd00d1452603a80dd02ce055a84ac5d72129451e3088036a28b1aac139482b85020d8c15b481f9056207a8a1c6ab086942d60c3805f05da42d27e5c5e71f950f3e03383cea28306642e6513f8b92172c259857690471a7c13a47f590461fd2426c8ab109921b6427886ca27b122421a47ef920a1fba89dc07304b60114043513981b6044a89bc033076944d603e819f21c544ce0ba81b4a2631c1c162512f8e8244b60f38faea257072c894c2a1222b019488a5127832a0322892c0350769448e0e581faa2430f2c28a511fa13608ea88ec29d0de51f562e781b881571f54055511b8a9a17ca88cc0d508b20322871c0d5218f116c064480d901a022a3f3c297218d1f8646e87e08fa7016c055805b0fa623d43f390e30225445e37b8474a22b191410f511380ee)) (q (ReplayFast.packedGroup 6 0x25529e5c82d05714f262fb92990ea2410a9e3c80707291e263c48915a10624529e2c26105814f0e11582291de14f061158f48a77f19a40fd4acf8f7e2184567434983020d22825d04b02314ef613f8fc08f3b1e7410753bb8e621cd40ee53b985aa0cb29dbc1c3276b0a3410753b3877a02a410753b188e6425684a887aa75f110c20783eb072a4eb642b886aa757182c34b53a98c964c329d3c0b501661e3c37953a5884e4e8e1ba8402a7431d843c9539f850642229ced02904394e6e2aa815ca73301740c687d6a72f032c04a539587061cda9c9c56d0a2d4e461428214a71f03b4282812ea71b4e2c39b4baf975e0cd4595538b88c61a1c1c18404a713232c44f538780ca087c01680c8a70b23e445d8618a7071b5c9c0c75d0f214dfe25587670e6d4df638e82e4a6f717e430c5379824e1d9c9a45377832e4b1a94ec58d253a1c6c38b8679207e1e1294ec58d253a4da29bac8e50dfd4dce43a88c0a6e3181411f8690a6df1d9c287536d8d624dae2fc9279a4f219e29b4c58d0aad4d9e35785ff0cf144de00f9136a6cb3c6c79586771e654d8e45e88e6a6c3152c3bb535f870e137285ad0b500dd4d7644684f4a6b708248865359850a22da9abc36d20b14ce62c19338a6ab31443c349038d32240a9a9c72126a3222c263534f87d23e6a9a6c75f0b894d2e3568786a69314f42894e5d9cc239740b48e22a66b15ec99a53398d464ce29a3c07b003a01fc01681fb04ed4d1603d807f04ea09c435491a0a687150426c53418efa09d299fc76322414cf62c0852d24ad4cee36588950fad4ce6040807b091a10ea99bc5f90c354cd6040807d0b5a15d2999c53109561d6493083d50a294cc6040807d0afa12b42bb463b8c761cda997d1fb04ed4cb613b91a1803a00b40fd4903810201fc8d042f58e8e0bd23d7c7af12210bd617a876f0f6a240a995c5b30bd94ca62c68558a64f00ec992c06b216e2352991c7b309914c863ac8776a63f05cc0b38e3ca63b1b44389531b8eb214fc3bb53198532074c10f5317a096044a98ac29326194c4e028809883b707640ed8736a6233e6c290858b113622bc2ed530f80ee09f43eb530d8396087a985c5cb0162126a984c44b06da0f0c983d10907dd4c161bb84ab0cc20ed2981c5e50b954c0606a849aa5ff017c0e1879aa5fb18cc1e052fb81be3ee2944c405081615fc9444f9580f2113445b4f8b8516063c8444edd8452070c0f5437d8a0a0df41e74ed98ba2169276bced70ba2175c76c4ed79f16175476b4edb9dba3e542ea8eda9dbb17442eb8edca5f303341318098a5ef1d243c352f581a24bce0cb80c8884b10943bf52f18e220b0a977c0d125db0664064490b921623da975c4a10ab14ba67d6876ca5cf17e430f52e5a58e032403e8330a5c710442078e26a5c31bec96fc7b111fd4b761b6844b25b747c41dd52d9a14a156296bc6970d3a100a96ac8970f854b4e06980cb1c590be6222920307810bc6178871905f14b4601d84110111209e4278826a59f45cc3e452cda16e021a965c1c70cee08ea8afc04922bd4b2633b86c8a58f01fc14d80c8a58b3f8c28b869d0d214b0e26285248fbb13143ee806aa583036c06f8e168fbb1f7407f51b1a36201aa95fc03d00d53ee602e8fb8a57b06140ab90cd022943d687a8236a577071c11b52b980ae189c0fd52b780ae00da95ac1c504aa08da306c60d25671d9439b52b1816a02cc3c786eea55f024413a481f84fa0adc40f8236a55b18a435386a901394aae13e81c5049a08e2954c6f705754a9e27f92a5833603a4097507782fe41dc08c52a38cf64a861a0929f846a0caa94ec8a1122a227c46586b10cf21c543c242cb819a0262161c2cb01660b0a94dc6b70df5405e28e9016a53317dc30d5297893e147426452958c6e4a4e45588b8a51f127c947508d8bee4232948c51d0b1e428c2ed88b512294a3e28e90a30992221c488528d8b021dfa945c58109b14a262598572a50f1ac43c35285895a2112941c29b06bd4a0625684d8a4ff1a643bf527d88d21bc293dc6a90efd49e630c9277917a234a93ac69f0efd49ce0678098a4e316342ed526f8afa12b426d526d910a22ec30c871b098d49ae25684dea4d31cec3bf52678ece1462932c767062d498e1d492618956137292fc58f0a42176a92ec4930be5496e44384c6a4b3232c33f52578956136a92ac3ad0c51494e3b38127062d49461228330a49f1ac433e524d8c0a1a3a925c7290efd49262bf83fb0ae1491e291901ca48b1d9c09385330a25156e2c6855aa48724043b7524180ea01e490a84a1202b405444e523f91f21dba91ec6090c0e00da91dc4ad0ae148e63968570a0e70af483952378e461dfa91ac6db019148ce47d8fa0a463483c2f7522f8a3e1dba916c5410bd51a0e37686830efd48ae122869092fb0914195496592ca0cd44be5229839a0922913c07900e61062912c07900ee485a911c67f24431dac90fc8fb11a510662388418a43b42cc90dc89d11f61dba90cc45b0932032290bc5f90cfd4856250855ca4271d7c3cc521180f2113c45b520f80f6032c064520d8afe15da886d10d0c6d482e0288096a413101c20583751f8d481e02981faa337034c8cd5205877a480e888806ea403064c8f650c78332034c86351ff808601748fe88eb0fc61f128fec173010d0d2614083630691) (q (ReplayFast.packedGroup 6 0x51b62fc867f28da234a92dc291059139de91f888511a2131c38d867e9cc339cc73085d51ced420e59d8f89867227aa505c1fb04f126b64d4833d066a27fa4d4c9e306722cca4d3c9ef06722cfa494c929291926963cb87950eba48124b7c3d9291d259e3aa879492c3038c08349558e260a7432e86f2925f07340fd4059923e15bc2bf83f307ee08d4040824b02c60ca419382410efe1c8c3ca8059127600dc24583a7087d249666b8cdb0baa330a02cc73b0e461ce41f3840d0036018c0328067020e0c7428c89a508da10744aa8059067a24ba02cc06700ca0164492896101f626a24b0ccfb19de33c46738cf3031e011c1458451101924960328063199e32f465f8cc701f60bb4492495592aa25844b78d3f12ce255c2fc867f0b1e420c46b49a580ce0194031843f070e26944d3833d1353019403188f1124a32b465282ed1939269e6678cbd19a6336c65f8cc7031e114406d84ef05163ee24d2c73b0e7225544b08d3f12ce255c2fc867f093e265e92d88d2923f15fc1f983f70102109c21080930122247c49a893a92eb0cf451e493b847a0584064491f923e24ea4a7c94f0ba2175c6a0493b8102058c1208975006d247e9348263123e058c083893a92530cf419a892892770c9c3bf87230f2a3e2449d497f866a0cf4505493ba92a1c9439187390ade08d404083e7047a058406481bf00c601940338ed50a32196c4cb893b0ee223e4468867f067a0cd42fc8a0692771ce449d897f01f6338a4cbc9a5134e26b44cb89a90d6e163c3db5495853a1bbaa47c65b0ce13e2619387230f2a3b5e389829d2929247e0b1891e9dab146c76a85d10bae3b5c2628e649dab523c7c485d31da9525e3a08747165d247e1319497123d34fe291851d16d5247e193877f0e261e5c48f896b832606fa48fc081123e090401b494f9a7e17546ea491f923e259c4a7896b12de06c43588d42a92f0a74193877f0e461e5437794958cca1bcaa49c3211b4152465a18b3f16762d1480e85f9243e19faa47c4c51d0a174c731548d923e0ce44a751e580ae47928f1c1a323c5447e0c3911e82030124080543188c650c2997c779265d50063a49400a75f0dac9d7537989664de2a45c073273d3e2e02f8f8aa617116c9854ed9888e3b621a7c287069d413e145904e8ca7119c329548981a206faa13c69f284d501e06e94068f5301143d4529d8d624a729cdc18927354dfe39e937e9dbb00fc76e52fd88a64bf297ac29525e94c0e0cc9302a57b037c95e50d181aa43428fec04323f9521e1438236920b113c48248fd889623f2479c28911e54d0e2c09342a8bb0754a2e543b80ae50eaa19c443286550be0cf942ea90b067ca0e540b8086502a864c29721914dc634f9370a233069488c519b8332466a475c05d11d5493634d924ca84b18fca1251ed833e47b2218c04d0861520e319879ca90315cc39a8330a8ff11a4a3ec29d019151ee23885d8a8f31cbc195547791a651d647d876ca8e7072c10e547185aa0c52a37c1e70c35150e2a18776a8db22f430d546b8e8a51a690d8f9aa8cf14bc26c54658a7a1442a31c1e525315186149822282031314080545f8062007c0fd485f90be000c00892daa8bb0bec110545b8396088296bd2d70d21516637f92df0ee1515e39a8318a8ab0da41df5453a302053aa28c0cf0135513e126882aa40b118c14e868b0dd91e76902879ca89b11a40d2878f0b914e460e39390a8971d7c25985bb0a1d51260298106a5cf0e3497354478b02136aa22c74f0e8a1d2c647544381aa03442f84fe7866209847f354418ece142418c50ff807643faa1fc5d708f150f60e1828b041950ee13094398c4e50de0e681f8a86b12b42b947b78e821edaa19c36b081e0faaa18c68b251150be230856d0b9150b616086a5059150aea158be10a3e300aa15c51d0a422f92a14c1a106bd1bae0e582248dd31ba406386eaa84f091413952958bee4a6435b9294a84b1cac392873120520a4c10f50cda19a05729c2c7430bee4e143b653eba7d61db29dac6332769508e353873b1f511ede3db8784a7e7070c9f95421a082083aa0fc5530b8950762b68164a83705fc7dc541983ea18a24a1c237104a4c3a49fcfdf0785246e4a1891b01f624faa0bc4230efd50560c684ef0229504e0c593e8a8230ce415b47b3893e1d143d9876aa48715fc21d489189e62244921540f8bc6051aa06c0670036009c8fd8d50a81705cc04454098ece0c72a03c04302da03fa8cac583232945f6021917ca80b018c0a3540385da23723d4c25b011511de3d48476a8031adc31a53ff8d6e0d0c97b53fd8e5e14629fdc7450edd1ece3d984c6a7f318cc9db53f7838e3f02837c28520dd471611491c49217242c81553f58d4a1dfa9f9c22727794fc605f80af05914fbe70684131bc525761148efe926b24d419e895ca7db1dac9f5c7ab11ed206643090851fba42240068114846320dc40c823092ff24ec0d8897ea7d30a2c40953e7845208b479e87111e454f9601d9064a2fb05cc8be53e38fc6044a9f0c3250e6d4f7e3a08784a7bb0fec34753db86da0faa97dc18525f54f662be877ea2fb02248be80fea40b005c0039204a7af10341da53d5808201ac1cb88070f754f4e2fb8618a7a31ee442d83baa79f43643dc820b116d4f2616793c8a3eb0da48fa53cd8cde0b224bac975066a) (ReplayFast.packedGroup 6 0x17e433f833d11ae536c5194c3fa5321bec1138636987330e461f453b8a76143aa7ec0d5059153ee49a94a9295a537494e94e186722cda9adc353062d269e10e865b29f624d44d6935b29c252a4a56929d166d25fe4bf89a6a9f74db4a7794f9253a53ce19e94f2a9f30cf419a8a0ca9ef1ce439b832d0eb60d7a61cc6b7187153d652680fb187d53ce19a8a02a9df0cf419a8a10a9bb279c94e89f09443285451094bfa53a2872639c6b10d7e31ca61dc6b10d7e30ea991c6b10d7e2e4a8b4c7390eaa1e44231840b07020e0c8b4495580b208d41f3895508fe118c801858308461c4c130866f297e53743358be392fe0cd49b694ef29e24c8c5f154f18bf219fc19e88d3294e283a991cc0b140e2fdc2919323205553be19e8a10a647128407d9322a9cb1dac25094e4a9bb532c33594cd135a5374a708b71171e53045c654e18bf219fca54833911ae279ca6dc8a129b312849b454cd966e2ccc59c8b4329822d12a65cb5916ea2e045cd8b9d298312849b48741298152fe11a91d127061cac3af8761263218a4a6583212622269c49a94bf0672279c4db89e513da27742c582091e6152fe4ef816b297d532ea77897ea98f00dc16e84b70e6d44be3aa91d0a007118c1f8847f018a03043898263087e4ee480183e10bd5400e38991651fc60f9ca63900312fe49a419a833d29da283c50889b90bf244ba801c263087e459411e823524d226b4801834106be499c49a8d3f29220ce495689e7246627ca801c387135a400c16e832d02a203a4a5f9465126a34fc732c339255a279c4f98e652429400e5ba8b8117362e74250852326d2400c26354c784c610fc1208081074e00da93bc5f924ee18629dcd23723a1313e2cb8c4ea55b2dec4fa8b6d29962e8a933c4b7025a499a90dd26d11f13b564d694db29520ce44f389e913e6485476a8e658e82486a4aac05901020f9c205802907060dd4956895504c60afc1309073298e18a476b841f0cde39949dc835906a653329dcc3e7065a4ee43978795299b25fc19a94cc9ccb102c0198023020e0dd4014823507ce53641ac835326ee3992a6cc40b0066008c0838375070200a47f1823501020f9c19693b9059a1cbc3ca94d90352535ca7054d9834e0424a6c54ef866a5344a7685f90cfe0cf446b8a03140222847cd54ed867a281a9adca7b16e22e3c5c48b25094217fc3a486bf26b545a63aa94de9daf102c1ba8263091210fa4aad2ad00b2102c1ba838307023b5c39d862904ce45a420f871312aa537c397878d065945a68b4843e9daf090402c840b004607ec76b54df8e6e0c8c3ca54d7847a03249bb819527fa0cb2a5ec359123d4c4649a94df166e2d0c9888b349daf0f9c02c8fe3081600a41c083750066008c08392ad0482535c13c84210852020411e8091019252f476b54cda99a0b3ca75c33d13ed53a611a8e65934e3994a6e833913ce27cc4fa89dd13c6539e76a84a11f4253968009368a99b4db44d6833d1406283c5088a0709421d042fc8ffd26d1399659b89df16722d14a5f858d02d605bc7324b2996ea27bc59f8b81165253345ce54bd8bde1dfc9bb94bc9daf09e404882351dae06a49bb8195065a247c397851929c2538e9b68335067a280c50793111401538649a89ad1a7e5244a6fc33913ce27cc98889e49daf39840d383591dad48ce2c6890a9cc308d408481a1065a4ee448f82cd064253644d6897f066a4db476a8e610bf219fc19e88d3141e48cc4fb4e61940e03ec73054d9935a536ca6c8ed529bb0ce44f454d9a9520ce44f994d913b9536e59c8ed5292153661a182f4a9af459421493bf04f14ab602c840b00660dd41c18381046a0544194816503264ab41318261298e18a433794d30e225356314843f0ef61cdc4bf873f066a0cf45078a07137217e489654d38066008c083837507060e041f38711087e1dec39b873f29aa52fc19c89e713c627a4a6989f2a9ab2d645ba8b811736534e90a8ed52435534619e8a04a55b016412092ad04f219aca67d4c9081553362c681b106863b4aa65c1b12621532601181faa97f52fc59954c7891a4822956c059081600cc0b28193064e05440118375070608d41f38267084210a49569259123e17bca62c97f29870cf419a936d14062844503889f0ab55306800876ca4b308d44d389ad297e0ce44f3925913d552fe59b8b3b24b3485444fc5f924b2227aa5ec729065952ee2318712a9730f2ca2554b7a8a605327f7c5dd1fde1dc293bd2770cfd30f63578c3c8d0317fc35f868080b30164a5854b5817e00daa59c3a50c5152c62bf8573295f1c9c3bf54ad93e20ce45a054ab92261e1a911cb3b16862cd42fc874524454a4659c89df166a4a3c0ba9290a95327d419c8b4487630ec4a4ec1f30c510166a4e8058a94f23ec81554a594a603ec621549d87e60fdc04089290482058c2bf949ca9471adc97b54a183260322a4ec93b006e123c04885ef087e0344a4e549f89220afc21f949d80ae09e2a4dc93526db0cf419a8a04926b27a419c8b38923f48dc3ca40598afe0c9c3bf87230f2a01641f98081123e24d4245893a923f1cec120816300b2247c2bf83f307ee08d404083e7087e0e1c49a893b006e015c13c82bf26da25d419e8a39137e079ca36507780ba41da9b6cb7d17022e1c9b68b82a9330cf4513548fa43e408aa46c33d1435)))) (q (q (ReplayFast.packedGroup 6 0x123c8b48a5312ea02c405a840b07020e0ca7b82cd0e5e0b544d3897e92eb069c11e8925091e45a45298739123e016403a80730efe10a40508e3d1c7e1bdc1648e36834f247c49280590dea028480181a70816024484840a1814201d4039840d085238f423a887b0f7a000c03a807300d637720d3c91f124a030411e805900ea08d404083e72006459420580c90066008c1ba94bd020e069c0cb8353298a53a20d3c40b0066008c08380c1010208f4064837522ca0f9c4ba8e61034d25d6205838101823f8c04083e70352535ca719310923f2494120823d064e2d4c49d891f131a10a4505448f924a08d41f3848f12e9263611a83e70efe269439c8974923f24945a9896116ee0c9c02c8075046a0f9c48f8423131a00cc20584630f2e19bc5f18ed4931b247c214892516ee2d4c19480c10482016403a808102ca00dc4c682610cde0e0c1c08423085208d4a6a94d2931b03144c0c241299e09e248fc925064e016403a823507ce459448f9259298624e64d0899b135e24e44c689ab01f6405249dc0b116e52496a58832702c615fc1f983f7048201640398081124a10843bf872319b6333c3ca8929006e24eca4f80d301aa52546618ccb19ba0d8c3c18980924b52c40b1857f07e60fdc1208059010224a401b893b012610fc02b827901a21dfc03989252935305e3af873698171d8c32d4bf98b2e155a5d1d38124452e7e2058457087d2e76062835e970718a4133843e8abb40042ae4b77832606fc5b9c165016a00cc2054b598b1e311a5a9c01f00460594062840a94ab234c45e937a94a30cd45fb4a4b866a303251fc335181528f616782e4818300a40604a35891a17aa519c335182d28c619a8bf894431d341a18786913f2e345d1889f17090306060840a943741cc3894a158b0645924dec5ff0e864faa4aac7590a1d1a0644588c08cfb1d7432d405980b208d41f38955137a2e7439d82f50cfa3ea4340833d1442286a340cb53142a2d6233ec73b146628d433e8a311f520cf451e924f11a623ec51f929d0d02198451d4a3fa48e28aa51ec33d18d631cc3308a4a94630cf45288a3129823ea451e467d8e7628d433e8fa9147d293e4f6833916792926a7089e6947f28fc330924f11a623ec524929d0d022dfa524cb6f16e6148c8114a3f96f627d45c384a10a463f1c33f8715147d19f639d8fa90cf928d6524833d149e28d47d48a4094932e6c6328fa9170928ce39d8a4516ee0cf45c18a5514661a043308a4896ef3ea45bb4a45948a2e7a63bd4a7122131ae2918b74970731ac7d48c768d031d2435f86811702232c1a094aa970312842ff87490d02234c46b88cf11420b345c0921496ef2e845c194c116ed484e47d901ca14b0c5c5adc19b0f3303a40b2467d8cc22d6a17ac73b07ce3ea44bf948d067a0cd49b689ad141e280c250867d05ea1e64909873f0ec21d7450089f714123e6c16785ff1ff90bd6291834106aa27dc167874705ea1dbc47c889b242a3e6c95e467d8a4608d41f386ad214a19f2a47c71f099152364bf9223135a1cec7d48241047a3f8c11a83e7295a523c4f389e90a4652343af876113ca27747cd90011f4152367f1823507ce52fc3cc835513ba3e8447c88d126ce19fca4689eca97f1cec11a83e70d5a118c902867d0816180c469838111f61cdc7d082d513b9523e19c8b39166e148c7e393670cfa19fc59e86ad291b17d4a464fc78942234c46b888711423f1aa46c75d0cb61e641aa821c973b26f44aa805907ce123c5ce5381867a0cd4507522393e60ce45a15221a9f252b2649c35f06592e7611a897514af160c243910e94a7118c3774a45867a294a51fc76b11f2221444d8fc692eb2e744ba8a3f067a28865108a16947f291419e8a4314824e0451f4a45948a0cf451a852314ae4a749118a4694af28dc9278741244128d651a929d14ad291619e8a5529b629124bad48d192625d2a36c8f90ed9324e19e8a3114a253045274c6b992631aca7a8c91202b5364250852320292e76a658b9d16a6285650a8b5e973b2e745c38b8517064e06927874128ed2e765ce8c650a4651b49c094dd13e951b65b8929d171d4e062fc867f11a6235c47d8887114240743b58b7b0e2e3f1e90a816f099131965bc929d17452e765bb8ba11716227e44f94d8891f31942c1877f134a1c8c1ac879108c6102c5ce8375091e02447e352238bf219fc852c8d311f61dc2632c9ad18ca25fc4d2835507ce42943c8873f0ebe0cf419a89f71402280c50382cf093e17e439088a11f364db2852cc6512fe26941ac823507ce118c3c6840b173a0e041c183750122537c3bd843f01aa09e40ef833d066a51b45034c6592fe08d41f38935135a31949c087910ebe34fc911833913e227cc4f68c73a91e4d9a632c9a506b208d41f386ad08c61e3433e840b173a52b4468838107060dd404888e529be1dec21f846d0df12e762058029258d2e66a7794a897230d045c0c1510659282e1648a0a937b01648b4873912aa0f9c3bf85830cda08d44bf94fb0cce26f4a774b75867a290a5adcb8117322e745ac8b7517221634a6c90a5145b1d2435b8784942b2d6c94e8b54937b28b44de833d297e2852516cc730cfa0cf44698a39137e22f42fc946e937b3194927929d11a60cf445e8a2d137a28bca7fc1e725313196a6d8c6518fe53649c48680a9b7) (q (ReplayFast.packedGroup 6 0xcf4129425f83ce29ba129c0290d420f9c56b8ae11cee0e3412f921704ae094c4ce425f871a097a73bc6a3066e2cc256bcad7005131ae2c7878495c30cfc4f54ad78d461a8435283e715c22b5c1c686650d4a1a8457085f918d649e2732c1e91cc317dc3a18fae9cb30b3c3a887aa9c7f0b543b283189c7b15bc39b4b9b963e0cec5cd4e3b866a27aa71bc33b15f538d63b381270a25377614e832a999f1d8c1e5850e94a7294c5a24c6ba0da2baa5c1c7550f2100a60148c6b1706271a4e4c33b1391271e4e38c73866e277a635c029134d319645f937a988f1d0c3b64be395c22b5c4ba8ae297070cec5b9c335139127ce19e89f296a70e049ca4af38a3e148c626498d806a008c4c649ab818e02d44d54ae58bfe1afc33c49f7867226924f7c33b139521d619a833b15e5097e46988d7117a21d4973825f083527564f7833b13a927ce19f8ae493570b044c349a786720cf44d2c33f15a926361c183752831123e02780968053020402c848f131a45942b3832f06620b6c16a89a5134e44bc2028029004641cc9df8272934f2dcc1af49a5816203142028023012e4efc13b498d931a26b24cdc1e7153126364bf8059091e2dcc4c6893706b2269c4b8938307ce26944cd8a0f13be281450489f70a4617fc3a182cf0ede23e446888ef0cf2127c356914f1401266e02c848f16e6263449b8359134e26949c1866b066a266c4f949a7810215ec9dc8405005203248398499246209d24d2c98d2706016419c866b067a2d0c59c8b3b16622cf4291838d2436408a4c6c98d12fd267e22b85ea931b269c02c848f16a603044d589a51422283c4fe8a05131a1c8c39d8a070bf20e344cf851b0a3e143c50049a594162634391873b066a27cc4d2851b0a3e143c4f24b77a6de24ca4d5c059091e2dcc5a980c106722ddc2bd898d29021ca439d816106560d7c19e8b431356146c28f936f16692dde19c89a7135d24ce499850f06be51e24d3c5cf134d2dce05980c7057a101413a8023012d2d4e39a856f0661269e33589a69653484c4884a538d7e2cf24d3c9a72935282e50289b3866a27a24d7c33d1671269e4bf8ba300b2148c4d789a7134b27ac4fa89a513c126c60678096935f148c19c833d13572d1459d89a51661269e19a8a07142227f44d2c5f913430e344cfc6191f5a40724ced2e726e6106a4cdc9eb13c225d44f64997867a287a4c9c3351411263e4f08339166126362bd877e891f19ac247498788ae52ea2b1c4570809123e11a805907ce123c9c18563130226b419a833d140e27f45048975141d26064d6897f2106485c46984cd117a0ce49bd838d166125d61c693848ac71ce43aa896722ca1e441918563271925c61aa896d8ec21e52247c9ad091e08d402c83e712fe0cd419e8a0713fa485c46988bd25ce25a60f389b892b731bc28e8c54891f19bc2474887871a3faa247c3e700b208d44d680c12446123c2bd877f0e4e1c8c443850f0a3652444bf83390999221e4bf895b06722cc459d88871669256e4f089eb13ca221e1c69217093e147c4cb44cd93c227ac1c69276891f0f9c02c8235244626b42478b3116762ce44ef8b3f071a485c29188d311ae221c43a84cd02f2106a247d22312fe52a419c874113c227ac4f4838d0a4639da17ac2d50c1903061bd845f08090286a788a0680b319ac02c82f5018202042478429083e09d413b82bd28be02844ad895f018a06742058fe92991257e0b2919292b70cac19782db16a607ea050c93706b202840b291d1127b1cbc1984937a8f21e52247c48f091a443a247c48f135924ce499819d03424ff4198493386560cbc397819b0a31123e49982f5297a45941f3848f066a24dc9b649398a3e2892492c2d506a60caa247c2f51266031420580330046041c1ba8381297a459402c8fe307ce24e41a08197033a06841a983310e521cbc2478519126a2494956922314920ce4a7389dc927352f4062840b06ea45941f3832b065e0b3439482d516ee123c5948935127217e49118a4929521d042508ffd29b124e65b88b8d171e539c592493380b224cc92583309267459402c82f51fc605440b2803305ba102c19580c727720d041af9267135a0f9c499936d07ce24cc19a8937867a53bc50794c1140524ce49a8d3f1cca24969488b44923f0cc4387c32b033a0592247c4210e1e09d2050d073091e028217ac08100b20fdc1f9857f290205840b1892920e6028417a827304ea073c210832b091f0a8c38942f5a0e600dc0d3c09304e9028683992af0191016652b81a70e76016420f877e80b3069c39d89251fc608f402c807500e60f9c48f848f05ea256c49e8a531c7e24cc49c877f01421ac44c989b318d624da499c07300ea38fc71d865f126524f60d3873b08521dfa17ac1a7124a45a417a448f923e016437a80a1091d24ce03a80731266259249bc99f127a03ec9204933a63218cc71a491f87ce0164492891f064e25a44d2895b047a294c21481a70cda24e44af8327134a08d41f389330cc22592499c07312ea1abc19e8e59126e24cc2c6893c92d349a40d3495f931e26244c3929d1325256e4ad896912be25b494e897092eb26c45c0899c923f19ac0d3448f834e2494801840b07060dd45c141a7924a069c20f848f08ae108420f8ed71301123e8b2848e834f24947f18241047a08d41f3891f034e) (ReplayFast.packedGroup 6 0x22ac471500388c21012800c2350cf53ff647f88c50c6d1f862c485d881fb0b4c16887e101f93fc60e287a11f8f208411b4f87824e50224eac73b0c064aca4d0c4a1265117be2f789a090eb21d44ea4f8585622dda76bc2db06553b565fd832a9da71d043a38743178d3b462308463170539de2ff86af0cf538d656d833716692dee71a8b7b0b162db271ac58f0b1a2d82649cae7066e2d02639c32d065e01fc5fd4c6580fa01fc1974c4d816a1712609cc131f0a175c7694c138ba617447674c039da23e0c2ea8f8697f70b6c16e803697eb0a2c8e24ba58ede1d1c3a28ba4973f2e7c21e4be3853a1e4a5edc0ff208e06d25eac37508092f4e02e907c972317fc35f92a325ed2e0624e84d896ff51d44734b77a5c240aa350c6a124d12dd62c785210f6d2dce19d833515f12d6616a835506592d2616a835506552556255895495bb01644bf4a678d4645924f9c58d16b101663378058935707a40f38a6292ab14c44aa405980b226ac91149a193422d0a4f7c765138f183c39b49ab80b24e02450c1e903ce29b217ac5970b1a314a02cc9ab00b22d2420382f52706474439784090066101c45080c507ce05941988235242e293c46988fb188d22861ba8383006603140b289c70d4a0cc44c382610c52420a17ac05913562d24014873d08120e0c1c08033006a101c23180c5018e3f8c1f38165295227cc52782f513de228252ec331065a0a6c12440a183ce299a02cc9ab00520cf45a4840700b22b748e8875f0e7e0f9c19a8a0514060284500405993562d24203802915ba0cf452e89ab067a01625b8cf2d045637fa02cc3e7066a28145038a11140619742c68059141129762fc833514ba28425a4c029168f1a8c8ee4add8b022b72581c59718992c06a2f825295ef1ccc1954af183ca2a0a570cfad0ed52ade3b1873694a3078c55b49ab94a226ac52889c695bb115c9164a5d8e82297256cc2d506a20caa52ed12d13712946014873d0d4a4f6251ac57d095a015c02984de94672e448104a158e720b543ad873693e71d04a3b8ae4933b3fc480e498d870e1332439c2d506651336974937a81431484a344029805226b202ccae5207e28c2014c97f014200a44c68873099a1a844ce8059080e102406291d1130e00cc1c183750e5e05947f3862890e700a489784070d4601644f944cd8052263449988730d46160c02c84cc91834d444604981893e312a439c0a10052101c231840923a21cfc397898d212e00cc06283e702ca0cc411a8981066a21cc90b833d11a6283c50088fb245d21ce19e8872933b1a844ce498d931a01644fbc9ab138d27260f481e714b914ee1c0853a938f27dc4e349ab866a0cf44e440598d4601624c6c0a10052101c20480c7018a474401a80330e5e2634352824902ca0cc24c6c0290142101c8e8872312eb161c3bf40a18052028435286a3080e031c2048035049200cc06282529143087432d40a192fe19bc0504873866a281a050c02910e6028439d88a1131a3ea420448a18e761dfc2c184070812031c062898700660e0c1ba825304c218a2050c02910e624cc05088a09267115c50a48a19142160c26648a19356101a2f7c335126513362f789ab081648240119396814322840148975099a01641f384070812031c062803304a608d419a80a0899b2284014805907ce101c20480c7018a00cc1298235099925d651a80591466199419a8bdd181a25d46094a4b846a0cc24cdc99b167128c635f87490f0921ce3358872913f0b3c9f64889871a49b2263c38d18ca2224263487390e600a444f493386762c0244fc3e7113e24cc518833506762be4a608b0094630cd419d8af6926724cca66899b2982268619b8ae893370cdc56f4933966e0cdc56e489f913e0cd419d8b02913f2bac19b8b4490e700a4525889f00b23f8c1f384070812031c1c0887312660cd46014933947e28c4a6c889d117a0cd45ed899b25cd21ce49989a10942294419a8bd510e6146c28f8be928ca38d45bb94290cca08d45c08bfe94a30cd45fe49a1866a2fd2499c7410a46539452885f9066a26845e9489f949600a402c8fe307ce101c20480c7070224cc5c68b4d16f22e14250889f10e608d428d8b771a7d24ce56c8b7d16922dbc25088730a36147c5b1946526de24cca148665046a2e045bf4ad98e82148c56c85f929ca26845a34ad98a461d04a728b70949700a451a805907ce28cc5ba8a4b0a460cd45fd8bdd094221ca51ac8a113e921ce1c684c7111222fc43988cb25ce106c90b81df010608d413b4a15891a101a4f9c9ab142a101a450c8a112fd27be3978c92933b26344d5840a91430cf445048d78b0628d2450c02912be26741f384070812031c05a80c50066008c1ba8097020e228411a82529143485c46b8a490672228490a8b3102de05c41c68e2684a70594129499d80b227da4afc66b2105094e4af832e805327cc0148253133a1a944f74ad79c5213bc71849f380521a9412989d595b20cfc4f1425380521a8c129877d0ef227544ce89f306761a9456b833516012b5e9c186a30d4a2b5c19a8af112ea2bf256bc6a10d4a0cd457d49f38efa1de435189d527061a843528c7317c62ba24eac75512ce44bc3c8840527160e049f08572933b00a419e86a513ed094e01486a504a6275435289f284a7094c19d8253133a00a43528b72933b))) (q (ReplayFast.packedGroup 6 0x115c5ea4c038386083a51dc8590f9927e66098c02937f27e44df82091475561e0e982990439561614982c8ab07117c1bd83ce91d31adca5182b511d1560614b90fd1f6955fe1ba9002aafb115422485d8aa7f1a6ca9f557b88aa1b32abcc05d00be0bda3d2c2f72ad601743d2557787f64832abac57b0b5a15caab9c2a10445267e2d5899f0ae155c6093814caadf4f2c03751258b16176a0fec057224a07f2ab6c44308e92ca62908b28aad70bcc17b818b022955a63af87910b76559e2308402aacb1cd43978512aac71be49b18618862b0d041008314aa3f2314489503b831e0d1481d551b896e1452847d4a3211e4a627c2c6b10e8217fc8158fa318ee3e1447c88ff031e2344462863500c2546a81dc4472075232e2fc88bf1196547c30d556180ae535aaafc27f0f391ebe3a687af202100664328018aabb016c832555ba0520882418c2b908ea22044185559807a03740b38159175a01aaaabd45d079e48bc01a8305044155560c684e729a9554e2289188aaa301fc14c80c8aa9f112c1b683baaa9b104c8d9554b8ba655260c181b4aa8f03a4a42554588ae1084a2880970046013ca1384048fbb00f43ee5163831a458aaa1c369098a0e52aa0c68b292954fe3028690aa7b1b4434854358afa50d2a9dcf2f05da3d82a93c2292a4d54e6475803d239154de305922aaa6b0cf44785533841618da7b2cf650c663d72a98c68b080913ce24f84f2a6234c449fd552f8e0e1bc2a96c58d14652dfe5bf86faaa57019c0328f2909de3cc2a94cdf50c6637f2a93c03f25fe3e4aa92c4ef25b5548e16a897caa4322ec46892992a3f49dc0ef823504e530fe2fb890f1222244c45d88c90f6230faa8ed22b048a2bdaa8dc6b70e864d9c2ff867b16ee113431b81c7128548ae34f922aaa33010481c52098c2e19c2499c4070d4624cc90455178cae312a94ac74925292b3e2228acea5530a0c954434f830e0d3a7c6c5891f1953c634c94f0a27b161489e43b18d560ec292ac6a724a94a062be9280a79f1d6c18f950aa3f3017c9e747a780ba1e9a40cc18123f110e602e8818886f10e43be8436a0e318cc83893b4aa2b05fca6a5513808201aa408c8110f7e01bc003820ea5b72b3c7ee88df002a001496d55118eaa1e441518966aa1f22ec310550d8eba1b9c3c9514fa29e1db2a85c54f0eed427e069909eaa131e4c14e8be3065e03bc0b254478a8a511a91ac6d92469541e14b92eeaa0b16348085503816602d4377550180f6020421e54fb80fa02042bb54b58e5a1cbc0794c63817252d25d6c7f10f75195632a873685eb0bd45d68c62a8ef12d41c25445a88a51daa7cc197207d53de36a94df0e2553d636a8690a9e31b3c3484ef98f063be2a77c07d00fe0cc2a6bc08129ad53a62e4942f29cf069419654e588b6172aa71c0ad01720b02a70d13f0ae9537606394dca9bf0a4414b8690a0a3030c82854dd816a0b028b8c04722e1536e3838690a9af0dd401b4ee38ba61e0c2e88ee2a9ab036c08a4f8d889a3e32a69c6770471533e1c08402a99b38047a6822b1e5d4e260589388a4cb0c5409d831ca04b049c812926529970a7c10f54c585461bcaa61c31d06414bee27792faa6e704840794c319ec23dec3c18f7c93034dcc4c08c30a78718cc8fa4df98eca52ec39b4ded9bf237b49e18ee6a9770b5ca5d54bf83460532a5ec321023e051aa58c0b3016a1bca6fcd4b11bf152ee16c80369e030cd45b64c4b8542087a5d6c58f18952eae7978f010452380259fcbad0d7e2eaa529ca53167d52c611682271be952ae54094a7866a2a62a4fc123028d40963b39024a9233d847a683631d9937e678f93c31bf1217e030885ea91b03940738736a90306642e55479968a0ad45d04fed84123fb2a3bc74318b151d619a8a9698ef31dc9ef546996a2516619a8bdea8571e3439b5419868640baa04c29105894ff612d90fea7db02cc058835ea7d717e433c53e1852a0d7a933c7470999324e6499266a77f153492e53b98a6a49729cbc4850be54e564348878a5b31d2c2cb84a725b21e129c4c0b50b994e0e1ab86db0f254e06243911aa6e712842538c2c97c70d5c5f1832aa6df1484614535d88920a24055513d8d460e8c89e5355a8562fa29a8c5970ab12e061c38b80a6530cd457a4a338942156647c88f711363144519855896532ca48515311a6ba23da90ac5212429495e2979256a5d3015c8ab52e787ce155a970c6a3087d183625a860ca5bf42b423952b391324baa957c15125d5295652a9276928709f44a1489f8e8e227a956c2350d5a19ea5d2c8f917494a8e1718fad8ed63eb499b5291a6aa238a5b9c0ab10aa16824cdcb73133543b604090ec95e312a416988ee84bf097c19d8af084bf097c57552838a3a221a649c3351925499e9338b40a4f31d2c3a68b22a4ef17e433d526786762bfa92cd3630dfd493e14e9006a49717fc3a886af248f082431b5241a00e11a44b343c5878a0e12918c4610b8940369c48678897700d425d4e37a01a38dc59d500d866e4032917c37f079d488e1c690af0d02188290ec5130a2a11942e4521b816a172a90ac7452439484e15a9458a32711a42e25169818a126a8a7d2df0dfd44be2308406a25b115c203510f87ce0e1c21a509191a231445c8507d8f8e47f2836c6b11441411e17f832aa07f0cc4941832ca02b) (q (ReplayFast.packedGroup 6 0x1c8c39c87790e4e57bc28a851307960f541ec86710e262a74aff8c9d098a012406d8c1f195a57f43f29045067a03fa60fccb50b121dec39c873d0ef20d04151878f241e326421f8415183a242c60f4a9d8e721cec28d87990e4e1c8c28a83cb0ce21de41ec871307aa144c52895ef007a01ac3dc87e328d22c44173954305fe0a8c90791d70ef21dec21f873d1a2a34146878cbf0456131420a8a9caa871c8c394831d29ef4c6419554699a12036cafe81171b0e0b9c88c54078e461ca439c92f5220e530a8ebc0db022d43ee68a87111a1130a66aa87111a9108460e1822904211e66528819509821e6406981be8f331cf42608799024e294409b8cab007a0654031806b0f721f0c42d888118521314a344c299b3e1c943bc8d992bf6475c6cd86f52c021114aa7847908ea3674aa185d1081a368c23090030b9653dc36892ef0e251e665288137195600f40ca873b0e7a1e64097945f1a9630a42628d992bf60f7c89b8d9b1b3e1034222806b0f721f0c42d888121f6475e39d87390ce257ec3158d9b088a0f023ccca51026e32ac01e81950982146c39d87230e721c9c0df80b301a2032c0698d85199a367c03587b90f761efc3e1885b208a20244408799098a57ec6cd850f2a9e11146ce83c12a8e18ac6908671044605b437a8d6108f208ac29189c28f33294409b94070a4a34842e88b5b1b4615b42848d9d2a9e366a260ca510a3606ec49884c123ae049c3cc55e187b2366a260c4c116bf1cf44d64a47986e079c55344c1a3ae1c8c28d87270a2616a42c485b316be130407d95e0938b291c0f389c4abc31ca439c833517462e64b0c8a02a3af57845afc51b01ea1ce48eb8b5f0642052a5afd1d70a36294449881bd03761c8c39396110a2616cc2d487230a361c9c28985890e521ce439e8b5f16662d0c5a28b37098258625afc73917461c8c28d87270a26162428a84650e521cf4b1084c516be242c1a0831d2aa20caab10c7230a361c9c28a873b07960ce4527938513d558662ac902aac2f109c90551d7a3ae049cb0851d7a3ae584659a833913c9475e528851b126206ec3ccd5ed23ae1ca4b0885a90f3240fa528c51b01ea1ce40a781472c32131452896170642146c3bd85ed034617cc031873b0e4a1c8c39c812706062d945b58a7712b22cd492e83d91f4a2da415a938516ce196c1ef82971b11585e52896190a3603d40a387392c2e049cb0fcd3f16c529e653c8b7d03ca2b7ab0bc51b01ea585a588c7390641294628d80f5029e1ce4b0f8320935726ac5288b10ac3f03d428d8147024e578619a95e08fd31fa4555561d8456520ab0dc73b0e7219c2b0cd6190e7a51a2b0cc51b01ea051c09396178e720c840a74c298e761cf45508c2903ce2d42b0ac85b1125584e39d873d18662a8c0f38b54ac231dec39187270a1e0f642f5560fa222553a995c2e31cc1475e3bd91b7212e475c99582a32bde427a821d0430c31508643181c304fe5082b06c28d04fe3652b05c1c32c1309fc107485390b6214ab03c42707695816217920aac0717dc72c5601aa9e0d9c1ba83bb088a371aaffc3d5195d57f60c594d4abf70f546cc55f996c60cd45f455f7881a44da616c739185924c6af58930abd300bcaf445b58ef606ec2da85ecabeb1dec2d884850bd553d6392877929e957ce3bc87250d221ce46bb8d651b6a36cc6de86770c66322a616cb6b0e721cf461680fb144d16fe2df91d0abe31264af155ef8e461c9c0cc81950a2504963918727024a144c0cc8146abdb1ca4a7755eb8e461c9c03180670a2957a63bd873b0e7a1de400e808108760ed2af3c0cf0be557963bd84952bc706f42f955438e721cf44cc8523130953ee0cc81be984f0124aa149838ef61c9c05d94fb0b89255e39e8a2516c603ec61349318e7a260c49880fb12ad578639e8bdf166a03ec50055df89d6139c6e143cd879a1442605c3cb1815577634f860b0d21576e122824703f1491e3a89246abb3182c36e8690abaf038ca4255d5854a232aae9c29f273957461c08569081549b6936923eab9f090419855cd8b0a0eb426c550788d2541aae5c6dd1705572692c8620ab8f1d7c2e08794a9cf067ca734f0fab8e3c3c2248f0aab8f11142298f16836f17540db55c580b609f405555c38396481aacad5a7045a5652ae0c4ab2b7f1d9c0938514a7b31cf49ec53df8b1a4f7a7f9c7450b163fca5edc0db02fe2f6aadec57b02c94eb61b583ed275a0e5a922c4ab248956d602a84d88cf71ac433d4e3d9c7a0cc2a78c69f048a0cbc195873301de521434a4ea98c1653c271cd5b51d5238e2addc7072409519e2559466ab731adc3a48ff6ab6f01fc14e909eab6b05cc71c548388a6520aad9c6e90dda11a43ca55b18b0a1382ad7c5eb01a617b268ed5af1a3a05cc66055af82da059c6614e4188a6070c1b490709c7339040b38e38ab5b068c20384050b5200cc09755ab86d2071c22990709d5305b475455a995822a040f48a6c95db078c0f28b8c95a72b4c59281e315d92b4e0f381e515a5569e01f9590ab4b00ec04355a381be0452ad0cfd7240d476e2c091daab3f037c0ac559d88c215b49d1559b88c24e8aaccc1d32229565e2a98164ab2b20b415b50538502414aac9c63f0e6d5646116806eab1f200c0dc558d89d61492ac5c36d08960ef2ac4d1bd0371304e076812e97ab) (ReplayFast.packedGroup 6 0xc8409e814105ce1f6c6ab8d031a3e34b482e87ed1fba22043df8c290e761cf42eb964d2bee11ea3edc739023e0c84173811d028204f4070965501b21dec3ed91970f721f0c3f1888124ba291c08b8d01054a1bd438390fb1a361124a1f47db8e72047c19082e7023a050407180e12caa34ac68b90d5232d047e08e80e12caa0afc39d945f1a9600fc08f8025005641cc4a2814d09061f6c6cf494588821bd4092c1bf0b9e12148d88d9e823f031408e80e11a16038c690873b28be352cb2a8025005600c43bd8727057a047c0d292f51b4615cc699814d128a3664a8981250f72070c3f18d6120ba0b9c85449458e761cf489b83d30912366ca928d9e824b5954012802b057a00c408e80e10e76517c6a580e31a42047c97a8d331a16061403a803f00b6036401995130f721efc3f1879b024a505408a836b02d2366c2718d9d199a0f3c7f182631d5104960c28fdd20be200c08a91cb02b1047e68587230e520c5c6cb821d1ac208a40e1904e823b0af4018811f0e521c9c08e80f3033a1c8c39c8193028a0c8418e8665043d047e09296550e76517c01882bd128a047c09c813b01d208746998d211a9633b46b0816704520b8c4db494581b21ceca2f9655024a0094015907309061104019801f0e7a1bd44a28d5519ca340c01e83db00d635443dc87c30fc62204a0a84751ab2103423083b51aa6103c6a74945824a0094015907325fe1f6eb2a803f08820364019801f00621cec39e82bd04961bd41ed806b0f721eec3e187e320b6220423a840d076a1c1c332821f128a346c6888d050c661f6a4a2c9451ace3594a0a840f1ade11846b449458ff600fc02d873d0452070c0f68dd91b660e341c489450f3d3766a0a93b51b7a376420784611b994bfeb2a803f01b2049415e8025005641cc24180311a2a550c3dc87e307b636fca0a8dd108c219946e3821f00f20db497f8d6aaa87465cb2a4125824a595439d945f01b2355c01f949305ce047c0a58d17297a549e8e48112a97b0b9c052818b238a36bc17f8d6ca9271ce4a494125804a00ac39187270a3652f409281212a8641caa5ec51b2caa009401582bf057a1bd4a5e848301921ca4393811d01e6064c0a354bd8a361ceca2f802500561deca5e85cf0be617ac977846508c21104a9381372ca6339467b803f2361594e01e84c1236236fc2758d14aa4f146c39d945f01b200c40a5811f01d208746908d4b1b3636746b0807506da549aa5ed4bd0e76517c394872712d603cc09b8d4b19da584e52384c0a97b146c39d945f0e72597c52394bd1a95291e39c873d148e584c28e852116b9584e52387392ca6584a523c73b0e72291cb09851f18de079c55d4a478e761ce439e851d0a42291ab2fc73b09822a746728cf719c6175c3f4565d89d6139468c55df9a22370467995df09815956b2a96578e2232d2b2ad65b023e327401887230e520af4b2a965707aa19941f08cb1043e32dc18c84eb027a130464d5657acaa0af4236965b023e3274012802b00621c8c3948665043e0c7418c92f5028604f41f28cb71936119426084e719715956650965b05ce0afc06c86f52caa03840718c9d193e061408987ed1102595ab2dc739064232aab2bd65708f6175c65b9659828232aab2bc033003e1cec39e9658acab328439d945f19460afc00f80330e7a0af435286f52caa1c1c65d84492cae21e423a9659881a0ed46578415012e3262b2bccbb193600cc012802b0e4a1ca4393824b20fe1f1c8fe8c9904c61a446538289038a08e433b8cb308c23f54064856d023a03cab2acc9b194232e4483887b20ea32ac39c832105ce047c4758c9caca7147c5c25651a15a11d269dc41102e634eab27d319262a09da997c03500464cbab26d1972a26353a964c2892591592e7dc84392c9300541dd5525888e5492b23c331033a0caab22c1bb0be1590e0dd85ecac831ccc3448330ac7f077ca13563d8b925384064563b94e6272454956398846157cacd563789562ada9a3c6a5268d265605c80ad00f601fc16482749317020403f917a930b261428f8523132926164c285211315177623885dcac6b127c28f84c8875b1a9c2c283ad2a0158ce1d49466a01b0fa48068556a9c302ec05b808100fa5382b18c2870f4d4eae040807f2755463e8c78692a6af112c9ab562f8b9658b62bd8576a32301fc03e9190ac5705a40da423184620b924e3c75d138d58a64ef946f13712b86570937aac4f098c14a8331033a0322b12c03702c631cab11c6050066091416e922b228e0cc423181630805527603f8081228d0ece35483b32939588612294272c3f09dcb0cc0cd012d580630481f124a957ee39d927aabdf0ca439b5425a632509434854599b120f546c551d7871a4dea60fc46322c129461fa868e92af036c0c681148fb734443ccd1f51a1d13063ed851b01ea1e64260814a8fb7146c49844c18982294428d87db12ae57bca444a9d8e721cf454e47db89821ce439e91d70fb62a76b0f8b508fb7475c52887990a361cec39187390ef21c9caf785150a260f2c1e483d507b219c454e8713193a32bc06d84c50202307c3ed8cad0fc657f28ebc7990a361c8c39391d728b2550e1e48514a8b3516439c94990982148cafc54598e7a51628ebd1d712ad30b62b68fc892af13044ab873d185a51a629189aca3af29443cc851b0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x367c34880291bb2367200dc46b007e077c08e82bf0d4a09dc00d846d00d61ee43f1859b199a1ce419089c105ce32f423d81430276330c4758cbe88f7270465e877b19b2130452385f30e720c84173813708f632fc82e8cc093831ce419082e70ef60504099813d19b232fc2f98cd11985166e00d846b007e01ac3dd87c70d4a077c13b824b264e45fc20684110b360afc12588f1003611ac01f806b0f761f1c8bf93270f721f8c23686a503be09dc02d811d0ef61ce439e832105ce27046148107028204cc09e80550be634dc6dc8d0f19a3291c0bf81189853092c00d932708221034235803f00d61eec3e3917f0f72416c35281df04ee1cf46788cf506ea00a43458cfd07aa1994679964f19ce08a49fc49c1881a01cc39e817302da270469d8d1d1a6e521419383751a8234d40148447031e1a2c45b828f1a8527060a1813708f6348c6958cff098213ac1ea8d2488f701fc193819312d611ec0b2459b8e7a36646ce8375048a00a200dc6a508d6077c13b811d0e7a0afc125859b0036041c01180551aee4c9c47891ad0f72270419387111a7a05a469449c1881a01cc02d873d0e2236b469e92c9030205a40148d290d1652146e98dd1051e115445b494595260ce44e0401b827e04f40988c290e7a041c00d8055128930a63918729062e561c6858d971ac20bb45fa49458ef6065c96381bf090a335c2f5932708c24b222cdc59b0e2233da2cdc6a508d6077c13b811d057e092c388859a8fb713ac260459b80fe335c478817302da34f46948327032605944b58d9f08f71dec39187290e721c9c1908143026e0c744cf910688d7166c23587db04c24cbc39d91a108f60af435286f5185225148cd8cd12a261f0c44084750882111c2228cdb281a4bba8cdc6a508d61f6c130932f0b3630a44a2873b0dea015c0fd81cb198e1c1c66e844907aa11d4669887b0c6642143de9063a1d623624a2c73b0e7a10344a28dcb80ae0ed24a2c40d00b61bd4668840f2a2633543dc87c311021c1c42d8cc900ee1c943488cdd128a0304224828919b6334c23c88b706d216441dd4c298b3611b423587db04c24cbc3bd87250e7a1a941258c29087e4c9c20884151b6a536c0144c298e761cf402b92ce8b3711ac3ed8261265e1cec39e824b0b36015c1da840d09124c9c66b459b8e761f6c8d0846b08f60af42cd8c2919ae1c2466e845508a6336ca0690c69853166c23d87db08d60984997824b18524c9c206906325921c248cd932d1b9a11546e5532d889e104c6de52c99b6e104c6e3459b88d635dc125932708d6166c6bbc71119ad166e206846b0fb60984997847b04961bd46149063265a104c6db8d770e1236f433b8289007601cc02d806b0f7220744288867116e466c11c92c91b76005c2cd8904a65b1c446e350638e7a00a2614c2610e4a1a94a6d4029a00600a23edc7db08d6331401d806b0f86220412588f1264e103423d873b0e7a0afc37a8411082a354c6a7837507aa0ed46a88055088a339423c816d0b9e25ac68f446b88d6019c614826b04c6351c03b807b08f6016c08e873d057a1a9437a8ea919ca00f49968021012601446a793c308ce541ca8b920f1ab23514035817b088e0a1483153c39a8e1c943488d5b018211246a9836b21554cb62358067185211b413582631a8e01dc23d805b0ef60afc15e86a50dea025c206870707aa356c21a84490512117c877817b241d11ae3838c2904d6354422282631a8e0afc37a8d5b08d6413c6a9867706da482c20692ffa07211d2827c0510e761cf4827446b84d6098c6a38d5b05121a94392869118523544222846d00ee01ec23d82bd0dea353c02083692156354c235806527863512235c46b08c24bba855c40f1bb219dc81cc87910d20fb2235cd592072353497a8add08d540e602d818f207130a613587db854a30a223dc47b0e221cec39e82bd04961f6c6aa8db72156098402b8cd7265e4b3e9eb93268fb711ec388811d0e7a092c3ed92cf25fe34dc66888f102e6512467852ff84c24cbc3bd873b0e7a1a941258057076a103421d92ff264e330a97fc73b00ae07ec0e581c1004e1cf4130932f076a103408e824b0dea51249938cc9198e32f4142803d00d61ee43e1881d110208e4483847525fe19cc66d80a719823f542a99558a5ff1bd4483847519b611040cf811ea59f1cf46968d4f198a23c40b98ce52397015408347db88f61cec39e826b1a9e01443ed904f86ea581a3edc47b04d6353c0288d2d023a1cf437a8d530fb601ac01e810719c91f6e22187c3110250fc1f08d5688f71c4415e824b0dea01043ed847b04d6355403587bd0f8621ec82790d59bb2354a827c26b00d61ee43f78d5504c6047439e86a50dea22044838d5908c2413c86a8093020e521467291491a3d435639294db080d413e2a9856d1a3e05f439e955919ca3aa6026810688f7092c15e87110fb601041c3811d0ef61cf435286f5087e11ec66b8cc504c24cbc03587c31102241c66d894508d2376466a84030aa615b4660817d2ab2512465e4dd9881e55b24a2c72519ba1a44224900308ea103c66a447b823a092c020894508f635524a2c0410e7a01ac47887bb02e61f1ca24917f19ed1f6e0208d2d1a7a42ac661847ba59e45fa08fc73b057e1a9483987cf00f64cb208ec73b0e720a9437a945f2caa047407080e3023e) (q (ReplayFast.packedGroup 6 0x341e65e877e884b111421288db10ce421443b83bd222e0d9c00b8369081a341c713442585061bdc22286c70d9619cc3c08425077a421443d84790b9e50bc70b8187030a389470a829f061a50a2212ccbd06ce0da48018fd51c4e15fc2124d1b8f02172a683c2830dee1114acd90030ada15a43398e1723ca061c0c28e1b1c4a38546838e1d0c66089c3639183041d341e18686c999fa388a20dc36d1c560da4713800900220d9c14186f7088a01843ec87d721de213c412840d08361b1c364862b0c6638746838e312b3615a48f28e1b2556343698c8e1e9a0f0a0c3c18e25053e376c986955d10df08b470d441b86da0da41b88017088a018420d886f115a19fc127894299fb33d40be81830302385c7188e25254a140c2858cbd19fa574c70e4cfda54a14241938e1f1c52376c2718cfd19ff44647194cfd99fa4bf400491f099fb114c31981c700ee0a34031805f197a41c41de822910c642144328e1b20821f0c47982e7211204dc8fa806b1c32389c01c817d0306060470b8e311c4a01f407492a50a16140c7eb832506f200da67ac1371c3133be12682368c77190431d4ce1819248d48e8845b0e2533462eb85d11d8113f671c8e5c89ef13f427b87369983140428390289853195cab94be59d1217447464a9d8bee18e2507d51703aa591a4e0cca906c632b2498cbe5141e03ec5a148eb8a1a1cda2cdc4a720190c669718e7c823f047c74084131c59047e20a840f1c55047608e8eeb05023bb208ec27d050e3bca014d0951bb1006e00d80291942047c09e8143026e326c65b8c9d098213ac2738cb11972019c08e411f803632aa08ec19908ca047a014c01b00520b9cb2d40298352006c12580290632596c64e811d028a326c17f91ff11d632b464c87e504c609ac83f8ca70b36328a08ec11d1262270401443198632006c23b47e9995e413c65943198fd20c624e0c6a5128f1994b27431983520c640a647e9805206a400d811d0ef61cec39187390e4e1a941908303196e051cae18ca31262593c38885f3196a192c52385d70a2a1fa454e49318e7a3aa22cdc1c5290d11ee233847a890b1cec891447baa2e195c01a83ce8053006c652801b00520c6423bc13b19550c66031801b2cb6048c08f84410352092c37a8cb70632120c65a85d708f232ac43c81330f8e326c8fe9613193209ac651431980c61dec2f985ed090a068c08f412582fe13ac08c4029824a00a400d87230e52092c37a965b193a32c464c831902fe47fc64d8141196e13ac08c87ed1102595c235c445287d0496014805f0036092c37a8125193a32640bf807323fe326c0a08cb70e2232d42eb870719760a342248477082a57fa014c26b003604940148ca2824b006c39187290632596a014c02904c61c1c4988711003606a43bd8c9d194e32d409280770892050483b8947196d049664e8ca7196a326c0bf80770892036c3d340298e0e32ec00dc11d0e7211ac00d826300520c84173859b05fe0c0409287110e0e11ec8e28931850a0a346c1447b80b63574682847b1ad635c403b817f1fba4d7223dc73d1a0a23ac7548ce6824b00a439c83210b360bfc09282e70036098c2358d3108f634ba2cdc12500521ce42cd813b126234040a08ce301b634d40c589c106420b9c38887071a7a350c224891a9263270403b80290b3604ec235803f00b60a944988d0d03020a1c38390fb235e346a498c46b13820714014859b0282006c125817f126233bc143807700b61c443838cf719fa11243e8908920fe1ef411c95130cee33c48278cf4926311ac39c802906420b9c01f893093831ce401483210b3604ec0a0812505ce006c131846b007e341c6748d3112634724475459b824a1ce401483210036098c235811d0e7a166c4988ea9028d251e2f98a4692630b9c099830319d233bc67382872389166e092873900520c84173801b04c611ac3bd80f5028e527c0318303023e166c9cb96128b3735fc6b6847b850a4712092c73900520c8400d826300f611ac08e8729057e092c09e8143026e04940dd847b0b360cc248dc0772c611fae2db91d08b371dec394873d0e4e0594195899f05fe501c033891b126208a46828d6709d635b223dc77b0e521c9c67c8ce919be11ec67081650656267c17f940719ce019caf5822919e613ac4a3447b838a0b9c82e87e50fd641fc82094870b3504960148739026e050c09e832105ce006c131846b0496049467c8ce919be291c0e2847a8b3733bc17f91d919cd11eea44817b032e046467787e520fe521a092c0290e7204dc0a1832105ce006c131846b0496584c6bf8d17038a036ca5e81130fca41fca448197290e36ba014c029003601ec235803f057e0af437a847b224e0654220812488f71cf408e801b00523aa41318d7500f611ac15f871119da342c0a581c500ee016c1258d9f08f606fc0bd8199032e368c6cb8447050e426ca43447b80b617946d184470b36368c0c680db00ee1f8c45b94d5282a0a1c14282892a56366c6cb8da508ce4bd2014cd3308d6006c1318d75038a016c01482291ac21c4438380651b3e3694224847b0b371ee48cb447b851201dc125881d116e08e40bd81830cee047c6d184611b3900a6235801b04c600fc15f86a500de1f0c4408029081a1bd438887071b3e42e46d240298e4a1cf437a920b012e366401187110e0e) (ReplayFast.packedGroup 6 0x2f405b8cbd043246bc18581292306386ab3bc6451c66192c71484532cf659dc71881a5033259e2b3dcddb0162030c10e81cb1c3608b47108e230592198c1905679acca3862b3bce2909de18ac0bd82e702321fb44329668aceb030c88a56739fbe0462b38d4551c4d59be70d822d230b4614710566d89ca554c2d2885510c159ae22984491c520f5c716566989de0f021a7c34f1c3d043617395871c3e0a2403b80c3043a072c70d82231bb62424229810caccb376c712817b0186016cb3282e728e6561c1118e1b1c3e192c3228e291c66114c99787bd232d59966ed8e25018a030c65e96611c3608b47108e23230a38cc14796651c52192c10f93192aae387c2718cc100ee38c422a9076a30b031405880c30e0e191489886ed26324612b32c17b051e114cb3284ef1c62067c70b92c12ccf01d43d35665887241dc03b96638022387c1e1862b263159866ed80c303964ea49868e290c561914719845323ea4ae4713565fab4e386ab2bd58700ee387a7c9c26105891f4e06f807502f6030c3e949c785ce0872307c8b7000e3e4a086c64b1c51009e0e98e1f00ee072c70d8e152cae0a7c2778e31034a138c0e0862b197a33fc7198453004e183c715810d1c5a4b4c06a8e191c4208b4484460f816a074c0ea860f006a57444e393890ada0cc2ae8c56925ae5742013ce1b1c2a13bc71881c1005a009c064845b08c238b47158ddb021b0db4030803f21e61eb442e810d0f3d33fe32281d31c3e072c70d84e3006a00b401396551c5213bc2758e311c5e11a47e9878f034a33fc98192c901ad595e0e98e1f0396386c2718035005a009c1448e332ca63f4c71884ef1c52195cb2ac467079d594e1448e3304fa38843228cfeac630684097562f85020a3c7108e3301aa1174883561dab0e387ab03c4eb022638bc0bf81431c3157de1499315044646bc70d55eb81a2449aae9c44306d60fb249fc93f0231566631582991c3e017499790850c960f04714556d86c606e28b5c18b00ba0bb48b590892126203c0098214a2d70034007916aaa870a7ca97cd311c3954ae37b90ee980708a460155258fae21341738348aa2f05fc0c08e15061a389268ecddb007e035471680b1197a02a42218445088e11247158e291c6238cc28495831a3a195c17391af1c3a0834882d04900dd33fe6ed80d11c32035471680b319fe387488294db043d44166ed80d51c5a034470c8cff1c3a02cc8828e292a2e087a882c0d11c32376c0bf807700b6035471680b501624b6c277919709c638c43dc87c30f7a22dc440932f0512389471991770f1e1bd488285caaa2f376c06a8e2d01a2386467f8e1d03aa075c01a817f00b602d465e83cf09ee138c6608e2f232e38c42eb87b90f7a1f8c451932f0232169471282e70f024fb2a6dccbd088611142238e2b1c5238c4660958299ff01dc0bf82850452471448493e905ce111c2248e2519fe38c2a5ec4e31c3214f471781470bae1424718844703061692677c27d19dd527e27184ef201942560c18e19212a376aa44c5091c61430622390c0a81b0f647165407834a1e3c34593f9ac5e17329fbce232176386a9ebc62b2a5d4f0e70c8a9905ce016c0a7830306023874712828b030222dc8e280770006386c70f91b104c24e5e37a82c29f1738c47c584e5261e38ba7c5ce3110b62a641dd80110012388c035830306021ef470e8f8b1c494e3e06a8e2d01a2386405a80b11c4e4b8ca8987b90f862144440943308e6154c2e785d50b8a38c29aec181050222da997c077050e422254cd30f15324cb609b8e22a61f04ec71152cfa092084a964c45d0f1e178c2e54a99824e110465e814f060e0bf41808e25153238b422284491c5238cc8ffc643245d2a6670c81270246018c71791ff015a02cc06a8e211bb6053c1b18303063e38741158a99151e14847d28a90a3ff048c03182e71bb6053c1818e1d23fe4ade1ec8e28a3ff02a4220844b08a638ac719808101920a7414b8e1f1c42071c11591d9a2aa08328d7c2292337388c1818e1ca3070de495b512380ca32f4ad3806f1c3600e40e58041006e0de471351178316388c1818e14a1f709ec13e827f0506387c70e95991c6542560308e21045a00fc03787b910b6416c84a8e1d04fe070c694820d1c660b9c23484631c6238ac7ca954f031a06242718e15254a385a84ace21045a00fc03787c311021f0441787b910b6425431590b51c6611a42318e311c56553c27784e51c2a42e609c8e2ea16b388411682830dee4c6415c909b849a387a84ac44121e638ac2318e330dee106e20d8478a0e3569c6ed500d825e3852779c4491c653b663c18ed89ddb093411382b891b734c470e81cb10ce21dc46d9085112a114c0308479083618ac98c930d1c3e0a7c9878e250316385411084258606388a20dc45311b243cc1e0841b1c5616442128e309dd751cc70d4827851208e441386c69d1b48bc7144e5d88c2574271cc2ff1c4536b6193905d1c2d35de03b93f69a87387c69ec3271c2d34ee03b80791c3e38ac22b92c6921b084c486905b00063e4a69ac22b1bb534c66948dda9a5718cc2299085101e0ef400b93b49a530a34b0e4bd5883a2f5252ec27f00be3f043eb88290382071c44a824b1c3e1b1c193867306462972692c6730809348e001800f21693476097938f01d61932409c8131c29))) (q (ReplayFast.packedGroup 6 0x544c8f387b90f86228c44085a108e6154c2068516a3cf06340c18e15265a386281cc05b088e546227bd675197a330471881d503ae13dc71785d11c66074c70f828900ee11241ea8e271bb6016c81c92c5096640a42868e15031a546281cc44908da38ac08f91e70cee0dac81c5675806a0f3cac19655088211947158e331c6259d470e81d31c3e19dc1ed83d51c5e389c97185d106d640e4239567588ca38c42209674a183060c860567587b60f547178ddb1c4e4b8c2e8836b008211cc9d88879045221a470d83ed039a59be33b8e1eacd70704315966b05ce086470e828d042a376c82d87b90b4959ae01880bd079604bab2fc297246a0b221a6c7811c3205fc17380ad1c420a8405e80d71c460bfc712962f06c60d3442486450f7a4c34b2f566783161ef402e932f1c3e1ee400688b70516387432293189a1b062c02e966500d61ee43de885b0fc6046408984e3001a0054afb8e3308f638a422288d9265e18ac6865665831601740018009000a00fc0898e1b0fda41d498a88650c56236471486571c6657de224828f2111434602f8e1f00ee1ee445b8e2319eb38940c58e15030233d267fc7b910b647541ec83df1c4a38a4713828b06d233fc70f81c721a20a5c71984530c660ef2868ccff1c3e1ee440e90d1049608da67fc29119fd5616115806ea9a70c9c70f505386c6414a8f3c46d1c56047c2218472a2f301041b484530c5647ca831d32f1c3d2b262299063031e06340c18e251c2a386414a91790c562b228bcc29508a645e4564c0d1059204e437a8e2f09ca174456483c0a2f318cc70e830d28c1418e2298061051201dc05588b70fb23f743dc886522f2418c3198e1d262a518470d82e7007e01bcafb8e1509de59248b1506380ee0a2422980610fb2219445b87b920c545e603087d910ca22dc3dc862b20c5447e14494d2887310e4425d5851c3910e6315844500c202f43198e3308d20a5c37691770ce638949f887cf0192387c03e81c7223e385a1a7d3191c39043621c83ba817b0434716834f1c5202f470e884b088e38c40d181a5033e38547128e1705da376c82e88f59fba1efc2d2484b9bb602f470e884b00ea000c0068e170336067470a8e252392479a425c84b1c320434716834f1c5202f470e88f51c66190c1ea8e272cca0a2c142827f1c4a387c71081a52b7638c4a89811f0baa45e2b32c34f1c520f5471380bd1c3a017c0bd9518acc31ef4a8948f5869e38a405e8e1d00be05ec14690890f7a1696a8985a4909702f470e817b032a064c0cb96611c2916961ea8e26869f043471680bd1c3a017c0bd80c50186111447a8e150342066c0d181951c4a385c7188e19051601d42ea9089015622dc842884b10ee376c86084730dea16942728e2f2cca38ccb33862b0de21e041f08e270082047caae920504120d3ab33c3bd06d20f847135665821a38b46ed80bd1c3a017c47a8e15088a066c70b807502f60684712828b21121ef4842863300d600241de45a5817a387447a8e1503423894145817b0336385c03a810d1c5a065470c81a31c62017c86086f5088a02ac42a9089210a175406280c30b4a0f0497e87810c561bc471948f5821a38b422280bd1c3a05ec47a84ef1c6206940cf96619c4a385c960828b05da599a47ac10d1c5a23d470c8445287b4b6c6ed48f5821a38b422280bd1c3a064c0cc81971c2e38c471284ef11e950c683a880122de0ce40dc531785da50f2086cddb021a38940d0819d034a38549608e3107be0f647138e2900824724a0a410d8186043498b519d88a24ada086d19d1c2a065470c81a31c6202f470e817b04560d8c08681b90ba61f4e1f18e2e821b467470a819b1c2e01d40d18e31017a3874145805f02f61ffc3fe880320fe22dc40887d308a218ac719810d1c51467605e8e1d018646741159317a1b638828cec0bd1c3a05ec9f44cff84c243423e9c0a9017a38740bd84551c62068c0d288131c490cce8ce840a821b02a405e8e1d02f603142c4844d1c560decac1881303364a24a1886731c3e071c11d40bd9bb6598408681951c32016c0d18e310342389405e817b0162030c03787b90f821ef440e882f06660874ac381c10396387c70d944f265e521c7108455088e092c1628e330e1238b2199c425021b02f470a83331c66376c67f810d0fa546be71c8e24a30b192c10f4cff9c2a02f40bd8ddb0fa633fc8d781191fba1efc0384333acea0ccc70a81a919fe051a3e9ce19032e38940cc8e310326385c19996751c66115414787d2866738640cb819303aa074c1994cff9bb602f498b8e332cea072c0e98e1b1c3e00fc03787b90f821f8c4178cff1c4a513c8c24cff82f6067467f92c102294c5e6ed966b262e598601f96611c354c5e05e810d02f65994037800d262d599602d80bd02f6043486e90651c2e0a3c0ce8e24a35f376c27180bd018638bc27384eb1c6238a40cf819908f6385c70c8e332752043486e803f1c3504a62298e32817b05ec0618ddb017a4c3410f93190446386cb378e1f05ce08b48d78e3300ee0a247108e151c460bfc86d96651c5a3864a6d819325821e9a05ecddb00b605ec05880c30c56191432586491c6638a422996771c2a06840cd81a31c4a385c718828f0f0601d48fa87d10fae389c83f88950d961bd405e821d2b0e070470f948704960ac41628e20817b) (q (ReplayFast.packedGroup 6 0x3bc328821e823741d4407811b22b24e421a5d09306670b9c11042bf8fee213441287f3101e071c1769487041a0abc8a540ed813e03640198cbd01d203ac0768e1700ea0afc19984091c660a8470e805f0b4e0d2c71490d91c6223ac525434b857e102471982971c420a8470e8d3500be03a470b82a31c4a0a7470f81c7066601d404f80d91c46376c09b80711c321ee43df87c106c6207442387ef116e200c41782bb069606e411d815d08964a722d3c4091c6603b4075868888130ccc15f80e91c2e01d407680eb013e32f42048e210526169c323864f1fb638a2327ce1d00be114c3e846478b4e0afc2048e210526387402f80e91c2e0ccc03a809f175a1f422d3c0e91c2e0afc2048e210522387c1498e1d038e0ccc063809f01b200cc83f87f10476057433986770aa6102c71544098812387401880eb01da32f4711830304421924ac944099a6a102471884551bb60ccc02f80e91c2e01d404f90d6881310242248453256e38b2204cddb0666017c0748e1700ea027c84482bf018e00cc2048d2b1c51102628483cf0c5601b2199c2bf018e02cc0748e1701da03ac04f8033004a00ac0c4817d030e38c470c8e251fa64bd414f8e331bb6388470e822b0666520c7144333997a0cca15fc0e91c2e03b40758033197a10249588e29057e062471883338a123f6c1e742bf8056009405e840901920ccc70c92d31de638ccaf58e210dee112415f86591c4a193c70e80e91c2e01d47f28a5c86674ac47148ef31c660ccc224940c866703a470b817d1fca169c7158ef31c6610243278e1d00be01d404f80d9006602ac3eb905f112a191c366867306653f969588e290b4e38ac0748e1700ea03ac04f862b2b063f941ea83d91c62389c71690391bb5191e0748e1702fa01d404f864f1c3a017c3ec8881256238a42d38e2b1de638cc07586470c561adcac18fe507b238c44838e2c8c8f193c70e805f01d2385c03a809f081202ac82f92b11c52169c71582bf01da03ac06c8033197a35dc70f815d0aa6102c34687370a1a191c1e752b19de638cc15f864f235f387404f91148b4f3bcc71982bf0c9e387404f85a71c524456a418dda8b4f445420480ed01d600cc65e85a7079e1d7431e87368b4f44543c08ef31c66113c3278e1d00be03a470b807501d6027c2718fe51c6206242aa80ab10aa169a88acef31c66113c3278e1d00be03a470b807501d6027c06c91af1c5244547f292b11c6144567798e33089e0f9c05e84090c9e38740748e1701da027c06c911527f238c28d7cef31c66193c70e8633235d3bce07480ed01d632f4a0b8ef32c821cda779cef3017a1964712830f06bd505e77984090cb2389407680eb197a18eca6251af857e193c70e809f08961e746ed511580be01d49584ef388121964712864f1c3a017c0748e1700ea03b4075809f01b200cc65e878d0f1e1cdc7188189222a292e715844d235d0afe0158025017a102406486591c4a193c70e805f01d2385c03a809f057e38a41ea83d91c4e38b46ed80410456388c710830125ea4fb470c817d00d640e43dc8e31116e1e3c77942bf8056009405e840901921964712864f1c3a017c0748e1700ea027c06c8033057e38cc3198d3508a6388497a80d51bb63864716817d1c4602ac3eb87ad0602417c44a8e2b27da05743c085530d9a19cc20542bf8056193c70e8409004a02f406486591c4a03b40758cbd0c76292c70f82bf0de21c1c312cd351c410afe07580ed0c7600cc018878d2cf61cdc12486ed0c2a0afc352862504f1292e07480eb149544563439114a80f0c04711440981d203ac2048330a56306248d7c0ab20be4e6a826c4611c55102632c8e250812388c32ac30119f9102622080b50c9e387402f80e91c2e01d404f8cbd01561f5c844905f2082225484286551c6646bc22f8e290c664ac400b8369276a389c69a8e21081219cc82686c6881303640198031049205742a984090d56505a958c441077946be0748e1700ea027c220864f1c3a017c055905f0caa38cc844908501b238ac9cd8e3108ca38a4319836d0779195606c846908c619547185115881610142bf857291d75954b3c88eaa1b31424b2a4bad81d603a422a8453089e38c47148e2b1fca560a3fcc033003e0094639465981d20d04075832c8c9f109432746518ca2196439b464f8062087204fc09f04f600c4327821c8cab4e6c715464f813e193c719828f235d193e04f827b00624452051c64f0ca9027e13d80d90066007c012802b006202f470e828d051609fc1428e331c4a388470f809f0192376c5fd83271c2e028c1248fe720e6386c95886ed1c621a2425c840b1c5643645d6939a8d1332f431d40a39c3a0a1470f828b1c4a0c9c019802b004a007c5fd809f051a38cc01880bd197a1a240518e310ff212dca63850b01e51fe63c7940709721732051ce1d050a387c1468e330d1638ac339828b1c4a0c9c70b8ddb015203642aa939b0fe61fe43de886d21d60fba04fce1d051a38cc2318e2b08ce38a41b684691c6200941428e1f04fe38841458e250152028c04f80d90066007c0158bfb064e385c2aa939b0fe61fe443683ef0ce63f9c70d81c30f4200fc6ed567b8f1a1a2439b567988c61a1c9445677831e33f41808e24aceb17442238881115211cc20685170aa6479c2d052c59bb6174422383d51c4e) (ReplayFast.packedGroup 6 0x38c40368e2901da385402e809f017a191c0638299053e0a8470f8e251c6601dc0c587d910da1b343448e190696138c27585c50bca38ba1a5c34b01da3854323829f1c4a062cacc46898c8e0afc71882991c3e0a847198077013e0a4c71080ed1c2a017414f8e2503161f6443686cd116e1ff406380d9017a0d8c3ea8fb886970afc71886470532387c1508e3300ee027c1498e2101da385402e829f1c4a062c3ec886d0d9a22dc3fe80c701b200c405e86891c320d8c1a587d58316138c3ea85c48d9b057470b806d1c52154c2b688fd1c551a2632382991c3e01dc04f80ed1c2a017414f8e2503161f6443682a11c66031c15f8e3102ba385c0368e290d12138c2758e2f0bca0ccc7e48e2b0aa623f2344c64701da385414f8e2503160a6470f8077013e0364018834a8c8f057470b80f10066007c012802b006232f410e821f0c7e37e2307c4690f1e4c0a199c46118590afe01882bf1c3a0ccc14f89c7066603b470a818d00da38a4277815d1c2e027c06c909300ee534a199ce2500da38a406c80ed1c2a0ccc8b187ed10ca41d415f8e1d031a13bc02e809f21264cbcb314333857e387417380ed1c2a06340368e2909de00c4110959904390afe0368e29066638cc31980ed1c2a13bc0ae8e17013e0afc03b8e1f22d60c9c71243c3a3aa3892199c0ed1c2a06340368e2909de027c06c8fb905b3057470b803300ee01e470f8e2b08c61a2c0b1840a857f03b470a809f031a01b471484ef01b23ee20aec06d1c5203b470a809f00ea0574718845125f5057616c8e250056009432383331c6605440368e290066007c3c7815d089611147158e2d0e0a5504307415d866638cc16c8e250f1e00ac3448e21057e009405e8647019203b470a818500ea054402e809f01b200cc00f87d10fe22fec0ae80f30aa612dc9c442d98d12388416c8e1d01da385417683c28d130ccc71982d91c3a03b470a818500ea01b4714809f01b2009401580bd052e191c06480d51c5a111497d87a71c620b9c1768659a2323892323c3331c6603b470a818500ea01b4714805d013e110423184690fb238ac718886506da13bc1dd460f97f60cc21e1c2bf05b23874323806d1c5203b470a8025005602f4220844501924b4c6ed94031c310afe1998e3305b238740768151296a38540c2806d1c52027c06c8033017a031c151829d1c4a387c17682bf0c8e0574228844b088a154c7188e2b1c5a102c37185cd213a12dc84c433385b238740768e15030a01b4714809f0c66114c19983c31bb60bb43448e24866701b4714845305b238740768e15030a01d402e809f0fae41041998e211a6a4ed43078dda866703b470a82d91c3a0f0c1768e2500da38a42298185013e01d402e87d910ca1f5c44a87d10fe20ccc31980d9006602f41af87810d961b340ae86f50ce6154c6ed82c929fa02d4716840b21e638aa1e1c06d0cb238a2199c06d1c52114c0768e15030a01d404f80d905ce1e9a16cc15107860b6401883330c8d0b660368e2901da3854012802b006202f4220845308a211147198e311c5a0a8484f90e3044a032416c80f31bb612e425b834d271123ae71c821c8fef1e3c9c443c38c5618fc32283c300da38a4719865988a6191e0768e1500ea0614204c0d9013e1e9a1e1c06d1c5238cc22980ed1c2a061403a805d013e03640198031017a0b9c10e95870fa21f5c3ec80c71c3e1fc444a886502ba154c96b840b1c560db433b939b07861b3471884e323c1045e22c8e2c80db376c204862b022e03b470a809f004a00ac32c8e1d05da3894036818d02fe06147188e191c2e119419392f51c3e38840e3822b22aa083a036c0ed1c2a045c32c8e1d05da38946ed8647081218ac173805d013e00cc00f8025005602f465e86890fee38841af87810eba2fec03682291c3618f432187371c6603c470b80750fae225436686731fcd01b60768e15022e0bb4712809f081218ac3238ddb1aee387c1938e1700ea01b23fbcddb0c8e1024315809f0456348c0364689852a0a6c7108e1f045635da32cc64b0811191e20483d91c5a11242d3c6431c651026a06840901da3854012802b08da169c7188ddb0c8e029c0bf818b030a38647128e1725ea38841ea8e272a261f0c440865108ea10349c9811e8ca31bd437b91771c65193e020802908ea38ac20693928c8f00cc20483cf01da376c2718e1501b223d408a45a781da38540c684471bb600cc20483cf09c603b470a809f01b204542d38fb8881303b470a809f01b21104232845f1c6238ac0c680791f7203b470a805d08821194718818d013e117c7158079116e1ee42738e2f07a6389ca898dda822f045c2328e3101da3854220818d01b2027c22f8e2b00f21e9a08bcddb11ea045a08dc06f000e083208bc0ed1c2a191c712864f014e06340c2811b1c62385c71080ef01e2376c2048e1d0456045c328940c822f03b470a80d909c6045a328c11b1c42027c01980bd197a0f3c315864d042638cc40a86f71102213c23c86cb0b9e346a204c29f0811193e0768e1501b2044a323c0ed1c2a03640c58112823703b470a805d013e0364019864705260a541488e1d1c4a387c0c5807702364222323c0ed1c2a027c06c8025005602f406480d11bb638640bf81130f4e169e7ee8003238d10260768e15006232f40c6817f030a38c470c8e172402)))) (q (q (ReplayFast.packedGroup 6 0x108e711840985ce0c0c17f8e151a1a389215fc0b3261a386c3e0882f0f7220742048e25084638541818137057e060470c44238f7220742048e2501664c3470d87c1105e1f8c05a8cbd03160afc173830505f6046427184eb1d190afe05982bf044a3e74a6d8e1f25a6513c70c440981664c3470d82ff044a3e740e08cef1c3d0f0e11590f0869f389c020822b0ca200a4715834d8f8622043dc87e3045609fc012958307aa138c71396751c62142470a834b1c4a19441a68115290a4b021a6c0a7030a193c70b434b9c2a062c409411188a60a0c0888e1f00ee0d2c70e8d3529050d2e71790bb28b638941818e1509d6062cb2541118506044498c840886671814314424f807e0a0ca41806f1c3a1ee4032881d049d0c3670f8181265d093e05e82832556520c70f95511c390446a41834e80d301a43218e290c56093c6ed830d1c4211743828e2306660d2c70e822b04fe386403888112abe1ee43e08803014e467482d882f084638c41098363022101a61278ddb061a388422e87051c460ccc1a58e1d045602cc70c86f10f020f8c71780710f8220bc1ec83df1c52389c02080691c4a45dc718919d0306174cb36434b8166191411186f106060d3470a424f88ba02f41e187d31c460c34710834b1bb609fc02f83331c32117405e851b00e21f0441783df1c4e010412780691c4a5014064860f00fa05f470b460f88ba02f40648d3b02ba4192211c2b7067e06ca034c82b067e01a2127c2a3053a389470f824f1055107e0c0956c8697117405e834b081334d470e433388ba02f40698ddb066608ac1e1ce1d06970a8432293868667034c382845d06961a2470f87b9103a0f0c70e82a106650f0e82d906f207a18ac09b8e1505da389415186ed0ce6454a1a5cddb01a61c1422e80bd00fe0a74adb912700ce385471481431c5e13ac03891112a9e38ac902868b0c562f54b384333817a01943229551261a1bb470f8e1b0ce64aaa186c30d0c8a38746ed862b07be389c02091d51c4a01ac14587b919fe416c6018e1a861b0a5c06a870508ba02f48f793871c3a43248ea8e191c4a0b140c0828b0d3e0f7c6ed8e27008201ac67f8e1b04ee08a43e7806310250b6627290b8857f016c7ce86eb1c3e386c03b828720cd080e14988ea81db207435680bd053e080c70f867701da38a432593a91c364aac710821f005a13dc4708e2c84071f8cac382e7061a36b470a40ed889e0db442d80ed0c560ef2076c677053e207410f81c1047502fe0c18f9480db38646ed806d01da388438483c300ce38a42258e2b0152019470e80bf015e110465e82ed238a386c162826d0efe3ec420f849a80db057405e806d052e438a0aec0811c56112c95b40ed80ca057470e406d9c32376c710806d088202f4064815d1c3a03b415f834d0406486432286f084070b9c70c8ddb00da029c22080bd0b96172410184e30aa64b0470b90cd02310afe71283631bb601b405494731c361914aca8f9d2135080e22080bd197a0afc2e540ed9c32376c0ae8e1d088202f40368cbd0f1e080c2e580ed057f50bc715844b1c52195c660821e81db02f496080ed1c2d080e084940e82bb2374a01811185ce1962076c78f014e11042e5944d09c6154c86688de80db0a841518e1d28063892012ccbd006601b4714815d1c2e03bc07880250882114c228844b088a38cc7188e2b1c5a15b420584030d0e1cdc3c58487285d009601283331c3100962048ddb004a027e43287c300e100960368e29069638740158025040638cc15f8e312a0e38842048ddb2abe18ac0768e15013e017408882d922ce062c71291770e0211a40ae8e170066553c1dd8e2b06d215b42018e270846341a204c2031c660d2c70e82bf1c62009401583331c32541c3124333840638cc16c811101da385404f80d92835080e088806d1c5203b470a8203287a3862101c40904060afc718802506663884088834b1c3a027c0368e290c6600ac97780d11bb61184a6e82c925fa08a471586f510c6386c44a82612cde1b1a204c06d1c520d2c8d7433380da38a41a5952e840704441a58e1d00da38a40768e15013e080c719863322d6389414a95431c41080e088834b1c3a03b470a809f01b20a8c14e8e251c3e062c1769112822301b471480ed1c2a13ac71784e30696387415f8e3102ba385c06c80250056080c0bf818b0222386471285e50c1e376c1998e331c5618cc1b68409218e38b446c88611fba581c71144098bca02cc4b54203869638740368e290cfa3894101829505360a8c7108e1f1c6601dc0e386331a6a4ef2101c4e304060b643238e32840703b470a834b1c3a1024173867d1c4a0afc718815d1c2e017404f80bd21121f643e887bd109e41fc34686cd040634d471091191c660c9c1af8e1f0f0208dc365824b272d1b361a58e1d02ba385c04f8d7729a51a36104868980e2376a204c0ed1c2a138c04f80d9081119f60768e1509c60d2c70e809f01b20bb4204c4091c660b643d34409881203b470a809f01b21e9c323c06d1c520d2c70e86330d5a0afc718815d1c2e00cc012802b017a01dc03c89651c3e38ac230856d081603249c4868d0cf910261a58e1d057e38c40ae8e1700da38a401980bd018e102403b80791c3e38ac14e856d081638cc2e6868d0c6619f44b2440981da102470a41ff80ee07fc9c8434b857e) (q (ReplayFast.packedGroup 6 0x18ac46c813b210a102470a411181da0a6470f82a11c6609ec08b8ddb0836386c71183d907c60f7c7148e2722f2044220dc03f045a09340e2830da1ea01ba160cddb045a386c0e592b8849f445caae40ed80ca045c6ed805b017a0b0471690791c5601e41278e2901da112c1b6822d00d2386c7118e33261a42eca398303050618ac7128e150316421a127c2c1281903b61608e2d00ca045c6ed80bd01da38c422d95510192387c0348e330cee093c70d930d2756252a076c44b00f20b0471681171bb601a4719828301da1e8caae862b007e4c3470d40ed9bb6063c71280ed21d10b0608b8ddb017a32f41608e29088a0c3431586450c9218fc71982830dee0d240fc822d1c36388c46d90bb28e60c0c36586c71c4a0bec70a86730f061cdc0c58e310f5a38ac230856921d907e66ed806f00720024020803f11b2389c70d88630c4e072c41781f904960ae21a4c6f7088a376c3dc87c310b6220420d430d858238a408b82a51bb602f49868e1b007e08b403787c1105e42d410f85a5270d0b1613e86468583192c27b864b017a119c9c341179bb63884186870d1c5a045c70e82930c960d2208bc70d1c5a38841868067017a0b1408b8449088638cc71582970102032208bce21022e1f9c71941179c42045c31e8e1f050a1c347168ddb00b60b0403b9089101e4e4417387d911520b14711830d00ce009405e86971c56020406482951c4a0bb470a812f0276138c2848e2f1db238c234bc63d1c3e0a146ed805b058201dc3eb882525950b06162863d1c3e071c7118e21061a019c08b80bd014e33d414a80c90fce0b2416080811c661bd41258e2b0cee209a162c63d1c3e071c1428ddb1c463884186811700b6031c220846508be119c7188e2b1c660b14b3b818d1c290b1633b80770fb21f5c42788250d8e447c37a824b058918f66ed863d0452386c4058e208c7b38841868067022e02f4711863d0f9e1f54220846508be119c70d8e311c5638cc0e18079276e0a3482088131f8118f6711870d1c5a38841868067022e376c02d80bd1c3e01dc142906f101e410434b863d0192110423287d71c62204eb3b93991c2918f670f8081129218f471546979c3e01dc6ed805b052e0a547198e2519ea57da31ec63d0c861a5c719867712951f563868e2d1c420c340338ddb017a1f3c409943b08be1bd47138e2b00530104014470d9c420f64186c70d0e22212c714870d0e220f7c713836900d238cc22981171bb6016c1de908523aa1f541648e251c320a4418647d59c521c340348e3308a6045c8ea8e231c4a0f8c1ef81371c5e389c70a84eb06d20bb40c5893e8e1b1f5471481171bb602f471684450e1a38ac879908510f6212470f807f220e387442386f50e0e11d471992e3051a4454a1d82291c3521263868e2b1c5238b43ea80bd1092387414993870cca0b22424c1171bb643cc42e907f038e0a143d687e71c4638cc67a911f052a433a386ce291c5a11146ed87d5022e016c01280bd0102441c70e870d108e387c16487e71c460a547198e2519ea4cbc842880f078223cc27182e705da4032423c0bd27e21f3a415d32f101e4e42409c2911f251c363ea80bd0102441c70e8e290e0e38cc716870d197a1dfc6ed828d222a08a470d880b1c3e2b247188445022e58e48fa8e2690170a449e247d59c52045c063880b0efa53743f390db059238cc71686f50faa251c70e47d5849611046ed828d222a08a470d82611c3e2b240e387d49023561c81982769017031ca168d068fab209c718867720991f4e236811f00520dac03786af0f7221441f64117822e38743f38e330c6638a408b8e1d0fce38cc14683d907aa38b471387d3017a019c3e78e1f1bb6010471681171c3a11243ea808101920a54868806a8fab38b42248ddb1c56047c1b5867707da598443547d388ca117c7188e2b00f21c261ea8e271bb6479c81c46eb8452070c01f806f03da10e640587c0822f0a4c08b90db1c59045e31593191c3e02f43758e3305264e1c08b8e291bb62b2471884390e1a593ca6e46eb85264e1c05d80650e0e44c4b2f964f0d3e1ba208bc2931bb60d2408b421184221b3601f91048d1b40a410f467da9123852323c24d05710b66222817f09d60b64008964a85b305fc275810c823711148a8409f9c52387413f80610882009405e8d311c66118c2348e2b1c6201e41b6809f0fae22dc84490410f7242141dd949f05ce046c6ed409f8306063470c8e1505b2376c04f954e8b4b0a9471984691c62070403084410396074c70d8e1f049a42544a143498692119c27bc4f723090d2630780bd270d0c4605e846506220a4c30793868623119465e8e2106220f3c2718509198238542d287b90fc60d22204c29f05320a847128e1f1c66062c03b95f68693088410f82e7053e04640c58e24862300d41b3837306f6389c71584432632312c70f8e330dee42aa0aece2306223884149828700ee545c1738065017a0c0c2048e151c5a057483b891b258201f489a88e115ad057606a80bd088205748834311850e08d403b951705ce016c1528311045a386ca9281cb069201ac03280250072010471394d707aa38ac2258e2886931ee442383488623388471c8e25062201f44394311aa2e0b9c01282d50692212442687bd20f6448c1888e148c1f183ca304625a3c638c2307c0d51c5a) (ReplayFast.packedGroup 6 0x62c6ed805b000e22dc3dc80af015a009465e80ed1c42388c17d8305022641c470d41138396460a076c4231bb5027e17380631c2a38940c58ddb00b64fa48e2822b1c363884033c067116e1e9c3dc91aa80cf018c70a8ddb00ee003470f811328763f7471387bf2a25018e033812700c6019c0038ddb013e3874307876301d9027e003806301a2386403381171c521424718818301aa38b422384ff1c5e175c6ed9443013e016c10083cb15722f044b28205116d0806003806301a2386406a8e2d00ce045c71484ff1c5e175c28494431c62027c2718ddb00b64b1471580bf040e082c5444117813e216c003806301a2386406a8e2d00ce138c6ed8025088a4bf4aa783c11c6638ac31595bb1c3e0a1442f818319fa1892076c09f10b6001c031806709c602cc6ed8cbd0c1e40cc3158e1b273a42a428281c11c5234741e0409f80ce001c6ed8063013e387430787630f7202bc0568025197a465ca898e1b1c4e40cc0e5830b2305027e3dc800700c60354716806709c6376c34482291c36388ca898e272876387c1ea82851c52111442f865519e9018e03380631c52142471884ff1c5e376c71080ed1c3a08ac1e1887b013e38b422385d108e611e41ea92e30dee389c7158e3303f2190c1a6409fa56e018e71080ed1c3a09fc6ed822b00ce138c08b87b910b6416c031809f041e005c1df406380c6001a08bcddb1c420e74076c067000e02cc65e812701da38a4282850d273903b603381271c42001c0598ddb01da1ee4ad38eea81db019c0938e2109c6001c0598ddb10b6388c09d94731c5e386c11695a7057e18ac1e084530c8a38ca033c025017a04bc8cd80ed1c42019c7148025017a04bc00380b51bb6080411581170c66027c71980d7037a04dc03887b91f16172c3c7876128e1045e0768e2104fe376c11580671c52009405e812f15321e72076c025017a04bc07694071c4903b600380d11c32019c7148025017a04bc54c82e7016a02cc6ed805b030203b470e828b238a386c08b862b0c6638cc38393d70426389c9c795131c561ef490290628427189c33883e1063e3f0a08bc0071bb60a2c8e28e1b01a238640c0805b23ea389ca1d882b1c3d03b601280bd084a04ba033d30f004a02f40978a9905ce001c05a8ddb197a019c71692d301aa38640a78e2106060c0418382fd1c3a3894917822b04fe0604315890c80cf009405e812f000e02d465e80ed1c66019c71080d1029e0c1c17e91fe822314842918bde81db03b40338e2081db376c7178025017a04bc00380b5015e02b465e80d11c32053c2eb830705fa4f0c917837f0f7259ac01b803900d5019e2368007054a018e99680d6800f018c71482c1000e11948f38e30800f018c7148ddb022e03b470e822b0582001c70a818b1c4a02f40c28e1700fa019c0c68e311fa638cc11d8e2d0dee4b1c70f834f04fe10243dc87c120b620bc83782b91dda18ac1258e1b205a0f3a003c34f047638b408880631c52019c08b80ed1c3a09fc6ed822b004a02f409782e708121ee482d903d041a084c70f80070c5601fcac1915b019238ac713829d0fa638ca204cddb022e03b41cece1d045601c21a7c0631c520f2c1ce8e25058208ec71680631c52376c08b80ed1c3a08ac2048e15031a38c427c8e2f00e20f541a7440989c608ec716811100c638a40768e1d022e376c27f85091c5e38c42e892c5078638ac43d847307aa4b8a1cec2c100c638a40c5818f0cf90b0611d8e2d0222018c7148067022e03b470e827f1bb608ac05e82c11c3e01fc1ce8e27008207e4aae8d230f721f0403c800f0c56416c451882f1c56560c106845f258e0324712829d05da38cc7118e15255204dc1a194bc873b018c1a4c3d51c510b06088811701da387413f8ddb00b601dc8448ddb022e03b41e18e1c83f30104037411180c638a4a0681f91c62045c0768e1d04fe376c1158111069638940318e2900ce11242218e331c5602047e9423b80c64ada0fcc11701da387413f8ddb045604441a58e2500c638a403380bd088e11542268e2d1c6638ac15190788223018c7148025017a2a6409785091c62111c22a80691c59027e319806880c7018c716809f00d301a4719409f9bb6045c0768d291c39018e1db811701da387413f8ddb045602f4694809f088a38cc3ce862b0222387c03f829d0192018c70a81f9123205720fcc18b05823892088c0ed1c3a376c08b822b04fe11143ce862b1a5238cc1db809f038e044471282a303f20b0470a91b900fa385c0c48e310f1e53141e18673104208ea160c025017a32f40c2818d1c2e38c48bb87010efe093e2b0816483f303b470e8077088a376c08b827f0456057602d90d6822303b470e81c700ee11146ed811704fe08ac02d90d71bb6045c0768e1d04fe08ac8ec818b1c2a0b9c36440ed81da0a847198117022238b414c8e1f00ee0a7c712827b0172376c20d8e1b02ba07e42048e2883f311246ed81f90c56516c12781cb00ca376c0128039008200dc713839d03f507e637b834903f1057608b80ed04f60a6470f81111c5a01dc2048e2905820572204cddb0c961c241888e3082bb389c6ed81171c4603b413d82a11c660a6470f829f1c4a106c70d81111c5a1124063805b076e0da41f284f728b6057418183051c32385420490850776138c2778e310f264c0a27bcddb00b6))) (q (ReplayFast.packedGroup 6 0x4ba47ac39b09b10c5e18b88f396b60cb2475c76116b20b541aa90a491c31adc7d146fd8f0e3fd437e48dd8bee1c3437c48db87961d8c255850e915f17dc923488788ba009a439c38d110e1a0430c486fa95e15c2436c35b2741218e51a915690bf217c64686bf1921217e35886b71915213e6478c970d5e3252426c07300b64f92425c1e303ca2e2a424c5f7145a547ca0048478d2a1a3c14e86f090574a4437c415d8d6e0572413c58509b1180e3018ab6904b1adca51951f0c6d2066ac388138446203e14f832a90170a7c11247d58bee0afa3e9c89b115e05d42ed47a383be3982199c69b06651e7625992488e1b239c46492468e130edc28a4703888a11d2380c047072a28ec04446cf8bea1c549a586908d9707dc0fd86a521951b267c7917a8d2f127c3a290268d13111496d467d82fe06d232cc7030efd195e32295728cab1d742db86e50f2108ee230823a8ca338242088e06881710fc2bf840b086d193e02b90c28c9311442e984e50776585429246478eba1e5231fc0dd0fb918f606280b123511896037844527a1183e901954e8b4f01e49ab45a580b608ac13f90648a1b02b405b81be8a0b0914b11891e89ef4474a62832a884b01344d8442381c6064c0b2440981960f0e0268096873b14f4890434f8d2a09dc23193a4869b0bd463d434b8d3a4f721a4c52128d50c4634f824504ed0c2e23886f8860f22ec41a937d0c350c1609182d526b50bf6367953685831b548c342bf871a186215cc053029508ee1ba840a843b14d428842138b6625c2106c08108c24bb2105cc490b1e3182103c19f2461081696b840a84071cb439a83168403312c348415d8bee558a094c7eb2be2032208bc4ab2b99044e1d195b081db1aa431440bd894e4d42057c7df01fd02a628f8886813f06942e5406d8d3e091434a406987f6469a031c447031e22da013c2a325e500960718164801f10dc3558fe30afe10fa006c6e90de2118c34a4007804a0b9c0138e1d00c638540068007001e40cc70d96532c39003e007800d00d2001a012c00f001a001c01280699c42035c1418068804b009c70e800d00c63854003806d1c4a009470f96531c36072c101402580da38940138e1d004a018c70a8ddb03a60c9c70b90dd007200fc70d826103e901b600380d51c5a009c70e802500c638546ed800d0152029414796651c6601bc3dc966727c5009e71180631c2a376c00780271c3600fc006828b1c4a0a1470f802500ce0b9c86e8d3c80cf0c843ba8146804f003413f8e21050a387c14680271c6500960068ddb004a387413f828d050a08a47108e331c3e386c013c70704c20b0a012c00d0152001c0568ddb017a009471282812c5e3884716842301d9009600680a9004d003e006800701a243ec710400d80c6001c6ed800d00da003c01292d3088e11240338e311c6638741a58658801f027c7108ddb0456003c70e4025813e001c06b800d004a4ada007c09f1c4200346ed800f10dd027e00680251c52018c00380d107b6051a036c00d004a38a405380631c2a001c05a8ddb05ce01b470e809f0892110c7198e2b06f6190c1ea83cf1c4e138c8259512813f018c70a80071bb638b496980d51c322374710406d804a38a4a068067804a38a46ed8447089238c47198657062100960318e15000e111422984511c5a4b4c719806d1c61003e0e580070166087c9d48645025238a2006c00d001e387401280279c72018c70a80070166376c10e8223206a386c1168e2101a2192c70c8e29004e4b6a012c0250d121ee440e80631c2a061470b800d001e387403381171c420c9c70f93f7038a33ba012c00d001e387403380631c2a376c02d9065000a00fc3d38e1b05ce027a007cddb004a386c0e1800d001e02bc3dc905b041a20740ae8e2119de387c10780631c2a019c19391f9030a385a057c00f0d1100960ae8e21001e00340318e151bb6019c0898185031a385c71886890f721f0c82d8881004a38a46948e3322320b9c81e94d2804b001c0318e1502fe3864969818d1c62061470b800f001a02d405780ad1bb6009465e92010402389c32786f70b4e1942100c05706e600dc0e08fd7041e141c315915a8227003c089415d801e0034033811780c6385400380d11c3205fc089c15d1bb5003e00680631c2a001c6ed805b0456388406a80d11c5a38640bf8067116e42243dc90852a26003c7138009000a1e9c10488d90691019e03b80751a85003e0358dda801b018c70a8ddb00b638940c5800f1c42003470e82ed238a019c70d400d801e38840068e2501db376c8198e1b007e018c70a818b00b6561c70f9173265d003e0068ddb001e08b411581131c36072c70e400f9bb6018c70a8e250316003c9f48e1c801f00346ed800f007e386c04fc1cb000e02cc10e400f80c63854712818b1bb6016c832800d1c4a018c70a8007016601dc001800f1c3e027c70d81cd022603b43dc905b022e51cc70e411785da0832089c0070166376c115821d1c3903b60378dda813f00340318e151c4a376c116809f1c3a0bb44a0409facae0036712809f1c3a03b4006800305ce018c70a818b2a4e376a076c2e700c638540c580070166376c02d88b721121ee4842811701da044c7108e2703f208b470d93a9261a38a4315811a822f001c6ed805b1c5a4b4c06a8e1910323882089c0631c2a) (q (ReplayFast.packedGroup 6 0x27741a1874d057a48ac3568787122221040469647059a159c17e89ed1fda26da2b3c9f7048a0af491588430d3e52b44ea800c811b277c4fb82bd2456210c5cc855b13ba1d341a186ad0f0e244442086d300da0914491892906be0324195832f059a1ca416e82db02ca1004b128567136e02347f38fed0cb2293c4ea94ac90871b7c36a855f81e252b215ec55b13ee091434f87330c160cacb2380f106be52b415182bd0d263f9c66087128ab727dc122869f124624a416a892506560d442af94270622033406486d30c22182c07894ad0582156c34946d380da118c915455f93ee091416a832b06822e642af922b142a1ab4421455f93ee0914492869f124624a430986050c1603c4a56855f0d261b4c8398fe70d0f013c0fd455f8c1618144fb824505aa0cac1a89251124a1a7c343853122ca159c580453193da2e8c07894ad13ee091434f892312521a4ca9f922b13d61ccc39586110656591c29889dd16920d443d1855b848a1a7ca13907307ea0ffcb10801f204514c61738e6103be509c83982bd08c247441af40f193da27dc122869f124624a437a80f10e661814928832b2c8e27ac2988ba30ab61ab435b869317320d5c73081df284e0c4406680c907ea0ffcb10801f02c9156e5d189f70e862dfc73082a52c7d14c64ef89f7048a1bd44f680f10e660cac1a086050c221c942fa89b7056a14c437d88e711c62324628924725ee27745a48b988a6327dc12296470656494434f89290d5a1adc3498b991da20d5c5c192e50efe157ca42840328be024418840f193be27dc036922b08c61ab44f682450d3e52b4491892901e227ac29886fb11ca239c45d88fb2532077ca13831129be3ed40668b49019227741ac9647188e0cbc5d181610ab514c64fb806d12520a947f39427009e077c7308ba3204e14c42008bfa93ab277c4fb95370dba2e6435689d505aa277451089130f62277c70a86fa93ab27dca9b86dd17321ab430582450656409c1a088439f462e8a078c9f713be0914a56873b0c0a38cc35689b7056a1bec47180f118a21b745cc8a2113ba0b54492876524a2275471e8c3481e3277ca5689f7108626dc15a8e3308c61ab43028081125227b407884010a622e8c3a18b7e9087509c1888333019a585a078ce330c0a1cec12281f303e22fec76a803724a24584078942a8a6327dc813872f059a1cd419c8335142a277491586ad00da091434f855b065e0d0488c82a30a62572c63089ed295a1d444db8209056a0bcc37d87b1108514c619c833513ce27741f38b9928522884487889b17f227a4a6c8f9b135a2794298851297f30ce419a89e707ce45942c185810a2e26b428c84a117f227922adc339066a279c16e872f0e6a0f9c0a88325290a2d6c4b38b9914424b6448789e51136144c2ad853713d1409e50a8739245601b4122869f24a20cacb2382a30efe0d7c2b38755186a1cda50ac73900da091450a875b05aa249471e8c3524a134ee4c783351a75408e12980c5080540660de80d698f312643894c2b985631e462d851d188540360e3828504713fd634f861304861a427f7c06f191e00f40034fe7848a208a7f2c4632a613f8e03f947e9f8301d486f4fb989ce2a62638c443017e453230ec5f703ce18725c3cb870b2e2d8a581cb0318e13ec630886131a353e5620786789cef408c90f8e769f272b746164f8b8966144a779c4492a553bae22991f49db31e4ca8387949d1b3f7c54c485f80ee09f4844484f90be213a71cccbd2212553a719c2452a7d38c623193a29c5f1d842d687949c5b0d6ca864e2bab9a1cc492a4e298a92044a713c5492509389623886fe9c47148c8054e21866625fa70fc53d028d03b60ef80ec874b0e941994e1d940a148c4ff41498642052270dc4630805386603d82709c2f09fca89822b2795385615a89b69c1300cc01181069c0f113c4064dad9b5a20026edc517299e14526d6d0751531350e2088d429aef12ac9454d438886203269ec2c904e134ee19e89fc9a6b2df44f581b1167534c62d488d6850f0a2c1438f1a9a57482c1384d23a71615c2526c33d14993476075963091231d14253858b112131b617a8c6c9a37040c08280369a1b05f4b15488781a6221a1cec7630739341e0be955899ff06949644cfd88a259a2635c74b18d533d639e963699df01dcae24cc1819e55124cfc57b133d32f622593da992f103cae9491f8a92247a64ac445231116d629c85b4930702dc4c14c8f807601ba646c5332b81322e2a695e498f71394aa94c618d3254f2032c0652aa131262979262975b1da45d64c2d8afa48ea2dfc75f0b7d300e03d95e897bf033cb024bd586ae54225e0c46129d114ee1bd853a975b1d04a2249ef8b064e0216bc2d713dd0166339805897171a3c34a846728f92b5e0fb81fb039a4d02564c0cb24152ae60658096840f15b41034ab780a6406254cc1852b452a262c185f294bb0944ad247d780ba062c3eb4a4b835e3b324e3c19d258d093e0cf80e3049d26c62b68fd492e30a74345922892d71cb4a2b4965831e1e0c99d494b853e088a4a4c38d0a4649b24a3c3651fdd250e2dd857d2896030491d42bf8bee4a0c34082be9283163c3c441a78d560ca40d38bfa927f429c9fd482b8d6e20aa48fc1050756137248dc2d506564c647c34919859a23ba486c7490d6e30fc51648fda79e) (ReplayFast.packedGroup 6 0x15d439a94e6896f05842bb415fa0e60984b23412b8066007c76a8c73047a057c06440f385ba12dc095815f01e52bceae390df23d52a8e5798aa297770d64ae34a598e862eea105c20b0b1a313a4daca59136a0cec4db4a59867a0cfc52c523f834a0684288496588aa259291ec54925012f761c68bdc97771d143a38bba9a4715ec691448f891e09ca691c72b1a4548ee0658274a46f1aac8ee52358b5a0c943ca44df819e2f7c04b84df0282209a918cd1b24ad48b619e89b8a43f25847048c72a437068c2e24d238e6216b469190a4a43359548e18790942f4c6450b520f812210ea7b8cf710b6e14c2901c1a306390876093821c86b70d6c36d93a0a4030b545c851ff8ede23e44428835291e0b928fcd47514fd47be06383ce942f285c10f4aa18166031c24d48fb91f62a828f3c8c11843346ca234be98a46147c6104201a632080250bc29304e50d4e8f38335172d048e0918353062504460888be90a3e2f8249cc939142d479e508833d16894786ac18436a3b3400c56e448f891e09d28e8c58b18e9045e2998116a38f124423f80c8a38b02d406281bea29b3feca4651158ec20d7488a4c5f8a9249bc8a692808d1b2a5419a8a7c8407080c3464b039606317a8dbc7310ae146be05880b50b9146ae058921aa3530d741ad919aa33b1cf439b519b8906125c0644c338ae21dec39b4aa3a6de30ca550caa10a422a8a8c3c35b019145ee1a8917aa3070d4c196517b86a603228bcca83066a2a6a1d7c585095e230468d83af09c145ae2e5819f0aed459e139868704e9459600d9050a2c756d426d5159a3720532431c4ad10c538b60d280c88cab19547168f70a2a706f401351518b6614c27b8c54d223e25247b850ab8af642aa479c8f3063945361cd8d1a8dcf16e44a446e58dce1b9406448638e7a218a8a5c335152544e619c833d167544d61e58c8c93ab27547ba4d77871a1332296c52d1aed3e2e2d48f8aa263123454451238d62286a890c2751fae1a1a88fc5b92c85445e3af85bb0f293efead98792915b22e445692769ee3578c0644f67894e580a727c77d04f114c629887909c9b02cc7df42bd8ec20af26f0cf711bc210442078e4c9bc33d9c20a8e4e8ca319449f7840f082a37827b8ce511ee2104c7b451158b721e52889c7550a622e0a884c1a10a31441e139827719fb03341644929925233f27f1c9291fc52dee4948b7a8a6324a42984be592522f927d8c9291f612ade4948ab69db324a476c4d1b9252346a5c5c9291715271e49489c6834f24a40d3420d92520832094c92902510b0649482c0a0f324a483c51059252460a87dc9292ac1009e494802699c324a467050f59252589a6fcc9291bf143c64949624a1db24a491e50e9925258f2871c929298d3b564948ed4a1bf24a491a50dd9252541a86cc92929ad435e49494ba97f724a45fd4c73925231ca868c92926ed1f3e49487cea19f24a497750c992524b1a863c92925c9430e49492f4a0e724a483950179252483a7e9c929218d3e964948fd29f3f24a487140c9925203224a4c9291f4900de4948036918324a47cf4889918e491a38bc8d1118d14de49485b3236e425c29c8359246a12640de85f082c724a43aa85b30a6e058a38ac38d12921c5438b88c10c31220e444923e8fa7079c9e4416f8b1605bc8059017110605ac959416f82de1f4c9754a1b8f62575437d46c992521fac90c8a1a897700c425d41638a62425a047c9292aee058c92483fb0d320c9c36486931fa61244047924295ef091457b806ca17342e41939576a1731a741fd80690d26182c8bb50b5a4921cc42bf83fb00d20c9c2ba50ad8af61b4434c923721493e3e39b89291f1d42ae49485ad266a14c485250a98a6649ba853c6dd2a6d42962d68790a13f0d5c3718792a13715fc89c50998b5a17b284ac2ff2b0d424e494807b1d5200dc7cf839f873e209a6efc0d124b519463288ddea10f0da41ca507f9ede3cbc3198f7c8aaf103c2ab4ff38a423fca83dc227194941de3558404a0e31a7c34850678af649fa832c57d24d5418e22283baa09b154c0ac504b8e861abc5bf493f8a4224fa820c58b28f51ece28f87b29d3f54ec74f503d8aa23f0a7fec74716fd311e62385f71ff940e62c0922ca06b16042f5503386961cc49245027848e0cc2811c4ad18693fb61f38f9a9f2b492c80a86fa9c871abc37ccf950df133f639e948d09aa2ada53cc41111a926ae4d58a789487290c0b681691cc5290e00381671c8528965158a250b2e290a5c3ce5502e63b7a5bdc07d29412dbe5bd8b8716dd04360c684ef2ce633f2008d64b002204327e8c17f03163b3a5e9c07517a531c62ea8c709e93114c1e04ed18886104423990ad01153a2e2a08e3d8b02138270ac36919812b363578acc99830184229908697f3532ca7b4be59a3613721ccc4c500920e6250ac589142a174c5f24a159d46175474549d59efa1bdc7a649118f26173247dc51f0a462aaa443c197037d210e7a484eb1d2d159e22486f708f10b1e06882c68abf039ca24455b89aa3f42298c7950bda221c2f54433863e1d6c9b042bd86aa2d24956879281e310cc905408d924627dc4948245011a0af4399872b0c0a182c928964701e252b48d186d10a621e44768948520e6517ca1342bd811a27dc122922b18c21b742af408d93ee277c1228b990ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207e91293eb242e0a247f845a79836148460c40fd93ce0fa4330936713d9016607e8059103e169c3a3876d11fe2314a568339108b19844f6924b136d207e33580fc875b1cec93d89f6822711c40d740fd80b2044c1d6833501fa2d9428f8b5681fb1d1c2fc8faf099a012c3b688f911a2489407e47b396c62d442908b54875b044c02c833521061d1c3b688f911a217e45708fad244a012c07ec7470eda23e444288f7067226b448e89e5093e0e2cb1a80fd0f55044e02c92c100b2044c1d685810a361d1c3b688f9117623dc3d984cc8227044c96080588227044c2c085450e8e1db447c88bb11ee2b843d9c175070e0b3494584e1250212bc4fb86c3a9de05be97b8d1a822727dc0b7805902263e242d3c33500b1044e3a38ae1070e0cd4a568339136626dc491921308e234ec2a4923d02262ff442241af928e453a0b7c9f70e7a05bc02c83ad0e7a05bc02c92c100b21d1c7d68ae100961db447c8335070e240445a88f7111a23fc462889b247a0ce44d989e7136e279433284a7224a162c7cd9215112207844c981af09ea037c36185a6875b0cd419c89b30a42279202cc3ad00b21e863a3876d11fe231433082e28d67317c39b42e385c60cf497a8b40875f1aa42c09268875b19ac02c416f8b024fd2054c5830a9a124c4f7843511ae11848a0405982de016491a89f704961d1c3b688f911a2221445d88f70bf248942669337070e012c1d683af13be2cd44a680a9166603dc2c184870d56127c1c584350f560f9c168921727d61e841448fc6875f1d1c5fb876c875b22143a38e75166a58d4599416f82de01620bac5f90c322e043d5416f8e8e16042a2817502de27da0bac4e1070e133491a416f8e8e16042a28105246a13349658387059e48f426c895325ee230202cc74700b21db447f88c502ea05bc0888661075a277c59a8b3316822cf424f833f1cee412c92589bd05a2207a1d6c2cf135a264c19e8e5313790b8e4dc8a0d249628220b7c05902ea1da42a483a9250205bc3538e292b9a0eb42c284af075e0c845cf9601206e4284a5b416f87524a043b48d3b0cc2264c1908beb0bfe1d1c3b688ff0f6223e4468816f1ed6390c5a041758e8e1db447c888511fe27fc76689f705c6277c59c8b3512a2253459d8b3325de2d0407c87b301ee17e424f86ab071623bc0ba82d1143624fc3cf86b50d6616443e849ff8a9227fc7148e27108a16141d189f70d5654045fed2f7075d27fe3a3876d120222d447c88bb1a7627fc5f5cbfd067a4db42908a0093ff38ec2fc937b070e4a040b78b39166a52b48208b3682df227c19e8a01094e280a02cc66b0e8e27fc351848917d604443b588f911763b3417189df16722cd459d8b3326f60e1c0b78175166e24fc2bf858900b210d2171c2e329d93b3644292350bf239d49798b389ceb0b3c19e88ef135a394e24f8a0097d715247138845227a12bc7ea805893ff1d1c7298beb02221dac47c888525de39d44ff92349ceb1d1ca76811125452fde47c82e391760b8c99b4beb8e8e1da42a4832117ee2fac9768bfc97ef49bc3a3876b1cea23e4480889b116a2fdc76682cf13be2ce459a8b3702ea4492976c2cf28da3b362fc88bb11de4dec24e935e9ca71d1c07a8e5302221dac47c8885246a02a44ffd2ed067a27fa729c9f704961d1c2a492fd0ed63b3447c813d1c9a102445d8e011ca648d4332932725f64dec99b822314e610549f352fd97d64bec5fecb390a422cd25f5cbfd0a422faa97dc7470bf225a47d752f785b60904198964700493b362a487470ed21dac47c88bb246a17e499b8619070e4a0419089691d9a277c59c8b35166e05ac90a50818ada067c84052f594e6492c59e52f396664a5c59a52ef81522cea976c76b11f22214441963517a12fde5eb8bfd17d64d3c5fb4a058a5a0e1c9bd92c093670ce44d949af935e2812972c33516a94b2e3b688f90bf21334477838725954b8e1208ed4a5b753ac59052d9866a26da96bc33513d92c361578b0ca5a70ac457a52cb893a4d0a964cfd515b94b1ea3095730e254b161048b3c989f08ac62752c1866a420a4b4c33d12d127264e4963b03ca2b52054cb35166202a45994a5394e6294c92352b786720cd44ee52b3941a0cf45a05235a9da2cea360cb35067a28021dcc5ff0d820ee431a46c38bfe1b0ca99412b805604aa8a8c75f22a11c56291871491231484448438188c20e0262fc72f2469156e9988c5e86ef0ddc2ad42c7852a0b1a68ec3091a390d3e1a786908b4f01842d3441b84fa106a779c2831de543d603d90f497ab030c5ea52b1808e55328ddc18323750e061c095d0a55b1144b36421184520842776c27d1dd943c663290f0a5531a7cb10529d88c256b2948c28d2905462e222918a836f060c0db52858456557a29dc7590a753b566328ed4a507064c80b4a13a2462e6249cc9390a46148450952358e6a48d4aba527fa056448c47f527786b20d5c863526d96ca0cd45f54b7d97fa0cd45be526b8d7e5062165c26b0595236e29788daa4c71d748554b638a46147c5b151eb8a7a333a640d1eb17dd293e3588c809327293c19e8992a4b7591c8118330a4ab4444ac55139829e03840a64e3ba27238ec50351eb866a2da2639c52f24c1313e13f956e9607230447ac54909b6152447a8d1a93e727cc58144b7868629c20b0c161096e) (q (ReplayFast.packedGroup 6 0x2164e18a9f010a29b2531cab9028d273e368919b0e2522b64569336939b27444e78ff31399294e196824f0f29293e7eb91de8dc31b8c37080c88597013c16547178d324c721f4c3e90e2d292e5838b0f0a3a2c4a520c5f722191c5e9b387172495131e24f851d098d22262fc9521111128c64a485f29437286c6124a27944e2eda4adc95b186d289e5df851d1785287e47d8abb156214745534a1b8a3a308a509ca41143e14745134a058966305a405c29f15e508962a68f70835f089440581ae94074aa4026831093ff0b043484315a11e0c5494a49ef8bee18da423c469108d26f6abe85930f6d268e195964706bd266623485cc932352fca5b498d818e2e721a6c34d187630e21c2c72d0e560e124c2c0b3016a1bc21a6cc45187a3102105c20b069925deb0f8272927f42c4633492d930a26444d1851d1331249e3a4882a87f30fe48d349238d5e293a105c20b18d2162c62c434d841631d217ac2f5069a31b42c58c5c92330dfc28a49138d3a1e12465c3f9228d223674e8f5f05da3cb228cc519026a143a18cc11f063239ea441c60b19e92116ac386572a7d20b635886fc903f161421e47ab94da298c5308b7514dd1e863998690887310e476e4785801a1a4235ac27f0d691c367738e4704aa3c6a35ac22b05770aec416806e8cf310549934675807a00ec003465d953e0fa455a45bf81a6126a2dac2970dd916c62c7890c8a6f3a8474e86f71d2d1436386830a89fb1d9c29c81271f1512a62ff86bf1462139431a448d8b0644543b0933906b604a21c4c3551c5d0b8e45d88d126f6443c9f542d38d621afc5e241af85421e4a0aacbb3066a2cba095d2b725b5006600c92b700324b6a07bc57b213103b638d84ca803300644bf405988e20c2c2ee947b0dfe55f4141818320a9007628f8882803327dc02c801d00321d1c3b688ff118a0ce419a88452959016607b80ed0d56007400c805902aa14e409587470eda23dc6288335295a41b45cc41558e8e1db447f876906720cd4a5689b313d6248450d86b50d5e148c26686ad132606bc1c5853d079611b41908f6f13aa33044768a4a81ef03b402c874701ee0062095c5830d563ea4af6915081ef0ce419a89ad13d626340aa401d93ee016407680f7003a006208bc07f00f609da00ec1170e8e1db447c83390e76465446889b3066a148c491865d132617fc935801d1731045e08b89ac81ef27dc02c80ed0d4603dc29c858327ea0b4c898848d1a62235c39485b5003657d40de8713223240fc095816481ef0164076801901ee26b49a387470eda23e4468833913660cd44f585230bf200745cc926b0cca4b5a07bc747127e055200ec75f0b7e2eec9c18388803327dc00e87a101da016400e80190b0614e435587470eda23fc91a84cd070e54048a88a13256500663a389af246a17e495986ab09c61da43b684cd1f5e23e447f8387009622ec44288d12246286c9128b990d5e264c0aa89ad0a460e2c29e83cb29720c84b148969075e3dbc4a68a731c4651540f080f70031055629984ab104d00764fb80ed02aa1cec8ca815500b203b43a38117135e26b4291876b11f223dc4688c5105c600745cc83af298212849ef952d0cea24621d7cb3700570cf4501401d8ed2045c3af865d0b7e2eec9c189930bfe0c841c4807d003a00ac03d892d0a1a041c27e43898d4641cc67091c70e260244356900104e90b8e2bf86a082ab016407686a30e8e4d1c0aa85392262123416988d7037616242d890730e261ab491a8b990f0a232c489415582aa01643a38769135e48d44d685230bf21dac7d688ff0a7a2314190896914e6199444689930ebe4e0c10482231e5d055602c918d01db03b44fb40fd8bfe1afc92340ed85c61d1c0aa876d11ee314447c88d100b203b429c838906720cd469d94ad20da2e643af90ab01f90e2633582e38e8e05543b688f901da016417188bb14090b8e4d68d3b0e8e1db447c88bb23ae4b02169d3470a6d05560aa8d3b05a648d4330866b0e8e1db447f88c505c50b4e4d687471aed055607680590a5a0e1c93383af246903b607689f682272b2413c40ed8496044c02c87471a7603b419c833513661db429188ff135a23140aa89eb0cc2264c33589b7249652b20aac7470eda23e446888bb123a185c2fc84cd266e25dc1c78389124d03b669d811300b21d1c3b489af0a4626b439e84ab123e055491a8c490752198444880f50206264c19085ff0eda23e441a88d101da0fa433c936715ca1ab45cc875f0f22556c8978f2b041219ac54b4155822626bc29189ad0a361d1c3b688f9099a0e1c9408d3b071222ec99b804b049625a4468889b13be253459b83e9103e12a40aa8fa6822727dc16987470f560cd44d98d3b022619aca5647ab84960b4c3d5805892ef14cc3a39281127f0e1c19a84cd21051eae7d088f911a21d1c19c83351a7638ec48e85f90f562b847d6853d070e012c1c49281124f279c1f48af1103d227e35493d885a71d1c3b588ff118a0b4c330866b05c522462be9632911b294c59e40ed966e25dc51e90ed01d90b4e4fb874705a648d43d5c9ad110634ea169c24b0e8e34ec71d8ae1070e48f43a38ae107123eb4025876b11f223442fc88f7111a0cf44a68b3707d2207c25482d30f5522363a38ae107123eb4025876b11f223442fc892713be280c44f83e90952) (ReplayFast.packedGroup 6 0xd647d186fb06820a944be81a7065d0d664fb86ad0d6e54dc4c9434796420bf619c89dc8057043c00c869d13ee00ac4818245126e468c1ac835707ea273a015c9f70a820ebc1a3833513ee15041d782fd021e0d1c9b680190e7a16142cd83411732242c2c6802a8b3709141fc951d12fa0cbc32c81a6868f525c3b688f718a22e6400c8347011a006459b8c4116410d1e00c808d16710bf61d7854113ee006417e8ed30eda23e448088b5068e2e64769876d11ee314419a8019005653442c693df187a242a1a3c89b110a52a400c808d16722ccc59b834713bd0ebe2a08019021e0ebc4fb4541821e00644fb8583048a4fd4a7a8729134512a612289a287ff162481943af8afe5384047438f8d5615fc1fd909b0e4e1c942b8920d0696067c36a82c1238e483a047c3fb00da2bdc398808e868f148c1a2ce231342059c938410f8c2e043a16bc2452a6e1b7c4d142138b1e288a087cd3b021e0cd40878019011b0ce4046410f821e0cf400c8213021e00740ef8b451cc2269c8538b3c8427043c00e81df00321e0419e902b1cc22cf447c88ff134e22ec3d882fd2a6e091431092210d5a1b7c1c3838d0616268c4d68b390e6a4d0a087c10f003a077c00c8a111cc2282485389f6821f1d0400e81df021e3ebc2fc897e821f00740ef8e610e821e048158faf11f223fc47b85f50e361c7445d883511361ec46288621070e0e34087833b05ca03d410990651d1631cc16b83450cca1e0481588f911360b5c4e6806d24560f9c356936916ea288a1a2c9d3145e01b41f3936885af27445158a2525ce01b2109c33b0bea272c50c869f048a48ac17e86cf0d5a28741a086fb06560a940e79166821f077c81588f9117618841c6838f070e240445a87411f5e17f42fd871b1cc22774490891d13da278c10989e905ae27942908b290b1e2bc44de8347068a043c82c42d7910631cc0e7920684270e344f18c3b03ed02f61d584e0814708245c4401d803a2e749608b9d246a007669d8b7705aa0b5c19a8339011a25fc10989e50e8a007405189b30a422b843b58387071e23e405e889b17322d640a890b31aed028e00e89ad0e7a023416a89f70b024fd41d78761222a1acc1aa8b5917c64e844798fbf2046028a1d7c01d135a1cf44fb858127ea4884046897f0bf20b545cc86b107fe279c2d58b9e84270b5c19a8339011a2ddc16a89f7173a084c4d98d3d09564dfc29783af16b22d24529894316b609041cd933f0c290ebe5cc83350672023416a9135173d0b5e5bb82d513ee0b5c3608745003a26b462c897f0bf212a44d7852115c21dac1c788f91202226c46888b5017a2e645ac8b4902a208d4859867f075e0f9c9d787e1185902f647b8c5111f22344290858f017a428c4ce93af06824a7c90b44a9803a26b439e89f723220b542c0854127ea12a45cc87610d660d545ac853117c623cc9d08fbf23da028a254c01d135a1cf44fb858127ea48842a0897f0bf21d1435886f907fe0ebc94083870b564dec57089931172314425443ff8b2e166a00ec74500390b5e4fb8b77042626bc38a89ad0956316416b8b9916b214bc4a188eb16b64cfa16bc97f05aa26bc38a89ad09561cf48c88741173e133430682d7070e306a109c9f716ee0ffc109897f17321d042668387071a14b44d644cb871a132a2d5c73d095a0b5c2ad43ff85aa0c44954925112fa509c633801f033a0594ade86d30b560ffc8db46c98ec2445436889030d9127364e889cd08e2275a529c3550ec20b54a338a5324c11ace39e84ad1a461aca305c60b1bf11b261ad86c90f212dde5bb8d3a9c4f1adc4574b77803227dc34f9427048a316415289ad071a4e144c995d92bba0bf45cc86ad16ee48826eec5530a2d35de4f3923d13c534f64f1871513c11be62fc88c7119222ec46888e70df24dea698c51f155133d690583e487731d3c1dc4c69845631a21c0c73107010fe630883f8873f12bc1cf46c98d4a1b22094d11f025131d6026909298db15ec2f94965851e2592047c08f217242d25e9c18517a531a6222955e92831d2c4a041a780fa069a633c0cd21e9317e0bd85c4926f0914a78893698bb32dc6c8822d1aad31669548b811406008c8328c4d0e62247a626c06d0da6100a61dc73d18753116a7385ca988354149ef8c3d86821ab4a8e4c3b8d3e4a3261cc1e715cd30de1588e24984b0e343104c1980fa02042ba4b9d8cc22e7210ec5b3212e190c10e48eb86aa0b543b088ea973b30645ce4c238ec20b545fec355274237747df48eb91e62c4c4754b9fa05623e447b897f2122264a5cecb99173e2e745fe4c1b895614cc5f24c1993ee2e7c5ce866b0ec20d545a4823d1f7d2ff65fe902a982f0d5448d4bfd91f223dc4688c5112fe2e64900899297ef58b4abf857297d7172ca7284690e252f1610b8784977f2fecae7441791fe1ec447c8871082d2ede1f0814f2272472a56fc33f067a2b7a5cfc019173e2edc5ddc73b21352ede00c833313ee1a6c302834f848a0d3a5cfc019173b0ccc4fb8b81a55201441884b63833e03225aac1bb037a0b025a8c14f029606540974417882e0c2c1f386ad24992c4e98c904695e702c48b44af18e8a4c424e7d073139d07760ee873695cb01fc03d80ad017234f20eec1dd11812a86a4e86e0952f0d748c34a6f81623132536caa129f9270e61a8b5b0a25))) (q (ReplayFast.packedGroup 6 0x2e56773868592e23c6a2f1cf2b139a107479787b910b61ef42278f331bea016c0678e4700e6034c76180d51e3e02c4225954f2b164d7442f84e309ca18ac7928f1b1e624e9c8bb878f0d0a12645f5441d889e3ccc0698ec3019e391c06a8f1f0bc62e5473583d708392e7e1938eb0972b1eec3e3825d23f9178e0c1818102fe3cc47928e9309f633fa20ecf290f7e200c3dc87e3089e3ccc6fa805b01a63b0c0678e4701aa3c7c20e844b13ae3cac2f184e309f63a4c54c81151d620364a4245e38bc633fc1038f251d620d8c8e0441d8f72216c3de807326ba217c7928f1b083a138c67f8f31145604d4749441d87764624aa783671e4e3cac20e8fe497170f8c7974aa1a35a37d2227c0d51e3e0a0c6fa805b019e391c01d807301a63b0c03587b9089e3cc422a8183116d113e06a80cf1c8e034c7618df5007601ac3de805b1e3e113c758817d2916114c4e6c3d91e51113e3dd87c70f72273479380d51e3e0a0c6fa805b019e391c01d807301a63b0c227935d116e3c940bf8e930916104caa38f2a8917022c12883271e35113e229844f1e523cac2459392939b035478f82831bea016c0678e47007601cc0698ec31ac20f44794845307ba01ac3dc87bb0f82216c9ae88b70f8e20bc792818302fa05fc7988eb11d2612ec773913b04b606ac6f682b68977034c0a780e9015a12ec271850b0a060eec1b38ab6897703a406980b1015a514c68e830f220a0de40e88fd7125215ac25d493190ee1ff42eb81b9056a50fa488d1c72485240e8648fe312211bc63788aa10dd9235e0c088b6891f537c24747858d3e25f412287330f0903b630f888b01d91fe679e8f570456383a1d8cb5b0ff223f2042c0851716235c2f5857b139a38c42f88ac9172a00743be90350dea173c383866b04f244dc33783d523960d3c6f98f111e1a3c5433a844b236102162f885eb11ae27345648b950af61df481a8707003a19ac13c91370cde472c1a783b11c8a39a477b808512620abc4814b8b91ae17ac2bd89cd1c6217c45648b95003a1df481a8b9f1762007437a85cf0cd644dc33783d523960d3c7c68def17163c2a5d8c5f10bd6235c4e68ac9172a1df45d84b9f8b9e1394294889310b628acaa78b9f17631c1c13c4b9f8cd619bc1a78e8f1df927362f896450bd6235c5ca877d07ca06f423389f7022e41cc064829d13992e5638385eb0efa40d446b85f10cd646841d781f70cca372c4e683e508ce2d54b2281bd21be44725c5c675236124562c7891518d52e162b6956696ef116c71647438e86311a576c077233d232e2a985c291430cfc044434f869e56a21d8cb4d16ba2de49118b8c869f0d3c57688a115d10d3e5608aed16310b5e30283b10e76023c122922b00da232c76a8bfb183e4944b2382d7186a182a199c6a90c0a0914199834f00d22e025bac71509512cde4e78b3696c309c44fb4b3798122a4c1588afa84a709141294a138cea01aa49cc9391425286e50d8c1c96674b644dc4b298e6e3f5c07790fa961b018403c844b21112bde20a8af18f9a22043e48857210a0da408d8703072e18ac37a920895cf03841bc8ab695c71b54b1d8b3b03c62bea4f9c5150a2212cc8d7493f927e27cc62b4ae1a4a21ccc0364abfa47242aa557c72906611a9e35394b289531cec04786051c6609141d883f91daa2fec15192512c8e12a461a942a951f2cb4535c3351761298652193952865294e13081f694a310547dd811a84034c645e282009487110c2078472945f01dc9ac4a2b8fc6216c27784512c92505249fc9f3127d288e0cb819912cd28460618a10943b0dfc90c4a1987ca17ac232922e942302c4164426d84da0b0a4f1c9e314c22a3c1598aae93c7278c9698bee9413031c87e49ffab0e518413849e9a9f20cb24f3c295200d278e15a8b0c93b3252cab99006899f1d6c3bb4377899e0ddc1f249d79e52114479846f38d161bca4e7c9cf055e404a4e7ca6505662afa1d9c9cf07664d0a4e9ca431d56290c98f8e5e91db532c6259006822723b408942138b1a084a4e7c6a90c1207c431443b38e620ecc46049cda476123a4e4c46719e926f62c6900f20151c6e7eb871a935f32341e38d1a904b1d2441245458b0215148f388c1074213624d3d023004a511a04ec0210139150e3ad8542934718143c249a1a0624c341509006933b117c5c54937a38e4b8248ec6b7190919660e5865892072c1c07d89d88143028457148eb856a0abc57343fd87fa30e453543fd83ca07a453f42038eb61ce41018312878b0ff41cd83c491070b5438a8bfc90a7127c3a79352908f304419a8b948fc32e1469f8b5c8f474eec26c471b83b625da38ac2d506aa25f21bec4dd06fa0f9237cccd11e29169e5f485a68dbf059c85946d58c2e2722369d32312fd1b3e34c89fe8d67214c84346938d5609b400e467f80fe01ec13a465998964c543894615a8be5122306c07f1c3117f6423868e8bf70f6c32d45aba0162d822cdc3af156d150634e85c9213a29421d7c0352991016648088b511fe1ec447c8871244e0162087c3df07c61362015c019021e00ac4fb90a7034e1e8c4c941a78d3a0914188809301220fe403d8bfb1daa591c93b86e107ea1a4a015c10f003200ac0d3812a865f0914a13831107f201ec0498bfb1daa263463341a797321d1c3b688ff0f6227dc910824507f2) (q (ReplayFast.packedGroup 6 0x1ef442888810c9e1bd437b8f3322ee1bb4792867303024cbc64b8f1b0d163caa327c1b31e5a216c64a84e301963b0c0668f1f088a01846b08dd908f23cac2e782071d6201d40be935d273e217c7928f33172a3c6a05fc1b31e5a3cc405f85d11e5e095c27bc3db1e51095e05880b3016a06cc7968f310baa3b0c80b8e470ba23cbc12b84b9882a0f4a155c24b04b60944773864f1e35095e12b8f2b016202cc05a81b31e5a175476190171c8e01cc6fa805b01a23c7c22382ab0496096c1288ee71e3625c49148f330ce60a0c37b8ef321a616548ae887e855702c405980b503663cb42ea8ec3202e391c6fa803b00b6034478f85d11e5e111c46a87c90f9a42143de8881191e11d4155880d0b2232541e9c3e11e4d095e0d98f2d0baa3b0c0688f1f016202cc05a90171c8e37d4223836d0822095c53c87c90f8a4214428954f0b160faa12bc1b31e5a1044059824b04b609447738f1b245219cc1f6886b10a21ef443b8c8f056211d205fc1b31e5a3cc422383d31e5202fc72382571d8603446fa8f1f0076005c7958411183a3b4415393b0802f37d401d80d11e3e13dc0d98f2d088e005c23993b110f237b43e388d504960944342401781a23c7c6fa81b31e5a111c05a840d082a19047938f1b06ea4e8c2028673002e1934410401784a209f41ba806104724aac0e080171dce43ec25c86bd10be06240c68eb101d23a4a35ed085077613bc8f281311d25095e12b8df48c83103420a8fe506ea3c9a12bc4f703663cb4223803b0c9a1f2443d8473081a104420a8f2b1e4e0dd47f28f1b04ae05dc04344f783663cb42238df509ee3cac20888ad08e513de79984f71e3e37d40688ec300c206cc79686410d7a241c456c64d10f51af627b8f1f01a23b0c0c18df503663cb422380b50d761af45288f270c9a21ec45384730b4610342a993a28c9b1ef48d646419bea3b0c03981b31e5a46ec3dc91ac89ef06cc79685670ade21ea05fc3d31e52018479881b31e5a03340658f1f1d8613dc7958079017e3ccc14186f7218102fe795836d01963b0c0668f1f1bea01840d98f2d1e621ab432080bf1e4d190622380411486103c9d8887b10f231c4116885710d209f41cb88ad192d02fe795836d01963b0c0c180cd1e3e01840d98f2d088e02fc78d885f210a0eec27283e11e5d02fe0288f2b01963b0c0668f1f017e12ec1339438897737d46f691d31dcd02fe0c1806103663cb422387b90f7e1f0c05f8803110212ec23c44f781963b0c0c180cd1e3e01840d98f2d088e13dc3dc87c30f7a216c440885f0c9a11cc2b38f1b06ce10347f28f3289ef032c7618183019a3c7c03081b31e5a111c6b084f708e611e42b3840d0dea3ccc3208f1b10be2e7c842864c8c833f94902864116a52e7e8758df48c9b06cc79680cd1e3e159c799844708e610349c584790dea032c76181831bea02d40588d610776236427184ef0c563a4c90289851e361e0467788550b46154ca6784030e6e00cc3b0812e89ef032c7618df503663cb443d90851822033478f8df503663cb405a8d6105020a0c13e8f251e663c6c345864d080a0d9c5a988d90f1a18ac27b464d819a3c7c13e8f1b05063ccc3268df487a706cc7968f31088e30b45cf8f2b06f60f4c72380cd1bea3c7c141827d140a3ccc78d887b1fca1ef4326c091084e25c47938ded03f10f4e1e987c90adf1ef455043d39e6230b46fa8b9f1e5606cc79684470ade3c7c06883d28adf0dec141827d140a3ccc78d887b1fca1ef42068c8f054e23521e9cb9f1e5602940d98f2d088e358476191ad0f721efc3e188a3100622042398479081a105428b8f270aa616842d184e30d7a560c1e98f330c9a3cbc2b7954b02d23ac25cfc1b31e5a111c61c887b10f21ef44348b9f1e3e033461dcaa11c8d2e7e0d98f2d050209f47928f1b183e50cc2aa8b9e987306cc7968473081e307a616c1b31e5a3cc4223848b1c8e03340658f1f185a281479583d514863c9a616cdf51d8606cc6088f2c940b06cc7968473081a2812608c05b10f621dc3de91bb000601aa502c51703663cb46b084790ace1bd479986432716560c5028984891706cc7968f31088e01cc2458e9300ba063445b87d910ee22a4239840d082a10447938f2b0a2e154c2d084e717fb0f4c797448b80e606cc7968f31088e02d405980ad17fa3b0caf58df500b630447e080631d623c946fa803b1e3e06cc79691ad0f761f1c2458415183f0f547934c1d9bea00ec02d8f1f00e606cc796844708223b44239825110ee3c6c7e080631d620c9c7924bfd80e606cc7968f3118222ff48dd4c118f722a825fec05b1be92fbe7358be997c63caa5cac68b0646397431d93a689770ab40dc41b3819e391c6fa803b036601aa227d4371e3510761ea8f2883671eec3e387b910b620746fa80cf1c8e00ec0698ec301aa3c7c6b0841d036602940538183030205f40bf8f311e4a3ac474983272a8e3c6c2458f2b256a104c7738f2709760f4479441b38f7e200c3dd87c70f721fbc6fa80d31d86033c72380d51e3e113c7358173036629741b18f1b1e4a0c9c2f1d1491d61113e20e8f2f0f761f1c3dc885b089e3ccc6fa80cf1c8e00ec0698ec301aa3c7c05885e307b23ca41ef8f2718f63cc45f18087227629741258b9497c705a475880e328392f16a428eb097634c9c3d4824b04a2) (ReplayFast.packedGroup 6 0x184794406383663cb40018f31088e029c06680cb1bea3c7c761805b0baa076416c8f2506c60a040db87fd00c647a44bc42d98306347427182ab8b4222a440281b483b306cc79680031e62032c76185d51bea3a4c33e88010ffa1ef45159513183e3ca2001c0a703663cb400181d91d86142c1558f271bea544c02087b90f761efc3f787c710060b64758850122e246fc0da8e470b9e03345378f1f0aa60d8c0ac8f2501be141a280c2ab1e4e06cc0ec8df52a261f0c44087bf1006029c0018ec30a163cb42808e47019a3c7c3278a6f0b9e159c0dc8f3306c61fdc792464f8a02391c0ec8ec305b23ac40b38e6b014e0394155923d1d510b661558f27036637d4a8987b910a2029c79680b101de0594a4282d88a030aac79381b303b237d4a8987b910a23b0c0538f2d016205a42808eb11e5603bc0b2863b8aa650ca285c18102fe3c94283cd1d1d250aae0ec82ab07c20532280c17310d5107e2758688861f341c75842ab814e000c05880eb05aa04ba0ecc30f1e4e02b405a80b3219e3c7c05890171c8e37d4053872f0e6a06cc7968d61235a1ee440e82ab081a10447958375170a400c7588673083e23c40b68e6b01ca015401b8ab703b23b9c9558f1a883f029c056825b1dce015c5fd430f815a02d405990cf1e3e02c480b8e471bea029c397873503663cb46b08415061e3ac48da932702da092c12d8e6b1dce03940298ab722ae0d9c30b93d4861f02c405980b5202e391c0d98f2d082a02b48678f1f1bea056c99342d98aa6107a0adc0a70e661cbc39a8d6104a2056a001c0a703663cb427180031e4e37d4a8987b90f86216c3f188511102325479484f90a123cbc74982d915323c9475895fd01de39ac1878ec30977108c2a9856d083f50cc795430f8bae290ca428f2a800706cc7968003040b111420e415babde3c6a001c4e3014e06cc796800302b63cbc27c84fb1e523a4c6fa8acf1fba08120adc51b0006138c05381b31e5a37d40ad8ec30bae0c3c749830901d614248f18f2900aa2b3c4048525097a041a187c1b31e5a146c0ad8ec30bae05fca1882d989c60814053415b89c6029c05a80b10166405c72391ad0f72216c3f1815b1d26081654c83251d61056e27180a70e6606cc79680b50612142479490632a9e4fb488c83671e560c8ca2582048007138c05387330e5e1cd40d98f2d016a02cc0568d611e4a000c723815b1d86433c6fa8f1f050205c40c3818b1d623a4c2848f29235a1ee442d90632a9e0d9c7958b851652103425d41719bea00ec03980a72aba37b40e792b882b73c946fa81810006391c03980a703663cb402d803b02b63cbc2eb806b0f721efc45b8803050e34341948eb0800706cc79680cd019637d478f8ec306c606040ad8f2f20d202fc001893082b713e435e8f28817f175cac440a783663cb405f815b1e5e37d40b88e47019a032c78f8ec30bae029c79382d90a020c3c20f806b1e4a1efc1b181812b1d14066b08449088a110c7998f291e56140428384272719107e16c81711c8e029c793805102b63cbc6fa80cb1d8606cc79685d7019a3c7c05f8d61061e01ac8d887c30dea1bdc4408f3308e645dc20693050c750c3e16c84e3014e3c9c0b88e4701963b0c6fa80bf03663cb40568d61007a00fc7358ee70c9e3ca43448e930a16140c57342d9814e3c9c0ad8f2f1bea05c472380cb1d8606cc79685d7019a3c7c02d80bf016202b46b0864f1e52111420f8f3305061bdc2b382d9236221dc7498003007a00fc9ae88b728a639ac7738f2502fa03841878eb106f22adc2b58024883f06cc796864f1e5211140b88e4702b63cbc6fa80cb1d86033478f80bf083e01ac038800312621f14792493180b606049ae8930883f06cc79681711c8e056c79780cb1d86175c0668f1f017e1efc40187c5083e3c923e2c0b50f1e1fdc636809e8c9f307c053c15b1e5e37d40b88e4701963b0c0d98f2d0bae033478f80bf0c9e544c3df87c3100622042b38a431e663cac1bd8a05014e06e41b18f250f1e4fb4a208643238505c64b88f2702e202b405a80bf01661f1476190cf1e3e37d40d98f2d235a4c9c3dc87c30496096c128885111023b9c78d90d324523ccc339868b192e3caa4b8c171015a02d405f80b30f8a3b0c8678f1f1bea0aae155932684bb110c7954171815a02d405f80b30f8a3b0c8678f1f1bea06cc796840d082210547958f2706ea2e14758825d02e223c2456cd610efd1f166fa803b02b63cbc05f81b31e5a175c03587bb0f7e1f0c3e388031102343475888ad1e4e25c420684110f8925c60d98f2d0162502c04484731cd6110c5f448ad9bea056c797803b00d61f0c44087bb0f8e06cc79685d7017e02c420a91711486502c5f7486b97c639aa3d4c1690aa612e60128eb082b71a1472383db1e5202fc6fa815b097202b405a80b31d86433c78f91ad0f761f1c12e88d489773c7c77384bb216e1ea225cc6851c8e06cc25c8f2c82b7391c6fa803b03663cb4222864d0d7a1f243f9880110d621ec3768f2702b611cc686840d082221fe75887c5ab3a3caa0adc1b31e5a173c53785530f8a1044795856d1d6205a40be815a8f8b02c4a058089197a2fba376c17723691af627184fb0d123a4a342c0bf07b60f4c327c0cb1d86033478f8df503663cb4794844500c202d4059804123ea01ac31587b90f86)))) (q (q (ReplayFast.packedGroup 6 0x60c7968447027e3cbc2e882871e4e000c6fa805b0552241c23986f5081a482c7238073007646b405f87b9062646ea154c18310f621f460887bd100646b403891970372391c1548ee721163c7a143c13f1e5e3cb41438f310ba2111c6fa8395aa261f0c440832908e50e4eb308df485a3544c6fa4287800604fc1688ec302623a4c7968df52a261ee43f1885109763ac454c905d09c60b9c14342d1870e04fc7978f2d02e235842eb83931d26068c6fa83e52a263f8423285090f721efc2a985cb10a246044018a611f860b44795892d1d620decac185691a1a3f6c723804d21ad0e4e084813f0352053209fc13f09ed0b462328207033e3cac31d85c4827f0f8409a8e93027e3b0c7968df50d1213bc79884450a7a000c79380412a260da48fa87b90f761ef43f186ed1c8e0b44758824f040e41ac8a183c285a31a2427684f102fe016c03a80df20ba1e7c168860111de443441f95f705e50ca6001840d082a0aaa189c27b055a0b2478f430986da2c34ac58cbd07da09ec35d85530ce63ccca2695b285b32b3c20f8fdd1d862a642118eb083eb04c476141718a923cbc0b88f2d03ea0b64793928107ca37d4a8987c311020c245218f2b2b06145c321840d1e66112423943098bae17447618f3108ca3f2216cc5491e5e05c479684bd00060e8c1cd83d51bea3ca415382ab8786391a153d1ad0f7e1f0c4018881055613942758f311d2604c476185d71a1a462c7588411170a3caa0fac1710a9207d4794918d09c63cbc79684bd00060f0c72382a71e4e0e6c6fa82ab959e06dc7ee88091e5614942eb85d11d863cc45c28eb102622a6474942a7992a011c20a86b283eb463425e800307aa37d479392810082544c28b83c30f763cac6f0880703e90a1ea7d89908367544c207836b278e1eea0b8c3df1e4e05c4795836b036612f400183c31c8e011c209839510b21f0c5504171971606cc001845709360f7c25e851b2502100ca67851706ce1364794828709c613ac0b88e92850f10c47238f291e4e1c146fa8f33235a114c3dc885b2311095e2048e46836706cc4e641f586d60e520d9c5491e5e103425e81b31d860e8c793882725020da425586491e6211f42e2817b034a067c0d183131d623a4c06f84eb022a1f943f68807112e0e4c0158526836715240d9842d23b9076627581b7ac1e46b20d9cf2f1e4e209c94084ab1f96108c0988f311d623a4c2738e8d18f505c60988ec30c92486c798415b853a3c6a0abc29708c6449a072d1a10b3502b6b288088814f04e474940a58892111c79990dd1e6101de20a8700802f10442394003802e391c6fa80cd1e3e000c79880a51d8606cc7968077014e3c6a03bc05b03061754223807704fa33bc42f90c110061ef40dc82b500e1029e00b8e471bea016c0668f1f00063cc40528ec3030606cc79685d5088e029c399872f0e6a3584af783231d623c9403a9052802f000c79880a51d86060c0d98f2d0baa111c056847310fa200c0da80e51cd602947618017016205a425c40ad83663cb420a80ad1e4d03960d98f2d00063cc40528ec30baa111c021817303b23c9c05692df011102b600b81b31e5a02d4206841127463caa052c0031e6202d405880b3202e03447238f1f014a39ac05687f301ca056c758818902da03740ab40e5815a1f2405880b3016a405c7238df50076005c0d98f2d22fe29e40458f271e5610349d140ad816202cc05a90170ade391a052c0b1016602d480b8e471bea00ec00b80031e62029c397873503663cb40568d6101ca108c7588189014a05c40e78ab706ce07ec0fa86170c4e092c793841522fe28ec1cb4171816202cc05a90171c8e01cc6fa803b01a23c7c0d98f2d00063cc42238ded1dce323caae825b0f760a0c13e87c71e663c6c53c808b0c823caa052c0d11e3e02c405980b5202e391c6fa81b31e5a014c02a8ded1dce3c9c647825b00c742dc8bf40178006029c39a81b31e5a154c00b80631d6215cc3be857f014a391c0b4816d1d8639ac0688f1f02e2014c02a8ded1dce09e4793825b082a297a0b8c0a70aa6005c0318eb1014a391c0b68e6b01ca000ca1a8106814b000c053855300c650d4758801701963b0c0b38e6b01ca3aa2031c1b31e5a000c7988447014e0c947928329031e3c6c0318e47019a032c6fa8f1f1d8633bc2ea83632b1d018e05383251e4a0ca478d80031e62063c0d98f2d088e37d402d864d265d005e0d98f2d00063cc422380631c8e06dc76180d11bea3c7c00b85d11e5e029409c8e9304ae567c0b88eb084af00ec02d80730fe6417c3de87cb0156323c153808682e3034478f8df502b623c2052c00304ae3ca479881b31e5a174479780a7031206340c78eb11d263c9418492a6802f06dc76180d100c6391c0018f3102e202942458c1d1e52005c795417183663cb40018f31088e018c72381b71d8637d40688f1f0556076479380a70b42138c1438e931a3a3c941408170855700ec45388a510aa1ef43e3887d191e021c1588478836f018c72381b31e5a000c7988447014e17540c181b71e4a0b6474981d91e4e0aac143c0031e6213bc2738bfd1e51076620a92df22e106de0018f31030606cc79685d500c6391c0da80031e62060c0d98f2d0baa01cc22387fd100a228c44085a3120e11cc3c087830dea104479995031e561a2c143848b116e) (q (ReplayFast.packedGroup 6 0x34340c18eb1170a3cc20dbcf2d1bea46d41e94189800239ac27184ff12ae3a4a0adcdf51dce3c7c6f693fc82b3000473581730baa022209ac0011cd605b406e87b90f761fbc3e38159000239ac0b680030312061c7988f2508c24344861813481c3000473581671e5e03846fa4101800239ac3f9914881c30004735817d22de3cb431f8f270b8e154c68340bf8aa6171a012c3d5004902960008e6b034606640cf8e931d863ac40b3867c804b15340124079aa264384521407380f2110c2078fb6804b000473580251d26036c7938f2f1bea544c3dd87dd208a0cf4080402580123c9c79685cf000637d4a8987c31102290c795808106f6117cac191270c86199479984490ace11cc78f840d05220b0caee84048013053c000c00104ae002479380251d26038405f8f2d0652056c6fa80a500e5056e2c081310be502fe05f89cc804b02fc794802502470f6479640259bea00940718eb1017e3ca40048f271ac20814a8984490f723ccc3f1865309c62a62012c109004a095c0a6402580123c9c12b8001000635840128f310332179c2f08f2d065237d405282051c8e112483583c31e6609bc7f18ea90f4631d2012c0251d62095c79780010b9e139c7dc87ed1fba225c3df8525097a37d48d680739d52391a012c05d00123c9c12b8f2f004a3cc4273818d024637d40398f2d088e0812039c00904ae108c9408df50aa602fc794800308b22dec083827b0002173c02680531c8e3b9c03991ad0f722dcc40e8455256a056c799412384ae04240a640258212095c0cf9485004a3cac2a9814d00123c9c00085cf0bce298479640bf8012095c79780010b9e02fc25e858109b2039c0918e9309d65634449885b0fc628acaa78a991e622f147954123800202fc0048257250212f479385cf000604c45ad8ec31d6237d4020806b0f761efc4038803210e343420682aa817f02fc000825d090e3cb205fc2571e5e002479380030786391c05f8f2b0826048c7498df5256246b40db87b909ca21440988f31197a3b0c0d187a8824702fc795844b00060f0c72380091e4e104c023836904ae3cbc00085cf09d6462471c885d10c2154c4038fdd10120e5c54c85291d6200ac0918024817f000c1e18e4704ba3cb41db82571e5e00042e780bf1d2613ac14389d70bce3b0c15395d71d610a9e6d68d0c817f095c79780091e4e37d48d687b910b631ec7989547017d0a1e12b8f2f00123c9c00085cf09d646244308fdd10122a642948eb1003a038ca24425d80123c9c22282051be9002612b8f2f0002173c00183d51e5201840048f2d17be391c039825d1e56112c6fa91ad036e1ee43df84e309ca13ac4018f311d26116c2f381a31d8626446868eb100fa03248bd827b11ae3c9212ec25700123cb46fa8bdf1c8e0f5479480551e5e46b43dc87bf0fc6200c404825d097a041c07080e31d263ac42758a9884bb095c79780010b9e56342928e9309ca03840988f31290a0daa004c3d51e52000c12e887b0f7a00247958c3b084e0f0a12ec3d51e520a1c16c82571e5e111402a80010b9e37d412e82a708e6391c795840d235a0ed43df88031012189c00e852909ca13ac7988e93170a04c41b5ceb11a1a3b0a16cc44506ea3cac004887b054f00042e7825d083e11ca004c2571e5e00042e790850f7a553c27284eb1e623a4c6fa8131235a3b0c0048e46850f095c001828700660dd41cf8f2b2416391c20880a51be90a1e25e8f29000637d4143887b0f7a46b472383a307850a1e12b8f2f088a00042e7825d08e6391c20682a6814b46b43e188810f7e200c3dd87c70002173c23984470892110c7988f331e5652140408bb11d623c7c68680a51d8509765ef8f2d00060f0c00085cf02e1095e2a68000840b00042e7839483eb46f40da4171881a109c12e8472811346b404487bf1e62200caa4413f87ba3cba09acf1b14ba3c7a05fceb10002173c8d687bf100634340fa40178f661f82000c0bf0002000c00b84210785005e6fa8e4700e6000405f8457002e3c9c001805b235a1ee43de885b07c60f647978f2918f63cc409a849b0e161c443828f1f1e660a0c2299089231205ec27184eb20f22fac749835b026252da09ad1ad0f761f1c00b8f27008e10344509326817f02fc09f81351e5d04fe05f8df5002e3c9c795836b00020f64794844b027e391c8d68413036e1ee427184e510a23cc41f5845b0346507a09fc04d02e2439c05fcf2b002e3c9c0008e9307c60f647978f291bea13ac02092dc802f0f7c000cf2d027e3cbc00085d71d8604c47498f2d027e3cbc00085d71d8602fc79883bb1e5213ac6fa82d9159e154c7ee8a991d6215b47958e39036e103412b4001850e3c9c796801702623a4c10282871e4e04fc797800109d61072000c2871e4e01540b883bb1e5200040c289611d61107e2088e4687770a1c60f4001827e3cbc796800106261ee40358df48627216c3f183bb002a045200bcf2d1d8602fc79882871e4e04fc7978df50012391c8d68089029a1f0c0d1888117c63cac22180168013000c03d906b078610342138f2b00f2110c239887b10f21ef4434806b00e2465c0048ee707da422c13393651e3e3e944988f24811300ec8d687bb0f7e1f1c401808925a23434206887e817f3cb409f8f2f050e3c9c05f8ec302623a4c6fa841d031a0004515910a817f) (ReplayFast.packedGroup 6 0x2b24723408980123b0c09c800a80ef11a43c794c480173ca400a8f2b000239ac6fa803d25ba37d40058e931e52138c27784eb1e623cbc0048ec30bca06640008e6b007a00547958f2906da112c1f18f2d00d61ee43e1885b10a22204ac58cbd07da11d4357855323263cca005c0011cd63a4c00a8f2b1e52112c0058f2d00ee3c9c6fa808909d62e2a044c04923e2462203bce9300163cb479480771c8e37d400a8f2b07ba0764797407780162f7c796407589d601ac18987b88017103400a8f2b00123b0c208840f1c8e2b247934009801201dc79685d5002a3cac00580891e4d002e20e80770016391c0048f2d0baa0054795800306da025479383e11e5e1394831908510f601d204ac0151e56002403b8f2d0baa022603c8df480ef01dc00483d91e5213945c540779bea000473580771e4e012400a8f2b0012113403587b90f7e216c40491891e520f5c79785d3258501de09f80770012060c0008e6b0ba637d401e81f480ef0004735817317be391a03ac1712415010e02d95188013010c0d480088087010c798400b800239ac0b9800a80870f6c79480151e56000473583e10a9a010c27184fb2a9e0264749404387c63c9c00a8f2b07b63ca41b6844b1e5a103c6fa951323ea1ee43e187bd0c56216c428888128660fb438185530dea1abc2e18f330f1611a462f8308804b45ac2e14015802a391c0218ec3000239ac0b980890015005603b80431d86009479380011cd6000c0448f2d002a0314220845f08c2118c7948f31012a3ccc0c185d5036a059c04b8eb11bea007ca8991f5055205943dc89070aa6228c35b85a2802b022479680431d8600947938015000239ac04d807509c613e427d8f291d2611148c480999fbe545203ac09b00863b0c0008e6b00ea3ca428b93930aa63ac46838df480eb37d40128f270136010c76180011cd6544c3dc87ef00ea173c10385e280eb022479680251e4e544c3df8803088a018404d80431d8602040008e6b00060294064827b00ea3ac42b68b850b9a101c01183830dc248ac04c407580ea05f40b390568137010c76180891e5a00047358f31030617548998095804a3c9c1c9880081130f8c00a4043802a0f8c00a8f2d09ee00540538445002a010c04480251e4e37d4a8987b90fc61ef402d8003282a3cc42f28207041a3ac413d8075030a4222044c0011cd6036c0534043804a3c9c02187b905a1010e27180251e4e005442d87e3192a3ca427c81891e6100961f08015802a00947984015808600547238077885610a44564043802a391c001809b000239ac03b8f2708c2010c75880151c8e000c12580890046013c20190031bea3b9c2a986731a0e3b0c106827b047e3c6c0e282392cc22082044c0151c8e000c04b4077802a391c0018d61262658e493a957e808700547238081000600947988461033e0324a428031003e00cc0778097012a26c44be842b047a3e9414a937122cd005679780011cd6010c00a8ec302e600940058f3108ae01dc758856d0b8e3c9c26295471d26036c5ed917d0b9e1034a1782070ebe376a03bc0151d860004735817300163cbc06e817d02021f7c8af80e11e4e1ffc2e387f1209900567978081000239ac6fa91ad002a3ac40b6863f026a002c05f8f26802b37d479780891e5246b43df88090f76201c3dc885b07ce005479880011cd615b403b85c71f963c9c27184c506d24624a2a85270732114c3a1408987ce00547988df5000202247589547029502261bd80011cd605b412e4077800239ac0bc800a804b0f9c00acf2f1e5602040008e6b1bea00f402d8003002a3cb42e8844700d646c43dc87bf0f86216c3f1886710122204aaa84731d26103405680891e4e131463d85251e52138c06085172b0619cc2a9926f0c56190c03b8f33019209ecabd859d004a262445b40ad9146216c22385d11e56117c2318f291e6613947a486310d6e418c29486bb0eda167c1b78fc10ab9022679780151e5a17446fa8447000239ac01e806b0f862204239840d2746154c6fa8f2f1e5a0004735803d00d61ee4451885b0ba2111c8d883d51e52139483183c10b42167c1b8818f104901de0008e6b032a066c1878ec2802b37d41ef8f2f000239ac01e8f2700d61ee442d8c7b1399002e0058f1f1bea01dc04480570c4e23c41258251089d002e057824b1bea01dc0448057000239ac05680dd1d6201f406d8e930016036400a8f2d0086000c8d991ad081a10443de8f2b06ea43645c281cd1e623c6c22381591d86055c1638f331e4a063c5764089802a0224057c8f11be902b603b8015000239ac0218df5236646b4478840d0f76092c82280ff097a022431381fc8113092c041800302b6502438640779e5a3c9c8da8df4802b3cb40008e6b008606dc79780891e4e13148b880770f92005405740898dea3cb40008e6b008602247958411088602b2044c1b71e5e1bd479680011cd6010c0448f310ba2111c12b4089836e3cbc79682051d86175c0448df4840b08141b98df504bb02040008e6b008646b48d9840d0a2e2e142a981351d6108160db8f2f0dea3cb40008e6b0086020c7948445015a10342088f2b01020dd41028ec304ba2e14acd8eb10aa637d409a8a1284bb3cb479484451e5e1bd479885d104af46c46fa4205888a00047358043015a1044795840d0bae11ac43e8803036a))) (q (ReplayFast.packedGroup 6 0x4d1c2114037977e00da0adc39b0a5e0f5491f815b078a4634082842b00fe10a2215c52f247e0e6c8c681051a360904214d3ed27c234aa1e2c4ab123e463492b877d022e25dc193832304824dcc01b415b8a5e0f5491f839b075212ac48f873d02b61d8c1ce88db1fae04842ad8fd90b9210ac99e415b8a5e0f5491f8105078a10a499e90a902b510a61d484ab123e10a4215d2f703f510a608184d707360ea4255873d26622adc3ac93f50ce10f1629783d507360ea4255895528ca143c39783c50d863e4c33843c582420e6c255891f21520a1ea7783c5006d056e4c685c8820b3234093810502b60b54096876709561cf41ce83c7149d041664683d5231a14cc09382d50ece12ac39e926109b204143be811712ee0a1c0ed8d1a880f495c639877d0756045c01b415b82b60b549bf860909561d9c62483a90a5e4d0c20388910266487405b89ae82b70b549bf86090956056a211c1fb15c904b616a812c88431a4470d8694825b10849bf86050c261a7c3b384ab0e7a31cc09683ab03f6045c7c74421a6fe184430994ef1a35107e01f8624825b04b43b3853d07aa546a0adc15b204910763039476880f198460b44058a7a56fa201c5870a5e0f921fbc05707c90fce676877e87db2bdc8bf43eb83961a1a1e9ce111e7e08ac7ac43c5839e07343878fe886eb138c512858f06e90f06311919c8777174c37c43b38446031caab43a387b247821cfd58728c209ca1ccc7390eaa28721cbc66723850e56120832a83e707cc53b424f8266093c9a440ef81de2e4a1c9cad704f10e267ce945d10250dee2598c3481db079c1c682e5106e20e445f80ec802b0dec00a8b6486f7079c1c942df859e1d4441e88ab1cb20bdc31c849d02121c22008c209059e1d442fb946f117220f445582f305ee18dc54e818b051e1ae400842dd8062007c7fd90e283e70cf44dd41758e5e25f20b7d0c31db1002e1c4837b0032002c07b9115134e2d62005c16f13ee0e241bd851b001619ac16e81f103e61aa44ca854480171d143b688f9117638ec4bf933703be002a0b7c38906f6160428d80a90e8240ac47c88f7117625fc1ca926d099a05d499b838705be4a049458e3d12b238d4257816e872b0e2400c837b0b02146c16e839503e207cc8c88b0281533c045f9400b803246441bd851b00160074054848d072d02a6355897f06f62e643a0927f099a48841c380ff01510e261cc83892c220e6628f89ac872f19546114111866a04421cace3506764ca21c9c1e316150dee1bd961107130cf41c1c33514010dee290949a86eb162c51b437392663f3a1b7d0df01921e4c14a871286d710e4ad34333852e279a194c95d1bfd0c4e302907113462614247430fa66e25fa184c6df22490bee4558a9c85af2dd416b42dd9c562e7216cc4a70b2e56e4516890f1176226c2ab93d285a30cf453941b3a93a06ca0bcc17923b10b1e02f8a2e857b516c4ff42b387520eca155c4af07890aa64c586ce812b068c04a40a98d4602a2153c51f0d2d0a1e25a891884cf15ec5fb425f85f62c4a12ec33512d1095e2ff8852847f0cd45ff420d867a24d20cac173032908168bd952283fb2e444bf41f58682548a0ecc755110506de19080be836b0c44a13909f19f906ce0708332835b2b1c0568acc83570bdc41e88b8832b4f4c45d88e51172314435b94a302ba28b49ff903b0df503de07b854d24c503de0ca854d01ed06561c48194832f4b347f74195832a065c0d58195266a1b648a94197a15a16b42bd8197214906ae0ca90ad0b5a15ec3ca81978e5a2b742b84195832a16b40cb89670ce1065e0de93350af6065c151878d0449065e0cb8357214a1cb499a81aa832b16b42bd81950a9a2afa0cad3350b5a065485287970e5a065c0de8357035703242a6899e832b19ac39d857b08c61a0c2bd95fb0b5a544437180190bdd0626206801c82f303fc9644173915e4a4c9e940fd8d7e03f4a8f8a2082e30b5447941659332440438941619df23c0a0adc73b0c0505665698a7114b607a4545415784be2b0c58d81e3171d04fe1a78d4a826b06ac0d68b3882471dfc394832a8203326c6519613196d03fe4fb86a30afe040407f81610d421dfc9a3801b024609e41398091047a3f8c8e38712824703fc351857f0efe1a849a3808f02c204045338123047a099c488412380361ca49a386a304ea0cac0488fa50e2611fc8bd8019174503fe08086a30afe15b41f981230efe1ca400d94e7065a0cc48648091092203fa091c10107ee0fcc2b680810d4600c400f82dd21e2539c19890c920e6024413c857f0d42517a080c57f1832023c56e857f0d4621ba07fc6a304ea09e4970824121f503be595820914fd0386302806d03e207ccb118401006d036e2fc82bc817f082400040af979e2f1c3578bca815b000c56340a79c0608ac7a840a5aa52380a04dd2e517c1026635782b51f2902562818c1281130acc1588a7280f30ad44da401594ee079456d400b8b060072004c2230eba4e72001c6b70d622b12000c003183e002479780011cd637d401e8003002a3cac26281b3024500261ed800380063ca400a8f2b000239ac6fa803d25b9000e0048ec30016065400181bf1e52022479784e51e62002476180151e56112c2e785e71e5a37d40048ec3002a3cac0008e6b007a01e40358f270f862204239840d0822) (q (ReplayFast.packedGroup 6 0x18a43b581df11f2221444d830906ea58d47f58049089e3fcc7cd846f27590dd61c189e48613240445a88f91136221400c949d0dea0cf41ba844f06120cfc16b8ada869700243b0893506960cf43aa80090ec200643ae8845064226fc000434b80562df215fc72b0e5e0e7a088c72b0e5a0d2c3c59248801300443aa800916ba0444910842d057e1a943aa87610eba211c1f8875f16d617dc4398b4d09124b1c1908000857f19ac5c641118eaa1d843ae884700120fc45408b5d0ebe2dac596893500221cac0888ae905620afc5a683a5113a239c37d86ad08521a741a5868f1fda2de21d2ca810562211c45e88171192518c117924b171a077c1d2897e857f0ac415f8c37171a23944738885102e23247f5822f24960e1c0ef8e2082230024395872f022225fc1cfc97d0f1a48aa088c75515021d744238761165a02645a14009885a04443aa8761001106de16788cf11de234c463936724961972004ca6b0012529a088c1110eaa06dc3358c42836f04443aa875d108e00443b0875f0e7e0e7c5e68c5b059e127c0db8c910bfe1c8444594a5099106de3aa8761179a47e43ae8847108a06da1cfc66b0221002637a8008822304443aa8a3e82230e7c08887550eba211c3af87d3132e127ca4c439f8eaa1d8453541118eaa529a008c7610eba1d7c3aa80170ade30ac0888847144e0e7c4ad8011143d0e7e3aa875f0ec20444513875d108e166c1cf81f1044206dc50f439f8b361aa43aa875f0ec20444513875d108e287c190839f017d166e3aa85ef02231d7c3aa8111002d15be3af87610ade00ac3358aa28adf166c2b7875f0eaa161a2cdc75f0eaa0cd400b4587935a14745f8456f8eaa15bc3358c6e8adf026c3aa875f18a6127c3b08bc30eba211c00b87d3157515a62d38a1a8abb18cc7b64375ac6a47fc2d54117a68a46843498116828b58c4a24814484270dd45128213145102de05b80bb0b950d463b083508ab714bc53943f1965a0824540417981fe05e456e8b5307e2539c9a68bc083fb23dc62888f911a2264c0fe8b988aaf39348e28b7b037e460c4f444ed867a005a17dc29d130e1bca0d5cbed066a2d9a008c2cf0ea2082400881e729fe42340d588b909da0bea2a2c5c12212571a12bcb0f04ae2c7a297d2c5164114b6591820916cd0d761ad876101925374670435186ba480c4b642dd80320b7210ad04904290876297876d0e8a08743b8800b0a5a0d42297c3510ee20874005876d0e8a0cec19a871515e914b638a8e3486a31db481587450152087610e810513ed08763b8821d06a251a449a4351867a0cd470e421d8a5a08741a8452d982e0d468158b9884370b541a8821b1f0d0f1639e8fd725d2401426e4043878a010a292c3c520ad147e1e28e148a330f146604517878a2592288c3c50fad142e1e285a48a0f0f149ae4505878a4e7a281c3c52bed14061e28ef289ff0f143d244f9878a557227bc3c527e513c61e2941a899b0f143d344cb878a43ba25dc3c50f3512e61e287d881570f1405544b5878a1f42253c3c5116d12661e2882889230f14484443988723682247c4690f1e027a246cc63043d122e2db890281db0e340f380ed0e3a1c7c30f8681099511fe6068bdd17cd11f6444897e88eb185413c44738c2e4d1a235ca230b721dd42f8444fa9e62922226c4c119e50946128825504b635ca128cd4704a2352221cc4c119d910c6173821085370a6c03f90d122b100263ae8755108e1d8439587230e5a0c8405f82bd28b6002411080b30042025c3538670885b1d542f7442b867a24e2214c6af1735108e148832a88431a9c5ce41aba53208240d5437388b62d8a0cac3c503290cbe24c86a501220dca0d3c1a7065d10760d985048627091416b8312878b0f14495833d12a10f1619a83c4880f0d9415b4151a42a3e6c0a883e715c1100e12589f6878b0ce449040b980fe020405c80bb231d0ea62c095fb020a056a1c2d12104e50aae1b289b8849f432c13c4243888611e20adcba3029300ac71d4103868627e2079c52f231a03cc296946718e648f43be814902b6040c33f824325ee306a121c77d078e10741d782790862100a081c4ab123e4634b0c80f328ce1df408288110556090c1e583c70a5e31cc91e814902b6040c00c82dd0eb219bc98d824f132a00da16ec321108e378454f80bf17690aae1ec82438486463429780f318e648f40a4815b020612ac296891f05562d6c38893010176116c28c8385006d0aae255918d01e6090c297923d0a5a144428a845b0ebe18f42e442438a5e03cc1f2415ba25a145c1f24149895603cc91e8c73123e463409081490cd607ec5014121806a04820a4c14901e648f4297918d0956056c0908be482b703cc296852f231a0f1c6398fb10556519c1f2843126023f9a0a4c07d01022b82090c69f0c260482079c0f30d3e1cf43bf918d01e60e6c1d484ab123e15f45c0869f03f60744090c243084103ce0ad839b0956247c971815b073612ac0798c65184103ce1e2839b075203cc918934715c903ce1e2839b075212ac29781050e7a1df426b8117080e048499f82dd01e61d648e2814881e7048408b84ab123e46344bb852f020a08f40798a63266609e40a490731f790f160ad839b075212ac48f892f1da9056e1ea918d0a5e056c4a1875f07360ea4255891f0a2a04845ad8037005a) (ReplayFast.packedGroup 6 0x13145af4215836e1cf46588caf07c632dc1068c9d0266326c26289ac841b1ceca2f873d09d61304a248c9a836f06dc6cc81ff80ae006c39d873d0ef207dc1d791fb076a10bc12741b780361cec39287230e721cf41d78d851956010433883d907c618ac6cd8da1036e000432d822b2b0a4a143dc844b10b6416c6ce945520de138c6ba8a1f090e3f920dbd12b1dd636920c4c22b04fe4b3cac24161808200fc6a7401babda006a0a2ccad23ea369a091caa312b5006e1d2877b06960514149801b0a9a28c200dc1450526436c39c83a50ef61cec3bc801b0ce227dc67e86450496204410c8161036e0c4c242805703fe4184091416193ee0a4c67e90db02c20fc40c441ff999a367c65586791b31062612581df0e722e8c3bd87790312007421f83e119b24c9c65b401b803627da0dbcd2d1a96328c6aa8cc51ab60c0c17f805b235a340c6a687bd02fe140a0a2c739074a1cec39e829521b607fc0048145041a1bd400d870706b642fc1a78d5b05ce34b46518d55198a11240db803b1aae175c8d8420d874a0a540ff87230ef608940a2873d0e72058439d867113ee33f4315824b041a08546518cc51aae13b4478421587e2105a106c1ff0e460e940a2820d0e520d54932420d8e7a002439c83212cb600046a582292955051639e873902c21cec394945f06262d241958321028907fe14a90db074a058439d873913ee092c00d8671059233f43158c8b2356083418982151942596c6528cb9196a329c0c182e700be111c14281fe842b1ceca2f873908320b1c6d18d6f1b02085466d44198e72367c6b58d7d19ae085619081c7050a46b41738214858f0b1c4a785d507c2330c33c8d36858f111c39e893501360b1ca9a8cc2858f016c0c182c70a4a23c4663828519910b1e39e80fb2892339c6748a13058e1ee2106c29513ee006c1648c8b02c246ac67e824b21b60e9420c8d2d194635646aa8cc50baa08344784419852a27dc00d82c919161ce439d86710c5633f450481610e4a1c8c1f884170bf60c443774417a92632dc2188d6c852b1ca414a8422874b0e9414a82930e5210141ad801b1bbe0caa202c7230e5243da1f8c73b0e721cf400b8a1f148e079c5518c54874b3ffc00d8fbc836f1cec39c81f7069e04fc6518d2d028204ec0db43838e761ce41c1439f8e52539c6d1438385ea00ac49f437590ca12e2197cd6d1b5e2fd46ab428b8e4e101211dd1c9023104fe39d873903ee04fa0b0c32f0e721cf40b08375047600245474161865e0d6c00d877902c21c94393829519fa2044605911923d508ee197835b003628243bc899504960d2c39c832102c21c8c6cb83750c8e1e4c88b816f2a1a3e7c36e8d3319fa367c0c0965b1022333402d800100760a2c17683cb1a86342c6ce84fb04760f921bac32f06b6006c50481610e5225f43bd87250ef2048cac3949518150d6e1a5873906421cec39e81f71a960d3c571815900124f840ab83431b2d0d2e8b28a10865f058439383cb0809058639d873902c219c2189c73b14a50b8617086bf0d5e3222185cc7d124631fa170c91d19050afe3e18881120d058615f816100360b82184cca5196218cc65d42e18e761ce40fb83212cb600046a5822913690afe0b0801b0ef61cec39487271f0e07dc14a94e320a242fc29e95bf07aa24dc12fc739003a17ba0b0c53d0526006c111825f02c106de681953919c905863949571239e494a06dc2b5105902e605c83128093058478240098092002430b80da8013002471d415b86720b42004c9f7001201243358019036e220a024c76902b605c402440e1836226da024c9f70c0a108434d949d0e76012425480e112e906de33081b682b705c40ad41b7836e036e00c821d11f223444bf80db1c7506de0a481718e2a27da088c2db204d01264fb80490e2a044402480f700120d545ea87932b6619140b841118cd64d1c352804906b600243f586c9222a03dc83980c918f20cbc36b801d261a01661aa81708093052400c90a7108a012400c90a7108a1da41908001011a156a024c3350ed20c84a75833d132602fc4dc400980120afc4fb40118a9a0f92004c7550ec200640ad81110022508c004401192fe1d5400480f70ebe26043ae88470ec21cfc0088b2d16f22d341f48a80802317fc07b81b714d500264d68761001200ac008873f00920c243b78901116a0b8402c8935169634d42ee405980121d8401582e116fa00243b0802b05c20cf4184873f00221dbc024830b13f623dc41e82cf2af20cd402c430b866a2f5a170c73f00220024184876f00921d843af82e1126a006469d8901116a51ec2ee818308e223fc3d888f9110a21c41858e250d5a55f41418947249a253459a83e7096a4a5c20c808920f90b8602480090e7e0044184876f11ee20f447c88850ec200643af872f0696132407d833506760b844fe83752af2016420e8af886eb0cd44b98059174d0d2e5ce81df093e47fc26195f9066a105c5e843098ec20024015875f06960c2424f83750cd632021bac75f093e49b21a5c95f24410c2600880090ec200ac19a87610ebe2e9444284c901f6281c3358a0c80931d84004802b1c760124088c66b244101263b08009005638ec39f801100121dbc47c88850ec200640888049070e42bc227404986961d8400480190d3a04442068673005600443af873f0e56))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac03f8027194635146aa8c690dee35443218d5a821b04340a28ca3045635120a2c22d20f5043600d8ca91a9208a46af4083ac3618ac39d8739010601fc00d91f9021a32a46a48d5f0422474c1a787470f722dfc82d93b6821b18ac37b810d194635146ad8c690c863542086c73b0e721cf41a7800902ae3e8c63b8281088e063c27b8ca5007e13e2041c07f004e006c65a8d6b1b1e355411586cd2c1501fe39d873900fe19c201ec01b0e761de40e5803c80ff192c4fb8083004e01fc65a864519761bdc910407f8106009c39d805b028a36fc3228dc50dee47e41168d9b1aa201fc1f590bb021a36cc6698da91a2210540c58500828b191412580830c56009c39d8181031205146de80410236217443287c70f8645fcac88cdd07d6356a0a2c445010618ac0a291f51b31051639c8321088a0bfc1818799088a051437b8283088a016c0c585170a22140428c851f0f5a36ec44a840d06ce36d42308d250d8d06266e98eeb1b6d060600d877900fe09e4139904f030235546e3803f24aa56420c0c1811ab6373401f9591222243ca0c0d58705061bdc8fc822d1aa6352c3d69095060635340c58d02810718ac013801b0ef2363c654864b0c8a362c6ca81890106332c4fb82732b0e361484a83031b0e3424147818b0a3e1eb40c08d888107006c6c781890ef2020c13c89f68313006c39d873900fe12141f581f71b1200e4665824b07d906068278d8c80ff015c2424061803609446658cc5049a3322013c3e3004e1c9439187290e721de4393806108b2115c22e845b090230cc347850f0f2201fc00582f507e2356203fc18900c2116c39187290e4e1c9422b8c3309021164287877908ba1a3c3c882250e721cf439d80271aae0c4c6e08dc91bae375401f822d0416183c1a6884f16de24fc99582a680c3009c39d873900c2355c1ec83130ce101860c48061004e08541ec83df009601fc0c0831b0531060600d806b0f72216c82d81811a9235446a2829504564a441518d5a8303006c0c08d8b1abe36241b48229058d0606116960b030235941b4958b28aa31ec1de8d6909c635bc2298081036e35c203fc02700c2062410a83d907be012c14c807f03a6418418d806b0f72216c6cd8d9923ea515463d845309c6368c0db8da48637034c868429980361de413989f6852b35446a783692b16515463d83bd1aa6138c6ac845301023f4c0db8d5a842b18acb0d41898e721cec0c4862b0ce106261ec8cb107be32bc0138ca3196e006c65480610e761c943918739031232944b782a3042a089ca104215a8aa562c63d8a47196632e424a81a520f10626030873919560bfc19041818036362cb058d6680c30f8cb0d862b004e006c39c873d07b201846a48ca31aa235346ab805b07be0a040258d4f06d203a46ac806b0f72216c82d958b28aa0ef46a984e309d6114c6818d5b0c8a3514115818920de287c1738d47090e1a2c94e40e9831e11441ba8c7a80c30f64b0d862b00361c8c3938313042a32a46568cb107be018465783690302089c65286450f2632ec22983bd210a03a465c850f031e1e0c1f885cf2559060610a83df195e586c1ec8cb1003632a4189862b004e11b439d87250e461cf48fc81810cb632940ff960b102a219463d958b28aa32e465984eb09d2291c0408c9d090e12542f381a319421b947fb89c108fd060665883df195e0da40308cad0c561c8c39386450f2632ec22983bd210a03a465c850f0f06139455940e9803632a4282845b004e1dec39e87790302062c0c38ca1193a327c0698fb30bce03a42b6849b02023aa421e421587b2586c315801b007e0a546c58da9045a0a0403787b90f82416c417960b1ace19146e2841b042a35e46e1807f05323f4c69c831b13ed0a561ef803f00b6586c1ec83130c56006c1a58da71b120a04116806f0f72216c82d82951b76582c6b286451b7a114c7a48507148e179c69b4295831e0a521a5c03f0c56006c1b4834b06aa08a46af86451b2a114c8f94355807e18ac00d806f0f72216c82d83bd058e114c6af86451b290d2e1b4803f0c5611b439187390e7a08b48fc806f0f72216c82d8c7b2b160ef41df845309d613a452384951fee0b1c1a586450f2634c4568434b8e4a1c8c32d8d631ad235bc68280810bce068c3728d2f06c62a6a189c62b003632dc6c88dc107be00fc1168db900de0da43dc885b20b60ef42298dd70c8a35b4163c1c327650a5622884f885271304675422580361ce46c88d9300160bd20b0c1611b2908560c7845509f107fe6578cb1194639046524161803636246c58d491c82357a025c161195e012c651402783fe009a0dbc77b05460694518848e804f0f640138214821b006c39d877903960c0cac3803da2ce07da013c73b0e720f8c338803d021218ac39d81f7234206dc00d8779044a051c01381cb22ce561c14c82e71fa6577c0868292804f04240a380d30e4a1c8c39487390cb6117401394c2852737543ed8cfa844b1ceca2f873d289100f639d945f0e7a512439c873b036e19c4315803d19e2337c0208321003633ac17383030312339a01ec7390e7606dc338862b07c6006c39e8727007a4cfc68b8d111a1e34240a384c5098259742f38a1f1856026c15a85210b0d00f601e801b16220b9c18182251aca06246c44225807a006c1738303044a35b40c48d90844b) (q (ReplayFast.packedGroup 6 0x63402e83d707ba32c465784ef08a246244308fdd29aa596464d407f995632e402e877b0e7a04ec09b8133196e32842f68c9b0ba6130404d84e5098a32c41e88cae80bb017403f800b00361de438986f50ef61c9c054805b0236345468c8d17088e0f6c1f08d111a1e544c3dc87c310b6220464a890708f237643818d010b1616446898415089e129c2318cbf0ae609ec941411b8152002c37a811b07c204ec09c8d991b46367c69982bf2a25046e054800b00fe1bd46e78da11baa111c09b8133129e33e423c90e1257d02a602e807f193a11dc65b408580161bd400d8d8f195200a46c6405d82121c8c393934900fe002c00d87790e261cec04281f722560174054873929322daa054c1090d5a1cec39187290e7a00240548c57205e0d044be831d003102a608486ad0e7a002408d902f0151046e391872906820c74015405d8036002c3bc87130e7602141d7818103ee092c895807f0d5a1bd439c873d00ba374465c8d931b8635bc13f8445045631a4418811b0c5e05144398aa682371cec39e80090e8a1dac47c88bb18ee2aa43ea8ac280bb01740c684ef02350606233916c8237002c37a801b1b7e362c6588d67088e09fc1158498810b01fc005801b0ef21c4c356873b0e721cf408d8085021a191498c847b04e606041a7800902ae1edc2778d8b045a32c20c0cd5909de3542042c01b0ef21c4c35686f50ef61ce439e8665028a02145538a81108e1d3c2fb8873153e060438b8acb05c6231c4f78635077213bc6e88d931ab209fc0f4883083031ce4332801b0e761de4389877b15a206046ea8d5907c20d3c8a182fb04e5060639c859701fe2ad2042c01b0ef21c4c3568665028a1cf40048bad0ed623fc4628085154a2aa42fb87b709de18d2042c01b0cca1de4389801d010a006c39e8009175a1dac47c88850ef21c4c356877b0e72100c3d58feb04e60e1c17d9142810b153404241458e76251208dc00b0cca07cc00d800b00ba01fc3bc8713021a4c6423d827301060f8408d8d551ab235246a38d511a9e0634223885f210a325208dc73b0029020e00d8c5c80ff146c391872700fe0424289873d0ef617ac39c842b002d01fe03f877b0a3617ac005801b0ef21c4c39d8d151ba2020c67b84c109c613946df866508ce0f3cb0983af1aa9020e0998d9e80ff1dec28d85eb023632e403f887d1006020a08dc11b028a174403f887b10fa1ef44019513257e06040c18189027a04cc680418999c604dc66f4183830606e20c0c77b0e7a1de468583f31b3204c45db41459a321dec28d85eb0a361ca439c873d1b460c8409b830106063e1c4a793548237006c39c811b1b2634646d18321026e0c046a083631b61046e3bd851b0bd617444d940838e7a174404d8935193a32ac09b81331942326c0c180fb22dd01fe2e8844700161bd423c40638ef6446a013d4031a15002e03f801b2c3618ac031800b004e32a46b98d5f22aa41ba013c00b00c6586c315807f004e006c39d8779028a07dc8b381c10106046c6b591552c11046e3bc801b0e7607dc8b381c1004209d4a2f862b00e21ee482d96090301020e031877900361cec0a281f722ce070413a800b23f2586c315807f004e32d465286f72c1232ec40a864310ca0622005c0632c3618ac03f802700361cec39287390ef204340fb82750106065c65a8ca51956329c02f81b7023632c432183cb07b632ec3488cb70dee002c522411b870e32d41db844502360f94842813b0286217c64e817f194106de39d83af0e7a32bcaff83e1209e372c6588cb719661034ac5820d210a327443d8137231632820cbc77900361cec0fb91670382008413a945f045635ac0c0cd5d04fa092c315873b0e721cf40c08d652a261ee43e1881d10b6220411c811b0ce6359c32183cb07b635c46b686f721a6159c0058c43190e131c62d41818e7a0f548278d671ad243cc08388650302339a041c0630ef2006c39d807f021a07dc8b381c1004209d4a2f961b0c56009c39e8d8f195235cc6af80831b1251648278d8d21e6041c4328ceb03031f0c95f408380820a1439d81f704964662031c02700361cec04181f7039a431412591fb00ae018c6c78ca9199619e46c4406380c6020c0e691fb00ae1cec0fb824b218a01fc0138181045635ac66386791ac906060138083218a07348fd805700721cec0fb824b2c361ce465a8c99195e45fc20a87cd15e2220465890d30c8632ea031c083218a009c0e691fb00ae014c01c873b03ee092cb0d807f0e7247e40318181196a326465786f722fe105465d8af10c8632c20c0c1811ad6335c13f806f032e1f044179410830318ac37b81811aca36f463486431b65060631581f90f721eec42d87c7023645fc66e864319a5018e00d8d8f1952332c6c4806303f1020e00d81451a9201fc6af81c3195200fc0138d8f0e7204348fc961b0c561cf4041824b23a6084437587b90f76216c82d87fb041e4edc76e960d1ffa0b3c3218aa71b160be408d88d90ea6127c1b89042828b01fc08691f92c3618ac013801b0ef205140c08cb5194a1bdcb058cbb102a020c321886504f20626658958b02361fa20c0d61b00fe04348fc81450c56009c00d8779030235ac37b8d710106190c13c8d6723a61ee442d90f3023635a48278d648303586c03f810d23f2051401f862b2c16416c3dc9584828b) (ReplayFast.packedGroup 6 0x1c4c1ef849706e600f4004886d2be6596c1908041027e3614000824b189d00f6005801b0ef21c4c249801708b60f8c01680050e461c9ca7285c909c614542a9803d00ba018c6b98d831a523572031c00b00361de438983df005a018c6da8d8d1b9a35a411595aa80bb00146e0805d0899018e005801b0ef21c4c1ef802d06da553c42e886510d21f0c4828d951b7a35c40209584807b00b40028cb11966329c65d83090cee4c22016c73d0016018c249848900361cec39287230e721de401e8065001200b433281af1f3a211c01081cb18c209cc939806115de2c1c5828b1915d2292c167838d04ad00b6032803d0016018c24b80050e461c9c2a28665035e00b4405919a80cb002c0318493092e005c22d80050ef61c8c394872700e614f428a81a300ca203c87440738016124c00b845b0e52311201ec00b00c6124c24b801700361c94391877900e619941f193190d2200f4139809b130602a406181a50f2601fa054c35d29c9026e002828a80ff002c03184890926125c00b845b000a1dec3918727043e4e1c01a81a30ac61454012407380c61c140054063800a005c2c4800b0dea006c39d873d0ef21c4c332912b0d5a312c963931904e6008401a802f194635546a48d511a8e352c02d844504fa0c0c17f8d031a9a062c42f84cb0f7a10341da964c805f1cec39c873d00c5001600b85890016006c39d87390e7a1de4002866507b21c4c356802f22564c64651827300c70d3c004807e805f00141ed8cb707b232d400d877b0e521ce439e802f194217cc2eb80631382596c7c3935480c700141ed8cb707b232d40178ca10bae1dec2f9801b1952329413f805f00161de4389866507aa32bc00b8729034a01dc031944d091e32747fc83c702fe01cc659939301073f94198402f8016006c3bc83d90e2619941ea801708ca1dec39d8199005e0a8c03b901725c23f9c0fb825e80c7002c00d877907b21c4c3928665002e01dc4c582c10a12322c247402f880a596c002c3d9002e002c37a801b0ef21c4c33283db07aa00bc1e380051b7236446e7804100c6355c041959100521f046e4882f01d20b1403b8fd51afe445c17d40638036364400586650dea1cec3bc81f70cb2092c6278d6c800b00bc27183d50e761cf426080050082012c30a8cf0800b00bc27184c100160f5433287790e761cf403587b90fc600140fb945f0cb2092c054944900161bd400d8ceb1c2e339a002c005005e0f1c005801b0ef21c4c3568665002e162439d873900c603a403b8fd5222e0bec04d40e98016006c3bc87130d5a005c2c4873b0e721b44345809b84e60d3c03fcc7702ad018e002802f09c61304031801719ca340c54c95d71a3d001601784e30016006c3bc871307aa018c002912b0136012c8b9887a800b01fc43d87bd00d6002c002804a8137006c00583d50cca1de4389801708ca1bd439d87250e721cf4895931905421a545078273270e52c4004834f1aaa43546a7407f80161bd439d807f03ee092c00280a90136002c37a801b1b1e37646c640a980161bd400d80a8800b1de43bd84350982006c39d8039000a01043658d891b6e35946da8d0f19e21024221827f09e234da042c00b0dea006c04280a99b12313c6b2408580161bd4042809b989e35a46ec8d6a80ff012c086807f010a02a4086806f0f8220bc3dc905b0fc6002c37a8d131aa635a454c8eed262e349c6bd83271b5501fe00d804b021a002c37a8d891aca09fc6278337057500be00d800b07aa0f6c33287790e26018c00b84650e761ce439e818108f6560c01783af0096043403787c3110201fc50f801b0096043403787c31102002c3bc87130dea1dec2e7925d013602a41218db68153043403787c31102002c37a80851bb235ac6aa8259189d026e6898d692826454c6d5407f80161bd46dc8dcf1bb23722031c01708ca002c00d873b0e721cf43bc81a30a120f6438983db030211ec1d7802f0066043409782e700c6123c50f832e80c7018c8a9840480bb04cc6cd401780ba0f8c02e800b0912124c00b801b0e761c8c39c873d0e4e026c287807f0f2a02a4091856901da19941ef8a1f07e204c40748d891b0e362c6ca838d09ca1e0c61740e980b608ac0a28d671aca358c14080e8828b006c98c803d023a353c6a680e91aa104c600d8d931ab208ac6b79319007903b6005870500b902a602e800b0e0a375404d8dc108a201fc6d7818f00363644140801700b6017400586f51bae199428b80a90c6601046b684f9263200f4041407f8e4e1c8c04d850f00ba002c2418493092e01fc00b805b003603b43828791026237546c88dc11bae115414181451a2e13bc0c68375231105163bd872706024a942b9838282631cf439c892d22f60c82076c7270e46026c287800b00ba01fc00b80a90926006c39c873d07be287c1f88d890456353c85d8d6481530f7c6dc409b87b2017203fc05d0016368c03f8d3309260f8c6d085d307b236846d187230e4e366c28784e52bf101fe02e807f027236846d1813108721394af0407f9b46342c00b805d001601fc28d814d029612242048ccd235a1ee451595e080ff01741f18da0802f01743918727197201fc64e80a9196e144c27384c11936002c39d87390e7a124c2448123002e15a4655813d1942174c04d8c5301da23ea08dc33d0cf902a665c807f193a))) (q (ReplayFast.packedGroup 6 0x51a0bcc5f10b663f0c2358e09279e470c09f41658be216cc7e1846b060234741cc813e82c30324864924e819f160c3aa85e9019e10942ef87951706117485e8067952e019a0a2c54f0c1a03dc3aa91130b7216dc5ea90172bce032209fc66d07ca44dc47e91cb00cd04e618f8542800b00140bc4131800a4532094c0050765048e00283848223001438d410d800a2862072c00501c90406002860a81db00140ee40e9800a419a06bc005213502a60028ab6813f00147e2409d800a568204dc0052ab50216002948c810700149174081800a4fd203fc005205101de00281da80e700141bf4069800a09ba032c00506f1018e0028fd680c3001439b405d9d823a9c2aa8ebc80a348dc4fb404ba32245ec48d404781ea28f201ec0050efd00be2bf844e805b1adc37e40278a3a2502012c0052329006e16a8316802f00147d540118c2600c412382db022201a4387400b85ce0522002c01b0ef61de40058017000a19940088025004e124c29a93b90e260f9403b8c0316a9009e00b8025034a00bc005801b0ef2009c389845b092e43245574027802e00940d2802f001619943bd87290e4e11a43c78077289a44fc200957701050096394802f06590046394802f065a005c00580110926260c244849708b600bc00d877b0e761c9439c873d0ef21c9c0d2809f235243242e282a9001215dc2b180350642459c09f4011805e005c005801b0ef61de43938713002215dc012878f034a2662012c03d0ef61c9c01780110aee005c005801b0ef21c4c234802d0e521ce49df85c5004a068c1a8965b064236146cb8001004e34ca01ec77b0e4e00bc0088577002e002c00d87790e2611a400287231f9245042f286db07ca300c0944011802e002c00d87790e2611a401e80110db61e3c2de8047202e006c017802d000a1ce4202965b0642367c6c28d971a4200046cd8ccd0502061c11584451099011e00d800b00221de438980170f1e0204234803d0b7a1b6c064802d000a1bd439187290e72035c82783e524ca596c1908d991b0a365c3428d3300820d8c35a40118102002c00d87790e26005c008848f19163e92008c02f0016006c3bc8713000a00b433282fb007a0f9c35680170e761c9c02380112aee012c2f283e5070e413c1d382750d9604340308a6526d629a2025c00b0ef64efa023c0170016006c3bc802d0b121c8c394873917d6068c18e8321073d00466458017007a16bc005801b0ef21c4c0028081005e1c9c1608267002100f600b800b00361de438984690ef600f42e19141277d00f600b800b00361de4389802f0e521e3c196402f802e002c00d87230ef201f40cf802f08c215b401e820702ca124c38b893b06dd00f600b802f000a1c8c393853d2a8e1452017c017033e00b400285890016006c3bc803d008e014402e810d0096018c38983e50d5a3f8c03787c311020214125806500fe035c03984e30c1e00bc6a84073802e11a439e93030012050c09f4065808e018c005803d00a200b402e810d0096006c03787c3110202141258017033e1de43898fe3053a1dec21a800507ca01cc2718c8b00ca1c5c8d5407380161cec016810d0cca1ce429e81ab156229dc7328aac80cb02741244063801600f4028805d009600b40868047002e067c03e80050dea006c391845b092e124c24483730e0a271c13d879329ca138c0319451049655bc0b04063805a0434002800b0dea006c03f860f1b1635440398cd280bb002c01e8051008e005c0cf802d0dea006c39d8723218a07dc365824b0072014c031845b092e124c38283e3138e1e4ca7284e300ba313c6b684c119cd018e8628005002e002c00d87790e260f942348fe301ae018c38b853d2605018e00b800507ca04e4005801b0ef21c4c3bd90c5087a1c8c01686650e521ce403b831d05b9014601e83df0ef61cec39e877900ca00b40868387007a08d40058665002e006c39e877907be1c4c356846900a2018c004911c80a3002c00d877907be1c4c3568047005a043400280170b121bd40288d8b1ace354413f803f2ade092c01740518036002c1ef87170ce6005c0cf803d0ef21c4c7f1829d08d2011c1f0877b0e4a026c80b80510be603fc2a0409b805a043400b807f01520db404d40a9807600fc662409b889601bc30787b909c621449c4855307dd01fe016810d00161bd400d8d8d1ad2354c66a827f007e01ce12d956e80a3006c00583df0e2e19cc00b819f007a1de43898fe307c200b408680470ef61cec39e805115720ed42f98367235646bc271855300e6371c20f8d5280e7112c983954e808f00f400b819f00fa001400586f50ef61cec392873d0ef232c4659844b06da011c339868f0582125c65a92ff081a10442078c99195e01448628ab907c20ed42f98e090201011e01682350016199400b801b0ef61cec39e8779008e0e1c1ef87130d5a11a488e800900c60434032c3af218a10ec6e540638e761ce45658a551581011e0058739000a00b43328cb3002e1dec39e8779195e011c08681ff197611a4382911d086a32d4004840f153d011e00580051962006c39d8739218a07dc64c86cb0496011c8fb841300a61f245788c9b10ae32d461383e3196d00f600b800b0e4a199439487790d2a00f403b832a80bb006c1498d90807b005c0cf807d0016001401686650dea006c39c873d0ef2) (q (ReplayFast.packedGroup 6 0xb63a4802c81731a6c05c412783520eea090c3d5074503a625680e8822f01b47df408d866a0232080c751201103ee03681d880fb01f41b940e989560dda06ac62b035902b63c080ac819711c449a40918cf64a84943408f8d822acc1a18a8680db19bc002404b8b76113a002c005174500ae0028526804b0014294401d800a14aa00cc2e10615002e256844e8013561c110894b1dad0016025866b003227dc34f80910096527400282b300110016005804b000a00644fb8091003a03cc01288f9113606cc2278335067a4db40a88a00804b087452c876c803b012c00c89f70d3e0244004c0090171002e00c804b293a04044fb4005803227dc005801d00da00144f580d5244200940158b65025a03ec09380cb1c3d00ae002806d13ee03549108019001600745c7802b089e087448088b501d2001449a8d3524bd00960028b8f12c600945b2802b011e113a015c59703ea242a012c005171e258c096838f16ae0094015844e81ab001400e806d171e02445c4800b13ee00640fa88e080db19ac00e801913ee1a7c04880b8803b002c0b880188017001400580190c0a03544fb869f012206cc036844f07ce19ac05c809101aa0074a2d801913ee1a7c0088769001203cc19091db000224d41a4852c8017002c59240d593ee006400280d5022e258c04741179776006206ac01913ee113c06a949d020319ac16b40d5800a27ac028800916ae005c5c7802b805624d2049c093163a0ad457e4093855e0ac46074091800a198471d4059970e3a0a00cc0190cd6012a00cc019009600449108661173225fc7c289928033012c00c800913ee198402c8051003901660f882d5113e2fe402c404b800a38ea015c523203a240445a88f9113622141a2401f8f3a113a008c15b166500160158005003a087447c88bb002200144fb861703be0ebc30d86210bea0e1c025801f03f628d4626401fa47a048200dd065089d0046015821d11f222ec00881df000a26b46128d3a80230074002c0050056087447c801101ea097418340118122007c4fb801b012600ac3558617048a00440fd80d48123007c4fb801b0056185c04880d78d56091400891668123024403d86ab04c608141fa91a4803f007c015804b843a23e445d830e8037006c06b804b00a200244fb86ab173249fc4bf40d781ae27dc01580510012185c16a824506222b64b238b0080970014015821d11f222ec8fc81e7266e293200dc01b0912014400480050056087447c889b0c2e160c2bf844f003e543c1c3843707ce26b419e91cd042614f4093804b028d007e12e8004803700ac10e88f9000a1224970838704ba543a002c02b13ee185c002801b003d03fe8d08ae4803700144fb8101071e00ac07f89f7000a006c0968009126a050c5cc401b8056001407f89f70036113c49a821d11f2226c08b814383ea050a08bc15116d903fe0128005005627dc30b801f822e007a002c97f13ee1aac002922124fe52a400dc051001100160028b47001100160a2802b043a23e445d897f13ee4dec1c380ff126a0874355844f05aa00145cc81fd2a5a48cc2c68765135a0d042ac8585103e006c24e91430126137a0a2c01713ed040623989f6803f488410e88ff0f6223e445d89f7048a0b5456c89250662023c38a83f904a630d400f8101122617d430d81df228a0a9437d83591731050e10e88f718a23e8c81092330d5a0512082c571089d03ee30a801c819705240938163009614e40dd81bd09fa113c3b3821d0ed227dc5cc83a905aa26b451985891386559410e89f7022e4944196917b079a07f2025c04b02c605240938767019638fc10d8305043206fc29e918513e5032e0a482d500961d9c093814302c6155c1e589f28097058c0a4821d01f6471416a804b019603447f381fc81f704140b1814902c216249bc844f043a23e44428403133616344ed8aeb161203ec7114161820a052410e8901116a06a4201816515be058443a4165939627440b0c5230bb504160b18149024e1d9c2998105248a12ac0cc921d10c605820b1c1490ece0024299810509560f140b0d18d003905161ff844e827f27144fa40f79db63e42072c06303f501663b0805881ab2b6488340d3863e0882067c1e90111019e4fb80d50a9e3f0c09f806700f6033c034406780ce2e0c80380d501a6468409f83570dcd034e09f80671706177cafd4067827e019c2ef95fb01aa517c1d780f70eaa034c02980e50e6a0a1a069c0d50a9e019c2d985b928be23f4069814680cf034c2a7813f0e0a117406a8fc30eaa1e54a8885ed23aa1df412789950cda481c24a91b900cd034e2a7813f0e0a117406a8a230bce17a406995112226468432f86f0827f035433691a1027e153c06a866d075e05145c184670be21d548a98794828b16cc1cb413f8a9e0f9406a80570c4e035407b81fb039e517c1d7828681ab153c0a2816101aa034405887551f86510c54485f30b661604333816324320c7c09f41638b0216cc0198e0911fa051a0b0c14506664f320a2c7550c1a05141388e4f02c605840b2854f0a61059607b85b90915058624a9019028b153c7e181450efa09cc2c1860d019e11ac0b281610b6e27245c141658a9e3f0c3068145019e11ac2c185810cce03dc06585f10b6605e40b283b10c1a05142c185810a9e199c7e180cf019605e40a3416582ca) (ReplayFast.packedGroup 6 0x32246068019056a01e208cc00500ba3de4336800d1dfe15447e1805702ae008c333806d172e2e845a286af056a25fc03ccf4b0d3e04ba02ec00500ae008c2a88fc30cce01b40068eff2b0201747a581e728f1015e00280230aa23f0c333806d001a3bfc03c81e702a204647bc86e92b021a7c7a5822700ae00020a8c0050cda01b40068eff05862b8c4758f4a823300140368667001a3bfc011807903ce1b4c356869f1fea04640028667001a285a03cc005004615447e1866d0cce01b40068eff00ba3de400c807910962c5ca1380050cda01b403c800d1dfe212c58b869f0cce04bea1281198652000203cc0051ef219b4333806d001a3bfc35b8b89180a078c15a8b151e962824188922b2a3a1ccc633405d800a008c2a88fc30cda199c036800d1dfe1ba4ac08f4b044e2cdc000869f00af44a4ab981d70401008e0028551099e001498d80050aa23f0c8bc806d23f23dd4336866700ae4a9474e807900ba542c396811909ce13ac7bb8f6d23860f54011928b12c2052a08cc12f0d8206ac1a1882a80bb00142a88f7500ae4a9474e805d1eda039627581f280bb00142a88057254a199c3368f7500da47e47e191791d3a01e43bb872d136a0f5402e81110686249c346407995162a1c54684e709d62122006c0050cde020c002903d00f2003206ac06b25aa00aa03cd31b00090036002866d075e517c02b800d03364a9447e875b0aa201e47bb91c311960fdc0a880e480f300142a88f750cda0ebc03c84e51eda0f541e78f691bfe031c2208a0900824c347a5800116e2142c2ce917880f3001402b800d254a19b40ef81ab00f23d2c64080050d821d6c15a9179128a0b5418a4079800a19b41d79581262a28247bc8001079e1572006c0050cda01e4a2d80011d3a0ebc0fb80570aa23dd415c81fb039a07440068f77238642047b684eb01aa1ba434f85fc801b3d0c0008e9d0496063427380d50dd219cc34f900d001a20841519075111a046206ac1ab1ef241c40b6820901a905b605782d3177901e6002875b0aa20ae407281fb039625aa02bc0050cde19b402b8eff02da0b0c5718f4b139e01e41fe416d800a015c2a88fc30cce19bc0b68f432632000419481af1ef2091437441af800a3d0c2a88fc322f219bc3338245015905b600282350aa224f43bb4057800a19b48d083af28be07dc01b80050aa23dd475a8057009e014c6ff8f6902da18fc739419f806a065e5fd8394828b00140a2800b09b20e6c0798667072e560c08241398106264c002806d0272019c49a843306722d04590800512a629cc2a5806300a219b45988b3b0bee143435686af12fe02a47fa89a4815302a447a413982722e620cacb2516560574593416b8d6e065209cc0050cce0ce4002816b0cde19b407986c1168229cc59d8b3d0b6204e449a416b86722c84036816b02f3020c59e416b800a2d040288b310cda2cec4a680f30d82151c03186b705b2002c26c8387067e06520a7c0050eaa01b40da412f8e921d2c0d541139a3a0cc2088c9ad0d82147454840f79d423dfc2738f7c81e32ecc15a8bce81d71e0c7a740b39bce37f4052809789d606aa041c6670009018e4fb8005086619bc33385810b0a025c3b980630e6a12c426884d301e6020c0a3812f018a2bcc1be4083a38a16fc04183e4812f0014219866f0cda16042c280f30efa1ddc39680b309ae2d440a7945f0225018e07b80b30b0216143be816b00c6044c04b4063800a07ec3b98062812f001407980f7016616142c084d7086605ac04b811101e202c407581468223001407b80b308661df42c280f30b02135c0b5809704f2051c50880eb825e199c3b9919d17023fea04bc77d0e5e04440fd8113028e03ac09780b11422025c727416b8efa03dc059899507422fec05980050ee60f02059c4d92516209c26e80f700ba040c212877d01660e4a081c66d000902ce3888a6c80bb001426c814501ee0174336819f03f5017600284d90efa209c07b8977028a137494580f30cce19b433781030786102405980b1016a0f94a0f8ddd079e00ccacb8433296e1dcc03992a90646065c377805c8207001433784d90cce1df441380f712ee051494580f31c9e28445048ddf07ca507c1e780050066565c6ee866f0cda199c0798433296e1dcc03992a90646065c0d7805d80ba0cf44bf8103126a1b4c2c68ee502d63aea081cb2f172e2a0c5d083e9169d0176505810300b903de00280f30046458c3be866707561374029804d1c9e09dc337829121b628241e783e480bb017409380f71e32155475740bd8e6a496a054c549095e230468d80bc8037002c054801a820b002c0824171833e002c03140c38186407a0b1c1630d3a05e40b887310bf906ce0d28186803f16242c6801e835f540c3f38278835b06ac2cb91d08123239447188d118a202420d4c02f02c610d20b6ce511d6a05b4739419f80620b6c7f481cd2c8e565a079c0f313ed040e09f8199033e27ec51c8103140d067e0f38b32833324d44ef810313b902ee06280b5017626720cbc9672482045c061941e820b0514082418f8016051426d4179805e058c0bc41898aa617320c3c5530b91060e2b9844e82f315d422741718aee113a0b2c579089d058e1fd844e82c31594227415b8ac2113a0a8c56b089d05262d4844e828b15f422741438af6113a096c4b3089d)))) (q (q (ReplayFast.packedGroup 6 0x1e403b824b0cce098413593151cde39b40e382851bca19d48cc4079800a01dc7338667012a39c403c80ab1bca08a473680fb28c102ae0028e7101b619b405581e7168a0ce409f40ab800a19bc33395811d0e01dc33680aa81b7001433780770cce19b401d8781004e56040f38e870157006434f94251cda08a46f24079800a0254738866f00ee2b94333866d23f202ac8bc958100f23a1c35b8abc815700143378e71141201dc125800d0ee605bc1998e6319fa3794003817721fd025605580db012a45e206dc0050156399c03b824b0cce00343b98de5007e01bc3dc87bb0f8220743fd882f019a39b498c89d911da39bc17f8217255619cc08b40cd84fe440c76e40b1863e0012055c0051cce199c055800c812b00141528e670cce003404a80ab844e39b404fc31f0711025600280770cce19b433791f900f22af435b8e87284e1ba203cc03b004e09747334077800a19b433782c31ce207dc73389b5166e079c4758ae280c30cd4916403b800a151c03184e109b63a0c00683d51cfe0c7c01d84eb09ca396c04a8e8480770014028854700c6136c39687310e6a13841d586670076001c006831f00c239c46f2866f1d0603cc25e802b10121efc4f195a700d2399a030c07b25f2518416580ec807700140308e630a8e018c2708de500760f5473f8e83097a003409b806b1cb61efc275880900550186002854700c613846f2803b07aa39fc26d8e83097a003403587bf1012007401585d309d63a1472d831f012901662a58004804f0014006831f004e016445888b311921ec40308343013e0014337808316562c9c35b901a80c30014590866f168219b404f80831676389c59e4059800a01dc3ac805d009a016401389ad00c217642c4858d025a14fc2894077800a01740268059004e26b4030927900ee2c84360858f122a127c2ec88b1111e13cc27a82e9119e18b43338b3c80ef01e40134061800a027c336866f0106018426284bf1cb601e403b8b3c80f30d0c17e40778e922c845a0852f16760ba435b8a4080c306541a18b41167a057459d4027800a009c02e8061009a39e402c87590b9e01dc28d8781135a13147c083d5028e51944f994fa804f001402e8061009a39e403b866f0cda199c4d68027098a2d940d5815d16d101de002800d0eea3e0a02cc061009a01742e7800d026e26a409d8059016205ec0d1819b033227e403b85930156036c07c40779dc23a140b38eb880b3016403b8339000a19bc5a086672b722cf203bc005001a04ec2e781370212277c0cc89dd136e02543a683430f5e1e2473c80271c0a0b3426289e5065601e47c0875900ee4ae202cc0050b2616542c485cf001a04dc3c0813b033227e405580f901b603344e992a506f60164771866f199e261206dc78301b61f9c7cb40db8fce3b8a055c7830156195c77140ab800a163c2c685892c223e5c3ac812d1852143a030c005009a01743c0800d0682036c18081a128524f8414f8137135202ac952813b064a1d641bd80610bea037406f85950b2603e44db87f90ba603f207cc0f90ba606c43fc8a7281f33b2c7318ec51bd603e428540df9dc20f4c08c40dd800a003409d92a50b1214241f283870cda19bc33381952022243c45d86191c7502ae006878106024fb409b942905460a7c13d898d034243249f08109068202ac08980dd0b1240fc16687af164229c40ab89dc81bb0014096818302ca1df429d83310f424a22055c5cf0f0216340c38eb91dc23a1479f8f471f3205f40b3914901ba017c0e387f520be1b1405540db8682013402e89a9004e00142e78781001a0c7c9f688872c2214fc0a3404d8286048406d804d001a04f40a08133068203d402e89a9251e05440d2812f0ba6285406f8eaa82a300143c0800d063e0d041af93e1053e05444f286c114ee055e0d880fc82a30014096866f073a05444db89ed13be23a44f84151800a003418f815701be3aac0a88eb282af3a2474a81518362156a06fc18501bd050e0028121009a1e04006831f131a04f40a08133068203d402e85cf0b1a26a494781b3025f00147528ee11d724af40d881690d82395c3ac8fcd010a3aa2090c005009a003418f8781033a4f8419380e328923aa45b040db800a01343c0800d063e26349f6813d028204cc1a080f500ba250406d8ea31c1e3b7c0bf80df1d6e0c940718327033a431ca248ea91e8a4f8414f8f131caa09547ab836b1e79037e54c80df2199036e4de89ac813f12dc539404d800a003418f80db027a04cc333804d1d12003404f83891d89027e1768346809b0014006831f01b6199c099804d0012050c74a404d800a0174006831f01b626b40a085cf0cce19bc3368d351c12487c010805300aa013411083e5025e0e344c781210792027c3be840b034e27da04fc09f13ed050e1b0855a825f3cdc176819481b70014006813d063e3b3c097800501b619b402981f7075e07ec8d08196825f017408cc0e114e503f67628deb04563b2a06dce0500f30014783822d04523d4c79a866728c10176002800d126a0c7c03c805d000a0d1c3a68339011a26dc4bf80db2442198c07e899280f30d1c1a1805d800a26a4333855b167a19b43378b3b16824a540ae86d5071a005c69d40578d3a06a2011c1430bd50036002866d0cce01b40068eff0aa23f0c011805702ae01747bc811903ce) (q (ReplayFast.packedGroup 6 0x3ed470982c314220a940058df70006040c00680b102664f846f48e052a3a0bb40578019009a0b4c0f3801b1791019e67a8270800b019c002406f86660012035c669000901a64ec800480cb133c002405d8406001202acfc30009014e5c18004809f4c840024041a00e001201fc773000900ee3ad800480731d6400240338eae0012016c7550009009e3ba8004804b1ddc002400b800a0034333809e800f00140038003001a002c18f80050cce19b4337800d0ee61dd4099813d004e3c8479e8e951d8a2824161802d013a013c012803f00d61ee43dd87e30f8e00e401980d911be138c27583cf1e7100e675480050496199c00687730eea3924045808702d238248e58eb307ca3cdc1e7841306224d244d88f3a805b3c84073802d04da00f40319448805b1cd479082c3049628245088025007e01ac3dc87bb103a1f1c01c8f1d005a07146338311046e16d41448f408073092c13182651c9200f404381691d66565c0b0402d8e6a0caa013c0050cce19b4006877300b65184ae193190cae026c4a582231dea3a647ad827b007e3f4403587b9094e484422a8f5507023d62012cee928c23bd2005c0070006002c01280050452199c336866f001a1dcc3ba802701fe00ec077802d2b921bfc1c388e507ca22ec99b861b12fe17d434f8085007202ec02983af013a00dcaed8bfb079e591c1bd403992fe092c11495130f72207480682451ddd00b60518b24804f0b0c0fb8ef4804b001400582290cde001c910801b800a199c33686ff11ca20d41838a3d05ca0cd471b871d059a1c646028ba901f6303401680910682548c603400b800a199c336866f000e47e4005801b26ea0c1c8a5401b94fa29ec92c92988017002c3fd87bb23a5002e0e1803f001607b419d81ee8017070c01f825d03d6092c4da4007800a001c115800b007e070c03787bb0f821fec417866f0cda47e400d80cf0456033200dc1ed04962cda009c5510009002e002800d063e001400580070456000c00680130b9e019c8bc805d026604f403887bf0f82200c417866d00363a4408d8ebe8027002c00380130005006e13f81f70496440a009c00504560034036813323f21dd4336813d0c2a08ac03887bf10121ee482d87e304fe016c7898e911d7e504c0bf8f07094e006c2718115004a004c093960922321ae478b401d800a1d54025812d2691006e1b2811080170014003822b04fe016c001800d097a03cc2a38063001601c4099813d0f721efc2f9880900363c4c7488ebf003a00aca09817f024e13ac78384a7034a3c2c220941f0289006e0028007045619b403691f90036092c04481e9166d006e003822b00e21eec3fd87c1105e0332005c0050cda003400181f70496481c0e681c10a8e018c003822b04fe01c409e87b90f8217cc40e882f056e526c11b8ec9066a0382003c00500060034003866d0016481cae181f7039a092c78e827d003601c409e87c11d8a20bc203401b800a19b400695c3240e073478e827d03ee092c07985471e7a0744a2f83af2342018c02884bd054a016c3b98667013a24a400d806901d23cdc6ee8e49072e0f3c0208f3b08260f4c22080d50b322032005c005000e000c005822d1dd2199c98c8eef04fa009c01a839b0071009e0028667001a1dcc2a3806300aa458c26c809b00fe009c1ea82e7060644a40718e911e1e2f4c7564055800a003407980e9063e04a2005c007000600ec02784af0015013e002800d0266199c3b9854700c612f426c809b07aa3ba479e8f391d2a00fc27580d48017001401d866f23f2199c00687730a8e018c079873500161354074810d243206041cb812922f23cfc7a086b7035900ee002831f0019009e03f848c800f000c01380070062472a003c0050006009c02a8007054a003401d822d1dd21dcc33383d52252418498c945d04423c3c783811d00ca0b9c181848d1d2203640c584cc807700140018027000e00343ba866707aa034c02a800d1dd23cf479c803f00de1ee43f18133027a3a5476284eb02fe045403a80d90896436479d4027800a001c0138039000600343ba866f0cce0f948fc803b1e6e3ba479e804100de1efc4048133027a3a547628e0905560b4415681b109220094220917480770014069800c80730014006822d1dd23c243ba87730cce532c10f945d00820f941108f07018e01cc1738303079e3a44271818b0475009e0188021020e000a003c003001a00143b9866d0abe0272001c005001a00ec3ba866d0cce01dc1258079012a39c405580031d02036c6f283af03f600e402783f7000e117c013822b1cda4c648b3882320ed009e8bc806f004e1eec3e390e481b737940028079039a39bc0e58e6d038200d401080031d0202547388077049619b401d822b01ba39f41da840d084e001c33a90f911a9000e00280ab012a39c403c80770496199c336866f00760f9c6f283af01b600840e081d1039607347368e6f045647e48bc80dd1cfa0ed48d386e900063a1a06ec22b04fe010418640db800a19b403c8de507ce01dc12581fb257200e40278e7d000e047c99240ab800a01e433380db1cda02ac6f240db93420012055c0951ce201e403b824b001a09fc11580710f721eec40e87c701564aec73740ab800a19b41d786670cde1dcc3ba90c5039a001c0fd92b911aa0fdc18c840d24324814ab44095800a) (ReplayFast.packedGroup 6 0x22bc46388bb0faa2cc406b952112fd000e37a800300162c8430b82b115aa0a9400488dd0d5a1abc4bf8ff5048a1a7c8b3400fa02a22ba004c2b115aa001449a800b1642185c37a82a50dee001c355888901ae25fa001c62b056a000c0058b20800751e415a8b3d05620a94004810300050026000820915aa00344a689ad02d64a541c681df1662509c355847c800729ec15a8b3a8003004c03183ad0002014403689f701fe02a40108031006a0b6c0cf8241006e591c0b880bd2b2e043c0a2800f000a004c03183ad000201b44fb80ff015200840cf824100a205c405e810f09b603d4001800f00124db491084711a75003e00593ed004a019a006c00d0d6e002c0368bae801b003c00686b7002b01b45a0400f8d7e02344bf400d866a003c35b800d0fa6006a006c0130676003c30b82e70d7e1adc3c086ad093a005c4d680f300c61b0426c838727a600540ef800d01022b8a00bc49d0002004c19d800f0bee0b3c35f86b70e921ab424f84a10d8200741db86330a1e145416f8149021222e417b87b5122e4f4c0368017003100762fb82cf0e92007431c88cd0f6a0bcc0368016803b082400dc06d23f1006607989ad071a01b45ec8c151802007c808400d982a003457f401786823054a8e8afe802b22e44618f671076011c0c7400f86761afc35b86ad066a18ac3c0800f00d6305405c8afe801f0b9c3c08c0912f6301c57d86992a3a48ac122800d131a1cc4399872b02be048a006d4272a3a48ac12293e10e66591a000c03f0001002e0588000800f001c5984009800a01b400780cb02722782000c0130001001e2388b408003000408181f700ca001c00d89b5001237b2003c00700024bc2003c01b000200a403680070206003400a800b002d005600081f70586013c00a89e31de1003600089b4801716242cb8022800f00340328103001600040368007136a000400bcc93000207dc71b8001058600a448680931de20794050400b80da0004161804f0032002c1e7902d1bda26d2005c46708ca01544c68103009e002c000802903ee01240ac8ae313560d0c2e88f62800f00040fb804f00160b0c2e889ab1df60074778400180ca001c0278001254a00ec1964007809e00049528055131a4fb468e829b06610006036801b000e015400b898d22c200940008010804b28449f040018002013ca668027079e00ac05981ab0456210a00bc01700da015400d86e902ea0092013cded02060eba00bc017009e006c01983cf004e38240a54033802e02d4062805d08ca11640368a0914ae17c481c85eb02061df40a5840908e9005e03680070002006c027802900665474022801718620134059401780b2031405a8045000e006c000803300da116c1f28103002e017602781bf296d005ea8e8017004a1cbc195832d00ba00f4031805e80bb001c000802904d237b48fc80ad0a6e504c701405998ca013c02a8059002e0094081872f06560cb411e805d129203241f280610312056caf14061ab5e40e402fd1372b7901760c9814c80b30114003801b2a3a0004019806d009e015400580b3009a52040a6404d80520164053822b01d501160368a11141201340224059809e00a402a80ad01ee023a026c06d1422013c06894b6808b1f3c195803b8e5e0092019c04f1d363d947ae80971ec1001e00d803300ca01ec110894b000d00ce032801b057900a600d805506a601548bc803300520a7c032822103aa53da014c02900aa45e4019c001041201940aa402b8002029c0528633278100a60328222803b13944f1400b8016006e0198024801701b402a801b1ef646ac06182c900163df400e89d52441007602a91ab01860b2405b88cb29ca4c2c5bb807d1fa6068c0178163292201741118e9f167e02ba00dc01b0356015400e823f126900762c783528037006c00e800100aa56047a68025007600a48bc820901e100a600d805500521b0404686e88053163ca4d401d80ca195a00dc01b20fe0094397803b1031006e2c480651efa015400c801b1412263422c89d5186247e405f8bce80370f547b595831ee601541e7810307b20ebc0068e01175600a435b917880330884111803523dd003e09c89f08017030c93e40078042067a001c00f0016001c8bc800300c20132003c007001e002c001800d0032040c041801b066a26b45498a95016204cc0348a851bd200746fb82eb05de128412e908c803700140068a73126a04f40708dea8033003c002800b000e004c7078111066a29dc53a851d1269003e0038003001e00ac6f4400f800e002c001800f00b2383c07980191bd6006c7088083008a0394705401b89ce174c555400f80b2383c0798005010640e48bc858900da47e4adc81ab09d6017a005c0070006002c007805900c6006c00c85f280bf382c022c465004d006e0158de90032006c6f5402b8266003200dc0591c1e37dc07984bd001a006c0419583004e11942338e11020a014c0d684e70ba608240588bb8804f018c07983cf22b612bc26c401b9c1e382c2758083005606ac44982090fc6049200cc13d0019003e0058003000e040c0068df700be006c00c8027007e01b4041806f14120b0c7de8cfd049637ac6f181331bd205fc30a8df1029e011409885b51c260a348e583e5001e030470686511c0d006e6fb81031bf6089c30a8df08033001c0368a090106))) (q (ReplayFast.packedGroup 4 0x4ada003c06d244100160468003810600545398b3d00062b540818b3b28c6230c40d8ae3056208bc005852e800700044a689ad14e60024002806d001624d45a08b2102062cec0418b3d0ab617dc0018751000e0edc1ea83d90c72231c46688c91176206c473861925321f5411986ff0df60e2c1c881e11662544c23786ad0d761abc3dc804100a625fc4ef84a709760d042c48057026a054c0858190800f00045398103167600240368b41135a020c59e80030bee002c2ad8b21000a24d4006851d0d82001c46e86ff0d5a1aec35c88e511ce010402988bb1136205c42083410b12012c30c92eb04660bc40c28042800f00040048005126a26b4006800b00da29cc5a081031676020c59e8013164211b400385d10d5600f4017800f070e0f92007c4a10ea217dc0b993d320861abc45c82cd12fe22649579250801b29cc0818b3b001201b45a08083167a000c005855b00d2004c01689531e4628240378cfd02de392c763817713bd0026081806d0002003c59d8b4514e626b45a08009071a020c5988b3d0e92003461f878706821e1406b82972a39002659d8b4100122d140418b3d27a64d8c94d400f92fe2cec0048a7300162c840368b451682020c3588b3d001e1bea004cb45020605e40008b3b054a29cc4d6800d00062d04352800b1642) (q (ReplayFast.packedGroup 2 0x264a000c1031c7600044d68003001604aa001c003002600442fb87d30412127c002861d11720cd4360803905bd00163e9849f0946129410481e70ea20b3c2fb8391098628f411883071066016c41f88c7020255ac17b84ff115e2a7483a818b0392114c57640038022020c001800b000a25fc00389930132) (ReplayFast.packedGroup 0 0x10106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41304 : (runProg 6 (evenMask 217) (s41304,get4 s41304 0) p41304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h64 h68 h76 h78 h84 h90 h93 h96 h100 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s41304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4982 u78 78) u96 96),Z917,Z917⟩,⟨Z1914,(R Z5635 u96 96),Z1914,Z1914⟩,⟨(R u57 Z2522 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),Z5856,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2745 u61 61),Z7158,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z3863,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1373,(R Z5245 u96 96),Z1373,Z1373⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u116 Z2905 116),(R Z7527 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4467 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5399 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6482,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3211,Z7771,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5020 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,Z5718,Z1954,Z1954⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3739,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z5148 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5970 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2809 126),(R Z7256 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4059 u78 78) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5314 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2248,(R Z6254 u28 28),Z2248,Z2248⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7583,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z748 71),Z4659,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5416 u90 90),Z1746,Z1746⟩,⟨Z2423,(R Z6554 u28 28),Z2423,Z2423⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),(R Z5040 u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,Z5785,Z1977,Z1977⟩,⟨(R u116 Z2644 116),(R Z6936 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3782,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5181 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2140,Z6038,Z2140,Z2140⟩,⟨Z2837,Z7408,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z588 76),(R Z4131 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R (R Z5349 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u100 Z2279 100),Z6338,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z3019 57),Z7626,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z811,(R (R Z4915 u78 78) u84 84),Z811,Z811⟩,⟨(R Z1790 u36 36),Z5489,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2446,Z6638,Z2446,Z2446⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5064 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7072 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3825,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1294 30),(R Z5202 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2188,Z6106,Z2188,Z2188⟩,⟨Z2865,Z7480,Z2865,Z2865⟩⟩,⟨⟨(R u93 Z641 93),(R Z4290 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u30 Z1609 30),(R Z5382 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2325,(R Z6410 u28 28),Z2325,Z2325⟩,⟨(R u121 Z3057 121),(R Z7737 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z868,(R (R Z4941 u78 78) u90 90),Z868,Z868⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5610 u96 96),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2484,(R Z6725 u68 68),Z2484,Z2484⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R (R Z4986 u78 78) u96 96),Z926,Z926⟩,⟨Z1922,(R Z5640 u96 96),Z1922,Z1922⟩,⟨(R u121 Z2542 121),(R Z6858 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z269 u8 8),Z3712,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),Z5861,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2758,Z7197,Z2758,Z2758⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1379,Z5276,Z1379,Z1379⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨Z2914,Z7541,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z720 7),Z4563,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R Z5403 u90 90),Z1718,Z1718⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨(R (R Z3234 u61 61) u64 64),Z7809,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R Z5028 u78 78),Z973,Z973⟩,⟨Z1959,Z5755,Z1959,Z1959⟩,⟨Z2611,Z6894,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z5156 u84 84),Z1187,Z1187⟩,⟨(R u57 Z2102 57),(R Z5986 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z2816 126),(R Z7297 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z531,(R (R Z4070 u78 78) u96 96),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5323 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6274,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z758,Z4714,Z758,Z758⟩,⟨(R u100 Z1752 100),(R Z5437 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2428,Z6574,Z2428,Z2428⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z5048 u78 78),Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z5791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2648 116),Z6966,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3787,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5187 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6054,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2849,Z7429,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z595 76),(R Z4172 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1574 u29 29),(R Z5366 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6358,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u57 Z3029 57),(R Z7690 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z833,(R (R Z4924 u78 78) u96 96),Z833,Z833⟩,⟨(R u100 Z1796 100),Z5503,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2451,Z6658,Z2451,Z2451⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3663,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1109,(R Z5069 u84 84),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z5831,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2703 116),Z7091,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1353,(R Z5206 u90 90),Z1353,Z1353⟩,⟨Z2197,Z6122,Z2197,Z2197⟩,⟨Z2872,Z7496,Z2872,Z2872⟩⟩,⟨⟨Z654,(R Z4299 u90 90),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5387 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2332,Z6426,Z2332,Z2332⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z882,(R (R Z4945 u78 78) u90 90),Z882,Z882⟩,⟨Z1879,(R Z5618 u96 96),Z1879,Z1879⟩,⟨Z2495,(R Z6759 u68 68),Z2495,Z2495⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z4990 u78 78) u96 96),Z941,Z941⟩,⟨Z1928,(R Z5645 u96 96),Z1928,Z1928⟩,⟨(R u121 Z2550 121),(R Z6875 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5120 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z5869,Z2072,Z2072⟩,⟨(R Z2767 u125 125),Z7210,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1387,Z5292,Z1387,Z1387⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R u116 Z2923 116),Z7554,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z728,Z4584,Z728,Z728⟩,⟨Z1732,(R Z5408 u90 90),Z1732,Z1732⟩,⟨Z2408,Z6518,Z2408,Z2408⟩,⟨(R (R Z3258 u125 125) u128 128),Z7833,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5032 u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1965,Z5766,Z1965,Z1965⟩,⟨Z2630,Z6898,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z320 71),Z3760,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R Z5163 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2119 121),(R Z6002 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2827,(R Z7322 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z573 76),(R Z4086 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5341 u90 90) u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2271,Z6302,Z2271,Z2271⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z774,Z4727,Z774,Z774⟩,⟨Z1757,(R Z5441 u96 96),Z1757,Z1757⟩,⟨Z2432,Z6590,Z2432,Z2432⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5053 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2655,(R Z6996 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z3803,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R Z5192 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2167,Z6070,Z2167,Z2167⟩,⟨Z2853,Z7457,Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R Z4263 u90 90) u96 96),Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5373 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6374,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u57 Z3033 57),(R Z7696 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4930 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),(R Z5599 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2459,Z6678,Z2459,Z2459⟩,Z3384⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3672,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1123 u94 94),(R (R Z5073 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7123,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R Z5236 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z2876,(R Z7512 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u30 Z660 30),(R Z4311 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1675 1),(R Z5391 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2342 u125 125),Z6446,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z897,(R (R Z4949 u78 78) u90 90),Z897,Z897⟩,⟨Z1898,(R Z5623 u96 96),Z1898,Z1898⟩,⟨(R Z2505 u128 128),(R Z6801 u68 68),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5016 u78 78),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5708,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6886,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5125 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,(R Z5954 u68 68),Z2076,Z2076⟩,⟨(R u126 Z2800 126),Z7243,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z3903 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R u57 Z2941 57),Z7561,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4616,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1736 u36 36),(R Z5412 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2414,(R Z6538 u28 28),Z2414,Z2414⟩,⟨(R Z3263 u125 125),Z7847,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z1046,(R Z5036 u78 78),Z1046,Z1046⟩,⟨Z1973,Z5779,Z1973,Z1973⟩,⟨(R Z2637 u52 52),(R Z6922 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3775,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u8 8),(R Z5173 u84 84),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u121 Z2128 121),(R Z6018 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2831,Z7389,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z579 76),(R Z4107 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5345 u90 90) u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2275 76),Z6322,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7613,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R (R Z4908 u78 78) u84 84) u96 96),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1782,Z5474,Z1782,Z1782⟩,⟨Z2437,Z6614,Z2437,Z2437⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u30 Z1087 30),(R (R Z5057 u84 84) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),Z5810,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2659,Z7035,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3818,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5198 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z6086,Z2183,Z2183⟩,⟨Z2859,Z7465,Z2859,Z2859⟩⟩,⟨⟨Z621,(R Z4280 u90 90),Z621,Z621⟩,⟨(R u93 Z1595 93),(R Z5378 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6390,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z3047 121),Z7724,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4935 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5605 u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6706,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5081 u84 84) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5850,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7140,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z458,Z3859,Z458,Z458⟩,⟨(R Z1366 u28 28),(R Z5240 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2220,Z6154,Z2220,Z2220⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7522 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4443 u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),(R Z5395 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),Z6466,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3204 126),(R Z7762 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z913 u84 84),(R Z4959 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,(R Z5630 u96 96),Z1903,Z1903⟩,⟨(R u57 Z2512 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R (R Z4983 u78 78) u96 96),Z919,Z919⟩,⟨Z1919,(R Z5636 u96 96),Z1919,Z1919⟩,⟨(R u121 Z2535 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),Z5857,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2748,Z7163,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z470 76),Z3864,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R Z5246 u96 96),Z1375,Z1375⟩,⟨Z2228,Z6178,Z2228,Z2228⟩,⟨Z2908,(R Z7528 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z714 7),Z4554,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5400 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z6490,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3231,Z7787,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5021 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,Z5723,Z1955,Z1955⟩,⟨(R u116 Z2589 116),(R Z6891 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3750,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1175 71),(R Z5150 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),(R Z5974 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2812 126),Z7283,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4060 u78 78) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),(R Z5318 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2254,Z6262,Z2254,Z2254⟩,⟨(R u121 Z2949 121),Z7584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),(R Z5417 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2425,(R Z6558 u28 28),Z2425,Z2425⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R Z5041 u78 78),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2645 116),Z6941,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3783,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5182 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨Z2838,(R Z7413 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z591 76),(R Z4150 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1560,(R (R Z5350 u90 90) u96 96),Z1560,Z1560⟩,⟨Z2280,Z6346,Z2280,Z2280⟩,⟨(R u57 Z3020 57),(R Z7647 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4919 u78 78) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5492,Z1791,Z1791⟩,⟨Z2448,Z6642,Z2448,Z2448⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5066 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2697 116),Z7077,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3826,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),(R Z5203 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z2866,Z7482,Z2866,Z2866⟩⟩,⟨⟨(R u93 Z644 93),(R Z4292 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,(R Z5383 u90 90),Z1614,Z1614⟩,⟨Z2326,Z6414,Z2326,Z2326⟩,⟨(R u121 Z3058 121),(R Z7738 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z875,(R (R Z4942 u78 78) u90 90),Z875,Z875⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5611 u96 96),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2485,(R Z6726 u68 68),Z2485,Z2485⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z4987 u78 78) u96 96),Z935,Z935⟩,⟨Z1923,(R Z5641 u96 96),Z1923,Z1923⟩,⟨(R u121 Z2544 121),(R Z6864 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z270 u8 8),Z3713,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1146 7),(R Z5096 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5864,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2761,Z7198,Z2761,Z2761⟩⟩,⟨⟨Z505,Z3880,Z505,Z505⟩,⟨Z1381,Z5279,Z1381,Z1381⟩,⟨Z2234,(R Z6194 u28 28),Z2234,Z2234⟩,⟨(R u116 Z2916 116),Z7547,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z5405 u90 90),Z1720,Z1720⟩,⟨Z2402,Z6506,Z2402,Z2402⟩,⟨Z3254,Z7812,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R Z5029 u78 78),Z976,Z976⟩,⟨Z1960,Z5758,Z1960,Z1960⟩,⟨Z2613,Z6895,Z2613,Z2613⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3756,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1189,(R Z5158 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2112 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2818 126),Z7302,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z532,(R (R Z4071 u78 78) u96 96),Z532,Z532⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5324 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6278,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z761,Z4715,Z761,Z761⟩,⟨(R u100 Z1753 100),(R Z5438 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2429,Z6578,Z2429,Z2429⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5050 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2649 116),Z6967,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3789,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5188 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6058,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2850,Z7439,Z2850,Z2850⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4176 u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1577 u29 29),(R Z5367 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u76 Z2284 76),(R Z6362 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u57 Z3030 57),(R Z7692 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4927 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),Z5505,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2452,Z6662,Z2452,Z2452⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3665,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1114,(R Z5070 u84 84),Z1114,Z1114⟩,⟨Z2024,Z5832,Z2024,Z2024⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7097 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5207 u90 90),Z1355,Z1355⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨Z2873,Z7501,Z2873,Z2873⟩⟩,⟨⟨(R u30 Z655 30),(R Z4302 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1666 1),(R Z5388 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2334,Z6430,Z2334,Z2334⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7744 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z885,(R (R Z4946 u78 78) u90 90),Z885,Z885⟩,⟨Z1893,(R Z5619 u96 96),Z1893,Z1893⟩,⟨(R Z2501 u128 128),(R Z6788 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z5012 u78 78),Z942,Z942⟩,⟨Z1931,(R Z5646 u96 96),Z1931,Z1931⟩,⟨(R u121 Z2551 121),(R Z6877 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z3725,Z292,Z292⟩,⟨(R u71 Z1161 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5870,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2769 u125 125),(R Z7217 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z3884,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨(R Z2928 u128 128),Z7557,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4587,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1733 u36 36),(R Z5409 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2409,Z6522,Z2409,Z2409⟩,⟨(R (R Z3259 u125 125) u128 128),Z7834,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5033 u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1968,Z5768,Z1968,Z1968⟩,⟨Z2632,Z6900,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3761,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5164 u84 84),Z1197,Z1197⟩,⟨(R u121 Z2121 121),(R Z6006 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2828,Z7327,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z575 76),(R Z4091 u78 78),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5342 u90 90) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u76 Z2272 76),(R Z6310 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4731,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1758,(R Z5442 u96 96),Z1758,Z1758⟩,⟨Z2433,Z6602,Z2433,Z2433⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),(R Z5054 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),Z5800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2656,(R Z6997 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z3805,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),(R Z5193 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2169,Z6074,Z2169,Z2169⟩,⟨Z2854,Z7458,Z2854,Z2854⟩⟩,⟨⟨Z603,(R (R Z4264 u90 90) u96 96),Z603,Z603⟩,⟨(R u93 Z1591 93),(R Z5374 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨(R u57 Z3034 57),Z7700,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4932 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),(R Z5600 u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2461,Z6686,Z2461,Z2461⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5844,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2719,(R Z7132 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z436,Z3840,Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5237 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨Z2877,Z7513,Z2877,Z2877⟩⟩,⟨⟨Z663,(R Z4317 u96 96),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5392 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),Z6450,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u116 Z3106 116),(R Z7755 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z909,(R (R Z4950 u78 78) u90 90),Z909,Z909⟩,⟨Z1899,(R Z5624 u96 96),Z1899,Z1899⟩,⟨(R Z2506 u128 128),(R Z6803 u68 68),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5017 u78 78),Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),Z5710,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6887,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u78 78),Z3735,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z5126 u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,(R Z5958 u68 68),Z2080,Z2080⟩,⟨(R u126 Z2803 126),(R Z7248 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,(R (R Z4050 u78 78) u84 84),Z519,Z519⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨Z2242,Z6230,Z2242,Z2242⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4635,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1740 100),(R Z5413 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2417,(R Z6542 u28 28),Z2417,Z2417⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),(R Z5037 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1974,Z5780,Z1974,Z1974⟩,⟨(R u116 Z2640 116),Z6925,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3776,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u8 8),(R Z5176 u84 84),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2131,(R Z6026 u68 68),Z2131,Z2131⟩,⟨Z2832,Z7396,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z582 76),(R Z4114 u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5346 u90 90) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2276 100),Z6326,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4912 u78 78) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1787 u36 36),Z5476,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2439,Z6618,Z2439,Z2439⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5058 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2665,Z7048,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3821,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5199 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2185,Z6090,Z2185,Z2185⟩,⟨Z2860,Z7475,Z2860,Z2860⟩⟩,⟨⟨(R Z623 u29 29),(R Z4283 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1597,(R Z5379 u90 90),Z1597,Z1597⟩,⟨(R (R Z2319 u46 46) u61 61),Z6398,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 Z3048 121),Z7726,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4936 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5606 u96 96),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6713 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5082 u84 84) u90 90),Z1129,Z1129⟩,⟨(R (R Z2056 u8 8) u36 36),Z5852,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7146,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1369,(R Z5241 u96 96),Z1369,Z1369⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7524 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z705,(R Z4448 u96 96),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5396 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),Z6470,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3205 126),(R Z7763 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4960 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1905,(R Z5631 u96 96),Z1905,Z1905⟩,⟨(R u57 Z2515 57),(R Z6834 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4984 u78 78) u96 96),Z922,Z922⟩,⟨Z1920,(R Z5638 u96 96),Z1920,Z1920⟩,⟨(R u121 Z2538 121),(R Z6851 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5859,Z2064,Z2064⟩,⟨Z2749,Z7164,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z481 76),Z3866,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨(R u116 Z2910 116),(R Z7530 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4556,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5401 u90 90),Z1706,Z1706⟩,⟨(R u126 Z2391 126),(R Z6494 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7788,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5022 u78 78),Z969,Z969⟩,⟨Z1956,Z5736,Z1956,Z1956⟩,⟨(R u116 Z2590 116),Z6892,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3752,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5152 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R Z5978 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2813 126),Z7284,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4062 u78 78),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1485 93),(R Z5321 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6266,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z2951 121),(R Z7588 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4694,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),(R Z5434 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2426,(R Z6566 u28 28),Z2426,Z2426⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R Z5044 u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1984 7),Z5787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2646 116),Z6955,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3784,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z5183 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨Z2839,Z7418,Z2839,Z2839⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4151 u84 84),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1571,(R (R Z5351 u90 90) u96 96),Z1571,Z1571⟩,⟨(R u76 Z2281 76),Z6350,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3021 57),Z7678,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4920 u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1792 100),Z5500,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2449,Z6650,Z2449,Z2449⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z5067 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z5825,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7079,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3827,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5204 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨Z2868,Z7487,Z2868,Z2868⟩⟩,⟨⟨(R Z647 u78 78),(R Z4295 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u30 Z1620 30),(R Z5384 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2328,Z6418,Z2328,Z2328⟩,⟨(R u121 Z3059 121),(R Z7740 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z877,(R (R Z4943 u78 78) u90 90),Z877,Z877⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5615 u96 96),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨Z2487,(R Z6743 u68 68),Z2487,Z2487⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R Z4988 u78 78) u96 96),Z938,Z938⟩,⟨Z1924,(R Z5642 u96 96),Z1924,Z1924⟩,⟨(R u121 Z2547 121),(R Z6869 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5866,Z2070,Z2070⟩,⟨Z2764,Z7199,Z2764,Z2764⟩⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,⟨Z1384,Z5282,Z1384,Z1384⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨(R u116 Z2917 116),Z7549,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4575,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨Z2404,Z6510,Z2404,Z2404⟩,⟨Z3255,Z7818,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5030 u78 78),Z982,Z982⟩,⟨Z1962,Z5759,Z1962,Z1962⟩,⟨Z2625,Z6896,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z318 71),Z3757,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,(R Z5159 u84 84),Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R Z5994 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7315,Z2825,Z2825⟩⟩,⟨⟨Z535,(R (R Z4072 u78 78) u96 96),Z535,Z535⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5325 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2269,Z6294,Z2269,Z2269⟩,⟨(R u121 Z2956 121),(R Z7592 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z762,Z4718,Z762,Z762⟩,⟨Z1755,(R Z5439 u96 96),Z1755,Z1755⟩,⟨Z2430,Z6582,Z2430,Z2430⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5051 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2651,(R Z6993 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z3792,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5189 u84 84),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6062 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2851,(R Z7449 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4261 u90 90) u96 96),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1578,(R Z5371 u90 90),Z1578,Z1578⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6366,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u57 Z3031 57),(R Z7693 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4928 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨Z2453,Z6670,Z2453,Z2453⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3670,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1115,(R Z5071 u84 84),Z1115,Z1115⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7102,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2204,(R Z6130 u28 28),Z2204,Z2204⟩,⟨Z2874,Z7503,Z2874,Z2874⟩⟩,⟨⟨Z657,(R Z4303 u90 90),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5389 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,Z6434,Z2336,Z2336⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7749 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z887,(R (R Z4947 u78 78) u90 90),Z887,Z887⟩,⟨Z1894,(R Z5620 u96 96),Z1894,Z1894⟩,⟨(R Z2503 u128 128),(R (R Z6796 u28 28) u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5013 u78 78),Z943,Z943⟩,⟨Z1937,(R Z5647 u96 96),Z1937,Z1937⟩,⟨Z2556,Z6884,Z2556,Z2556⟩⟩,⟨⟨(R Z294 u78 78),Z3729,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z5871,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2770 u125 125),Z7222,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z3885,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u57 Z2939 57),Z7558,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4596,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u36 36),(R Z5410 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2411,Z6530,Z2411,Z2411⟩,⟨(R (R Z3260 u125 125) u128 128),Z7837,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5034 u78 78),Z1023,Z1023⟩,⟨Z1971,Z5771,Z1971,Z1971⟩,⟨(R Z2634 u52 52),Z6919,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1200,(R Z5170 u84 84),Z1200,Z1200⟩,⟨(R u121 Z2123 121),(R Z6010 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2829,(R Z7357 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z576 76),(R Z4094 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5343 u90 90) u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2273 100),Z6314,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2963 121),Z7600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4904 u78 78) u84 84),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1763,Z5462,Z1763,Z1763⟩,⟨Z2434,Z6606,Z2434,Z2434⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5055 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2657,Z7027,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3806,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5195 u90 90) u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨Z2855,Z7463,Z2855,Z2855⟩⟩,⟨⟨Z606,(R Z4274 u90 90),Z606,Z606⟩,⟨(R u93 Z1592 93),(R Z5375 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2310,Z6382,Z2310,Z2310⟩,⟨(R u121 Z3045 121),Z7718,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5601 u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2463,Z6690,Z2463,Z2463⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5078 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2053 u8 8) u36 36),Z5846,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2731,(R Z7133 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5238 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨Z2878,Z7517,Z2878,Z2878⟩⟩,⟨⟨(R u30 Z664 30),(R Z4430 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1692 65),(R Z5393 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),(R Z6454 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u116 Z3117 116),(R Z7759 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4951 u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1900,(R Z5625 u96 96),Z1900,Z1900⟩,⟨Z2507,(R (R Z6808 u28 28) u68 68),Z2507,Z2507⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5018 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,⟨(R (R Z2584 u52 52) u58 58),Z6888,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z298 u78 78),Z3737,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5138 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5962 u68 68),Z2083,Z2083⟩,⟨(R u126 Z2806 126),(R Z7252 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4057 u78 78) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,Z5304,Z1393,Z1393⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,⟨(R u57 Z2946 57),Z7573,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4639,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1741 100),(R Z5414 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2420,(R Z6546 u28 28),Z2420,Z2420⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),(R Z5038 u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1975,Z5782,Z1975,Z1975⟩,⟨(R u116 Z2642 116),Z6927,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R Z5178 u84 84),Z1212,Z1212⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z2834,Z7405,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z584 76),(R Z4119 u78 78),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5347 u90 90) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6330,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7623,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4913 u78 78) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1788 u36 36),Z5477,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2443,Z6626,Z2443,Z2443⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1090 30),(R (R Z5060 u84 84) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),Z5816,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2693 116),(R Z7058 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5200 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2186,Z6098,Z2186,Z2186⟩,⟨Z2862,Z7476,Z2862,Z2862⟩⟩,⟨⟨(R Z625 u29 29),(R Z4286 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1598,(R Z5380 u90 90),Z1598,Z1598⟩,⟨(R (R Z2320 u46 46) u61 61),Z6402,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z3055 121),(R Z7734 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z859,(R (R Z4937 u78 78) u90 90),Z859,Z859⟩,⟨(R u100 Z1855 100),(R Z5607 u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6715 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2057 100),Z5853,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7147,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),Z3861,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1370,(R Z5242 u96 96),Z1370,Z1370⟩,⟨Z2223,Z6166,Z2223,Z2223⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7525 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4451 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5397 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),Z6474,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3207 126),(R Z7765 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4980 u78 78) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1909,(R Z5632 u96 96),Z1909,Z1909⟩,⟨(R u57 Z2516 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z4985 u78 78) u96 96),Z924,Z924⟩,⟨Z1921,(R Z5639 u96 96),Z1921,Z1921⟩,⟨(R u121 Z2541 121),(R Z6857 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z268 u8 8),Z3710,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1143 7),(R Z5093 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5860,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2757,Z7166,Z2757,Z2757⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z3868,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1377,Z5275,Z1377,Z1377⟩,⟨Z2232,Z6186,Z2232,Z2232⟩,⟨(R u116 Z2911 116),Z7534,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5402 u90 90),Z1712,Z1712⟩,⟨(R Z2396 u78 78),Z6498,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7791,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5027 u78 78),Z971,Z971⟩,⟨Z1957,Z5754,Z1957,Z1957⟩,⟨(R u116 Z2602 116),Z6893,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3753,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1183,(R Z5155 u84 84),Z1183,Z1183⟩,⟨(R u57 Z2095 57),(R Z5982 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2815 126),Z7293,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4069 u78 78) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1487 93),(R Z5322 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6270,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z2952 121),(R Z7589 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z754,Z4710,Z754,Z754⟩,⟨(R u100 Z1751 100),(R Z5436 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2427,Z6570,Z2427,Z2427⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1067 93),(R Z5046 u78 78),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2647 116),(R Z6961 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3786,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),(R Z5184 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6050,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2848,Z7419,Z2848,Z2848⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4154 u84 84),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1572,(R Z5365 u90 90),Z1572,Z1572⟩,⟨(R u100 Z2282 100),Z6354,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3022 57),Z7679,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4921 u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z5502,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2450,Z6654,Z2450,Z2450⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5827,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7090,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3828,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5205 u90 90),Z1341,Z1341⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨Z2869,(R Z7491 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z653,(R Z4298 u90 90),Z653,Z653⟩,⟨Z1659,(R Z5385 u90 90),Z1659,Z1659⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨(R u121 Z3060 121),(R Z7742 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z879,(R (R Z4944 u78 78) u90 90),Z879,Z879⟩,⟨Z1871,(R Z5616 u96 96),Z1871,Z1871⟩,⟨Z2489,(R (R Z6754 u28 28) u68 68),Z2489,Z2489⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z4989 u78 78) u96 96),Z940,Z940⟩,⟨Z1925,(R Z5644 u96 96),Z1925,Z1925⟩,⟨(R u121 Z2548 121),(R Z6874 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨(R u7 Z1149 7),(R (R Z5118 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5868,Z2071,Z2071⟩,⟨(R Z2766 u125 125),Z7209,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z509,Z3882,Z509,Z509⟩,⟨Z1386,Z5283,Z1386,Z1386⟩,⟨Z2236,Z6202,Z2236,Z2236⟩,⟨Z2920,Z7551,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z725 7),Z4579,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,(R Z5407 u90 90),Z1731,Z1731⟩,⟨Z2407,Z6514,Z2407,Z2407⟩,⟨Z3257,Z7820,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5031 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨Z2629,Z6897,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z319 71),Z3759,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5162 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2117 121),(R Z5998 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2826,Z7316,Z2826,Z2826⟩⟩,⟨⟨Z545,(R Z4082 u78 78),Z545,Z545⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5326 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z6298,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z768,Z4719,Z768,Z768⟩,⟨Z1756,(R Z5440 u96 96),Z1756,Z1756⟩,⟨Z2431,Z6586,Z2431,Z2431⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),(R Z5052 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2652,(R Z6995 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),Z3801,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5191 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z6066,Z2166,Z2166⟩,⟨Z2852,Z7456,Z2852,Z2852⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4262 u90 90) u96 96),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1579 u29 29),(R Z5372 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u76 Z2287 76),Z6370,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3032 57),(R Z7694 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4929 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2454,Z6674,Z2454,Z2454⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3671,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1121,(R Z5072 u84 84),Z1121,Z1121⟩,⟨Z2038,Z5841,Z2038,Z2038⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7113,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,Z5220,Z1361,Z1361⟩,⟨Z2207,Z6134,Z2207,Z2207⟩,⟨Z2875,Z7507,Z2875,Z2875⟩⟩,⟨⟨(R u30 Z658 30),(R Z4310 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1674 1),(R Z5390 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2339,Z6438,Z2339,Z2339⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7750 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z888,(R (R Z4948 u78 78) u90 90),Z888,Z888⟩,⟨Z1897,(R Z5622 u96 96),Z1897,Z1897⟩,⟨(R Z2504 u128 128),(R Z6799 u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z5014 u78 78),Z954,Z954⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5652 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2560,Z6885,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u78 78),Z3732,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5124 u84 84) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),Z5872,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2771 u125 125),(R Z7238 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z3886,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1390,Z5300,Z1390,Z1390⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨(R u57 Z2940 57),Z7560,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4606,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),(R Z5411 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2413,(R Z6534 u28 28),Z2413,Z2413⟩,⟨(R (R Z3261 u125 125) u128 128),Z7845,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u29 29),(R Z5035 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨(R Z2635 u52 52),Z6921,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3763,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u8 8),(R Z5172 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u121 Z2125 121),(R Z6014 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2830,Z7388,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z578 76),(R Z4095 u78 78),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5344 u90 90) u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2274,Z6318,Z2274,Z2274⟩,⟨(R (R u121 Z2964 121) u125 125),Z7607,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z782 u8 8),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1084 30),(R Z5056 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2007 71),Z5806,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2658,Z7028,Z2658,Z2658⟩⟩,⟨⟨(R Z386 u68 68),Z3808,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6082,Z2180,Z2180⟩,⟨Z2856,Z7464,Z2856,Z2856⟩⟩,⟨⟨(R Z620 u29 29),(R Z4278 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1594 93),(R Z5376 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z3046 121),Z7723,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4934 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),(R Z5602 u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2472,Z6698,Z2472,Z2472⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5079 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2054 u8 8),Z5847,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2735,(R Z7134 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z447,Z3858,Z447,Z447⟩,⟨(R Z1365 u28 28),(R Z5239 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨Z2888,Z7518,Z2888,Z2888⟩⟩,⟨⟨(R u30 Z666 30),(R Z4440 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1694 65),(R Z5394 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),Z6462,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3120 u128 128),(R Z7760 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4953 u78 78) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R Z5626 u96 96),Z1902,Z1902⟩,⟨(R u57 Z2509 57),(R Z6813 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5019 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,Z5716,Z1952,Z1952⟩,⟨(R (R Z2585 u54 54) u58 58),Z6889,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3738,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5146 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5966 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2807 126),(R Z7253 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4058 u78 78) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),Z5308,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2245,Z6238,Z2245,Z2245⟩,⟨(R u57 Z2947 57),(R Z7578 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5415 u90 90),Z1743,Z1743⟩,⟨Z2422,(R Z6550 u28 28),Z2422,Z2422⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R Z5039 u78 78),Z1053,Z1053⟩,⟨Z1976,Z5783,Z1976,Z1976⟩,⟨(R u116 Z2643 116),Z6931,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3780,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R Z5180 u84 84),Z1224,Z1224⟩,⟨Z2138,Z6034,Z2138,Z2138⟩,⟨Z2836,Z7406,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4126 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5348 u90 90) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2278 76),Z6334,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3018,Z7624,Z3018,Z3018⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4914 u78 78) u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1789 u36 36),Z5479,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5062 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2694 116),Z7063,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3824,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1293 30),(R Z5201 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2187,Z6102,Z2187,Z2187⟩,⟨Z2864,Z7479,Z2864,Z2864⟩⟩,⟨⟨(R u93 Z637 93),(R Z4287 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1604 u96 96),(R Z5381 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,⟨(R u121 Z3056 121),(R Z7736 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z864,(R (R (R Z4939 u78 78) u90 90) u96 96),Z864,Z864⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5608 u96 96),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2482,(R Z6723 u68 68),Z2482,Z2482⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3694,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,Z5854,Z2059,Z2059⟩,⟨(R (R Z2744 u54 54) u61 61),Z7153,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z3862,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,(R Z5244 u96 96),Z1372,Z1372⟩,⟨Z2224,Z6170,Z2224,Z2224⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7526 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4462 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5398 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z6478,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7767 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4981 u78 78) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1911,(R Z5633 u96 96),Z1911,Z1911⟩,⟨(R u57 Z2518 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41304 ok41304)
