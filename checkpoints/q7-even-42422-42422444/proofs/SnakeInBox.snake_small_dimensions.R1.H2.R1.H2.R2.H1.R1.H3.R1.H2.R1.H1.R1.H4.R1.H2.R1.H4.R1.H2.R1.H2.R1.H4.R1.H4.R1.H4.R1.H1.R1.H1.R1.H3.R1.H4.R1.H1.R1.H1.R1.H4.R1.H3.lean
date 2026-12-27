import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s41990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 7453250305681208459296) (lf 57349)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 119859653066816) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 1103496271471706186) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 80999653353768227677749252) (lf 85765799510027) (lf 936849888971980842) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 117659287601196) (lf 101166882275464) (lf 101166882275464)) (node (lf 119311039013001) (lf 14362329174) (lf 119311039013001) (lf 119311039013001)) (node (lf 140753663541424) (lf 7969759126551875895304) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 30238247673875) (lf 1080989262411497483) (lf 8191291225207982391364) (lf 30238247673875)) (node (lf 12282405043) (lf 963869284760207412) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1035953267077333092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 7453232280287582666764) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698127515) (lf 8043744270026546003992) (lf 14698127515) (lf 14698127515)) (node (lf 12953526425) (lf 8855464076158700388406) (lf 12953526425) (lf 12953526425)) (node (lf 794715) (lf 1103489671180615706) (lf 794715) (lf 794715)) (node (lf 3227941) (lf 7674755343157132083220) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3342681) (lf 7231871364596804927524) (lf 1597573)) (node (lf 29140078338083) (lf 126454307012636) (lf 29140078338083) (lf 29140078338083)) (node (lf 47833655337027) (lf 981890280339488832) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 5903624711100845686792) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9961593105863934033926) (lf 12080021515) (lf 7453340386469849055280) (lf 9961593105863934033926)) (node (lf 1351106279510458380) (lf 1035922480751755308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027415693) (lf 131956831289446) (lf 14027415693) (lf 14027415693)) (node (lf 1859763) (lf 7453340364479616499720) (lf 1859763) (lf 1859763))) (node (node (lf 14429905047) (lf 8264916047727113371672) (lf 14429905047) (lf 14429905047)) (node (lf 99517816152213) (lf 9150620987438333214772) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1103478674856214536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 9150620972045170425880) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044384964764) (lf 1080969471201902650) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195735) (lf 1103489671851704356) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440941) (lf 7453223278585886048278) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 7231979450987862016036) (lf 9463472261)) (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 126458200129735) (lf 125357748158536) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121098313) (lf 5903651732698609958920) (lf 8121098313) (lf 8121098313))) (node (node (lf 1812127763) (lf 123151745236999) (lf 999903583229689918) (lf 1812127763)) (node (lf 846771849111306380) (lf 12080070708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 8855464093750886432854) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929301) (lf 8043600154838469885976) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438467608) (lf 134702523580428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293455) (lf 828750302298767380) (lf 3293455) (lf 3293455))) (node (node (lf 1826977) (lf 7084360458003596869660) (lf 1826977) (lf 1826977)) (node (lf 175926223028272) (lf 16107044922) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490649) (lf 1103478677137915946) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 882806693175001126) (lf 40133852209157)) (node (lf 15503646887) (lf 9150404810258172526636) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 8486529204579442917448) (lf 5973286981) (lf 5973286981)) (node (lf 69826438291535) (lf 6493992579054663139336) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83417800140907063963435012) (lf 15301640203) (lf 999917876880851032) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 8412616116499787612212) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151171) (lf 9150621008329054142554) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410180837560) (lf 6051207673089068548108) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119307817394313) (lf 864774699795087384) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 1103496267847827476) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3490073) (lf 7969759133148945661972) (lf 3490073) (lf 3490073))) (node (node (lf 10625756950164750401552) (lf 8412535038512355262492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9445602264933595545760) (lf 123153758814266) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806307) (lf 134703463465030) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 7969759136447480545306) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 855785095008075808) (lf 548869)) (node (lf 87650737709102135901454371) (lf 8486367050803601473564) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953940559313576148996) (lf 131954281152576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913024039) (lf 1103512764549021776) (lf 6913024039) (lf 6913024039))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 7969849217236121141290) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 131956025983066) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974947) (lf 7453277314084833198088) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 8043483061248158040088) (lf 8191291226307494019142) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 8855419039062914973748) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 9150666050922397696102) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7969759128750899150860) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103478676466827296) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8781587009179482718228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106663500726404) (lf 3244383) (lf 7010528450110397169700) (lf 106663500726404)) (node (lf 55528894275589) (lf 8043744272225569259548) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 1008911878103760960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957261) (lf 1080962874132037643) (lf 7674728336952530599984) (lf 5435957261)) (node (lf 103915728511147) (lf 819754092120686644) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362766885004) (lf 16107159664) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 9150359763266782461976) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 900819985864540214) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1103490769484300296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 1116976278928293912) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 963880277192015930) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373654) (lf 1103500666968145956) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 6715425585324827770924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 13422805064) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878251) (lf 7231817306008113594376) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013707411) (lf 8456192011) (lf 936856486981271620) (lf 12013707411)) (node (lf 4228259887) (lf 98964502691892) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 9150666042126304673878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929289) (lf 9150404799263056248856) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 8855301946572114755638) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1103492968776024076) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 7674566191972782178324) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 8043591149838238384156) (lf 1564823) (lf 1564823)) (node (lf 106115691421873) (lf 1080981565829988410) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490593) (lf 1103500667370799146) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 7969849206241004863510) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 972878685722574886) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 11543199788) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 8855473093253559795784) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 8191093033839028895752) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 16643981323) (lf 7969876249829001691198) (lf 99516339626131)) (node (lf 12953460909) (lf 117659824472116) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1117012562812010586) (lf 14698602707) (lf 14698602707)) (node (lf 17181868220) (lf 6272586616372495335436) (lf 17181868220) (lf 17181868220))) (node (node (lf 7969714099905612644488) (lf 8412616101106624823320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526455) (lf 9150548930943806783542) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1103472078725873686) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 882806691967041556) (lf 3277083) (lf 3277083))) (node (node (lf 12953329821) (lf 864776894657544220) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 125352782102586) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 134705074077790) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 882806692369694746) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3195219) (lf 999900283084193824) (lf 286731)) (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 8412679173491640680512) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 5682227753418909384712) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 94568470126724) (lf 94561892663307) (lf 8191291210914331230250) (lf 94568470126724)) (node (lf 11544125602) (lf 8412697176895033917484) (lf 11544125602) (lf 11544125602)) (node (lf 1486230763019452426) (lf 126458870415456) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023669) (lf 891813890416492552) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 8855139800492854706200) (lf 8191291228506517274698) (lf 100615582834835)) (node (lf 169328347856932) (lf 8486511179185817124916) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441649815) (lf 1103458883646619656) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7969786150348663422988) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 8486511163792654336024) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 1116992771602710582) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 1103490771094913056) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 828750302432985110) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 828759099465662500) (lf 2483101701)) (node (lf 11611185315) (lf 8855419025868775440412) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 1026926276613275712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121016421) (lf 6272568599774962565128) (lf 8121016421) (lf 8121016421))) (node (node (lf 3288604689) (lf 12214255627) (lf 8191291214212866113584) (lf 3288604689)) (node (lf 103915460059277) (lf 7896026217641687826484) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 8855419057754612645974) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 8412526029114077249560) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 1008906378532044854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1103503963624030216) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 94568469331996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148527) (lf 1080973869248479290) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 1103486373450989606) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 8191120063133374562326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 7969903257133114802212) (lf 13221666949)) (node (lf 56628540203047) (lf 8264952087519248678956) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 8486466154184659615816) (lf 5436416071) (lf 5436416071)) (node (lf 15973761194) (lf 6493974564656153624584) (lf 15973761194) (lf 15973761194))) (node (node (lf 14161207443) (lf 1080969471201902599) (lf 972886383511928902) (lf 14161207443)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078722576) (lf 8486511200076538052698) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 1026904284635545624) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841255) (lf 8486403093894271664182) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441666201) (lf 1103469879568367636) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162391) (lf 7010501419716539875348) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 8855247889082935050268) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 1035947767908483130) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 1103490772168654896) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 6272613645666841002010) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13490004101) (lf 3506559) (lf 7305766428382346068006) (lf 13490004101)) (node (lf 12416589989) (lf 7379562415175108132908) (lf 12416589989) (lf 12416589989)) (node (lf 119310502125765) (lf 1080973870188331080) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584210993) (lf 8781397851398063046664) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 1026940568519524363) (lf 7969930293024530235454) (lf 99516339626117)) (node (lf 131954281685164) (lf 126455917625396) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698569875) (lf 1026943868799320160) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 828750301761896460) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 8855419040162426601526) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 134702523662358) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 999900282278887444) (lf 3178785) (lf 3178785))) (node (node (lf 15101075617) (lf 981870486714007580) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 109964048269376) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7674728324857902694426) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 8191210140623480274976) (lf 548899)) (node (lf 12013887651) (lf 117658213859356) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 8412697187890150195264) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 819754091852234763) (lf 936849889374634032) (lf 647185)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 126459138850916) (lf 1663171) (lf 1663171)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 7084324427007554584600) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 8855464075059188760628) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1103469878763061256) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 972878683977744396) (lf 3449251) (lf 3449251))) (node (node (lf 2214830093) (lf 8855464059666025971736) (lf 2214830093) (lf 2214830093)) (node (lf 12953559197) (lf 981890277923356730) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1103473179177041956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 7969714098252183502870) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 7969786163542802956324) (lf 4630618117)) (node (lf 12148121765) (lf 9150593952646429409308) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 1116998269160849472) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121016393) (lf 7305586267904576503816) (lf 8121016393) (lf 8121016393))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 891817192172601406) (lf 1204243)) (node (lf 103915460010125) (lf 8855256909476329340980) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 8486511197877514797142) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 7674755336560062316552) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233353) (lf 819738698957897752) (lf 48930482233353) (lf 48930482233353)) (node (lf 65425170161687) (lf 1116992771199549494) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769417) (lf 1103472078054785036) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7305604288900155785236) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413179532) (lf 9150359765465805717532) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575607) (lf 14630469690) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 1103496269055787046) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7969786155846221561878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3408249) (lf 8191327236412815376420) (lf 188423)) (node (lf 10847144912193109417990) (lf 819749694074175532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899528713) (lf 981894678385999944) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 7674566185375712411656) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 14362001415) (lf 972888582535184458) (lf 1220629)) (node (lf 1450033) (lf 864790092957876276) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 8855464095949909688410) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153058410315284696) (lf 7674512144379207122956) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930329) (lf 134702523645972) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293463) (lf 7674593213570546450452) (lf 3293463) (lf 3293463))) (node (node (lf 35736342700049) (lf 7084369465202851627036) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695665) (lf 1026943867054456890) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564843680) (lf 1103503966308384816) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 7453223280784909303834) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 10200743947) (lf 828759099868315690) (lf 221195)) (node (lf 828759099600830600) (lf 864785694911365164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502125705) (lf 125358687682646) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419363505) (lf 7231889363602151653384) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 1080987063388209163) (lf 7674737355146901635140) (lf 810731505810817156)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1080987064327864416) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 828752500785184780) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404368996933625331722) (lf 126454038577176) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136902151184565) (lf 8486511180285328752694) (lf 136902151184565) (lf 136902151184565)) (node (lf 122060489244826) (lf 1103500666028621846) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326241) (lf 7969849205141493235732) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454617) (lf 1080949679992553500) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624729795) (lf 8412616123096857378880) (lf 13624729795) (lf 13624729795)) (node (lf 6778806309) (lf 1103496271203270726) (lf 6778806309) (lf 6778806309)) (node (lf 3342663) (lf 7453223284083444187168) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 828759099197227040) (lf 90117)) (node (lf 2886000675) (lf 8043645193033766928412) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 123158187999296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788124324) (lf 1103500669518282826) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887580933094851559428) (lf 864776894657298443) (lf 972878685991010346) (lf 9887580933094851559428)) (node (lf 101166882259080) (lf 119858310889516) (lf 101166882259080) (lf 101166882259080)) (node (lf 972891882211819716) (lf 123159932829786) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507124760752) (lf 8191120055436793167880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832447000599) (lf 125352782102539) (lf 7674755370644922777670) (lf 47832447000599)) (node (lf 12148170915) (lf 8265123228703135580212) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 9150666049822886068324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1157561459784024256) (lf 6494019602851450667020) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120407060603027) (lf 8265105198911463276568) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 9150611981338590085174) (lf 16711688377) (lf 16711688377)) (node (lf 745501) (lf 1103472079396962336) (lf 745501) (lf 745501)) (node (lf 3309861) (lf 7969903248337021779988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3293533) (lf 7305658340891777351716) (lf 1335443)) (node (lf 55528894275619) (lf 131951865233436) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 8412724209487914467392) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 6272559592575707807752) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1140957193) (lf 963869282075574283) (lf 7674701315354766327856) (lf 1140957193)) (node (lf 1351104630041640972) (lf 9150666019036560490540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13624713357) (lf 136354877866086) (lf 13624713357) (lf 13624713357)) (node (lf 1728691) (lf 7674701293364533772296) (lf 1728691) (lf 1728691))) (node (node (lf 963870386017198226) (lf 8412490000317058220056) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916265447589) (lf 1035926878798266420) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 134702523547656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 7674737324360576057356) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1035911485635477528) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1116998268757737530) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1103490771363348516) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 7674584207470803320854) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 7453340379872779288612) (lf 10000343173)) (node (lf 15369281669) (lf 1035913684658733084) (lf 15369281669) (lf 15369281669)) (node (lf 126458200121538) (lf 126457259802696) (lf 126458200121538) (lf 126458200121538)) (node (lf 1621357445350457416) (lf 6272586614173472079880) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 5570224147) (lf 123151745237003) (lf 1071961177267748926) (lf 5570224147)) (node (lf 846773498580074636) (lf 1026919677798334516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 9150611998930776129622) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503480342) (lf 8265006136212335362102) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900403601495359512) (lf 1103486371706159116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326223) (lf 7010483405318030360596) (lf 3326223) (lf 3326223))) (node (node (lf 1269911) (lf 7379508363183486566428) (lf 1269911) (lf 1269911)) (node (lf 175926223028256) (lf 16643981370) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 134702523826218) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 7231979443291280621590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 891813892429758502) (lf 40133852274697)) (node (lf 126456052375714) (lf 819749698637578284) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 8855464086054305038408) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 828752500516749320) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182728842672787832836) (lf 15435874315) (lf 1071975470918910040) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 8486403092794760036404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 1035947769519194202) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 6493929530858903093260) (lf 2105589) (lf 2105589))) (node (node (lf 119309428072601) (lf 109961363914776) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288719541) (lf 12214845494) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117012018962432152) (lf 1103500665894404116) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162395) (lf 7010555462912068419604) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516209168) (lf 8486322014807327686684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595480224) (lf 1035953265466703930) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13060754226330580041762) (lf 134703731900490) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 891813892027105312) (lf 155655)) (node (lf 11208532131) (lf 8855301932278463594524) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 136352327729216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1103503968992739416) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246853) (lf 1026906483658555403) (lf 7453367404769078444074) (lf 10537246853)) (node (lf 10994466657705893576714) (lf 131952938975276) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972891882211819656) (lf 136354072559706) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974899) (lf 7674638242969750470664) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 8264843990133075312664) (lf 8781587036667273412678) (lf 10256777044238889312262)) (node (lf 819754100241744018) (lf 9150566944242804670516) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610110881991) (lf 1080990362862747750) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 828759097855049740) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 8265123213309972791320) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 1035927978309894198) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 134702523744288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 8191327227616722354196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3277151) (lf 7453250307880231714852) (lf 1089541)) (node (lf 10773132750418740527108) (lf 8855401011470265925660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 8486529200181396406336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 7674512142180183867400) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2214731785) (lf 98964502642699) (lf 7674755358550294872112) (lf 2214731785)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 13960298636) (lf 16644030584) (lf 13960298636) (lf 13960298636)) (node (lf 2007221) (lf 7674728314962298044424) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 774702707247513624) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 12214288438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1103492968507588616) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7010438369321756573716) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 6715389547731715719196) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356211759) (lf 981894675969933370) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1103512761596231716) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7010528442413815775254) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 1368103) (lf 7379508371979579588652) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8043744296414825070664) (lf 4899528773) (lf 4899528773)) (node (lf 16040681643) (lf 7305604282303086018568) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161191059) (lf 12885426187) (lf 972885284000301124) (lf 14161191059)) (node (lf 7449485359) (lf 7379562419573154644020) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 1080981566769725526) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 819738703521300504) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091735) (lf 9150449851752004452406) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 1103496267310956556) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 7969714097152671875092) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 8264952078723155656732) (lf 1826967) (lf 1826967)) (node (lf 106115691389105) (lf 117656200593466) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 134702523875376) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 8781505945485701529622) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 999900283486847014) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 1026915279751823404) (lf 12416589991) (lf 12416589991)) (node (lf 5436416009) (lf 9150620998433449492552) (lf 5436416009) (lf 5436416009)) (node (lf 16108085478) (lf 828753600028393480) (lf 16108085478) (lf 16108085478))) (node (node (lf 86321931657349) (lf 1032203) (lf 7674737351848366751806) (lf 86321931657349)) (node (lf 16174686381) (lf 119858847760436) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 8486529217773582450784) (lf 14430134467) (lf 14430134467)) (node (lf 69826975096895) (lf 7010456379322219577356) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7969822190145161576596) (lf 8486403077401597247512) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719513) (lf 963870384271835190) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376087635) (lf 1103473178237517846) (lf 6376087635) (lf 6376087635)) (node (lf 3293467) (lf 891813891221798932) (lf 3293467) (lf 3293467))) (node (node (lf 15100813469) (lf 900805692213379100) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 1117019159478976570) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 134706147819630) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 936849887898239002) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3227987) (lf 7305766425083811184672) (lf 548875)) (node (lf 11476983971) (lf 8412616103305648078876) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 9150548936441364922432) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 900814488306286603) (lf 8191327239711350259754) (lf 139275)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 1486237360290619402) (lf 131956428636256) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007267) (lf 909828288926007304) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 9150287705672744402968) (lf 8781623067663315697738) (lf 118207768879251)) (node (lf 169328347856916) (lf 8855446060660679245876) (lf 169328347856916) (lf 169328347856916)) (node (lf 135804250415255) (lf 1103463281693196296) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 855785093665898508) (lf 3293443) (lf 3293443))) (node (node (lf 1946378261) (lf 8855446045267516456984) (lf 1946378261) (lf 1946378261)) (node (lf 11584834533905444192282) (lf 900825483422728250) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909938767) (lf 1103496268653133856) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7010483406417541988374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 7010555471708161441828) (lf 4630585349)) (node (lf 12148056227) (lf 9150566931048665137180) (lf 12148056227) (lf 12148056227)) (node (lf 118210990497987) (lf 9150620994035402981440) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913040457) (lf 6493929528659879837704) (lf 6913040457) (lf 6913040457))) (node (node (lf 5436088337) (lf 1008906378532012039) (lf 8191327243009885143088) (lf 5436088337)) (node (lf 103915728511141) (lf 8043600170231632674868) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 9150566962934502342742) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 8486313005409049673752) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424645268) (lf 1026920777309962294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 1103512759717183496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 828747003763834900) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413228692) (lf 8043555121041219354652) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216705591) (lf 1117002666804314170) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 1103489671985922086) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 828759098526138390) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 8191264186018032074788) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 8412526040109193527340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 8412697192288196706376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 828750301493461000) (lf 15973564586) (lf 15973564586))) (node (node (lf 12013756563) (lf 13422362631) (lf 999907981276201030) (lf 12013756563)) (node (lf 4228243495) (lf 8412580087702768582708) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 8855446081551400173658) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161176) (lf 7231790286609372577804) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954912905) (lf 1035911484024504344) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 900819989488533558) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043033) (lf 1103472078591655956) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211543) (lf 7674584206371291693076) (lf 3211543) (lf 3211543))) (node (node (lf 35736342732825) (lf 9150395794262824747036) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171377) (lf 1080983764853276730) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564909264) (lf 1103492971191943216) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309887) (lf 7010483408616565243930) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13490135177) (lf 3539327) (lf 7969849215037097885734) (lf 13490135177)) (node (lf 11879620745) (lf 105564659515436) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 1117002667207360584) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856716849) (lf 6494019600652427411464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 1026943867054456839) (lf 8191291221909447508030) (lf 6641530511650192507012)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 8855473106447699329120) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1720444884563509310) (lf 7010483400919983849484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 9150566945342316298294) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 1103489670912180246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1071957876316946452) (lf 3211553) (lf 3211553))) (node (node (lf 106113677893785) (lf 1008892084880883740) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624713411) (lf 7896107289032050409536) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1103496271069052996) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 8191327230915257237530) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7674737335355692335136) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 8486484164185122619456) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941383) (lf 828739306377019400) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 98959939239947) (lf 972878686393663536) (lf 385035)) (node (lf 26941055082509) (lf 1026915281496997932) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 131956697071716) (lf 1794251) (lf 1794251)) (node (lf 2023635) (lf 1071957875511640072) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 94568200896536) (lf 12282159251) (lf 12282159251)) (node (lf 101716973740181) (lf 9150611980239078457396) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1103472077786349576) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 7231979437793722482700) (lf 3514795) (lf 3514795))) (node (node (lf 1946329101) (lf 9150611964845915668504) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 1008911876090232890) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393756520526) (lf 1103475378200330276) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326251) (lf 6493992586751244533782) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 855785095276511268) (lf 2483200005)) (node (lf 11611185285) (lf 1008892086894460956) (lf 11611185285) (lf 11611185285)) (node (lf 117661167575234) (lf 117661166649416) (lf 117661167575234) (lf 117661167575234)) (node (lf 8121098341) (lf 7453160220494521352200) (lf 8121098341) (lf 8121098341))) (node (node (lf 1543675923) (lf 105557411708939) (lf 909831590682116158) (lf 1543675923)) (node (lf 846773498580123812) (lf 819754096684089396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 8855446079352376918102) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7969930263337716285448) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454868) (lf 7084369463003828371480) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437260579116744491030) (lf 7379562420672666271798) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287234073) (lf 1103473177566429196) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 1319067) (lf 774704906270769180) (lf 1319067) (lf 1319067)) (node (lf 12886466742) (lf 15033172026) (lf 12886466742) (lf 12886466742)) (node (lf 53332287299617) (lf 1103500667102363686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 855785094336987158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3424633) (lf 828755801064947750) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7084369473998944649260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8486511190180933402696) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 7969714090555602108424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29138736029715) (lf 14362001419) (lf 972891881070067792) (lf 29138736029715)) (node (lf 35737416622125) (lf 109963242962996) (lf 35737416622125) (lf 35737416622125)) (node (lf 131956429430984) (lf 9150612001129799385178) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153058410315284664) (lf 7969660049559096819724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119307280490633) (lf 8265006119719660945432) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 125356540198966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903761928345) (lf 1103486372243030036) (lf 136903761928345) (lf 136903761928345)) (node (lf 3326231) (lf 7969741118750436147220) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293657) (lf 100066027552796) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 1035951066443415610) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 1103512762401538096) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440961) (lf 7674584209669826576410) (lf 3440961) (lf 3440961)))) (node (node (node (lf 352267) (lf 774704900767711243) (lf 7674638261661448142890) (lf 352267)) (node (lf 101166882275492) (lf 109962706092076) (lf 101166882275492) (lf 101166882275492)) (node (lf 119311039013061) (lf 126458199326806) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507191877809) (lf 7305676339897124077576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733704834072708) (lf 1117015860944044039) (lf 7969885260326791331908) (lf 810733704834072708)) (node (lf 3691405347) (lf 8265105214304626065460) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1117015861346893920) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 7010501415318493364236) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404369013426366930954) (lf 131951596797976) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416622745) (lf 9150593966940080570422) (lf 12416622745) (lf 12416622745)) (node (lf 122060489179290) (lf 1103503964563554326) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522851) (lf 8781505944386189901844) (lf 3522851) (lf 3522851))) (node (node (lf 1008911880453062808) (lf 1116978477548388380) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14161600707) (lf 8486403099391829803072) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 1103500669249847366) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 828753601639006240) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7453277327278972731424) (lf 155653)) (node (lf 3422871587) (lf 8265006121918684200988) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 125357211287616) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103503968053215306) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 10469212171) (lf 999900283755282474) (lf 9887652990688889487364)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 125358956118106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1153054011731607728) (lf 7010555456314998652936) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10256632912558071889926) (lf 7379400274593406222360) (lf 8191264204709729747014) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1080989263351119972) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 8412679151501408124952) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 1026920779055136822) (lf 16711622809) (lf 16711622809)) (node (lf 794653) (lf 1103473178908606496) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 7969930269934786052116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3162463) (lf 6494019616045590200356) (lf 1597587)) (node (lf 29140078338053) (lf 136349911810076) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151028807) (lf 8486511185782886891584) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846502) (lf 828743704423596040) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731789) (lf 1026919677798285323) (lf 7969849220534656024624) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1080958477025542188) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027366541) (lf 15436071014) (lf 14027366541) (lf 14027366541)) (node (lf 1108019663920054450) (lf 7969849198544423469064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 8486276976612030644248) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 9150666023434607001652) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1103486371437723656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 8191327223218675843084) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 9150666008041444212760) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244535) (lf 105561572507706) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321431) (lf 1103492970386636836) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7674701308757696561188) (lf 11074084997)) (node (lf 125906229502117) (lf 1080949680932519964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 1621361844068073544) (lf 6493947543058389352456) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 10134659219) (lf 125351036928011) (lf 891820490707484740) (lf 10134659219)) (node (lf 3288719403) (lf 1035926877187293236) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8855473100950141190230) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 5903624713299868942348) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 8412535036313332006936) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297584074776) (lf 1103489670241091596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3490065) (lf 7231844334202947633172) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 1441187619047604256) (lf 1032250) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 1103489672254357546) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 7305766419586253045782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 909828290939273254) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 864785690750566444) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 9150611991234194735176) (lf 4899512329) (lf 4899512329)) (node (lf 13503521126143398363182) (lf 7453223270889304653832) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 86321931657363) (lf 16107044871) (lf 7305793463174249873470) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 9150485879449511854132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 9150666044325327929434) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 828744804203675660) (lf 2105533) (lf 2105533))) (node (node (lf 119309428007049) (lf 7896107267041817853976) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 9150593986187843141784) (lf 1103512760522489876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195163) (lf 7674638249566820237332) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516176400) (lf 9150404801462079504412) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602264933327044768) (lf 1080989262411497530) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023779) (lf 134704134553680) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7674638252865355120666) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3293521) (lf 936849888300892192) (lf 286727)) (node (lf 11476967587) (lf 864776898818342940) (lf 11476967587) (lf 11476967587)) (node (lf 1459221259681832964) (lf 12885934144) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7449927719) (lf 1103512765085892696) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 1080949679992307723) (lf 8191264189316566958122) (lf 11610988677)) (node (lf 10994520702000933650442) (lf 136350985551916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 972891882211803272) (lf 14630764634) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 679987) (lf 855785093397463048) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 8412417942723020161048) (lf 8191327255104513048646) (lf 10256777044238822162438)) (node (lf 1482805) (lf 981883683269722164) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1117019159881777254) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 7010555458514021908492) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 9150566928849641881624) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 9150666024534118629430) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1103486373048336416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 8781623037976501747732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7674611236765148987428) (lf 872488965)) (node (lf 10773348923200854310916) (lf 8412697168098940895260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8855464081656258527296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 100059450884107) (lf 8191264192615101841456) (lf 3288473609)) (node (lf 103915460059301) (lf 7379517383576880857140) (lf 103915460059301) (lf 103915460059301)) (node (lf 13557596300) (lf 8412697199984778100822) (lf 13557596300) (lf 13557596300)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 810731499703140376) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 963870381587251254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1103496267042521096) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7674521155976508391444) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 774704901707366428) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956087) (lf 1008916274136809530) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338137) (lf 1103478676869480486) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 7453250300183650320406) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 7674737337554715590692) (lf 13221601413)) (node (lf 30239724199971) (lf 98967589650476) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 15235375275) (lf 7453178234893030866952) (lf 15235375275) (lf 15235375275))) (node (node (lf 10403111059) (lf 1026926274868150279) (lf 999906881764573252) (lf 10403111059)) (node (lf 3154468903) (lf 105565196386356) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1117010363788755030) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 900803493190123544) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 864791192469504054) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1103500665357533196) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))) (node (node (lf 1827007) (lf 8412526031313100505116) (lf 1827007) (lf 1827007)) (node (lf 106115691389089) (lf 1008926169741606970) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 1103486374122078256) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 8781541974282720559126) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9740205143287027277830) (lf 3408255) (lf 1071957877524906022) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 1116987273641410604) (lf 11879637129) (lf 11879637129)) (node (lf 5973286921) (lf 1035937873914544200) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 1026938369496236043) (lf 7969885257028256448574) (lf 99516339658901)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 8855464099248444571744) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 7231817308207136849932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7969822186296669536392) (lf 9150485864056349065240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087579) (lf 1103475377260806166) (lf 6376087579) (lf 6376087579)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 12953329817) (lf 10469457948) (lf 12953329817) (lf 12953329817)) (node (lf 5033730115) (lf 126452293746746) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 1103489673596534846) (lf 1892579) (lf 1892579)) (node (lf 3342661) (lf 972878684917268506) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7674701306558673305632) (lf 286739)) (node (lf 12013854883) (lf 8855337961075482624028) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 963875881829974080) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139271) (lf 11543085067) (lf 8781623050071129653290) (lf 139271)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 136354475212896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 936849886690279432) (lf 2007251) (lf 2007251))) (node (node (lf 12282175639) (lf 702645113209454616) (lf 8781623070961850581072) (lf 12282175639)) (node (lf 1387137825643986964) (lf 1008905281033994292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 1103464381204840456) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 891813890684928012) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1008889887871205400) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 12885426234) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 1103500666699710496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7231844335302459260950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 1035933475868033088) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121098343) (lf 828744803935240200) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436219409) (lf 1008906378532012043) (lf 8781623053369664536624) (lf 5436219409)) (node (lf 97318390243469) (lf 8412535051706494795828) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 981902374967394390) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7969885227341442498568) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 8855247886883911794712) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1103463281961631756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 7010456383720266088468) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 8412490002516081475612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732417495893935570990) (lf 109959619084346) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332689952801) (lf 1103490771497566246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 7453277321781414592534) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7969930278730879074340) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 9150395803058917769260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286983) (lf 8486484168583169130568) (lf 5973286983) (lf 5973286983)) (node (lf 15168258218) (lf 7231844327605877866504) (lf 15168258218) (lf 15168258218))) (node (node (lf 14161240211) (lf 1008916274136809479) (lf 1071965575314260038) (lf 14161240211)) (node (lf 7449468967) (lf 8486367063997741006900) (lf 7449468967) (lf 7449468967)) (node (lf 16174948553) (lf 9150593986731289870426) (lf 16174948553) (lf 16174948553)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715631349909) (lf 83571339903000) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 117659958689846) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930377) (lf 1103473178103300116) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777241) (lf 810733703289798684) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 1117012562409111610) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976446263456) (lf 1103496269726875696) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7231844337501482516506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109961364447364) (lf 702645106632753163) (lf 8191246172719034187814) (lf 109961364447364)) (node (lf 12416491657) (lf 8412580083304722071596) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013063) (lf 119861129461846) (lf 119311039013063) (lf 119311039013063)) (node (lf 7583965233) (lf 828755799051681800) (lf 7583965233) (lf 7583965233))) (node (node (lf 702645114753925252) (lf 1026943867054456843) (lf 8191327250706466537534) (lf 702645114753925252)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 7231844329804901122060) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 981884782781349942) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 1103490770423824406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7305766418486741418004) (lf 3244321) (lf 3244321))) (node (node (lf 123705863938201) (lf 1026906483658801180) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 8043681241621995257920) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1103500669115629636) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 8781623041275036631066) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 8191327234213792120864) (lf 1204357)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 8855419045659984740416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 7305541231908302716936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 864790088797028363) (lf 1071957878195994672) (lf 647179)) (node (lf 11068262641749675245580) (lf 8855473077860397006892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698504387) (lf 136354743648356) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 7895981166252251250712) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 1026919679543509044) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1103473177297993736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 7305766414088694906892) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 1026904286380720152) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685058205) (lf 1026926274868150330) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357932669026390) (lf 1103478676735262756) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3375405) (lf 828752501456273430) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 936849888569327652) (lf 4630683653)) (node (lf 15369347237) (lf 8486529180390187106332) (lf 15369347237) (lf 15369347237)) (node (lf 126457260597442) (lf 119860189937736) (lf 126457260597442) (lf 126457260597442)) (node (lf 7584129097) (lf 7674521149379438624776) (lf 7584129097) (lf 7584129097))) (node (node (lf 1812111379) (lf 475147) (lf 936853188446388286) (lf 1812111379)) (node (lf 792728653582860428) (lf 864790088797077556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 9150593984532266614870) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 8191291192222633558024) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454856) (lf 100065759117336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503578662) (lf 105565330604086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1103475376589717516) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 7969687075554907602964) (lf 3244303) (lf 3244303))) (node (node (lf 1319063) (lf 6715425576528734748700) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 15301640250) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 1103503965637296166) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408183) (lf 891813891356016662) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3449251) (lf 828759099599880230) (lf 581639)) (node (lf 12282290339) (lf 100067101294636) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 9150593976835685220424) (lf 5436416069) (lf 5436416069)) (node (lf 62129856897071) (lf 6125057697579801018376) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004497941) (lf 14630469643) (lf 999913478834339920) (lf 29139004497941)) (node (lf 35737416605713) (lf 8043681235024925491252) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1026940570264436826) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 8191020978444014092300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119309428007061) (lf 8412580072309605793816) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 126456051843126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570696) (lf 1103489670777962516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3408153) (lf 828755799856988180) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293649) (lf 8043600157037493141532) (lf 53330676293649) (lf 53330676293649)) (node (lf 7121298999747529801888) (lf 1080987063388209210) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 828753601236353050) (lf 3473729) (lf 3473729)))) (node (node (node (lf 614411) (lf 810733698323546123) (lf 7969786166841337839658) (lf 614411)) (node (lf 96768164659336) (lf 8486403088396713525292) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 131955757547606) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419117745) (lf 7453250292487068925960) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733705035423876) (lf 1117015860944044043) (lf 7674755369545411149892) (lf 810733705035423876)) (node (lf 3691405331) (lf 8412679166894570913844) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470487) (lf 8855473108646722584676) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248952545) (lf 7969732107153134878732) (lf 17248952545) (lf 17248952545))) (node (node (lf 10404369013426299748362) (lf 136349643374616) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16711622837) (lf 1008906380545622070) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 1103512760656707606) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178789) (lf 7674728321559367811092) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 85770363158556) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 900825487046672448) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370116) (lf 1103503967784779846) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195211) (lf 7305658338692754096160) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7674638256163890004000) (lf 286725)) (node (lf 6644097059) (lf 8412580074508629049372) (lf 6644097059) (lf 6644097059)) (node (lf 1459205866317692932) (lf 126456722931776) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449927779) (lf 1103500669920936016) (lf 7449927779) (lf 7449927779))) (node (node (lf 9887652997285959254020) (lf 963856087935844363) (lf 7674701312056231444522) (lf 9887652997285959254020)) (node (lf 32438747504683) (lf 125355869110316) (lf 32438747504683) (lf 32438747504683)) (node (lf 936859236700815496) (lf 126458467762266) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140753663295664) (lf 7231916385199915925512) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10256777027746147745798) (lf 85772107743256) (lf 7969930297422576746566) (lf 10256777027746147745798)) (node (lf 12282388643) (lf 8486484157588052852788) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1117018060370149476) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075))) (node (node (lf 119857237680274) (lf 8855401009271242670104) (lf 119857237680274) (lf 119857237680274)) (node (lf 9150449853405433594008) (lf 8855473083357955145782) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 191321466421276) (lf 1103475377931894816) (lf 191321466421276) (lf 191321466421276)) (node (lf 3211559) (lf 8191291198819703324692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3211615) (lf 828755800930730020) (lf 1597603)) (node (lf 55528894341157) (lf 10470015004) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 9150593972437638709312) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 7010429355525432049672) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473613) (lf 1080962874132037639) (lf 7453367408067613327408) (lf 3288473613)) (node (lf 97318390292645) (lf 1116987274044571692) (lf 97318390292645) (lf 97318390292645)) (node (lf 13960298692) (lf 136355548954736) (lf 13960298692) (lf 13960298692)) (node (lf 2040053) (lf 7305793433487435923464) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 8855211858086892765208) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 1080962875072053300) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1103489669972656136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 8781623033578455236620) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 1080947481909264408) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244527) (lf 13422362682) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070935) (lf 1103496268921569316) (lf 14967070935) (lf 14967070935)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 7969849213937586257956) (lf 13221568645)) (node (lf 125906229436549) (lf 1116978477951549468) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 136352864600136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 828747002958528520) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403094675) (lf 131948912001035) (lf 909834889216999492) (lf 10403094675)) (node (lf 3288719399) (lf 1080962874132086836) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 1035945570495938646) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 6051198665889813790732) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507029) (lf 8486322012608304431128) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957911) (lf 8486367065097252634678) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987383320) (lf 1103490769752735756) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178773) (lf 7305631310497920057364) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 7896017197248293535772) (lf 1826971) (lf 1826971)) (node (lf 175926222913568) (lf 1026938369496236090) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 1103490771766001706) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 7674701301061115166742) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 936849888703545382) (lf 79791760533807327459983364)) (node (lf 12416508069) (lf 900814488306401324) (lf 12416508069) (lf 12416508069)) (node (lf 5973352521) (lf 1026930674659786824) (lf 5973352521) (lf 5973352521)) (node (lf 110621361578709332299202606) (lf 7674584199774221926408) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 16107044875) (lf 7674728344649111994430) (lf 99516071190675)) (node (lf 11216124835161333678096) (lf 900818889976905780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12470404365078690807826) (lf 1080983765792981082) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007229) (lf 6051225687487578062860) (lf 2007229) (lf 2007229))) (node (node (lf 6789122479188201341064) (lf 8265042148516679974936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 8855401025763917086774) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117015867454455960) (lf 1103469879702585366) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315))) (node (node (lf 10805813401) (lf 819740902544556060) (lf 10805813401) (lf 10805813401)) (node (lf 9445602263833815416992) (lf 1117018059967332410) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876195) (lf 134704671424600) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 7969786158045244817434) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 972878685319921696) (lf 155659)) (node (lf 12013838499) (lf 109961632350236) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 8265105220901695832128) (lf 13490495683) (lf 13490495683)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663))) (node (node (lf 11611119757) (lf 810742494416699403) (lf 7969930282029413957674) (lf 11611119757)) (node (lf 11611234467) (lf 11543756844) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 882806691161735176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268893331) (lf 8486204919017992585240) (lf 8781650087062056714310) (lf 10268893331)) (node (lf 29140480991253) (lf 8412724202890844700724) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1117024657439916144) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 7674638245168773726220) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 8412724187497681911832) (lf 2214830107) (lf 2214830107)) (node (lf 1414164371814563866) (lf 1080963974583681078) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 1103489671583268896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 6272586621870053474326) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 7969759141945038684196) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 8486484144393913319452) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 9150611986836148224064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584145509) (lf 6051207670890045292552) (lf 7584145509) (lf 7584145509))) (node (node (lf 5435957257) (lf 864791188308672523) (lf 7969930285327948841008) (lf 5435957257)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 13960249484) (lf 8486484176279750525014) (lf 13960249484) (lf 13960249484)) (node (lf 8523817079) (lf 8191237149027105013768) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 98966247473176) (lf 48930482233367) (lf 48930482233367)) (node (lf 9002839869819446395028) (lf 981884780365168694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1103500665089097736) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7969669061156398088212) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 7084324429206577840156) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956079) (lf 1026930672914726970) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338081) (lf 134702523793446) (lf 6510338081) (lf 6510338081)) (node (lf 3326257) (lf 7674611229068567592982) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 7674755351953225105444) (lf 11074183301)) (node (lf 56628540137507) (lf 8043591158634331406380) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 8412679177889687191624) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761226) (lf 7674539163777948139528) (lf 15973761226) (lf 15973761226))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 936857586492899398) (lf 12013723795)) (node (lf 4228243499) (lf 8043645206227906461748) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 8412724223781565628506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1117028512710705334) (lf 828743704692031500) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119307280507017) (lf 10201022488) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 1103464382010146836) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326229) (lf 828752501322055700) (lf 3326229) (lf 3326229))) (node (node (lf 999903581619568790) (lf 8486313007608072929308) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115691323553) (lf 1026940568519524410) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441441) (lf 1103489672657010736) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244351) (lf 8781623039076013375510) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10268778629) (lf 3441023) (lf 7231979452087373643814) (lf 10268778629)) (node (lf 12416508041) (lf 94566456180780) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 9150666034429723279432) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211025) (lf 7674593206973476683784) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190661) (lf 1026940568519524359) (lf 7969903271426765963326) (lf 99516071190661)) (node (lf 16174817457) (lf 125356405981236) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 9150612004428334268512) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 7305604284502109274124) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7969822190145161576584) (lf 900803496814116888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 8412697182392592056374) (lf 12416639129) (lf 12416639129)) (node (lf 6107586587) (lf 1103478675795738646) (lf 6107586587) (lf 6107586587)) (node (lf 3440925) (lf 972878684514615316) (lf 3440925) (lf 3440925))) (node (node (lf 15100813465) (lf 963856087936090140) (lf 15100813465) (lf 15100813465)) (node (lf 5033746499) (lf 136347898544186) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103503967247908926) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7969849208440028119066) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 7969849211738563002400) (lf 548883)) (node (lf 15235080355) (lf 900805695837372444) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 8265123235300205346880) (lf 13490495621) (lf 13490495621)) (node (lf 131407143526567) (lf 6272523563778688778248) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 1080958476085461003) (lf 855785096081817648) (lf 385041)) (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 15033417824) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 972878683709308936) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 6715389545532692463640) (lf 14429659287) (lf 14429659287)) (node (lf 169328347742228) (lf 8486529193584326639668) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211661586583) (lf 1103466580228128776) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935))) (node (node (lf 2214830101) (lf 8486529178191163850776) (lf 2214830101) (lf 2214830101)) (node (lf 12953559213) (lf 963875879145439290) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1103512761327796256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 7674566193072293806102) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 7674638258362913259556) (lf 2483134469)) (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1080969472141819968) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584145481) (lf 7010438362724686807048) (lf 7584145481) (lf 7584145481))) (node (node (lf 82209907429036952849055752) (lf 1026920777309929483) (lf 882809992917844030) (lf 82209907429036952849055752)) (node (lf 103915728511117) (lf 8486322028001467220020) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 8412724221582542372950) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 9150395792063801491480) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 1080963973643714614) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 1103464381473275916) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 7231817312605183361044) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 8486276978811053899804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719070832541742) (lf 14362001466) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510288929) (lf 1103492970520854566) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 7674638250666331865110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3375481) (lf 8191291207615796346916) (lf 73735)) (node (lf 10847144912192639614982) (lf 810742499382820908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 9150566955237920948296) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051963562) (lf 7305631303900850290696) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7748434236364146507923) (lf 1026930672914726923) (lf 936859785516154954) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 8855301945472603127860) (lf 7449600047) (lf 7449600047)) (node (lf 16175079633) (lf 8486529214475047567450) (lf 16175079633) (lf 16175079633)) (node (lf 141303956054201) (lf 7453151215494289850380) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307817394325) (lf 7379562404179991855128) (lf 119307817394325) (lf 119307817394325)) (node (lf 7010591510958326464662) (lf 119858981978166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622395033) (lf 1103478675661520916) (lf 123709622395033) (lf 123709622395033)) (node (lf 3277079) (lf 7010510426915794632724) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 819740897981153308) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 119855223881786) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564909216) (lf 1103500667773452336) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 7305631313796454940698) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106507) (lf 900803493189845003) (lf 8781650069469870669862) (lf 106507)) (node (lf 12416589961) (lf 8855301941074556616748) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614601) (lf 123159664394326) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363537) (lf 7010528434717234380808) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810733705035423890) (lf 1035951066443415559) (lf 8781623061066245931070) (lf 810733705035423890)) (node (lf 3959857203) (lf 12080627764) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1035951068054077536) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 7305631306099873546252) (lf 17249018097) (lf 17249018097))) (node (node (lf 10404224881745549475850) (lf 125354526933016) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115288703129) (lf 8412724203990356328502) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489244874) (lf 1103496267982045206) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 7674701299961603538964) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454621) (lf 1035913683047759900) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 8265042170506912530496) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1103512763743715396) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 828752502127362080) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 828753601907441700) (lf 1335429)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5682263782215928414216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 900818886352863243) (lf 7231979457584931782704) (lf 647215)) (node (lf 1351106279510458404) (lf 9150620983040286703660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415749) (lf 15301853284) (lf 14027415749) (lf 14027415749)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 8043555118842196099096) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 8855473082258443518004) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 1103475376321282056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 7969849200743446724620) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 8855473066865280729112) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 1035933474257109050) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357932668993614) (lf 134702523777060) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3391789) (lf 7010501420816051503126) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 972878685588357156) (lf 4630814725)) (node (lf 12148056197) (lf 8855464061865049227292) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 123158724870216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121000009) (lf 7969669054559328321544) (lf 8121000009) (lf 8121000009))) (node (node (lf 5570207763) (lf 119852807700491) (lf 972881985465417790) (lf 5570207763)) (node (lf 846773498580123788) (lf 900818886352912436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 8486529212276024311894) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 8191327221019652587528) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 7896026202248525037592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578646) (lf 7896071254737473241142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1103478675124649996) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 6493974571253223391252) (lf 3260687) (lf 3260687))) (node (node (lf 1564833) (lf 810733698726395932) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 15435874362) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 1103512761730449446) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3506553) (lf 855785095410728998) (lf 1122313)) (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1008916276150272072) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 6272631650169745866760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29138736029701) (lf 15301640199) (lf 1071971072872398928) (lf 29138736029701)) (node (lf 62126769446957) (lf 8265042163909842763828) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 8855473103149164445786) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 8781316788803793485836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101715631349897) (lf 8486367048604578218008) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 1103490770289606676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3424537) (lf 7010528441314304147476) (lf 3424537) (lf 3424537))) (node (node (lf 10625612834976674545680) (lf 8264961085922410414108) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 9445602264933595545776) (lf 1117015860944044090) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 7453250302382673575962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 819740897712504843) (lf 855785095679164458) (lf 1155085)) (node (lf 101166211170440) (lf 900814491930394668) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502109321) (lf 136353804124246) (lf 119310502109321) (lf 119310502109321)) (node (lf 140753663541456) (lf 7674611221371986198536) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237015) (lf 1080989262411497479) (lf 7969930296323065118788) (lf 1237015)) (node (lf 3959840803) (lf 8855401024664405458996) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 828753600296828940) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361555) (lf 10201579544) (lf 10537361555) (lf 10537361555)) (node (lf 136901614280857) (lf 8486529194683838267446) (lf 136901614280857) (lf 136901614280857)) (node (lf 999919527894007962) (lf 134702523695130) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 117660629778496) (lf 14161633475) (lf 14161633475)) (node (lf 134155788370084) (lf 1103512763877933126) (lf 134155788370084) (lf 134155788370084)) (node (lf 3244363) (lf 828755800662294560) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p41990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d2685c67523651cfe68286311a15095602d825481431cfc05052998a9a152403a529787e24a56288843aa527016c19b91e0a523155c2ed528fa3fa02124f4c9d7075a27a23a6c8450e99499e1df81de8e7302849338738a51b1fbc390528b86de0d6239dc0a10ffa1cea944d22b03c94a1e0038064a3c347840505285859a46da941c7f10ffb21943fe51e380ae028439c88630e4201a400391ba8fe702848f181068e7b028439c873d10c6215439087f300ce0024214528188be132293fc4d70d0d49de03c9276a4fb19cc265527b877e27fa93cc4f5241d472e19b91caa4ef030419b920ea4eb00b404252738e4a1e52938c05708a610aa3a1c743014149be050873910c61c84034526d809a0242935c057025a041a934c5b5247d499e43188050995499639288088e0f015c38352638e720282930c453099146ee8dd82548fa31f44050484f90ce213c347525180ae494292fc3890769497639287a8a4b711c421d525987e210ea92bc12d24ab02ac036c05700d9494e2d585a8a4a300c4032524f80ae4762926c05700661194033524b877e0b9a924c5b5099d472e02b91ed105a1e341298015000e472a8f6c0570e521d648f651e1a3c209623e8c73f108a1f42923c7550ecd474600d80a123a21c22922c82d0f31490e0e483588fd321543f447f98faa1fe28fed1fd0141490639d80a0a3a70e2405091d302ed45060509141099148fe05084cf2283450439c523da3160f1a91dd21303bd48e602b80a30102019c91bc7250e6148d6060810485130e24144523380f60a22918c1bb037148be1d483c0a45b21b43e2c8670f8948ae3aa87748f2f21143cb5229901e1f5439b47358f3220b439a5227856a4812912c1f90bb5462e42d87da8e2f1c5c4074871905a1c4a3e1d18b0f85216e42e885a8e831d040504819903220cc4385223824e0c4a8b1c2f706251e463c8916305c548861e09191a3221f0a8cfd19f0621487e26b8684a43b1ae42c786f2a4370bdc188521985f20ecc1c6486990d621a48d247498e922194391520d85ee48323c9c0a123a21e4a90bc8630f21485642a8788a4271dd4392c8550e4948460c581dea41f016405091e30219483618891830719482e43587c2a41301dc14d8084a40f0dbc1dd51e78f26479c172515d80864572397c8650e5d46ce8d982e4a40b012c04851ef80f6016c10191ef05161e1c901c8650f2547868f08788a40307dc1f351ff80b647ba8fec73910c61cb28fdc0a705360b928fcc041012126de4db89cf044e28f28efc7f90e2f028438b87428e1f1cf4050470781421ce439e87070e1e1c843f991df00d147de050842b0e7a47d642a87f2a3e71e3441687f6a3e31c5417251ef840609528f6c065000a04128f5c08105c647a639791e790ca1e9a8f2d1e301411eb63d680a08eab21543aa51e38eaa478642a873c8f5b1cfc8ac81048e2b1c543d651df801210aa8eec1a9235d476e43187508e17016438551d980ca46c605091b10e41475e33882e6a38f21143b44785a38e1e128eac8630f091d9643287648fdf218c3f751d38eca4746432873aa39f1dc40f051cd8f0a218c3b8470b8182028439c873b0e7a1c1c385870f0ee21d943aa81e102f2162c08347578eae21143c551cb820a01948e4c751238f218c39051c58ee6470e4328748a38311dc28f51bf8e2a1e328dec1f70bb146ee3c680a10e2a1d028dcc34b079a0eea8dbc20304a546d617191b381421e948d8c8630e7146be0248090a35b16242ec5169848245a23e0c4d30cfd1c7638e87c0a307460c3e151ab842a085c35251a9a31e1c7e38f8868a34f04641ae51a58d5e1bca8bed17d0f85468e17b91a18da60c4c8cfc8590f67219c3d951998d5646628cec7db07811c7e38f88570da5466e1ce86e8a3330c0419651978d4e1bdc36d51958d4e1bdc36c51938d5e1b4a108c2110051464638f87d6a31f1aec379518d83b60f0a8c5c71f0fae0f0a8c4c3c3067e461e3eb87bb90d61eea3dac0ff02d11c663da83c30e321f6a8c2c869230721ac3d8518185ea0c4a8bfc07309152146081833e8ec32144347471b8e361d828bec86b10ad45ee35386d8a2f307dc2ed51778e321efc19f481590d620528bac85d0f6945ce0818500a2e31a4c895516f85c207641e3516d8936129a8b5c6bb075a0cf2156c20d055a0a428a1c4b30cea450a8b4c6ab06ea0e541955167a2ce3aec2288eb48dc31be4370516788ce1154759516585ca1e148b1c8630f4945861cb86e8a2bf10f4364843aa2bb054c03a515b8fea456642287568423083c10886a48a431b2421e8520a2af1b142d4515582c2120403a51538d321a7c29151438012000422884292286132a8a8c6fb0dc1453e36186de904b058423f807482af055c2b3459f896a13342cf880510c620920a0c141229b031407a514b8aaa1b828a4c6a70dc1451e2e384daa28b0f5417851438fde450643188048a4f149c34d8520a27f174437445c58b8a1ba289ec6ab0482180a89dc46f22730fc421e513788ee10f289ac47d00e944ce23b843aa26311dc26d512f89d613b43518695065608de1238237005144b61cf86e8a2570e64374512984260a42893c61f222d4496378912390ae44864358868a23f1acc29b86d2a23b324c2978c7ca2371ad4369511985f20e941c551178426098a14fc2df053d) (q (ReplayFast.packedGroup 6 0x4d860f585d8a6bf462c1e1535d85be0a829adc15d03654d662f385fea6af0bdc1c8535585d20f7a9a9c85b0da50e4e17c83b307254d4602d87f723ea46fc387801104a94d3e03e84bd0fc5496e1f8925a876f0e241db534d8e5e1fc2787c0af014602b4787534b87de11642159349a51a01a29a3d1db0e594d160ca8080876b0b241df83b4a68700cc056934188ca01a299fc5ed0c9d4cf69468066a67713a42bb53398aae175299bc3bf24754cd619b8104a66713a42d08576a6630fc428d843aa65f0a5410091e6a64f47740d48049056e4c9a996c4f902190d3e288847502460d3c21d532b811e06d2994c03100d14a9696f866aa20b17d49525103a20a12d425f9102a20b44442599104a50b009406480cb0886185430d86a48f2b080c1668389051a1e5490a928487ab0f541eb91dd03520124993c2b525ed4a1619b9284869f0d1c1a7932587fa0fec352532380f60b3c3c9874300321fe421451d380f60b3c8e95321873a0caa3c9c07b059e0e243c9531f8f0a09528dbc337236e1d5c129531d866e02ec942875702094c6e1ed83d50dd14c6624084daa62f11d42205315818a050c07a53138b160782988c6990db547ce8f98256a61f0c04195530d88f201d21e9c3d30dd14c2e016845f2613450c0335307901e133a982c2f10cf21ba2981d18707814c062f385fca5ff0ba48fc467d8cfa1ba297ec0a3005a019297dc389059e1d8c90b92f9002a0a3297cc38902ed4786100828b23c208b297bc0f501fa032419552f58cd617b432a52f38b761322978c3eb08514bbe417878ea5db0784975c0830e5e1dca974d24908394b9e12a801908554b96163860d0ce21992971c5e70ca947ce8f9842ea5c31d2c39852df8bda18a296ed26509914b6e90981e0a4e30a6493852d98e96038a96bd14300c94b5617b838a9e43183c79052d386221ecc3ec83c0a5a316ec0f052cf820e456438852cd85721ba2965c50b087548ae2d984f903c248ac0835165a2ca0952964d1db0e8d4b1e27f810ca39f1f8c8e752c580460922961c0e9046600a2960c6550bce17d412452bf877a0eea95ec3f108854aee034878525094ae63928068a56f1aac3538386a56b183c959c3eb0855497e269925ea51f135434351e7858a479c145528180960ae493bc1ad012149d601180cf065a0922939c72500d949c601b820101021cd4145479180f60a541008790a4c749cc034524b8faa0f0a924c3f707ea1a9291cc06523924ac28f7c7bb0f6147ae37b9148a3c31e043ca4863814e00dc14d8862a3770c9c8a5c04f01f1450e391886b8e5e020a433c73101050d7e09692b086af0d5c34e835e90cb09648f9842a8f230b143c847d380421f4a431c07723d5217603b928e90ab016c8dd485380b64782290c5210a451e5e1678796851301ec144484d815e4a02424c4b52491211e164924a908b0b4c93b484180ee48e241fc0b5228520f62599270907301dc93a4837859a47ba419c6a7229501a602b806880cb015c032406b80ae01aa033c05700cd05de03c817684a7016c129408580ee0212043c077010d0a2e03d828a82f301e40bc417d80f205f2216c05d085910ae02e842a810301dc040449180fa1242214c05d085110c602e8430885f0174217417b80f205ea12bc05b04ad096e02d825a84b3016c12c410d80b20432083c059020d042602c810882170164085449380fa124a041c07701050a3603d828c892b01f424a46d98d4e1b623b0c85d0ec1205e42e88168f7f21743df475f90ba1d7a3cfc8670f3d139e42a84e68e1b215438647fb90aa20f23c0c8550f011d2e42a874a8fc7218c931470590c61c123f0c8630ff508263f182088fab1f8c3f047cb8fc61f2a3dcc7e30f7102de41980b68ef721ac3bd45e38faa178a417c7d5109120b63ea884090571f5441748218faa2082407c7d5101d1fb63ea87ec904720b4423481f905a20fa3c1c82d0f05204e422882a9023211440f4777908a1dda3a2c8650e891c4e43287128e13219438447e790ca1f9a3bfc8650efd1a3e429868e8ef7213434745e39072178a3a2c8370bc5161e411858689cf204c27347139022139a104c77b041102de3a280b680371c4c00d47118e22006a386c70d00351c26384801a8e0b1c1400d523b8156015c91d528580b64a12958c0c1020b016408246e18d4e1b828a7c6a7229d454635391508bff1aa42ff432f8d560cba198c6ab066117f635485fc8c071aa430146018d521802196c6ab06590cce355833286571aac19546db8d4e1b6a36fc6a70dbd1b7635386dca55f1b0c8ca52ad87f210ea412c04710491e463c8828aa55704e40f052a9818a03e291dd23b00c94a9e03c80bd031605da952c5f300514a1e38186e890970a8c3dbc7b70f47212c3d1525f8dfa1a1a36cc54f0d8a1b6291ac2c901620efc171479780f60e243cb8176a36f016c19b92348fa7009407d47998b9a07ea3a8c0ad00ae0e2416492350ea2218c390805700f647b44168799250e0a323e8c5950b261f441db47cf88ea136a3cbc28d0ed31e5c3b44789905a1f4a1f2c2d300b6497c8db878910aa1f3a1eec3e50dca0f72401c7d510051d8e4318762a54701dc053829b006e0202438c62f05c91e3600d88710f194a8605d812702094a7e012801d08fa107294ec3f108394a6e21b85248f271e4c1465135808e) (ReplayFast.packedGroup 6 0xd4a6454e38f0e0952a70c19703c1537e05887f2a5b702ac01792da849b00d403b80bb299e0294398872d0eaa1c343f1824d02091e0e3c1822ca9bb13fc08354db85360202a6cc2df078d530623294c0a9af06b437454d581564b6aa69c4651be1533e0ca94cea9a301ec1018708a99f029404154cd806a064407154cb8e961d9aa64c19525d93bde01a80a51ded10c630782c701624d442188013003251d2a63d4a71d4e117475954c58b961ba2a53c451294d4b6e09692db00c9530e3908064a98311ac87c482b8b360f66415875a87a70f641e947178e2e1332a5fc1ff04a552f632d83ad27f552ee7128f6b08a63db2a5cc6b30da552de91b9250a96b080c42a54b38c1a51c28ffc2cd23fd1e9e3bf87a6884b0b1c0ff829b10ba02142128731242a0952a58cd2f08aa34a2a57c2970536397aa56c459219d52ae42c87b3230152a6235846d220d081610382050ef5529e2258eaaa94b17942ff54a38d3e1a6429254a185a6472a315c7b3062d189e31586990c4d4b8622690c88cfb19f41404fd788d63a4277bc19525c13bbe7778fd703223bda777c19503163bba2bac575094606c2a4fc6af0ddd527624d864ea937023c2574e2183fe51d270fc3a92349384e1f784949c2338447108e0f031a387a708ce111c2606447204e11832a062c70852e181064b840715499a92a3a42a4bc71922c55256229845f21894d369a6808286db1b1c1b6943aa5a70bd49695493a4ba0b92a48c7e7080d523e74b812f1c6952360938e34a917522c09681331e51522e7a081291f21522612d875702194f9671e81271c5541de9f28178a0eb522483a860b20ed5226307860d221d521e1d6918f290b0f04a41c7d510e54ef61cf93bca90304b40998f2c8e931d24032547f848a51f69d4832aa8f7179431454798e4e1fd422984290012019aa3bc64b0c9a188aa3ac2c710a951ce1f58449085151c60ff82d504a951be26492b9a5722022a36c04100e949163f487fea46702f40c881788ed70e2414b876b02ee001400a92328ed71dac8e392450e660a240038080a8d715cc0be5233858a48caa34c0c10219519e02c874088031004352546582e60e32a31caef143e03744bb54618dfa135c2ed545f928e18c44a2545d8d9a1a928b0c70122c1516e36383710db951661b393c0a8af0e0ca1d5455855a4b8aa29c49b095951462f285fca89f1b3428f544d873e023c15f441188221064014544b875a0f0aa24ce6b20c2113483154478d8650eaa22c23906654c7e98f80689f673ecc82e8337212d510e0398282a8830e54195543f85363c12a1ec6c30db550ee37d86daa873152ca0a543783f205aaa1ac1f907cd50ce1778686a8631964378542f8cd21a02a16c2410bfd50ae2a88522a8530bd406e8312a84f199c41187409e1b0a6414a8f0ca84b21643d9921a9df73bec14b9032a8231b04428534b805a3bce25c934a9dd73bcc77551778d6a50927a1cf7903223c7a779d4111e8606447794fd3a2ee21ba775ceeb1fa5508ea11833ea84b0cfc36994238e3a21829c2c6ab270950861018704a83f3fbc80b818d1e3d5076274857ca7a700b49e98066a8371ad417c8313283347bc19f519b8d56466aa0bc4d30bb5462635a82f9074a4622a0ac6c50db9504e3b0886e9dd73cd40ca8eeaa823062c0c68ed0a81f49348e48104a81b086410d86a48c27184c217540b81821fcaa04c07d09761f8aa03c2d30e1d50160ff822aa80703bc19954018a2e0fec22153ff815a02bc81b53fd8262042a9fdc6b70de1432e865845f21b54fe67b6845f1ed10a9e15393f7841a0a429fac04500e94fce37e868098d318fc31d8c6898c718d431c863118c521a64348856a7e310cc014535fa6be446a9e7c6c5279d4cf699e84289f9b3b6c0988ec08d173f343068fa6868712cc2299349085d0cee19d868b06854fbe2b98494a4670a5c919479b905e1e6a919c0810e6a48ca9f6c4b50e714fae8a18068a7d3187c13153e787e212a29f2d1c727c71ccc04153e1818205da9e7c54b279d4f1601b93c4a7bf00b404153dda46e02029edc03d01c54f660568064a7ab118c9ea8066a7af02ec0608ec2a7ab1d2407153d38e461cbc41c47f380b21fca923c177248e041a9e8c05300514f3e37c917aa79b058403a53cb8bde1b2c35253c9858a080414a828aa78f1304305842aa78b0a6c04291e9a3d20b929e1c50b088147968f2810aa7830c041ce832ca77f45d43ed51a9876646a29dec08f03710dfe1bf832ca777156437053b9870645429dbc0ed06594ed611c832aa7671bec37440fd89d215e207bc0fd003a03da9d6c6a727594ec61fc843ca75f023c16153ad8dee1ba29d5d17b0d3217fa9d4c6a10c014e9e0e885d6a74b126c99953a387520e3a9d0c37706654e2635785e7093615dc9c4864ea73f1964377539d82324e6e3668528a7331b341ad53978dfe0bbc3405395872a090419953938e02174a9c8c1c10ba54e3e37e86e8a71b01cc0b8538b8dfa13642ed53898cb21624377538785ea0eb419f5385872a1ba29c1c301065d4e061ca832ca6ff126c2be537d83ea17529bdc7c722ea458a9bcc6cd02320d6a9bbc5890af14dd62f3864ea6e707dc1f05371893615da9b7c5eb00514db6372867ea6d701cc24653698dfe0bbc1f353678d521ba29b2c6ff0dd14d8e2f585e90051))) (q (ReplayFast.packedGroup 6 0x14b461d853112c5449689286d28a7714ec623566581a2048ab31c4eb0866100a9dbc37b276d59861bb93b6acbf0904300565d89d61a92296c52d0a7625c2b2dc0f1048e0cc2b2cc6db22921b142af5657870a1b6ab2ac3710dbd594e2c08c8ca6b7058c9ad565185ba0b6c050564f89d2582ab1ec6c92c79593621b848aac97097c314564986de469ab23c62904d21222b22c5e50c01590e21b959cac830bd419f563f8d9658f621b8628ac770e040b85639808e09f2b1bc2430c0558d620a85fcac671aec37856318b0230f2b17cc970a723122b16c24b2c570bd435a833cac435884601562995ea2bb429c8adaac4314e45f8561d95da1604575555bac42556cb0e56278b023222b12d62112ca25f4b11d4eb18fd588663b8c950a6630fab0fc43b0c4d587663f852d188d586e35786b50d622e2a57ccaf9161a162c5804af98b1e163457c50f3837e06ca4b2c53d0a5e14e44b25019a03214dc29f8c4ca033259c2998982a02b405487985bb203140562d985b12029586680b90f10b6a43d2b0bc2df0781585607191c503c1584e35791a0ac23099c36d560f8d9609842f28624ab6b1b2cada560d87465216a4286f0ac1710ec3145609aae20eb4a42555faabe1e82b03c55b229d58168fc8486ac070b7c11392d2ac03218488d558f8b1a563aab2c0dd03a65592affc6cb0be21a92afeccdb0b0233ba65ec5950b1a32f2afdd5fb1396160c58155fb8b0216144e455f99406160450255f7a3f212ba65bc595196d57d606c9180abe717ac11a85feabe31b2435255ef816238822d6c3ad2bde16dc2d683c32906463aaf7c3ad2236560c42b85af2242463aaf6c58315d550ce37f9432abd72d5c2c08b58abd357a42c08583143957a664185851435579e11395e5875a4b4aabcd5790a3d56fe16c95beaafb55f460055e39916160464a55e1990a1604647424d80b60932aefc0530839577634886930c45576e27f8edcabb3207c3fb55d78b1e1bbaaeac58519294dbe30185ff08364dbaae9c2ef07bd57462c28aecab9f161464b55cd8d960d72ae5c5530d8a45eaae4c6cb2b41571e113919fa33e446aae2c6f72b6d570e36681190a45570626b85d8ab7f07441e355bd89ae174aaddc4d70cfd56e626a867eab6f1b1c1b886daab6b098494555b38aaa4652ad8c2d90d0556be0fc85d6ab5b089c200c2f506210ffe1ff8400ab571bdc33f55a98db6569e1358680ab4b19649cb422b8f0208aaad1c2d9057556861308628aacb0eb4ab2559f82e603f2acec6c90c45492e9258872ab372d5c1d68c8cab331abc35d8b7aab2f1604610519f85ea467aacac6c30c59564e8b1831305ea2ccaac8c1d703a6263aaa3c3972a8d18ae31586d2942b18ec31f8a14aa6f54dc503558f8b1e32b2ac6c1d32b05562e3e393538d5e4d4aac4c36906ad10960538424ab0f0e949af558583ae560e1d6935eab0305cc9ab557f804a008407c557d8b02300a18ac2f5062955ee35386f90dd155e634f8622aaef13ac014523da47a1b4aabac6fd0ba555ce17582c2aae31aec1d686f0aadf03640b981b6aadb536c96a5183a3064b5210dc21b041a17faab5c4ed005155a68c286f0aacf1054a2855658e324602ab1c4d30bb155863618622aabf45d418b555d8b1a163c63a555b8a5e14e461d462b8c562162aacc4ed0d49555e2ca8cb8aaab13b408f939aaaa74efc1e35551816a1ce2865d0cb1d2d553e37e85d8aa9b1a44374554b8d4e4ecaaa4d3572306486a434c8690da5551e17482c2aa8b105c25754aba956446a7b9c1d726bd3dc67b38f730dda3dc2aa1c65b27f5550631c8ceaa3cb01648f2553f8f8a4462a9ec3a9241954ee11e8602aa7308f42ff553783aa2572a9ac07302d154ce06380faaa630e142af552f8a5e25c2a96c47304f954ae1d9921929b748b4378546f815e51ba3b5c2c90ed546a635d91a8a58708fc961434f82a20d3a93ac0c524e9532605894daa8f30294a644f0d815e51e277dcf0d1df5501e02d9406a55702ac9554343815e0d0a1dbc2cf076d46de16991b6a99b02f4a665209806e4822a68c05b29a1529e22c94a6a80b00c4a0246138982184a634c63118d154a60548082a48f03049235345806a4d12985c0a926150a261678288909302cc42448478162211a420c02d108153ee25894faa76f0e749db54cf806a533aa93c3ad231d4e561ba9394a54301649504839814620e2419c6f9106550e637c9438a8b303b4a2c552580960922a91d51f1189548613b8682aa3f01e403d9356aa3b142c92d551b870a4522a8cc4d322f11cf639e800300264cf2a8bc01d004a1072a8ac6a10c51544e09694a0aa231a8c1ae550fa392019a99bc133005e4cdaa86c3eb0859542e14a9234aa13013c07d4f439e863fbaa83c6bd0d661ae4686550592e6160c48354a98c7a18dc3208cfea2cf0ad41784c6ba2ce1164a544c638c5e18f431d8c6a98c331946318c60a9f300b4a7c55038eae042aa80c14f090251b2a7fc1ff05a6094a98ac043262953f62f88028a9f70fb424a54f981464f7403254f7807e11742fd8408a8ff0e6ca3f54f58be6126432754f3873e4e3a9ecc02f27b153c618080f8a9df082c131523f859202d433a923ea9db0aac93654eb8a6214dc64a54e9804210eaa6dc19529b5539e39887810459539634a86910a511c7e38f86eea993) (q (ReplayFast.packedGroup 6 0xd825d4d7a90bfe087caf9979b2f2e5e6420980290d5241e4bab93b10522194432c8ba92ab658bc29d86af2efa315eb989742975357ccbcb856708265e6c0148fed276217fc24f821f0ace4fd463596531752315c2c08c5c9fdb13b408e93b10a4a148436681cd070e098c7f69083217e3f043ca9068af5357ccbcd841302fe00a2bd3c11106b95e9613b8c6aab870464ae186a327315e8e2b691a4af431a6c34e80d6af3f071406b579d83ce06e2bcdc41b2c6d5e66af985e70bfa17fc20d975709465c7c7cc57978d525e561cc9364af271d9c3aa9468af231b2c130960a8ed7029c3b5578f84d60d82bc6c6a10d320d6abc5c25d04395e2603a827eaf0f1d9439157858c3a1a92bc1c39903ee06e2bc0c5890bad5dfe0ae815b050124e61d48938aefb58a4b10962f2eca59dcb96858901fe5d6abbdc5772ef3071c2be5777822e05babb2d76516c15d760df81c503695ba60dc81b5018e452a65ec05101f1325665e8c9519a95976bae8c38aa0f1b34b2e43c5aa0e5ba2123d18b078908de1238236a7970c049e55569875255a490d548d8b4203f2a45d48b1ca652347125775852a0f02bb9c6690ca1556614a92d4a87f1b24aac50798bce529433497570ca240e6894976ca05f1b940dc5027a0f250fc8134f118dca1a0277ecefd20fa3c4414c90389dfb3bf414a829b1e113bf677e8297205d42ce82c8f25053642ca52cc3ad07522962bb8c3a907195176b98945caedf0e9455d564f8d36593abb6c6272daa4ab2b75c1832dd55176274945cac3f5b54b0f576ba73a513abb4d0971e260a6c81d574780a617f2a94c0392a513e661f980289c7f5d1c5dd4e2d9c7e3d2c716812d1e5d396e05d81069c7f396c71f81331f31396e09381291cb5440e25d9102aecf10f4292576596b214e45a747198e320c42bb1c7c5109e15c41c64237873a08dabb0c12106b94e1e35d9386aebf13fca05575d97de0e945c8575b8a56149caad575987520f0ababc5e72eab1954106973eaea70c04a2e5751a17e5d3e87086ed21c55d3606094deae5b10048f79386ae5706042bc54238d5e508c8c94237846e5cecba64ba98e3e464cb96942517515c1eb83972aae9b03a41964b2987522ca2ba5c02f00cd5d261f8973aa03341fc81d8295212d25964b29018ae8f14e45d35653aca6325aba2c35d01a21a927ebc4511fad5d0e3669558ae8317fc350832a8437179c32a821b2e7f0a4432a45eb8bfe1a842f485eb06625cf60748028ae770c0c1828028ae630c1cb985739839605bab9bc11702cd5cd60898166ae671694aa75731861200a2b97c9630a7a30fa892c6af22495cb657c8ade8deb1bbc37a86b717d60ea4619471f8d5e1c7ab95cba307662d2aaaed0bd0b764022921d24306b932562c78cb2931755744c5453b92fa14ec64a572982fe06cab93c1830af95c961d486f3245a0e3ab90d7210b515c8e86f86ed21795c860c081e703655b8eb718c0aae3f05fc07281e703615c7636684ed06121a92b17d62f19555c6e37a93fb19c2163467a571983ce073a8d3c6cd234d5c5e04784aaae2b04641ab571381da0ccaa6dc6a306b14e762b3939d0ab92eae1d494db071d2ea65d5859517512cb61d483ad16595886b108c0aae0b55c4b8286f0ae2342fc84d83bf201d5c3e1d4838aae1b0e944aa570b9d1a3d9c0999008931731dc2ca8c82930326044c5859513051cf602e873cae132e541d98b3cae0f0eb4b82c3a916715c0e0c0857cae0304849cd56ff87520e2c91686f4adfb1efc43756fb8192032c35256f986120d62b7bc1c103655bd690d83a923055bce2f39538ade3031c0da56efa1460e247f256ed8752550ab75c4f10af15ba63588cc6957b2aac1d98abcadcf32044bf853518915b9629b897aadc72ffc29b8958adc324bc29f8adaadbf29ec29f891aadbb14fc4b84a81950214dc48d56db950214cc53d56d997e214cc5ff56d798ea14cc61e56d58d921892b69cc7f12fa14d462356d18a4a072c28f495797e62cec0818956ad9f1abc3598ccaad9b1abc35a8b8ead97070c0d956c98c6218ec58f56c785e209e238bc4b10e2d5b161f8843ead870a049fa827a9a1318cc68451738b2a45cab60c37526d15afe0818fc0a35b07448d656bdad320caab5dc3ad078145ce26f9172ad73155c9c554178a92505ab5bcaa3044e2c92ad9c6c72b655ad626996b380e6155c24656b18d72140437756afa9061bc2b56c3ad249655c2b55c7fd100d5aa636196a78df215548bd56a58df21554a0b56a389a64a42b50c53d12ed5a7e2978c78ac971b2435294fd8bde53f22f8c5f12c952066aff80288a032064280569d901e1de2434c6af10d15a6e26a9432aba71bfcae95353a43a4d4c4375699846608fc01456978d9609842f784350c515a561c09368ac931b34b24569389aa12bab48c79f0fb15a3e27593caad1b48a4264568b80e61222b44c7e10e595a1e05088130b355a1604581b8ad0705cc0d9568186f250ea962c04f258959fe1c19446a32b1b142a791948dbf153c36f567d86fa1b7ab3dc3850dbd32c62c6858f196159e62c08a82acef549c8c2840095631ae435d8ab0930316342c78980aabf089caaf82a2aceb160452756738b022b3ab38d3bf062559be3d9875cacdb0bc413e566b803e008c07c566984e6121ab33c1b3036a14c602480f88a5b) (ReplayFast.packedGroup 6 0x630e0f381c730bd62e6c5c98c18d521a9cc4c58b98d5262e4c5fc63f317b190464d58bb8a7e18fc4bb58b98d526296620863b1889626664e8ca70c7a311ac46cc7f311a14acc4c938b0a5662cc34886952da2036434b86e70d5662e428d81c701ae6292c5cc52b31661a4434a86e70d56148c0e1811d314b599cc5258b780e262d620b848cb1671a4434a81c1037a148ac58c6e3315f16942eb538b8a561aa4c4a938b315b62a431898abad42323ac54cc910a7a25e249bc937044e266ac53c26b251d629635386ab31472bd44be80dd1449628635486a7313f3274653989d8c5e328ac4dc62f133562663488695086e5b42c4bc1f32c75625635498950c6a18ec64c58958d52624e64d98918c623282c47c6910d2a045cc478522b11b31fc29586910d2a623408b8522b11b623403980d90a36623e0e08168b11b1a5434896d098ff1a9c63f86a90dc631e431d863f0c6231f461d8c7b31171354c44c6690cfd4e2e37184d927224e2abedc03d2fb5621e27d84f91bf962163658360b10717b4328588186ea574aa9fd53f0fb1568e1d2911907820a14ad1587f8a164ab2c3ed6fb005161ee0e38576b0f302b49284c5798ae00a2c3bc27b04fa01cc1c358759e1e00b4937587180ae61c2c39c0ad016202d472c587180b2017471c5007815e02ac803586f877e0b24431525da4ba4942c36c63b147961ae2c6949e8a031ae428086f2ac2b02ecb0a524587da12449228408b0d30ecc17c838aaee717b4bb9527d896e49f2c33c7870e5e4822c32c0c7019615e2987c365261d618e26b84a6b0c319a499f585f8dce06cac2ed0b90c1e417ac2dc2d304b1616624b8402a9b71a6ca6d5857858e183c51d48658c1e0b4c43258558d9217c4c0a8028b0a730d45cf83b3168d614627d97b4affb028c034522181661d0a7ead119074a488240bc3692ff9140e3df8817067e1a342814ef5a906512a776ceed0322062c77a4eed9dda06547ea4f399daa3d1c0c68f38a9cf00dc14d94e72411613e01880668f57078c3bb87aaa91f523c09c812d1f8161360608106b097127c2ed5849818205e2c23c399036948ee1de923ab08b203c2645213825a484ac21c02d29a95036a068290a4bb4974171584185a61f8ac1fc46f24b160f61f784b9085560ee0168066871b0be41c65839859a53423c8cecd1d8e1e447655837804e00941859248a5134a240825835824e3b3ac19d063066e42e2c18c047226a01d423f85dab05f1fb439b56558d8e5952c16c39f2af5243e51b890f03b62822c15c6f90bb54b4605992d0ac334054b0c5829837a06cac13c04301f16096091801d00e951c61fc8442a6a31834a38878f105a190a51dd3510856004c00c8854922b2454614896103aa283248ac9151476074c4ca491583b6075c48a52f3889e4bcaa71c05900b60d02a68d4d129c5608e3aa870d09c2396a0a2c14530430314091581f823205baa49c0ad292601a2b4ac1f307325a52c0ec4b109951b7e36286dea6230df4120981b06561b9498885feb0371a842ff581386f6604a9a9c52f26a56066b9d802901ce0cb2c0bc589290d60562f784390c51604e12095f3227a17fc19783f700a2039c0145413a8261bcac08c6a30d3a148ac07c91b0a7a2a12540ca8115194f2e35593ca904f166c0bc8765104d60362fe849f2e7d602e13086cb301317b431258078b320282c02c1ed30070ee41ee57f5872a5fd2c00c24b04f55ffe1ca82412fe95ff6130827aaff71bfc177942eaff3187c24457f786c64662bfac363261d46d605a84b523695fce0298f98afe302b405a8e4eae5b1aecb9657ef8ae63f727e9c6bb1fa6463a93ec0b524f91c461f6803f0e215fb628c8515281949be02b926eafd71b848a486f709b55fa605a82e50996203c3d757e7805e02f40c580ab02f25e1c03357e589f2396aa39c4bf28e55f8e25984fb28e55f8625c83ef08515f7e2379330afbb02f40bc52ab8b664aaa9eac02f27a95f6e1f58449080d5f66a67934725415f5e2f38650af8f5f1c3ec57d5a0d20cdc85f57d3815a01a2be8c0a31de55f3e17b9612af9b46148b157cba9065d62be4c21f04f9519617c9464af8f1f14be2c2f70719484e05581df2426019abe1c7c507155f061c0816eaf7f049c1e157bd8bce58d2bddc2f70ef55ee6018946eaf6f0be41d2833c8f1b07fc3c694fea99300d4a644f0d89663c32bdac1271cb5440e2c49102af67023c2565713873a5c4ab60c3952d8146f638091bcaf2f1bdc9475209814e48229a2c0a526890dce36386f906e65e5a212c05d08495ec609592d88f5b01643d6470b80f21c2abd7c45f0066019a99ec12d1e1a114c8ac926b002e001499e540b80f2502abd6c0450421554eaa99162af57010c03a53b587364ed2bd4c5fd2be61042bccc39b0dd15e5e2ac86dcaefb0bdcbb3c0dd234159c6b389758a85b1794a1657339ede3a5c0948fc0acb716348c74ba9809a01440d8462d8ca244a431645eb97520e7412085ff0d42596c2f54ba997520e7c047823d2ae52ea69808ba909ae5d9cbcd95f3082600a4bbe97330ac55df6b8f84a304355d9e37e81eb0bb55cce0f5973297532ea498049819302594a5d4c5e7175158c6b188c3ea21b047cbb34ba9abe65e6c2098029175241e6278818326fd3fb63658261023e0d7275fd10d08b23afa62ec35b04ce)))) (q (q (ReplayFast.packedGroup 6 0x4912722c07d040238cc02c95311c7a06ec8468e851ca23a2c16780b309621ce271ece452fe24cba719ce33298238f23c9d0531d1206ec0fd81891f3e00fc3c98e7d1c763a8472682010f2f03043cb479380ae3f8c03487930e423eb47ef91db28d13f8e05680af21551e4e100932f21563f8c85084b50f253e7e7328fd9209e40ac7d0904327fe015c25a991c9d133e7c01f9001211a40147da8e88a11b61cc9975001a0023ed473e5053a15a42348299111298302d49974ff98c3e195435083fd042e10f41318121314e4e627cfcff91cca00cc7cf4fb5815601a4390921723b653047da93c91f595656056813124713e7e05580690e421ca48ed871529823e6c4238f9ea98304b40854e879d0e530472a553180fa0164060946922b21c42a60c0b1265d52de1f593c6a94f13ec085541d83524c4a9cfc511025235c2989c04901f5455e02880faa09b0b548f14eb1a2b2471c3bb8107262605e273dcd751bf6357cc438c7e9b6b36d4306860f1bfd36d66df860b1b6939be91484ca92770134c64493988a211ac694483587e61072418c6c30d7b19a4c0445bd802e10a2282c1ef0ba90f1e49c893a85671a9c37b86e9056613142c486f70d7a45ec36d852b0b7e1414ae29457070a0df42af850b1cde39ec75888310b7a25dc60281db078d20c64ba8c0315da2d641d6952705ea3f4c43688730f661f5491183c28b7b16f4603863317e116f61e381db03ae24f449789072cee0e7c113891a878f16f4418883522421f54a9383c716ba0b6435b939f0d013ac66248ca50c66327a73dc2b326b2179caf9823d301939be33485ed2b29392e1d483ad1661141637b86bd0db6569c15986f722f616fc36d86691c961414a984e4b8d4e46acae282629c3b11244b14c158bf63102594c3ad16512f2e5b18bc5074a303238bcbcb16d60e9460a46bd8566135c34d86bc85671bdc159917b03821a6cc1586bda2ae071c9bf43d381ae00a2159c1c70dee19fc34382b30cd219642c483d30e2e4f3c2d189630d7a31223cad385073203da35ec52b05b2310c61d8c3d0d7a137c37796b110e6040c3ea8b4f06da2fc49178ba68e2f0accb1886f728390f4e37b87170936156482642b38dee19fc33487950d0e387473d82b3008e01d40e38e4b0e2d0ace37b867f0cd21e54159845108b21a1c70e83d30daa3a521e9c6f70cfe19a43ca82b3039a3ac422c84511d461a1c73d99291cde183c19b86a70db657145c58f2307a62d1a791c3a916693ac60e586f70cfe19a43ca82b308b2114471e4e7b8dee19fc33487950566529c37b86870cfe19a43ca82b304ee112c22890c89c3b5e948a44795a786110428c917a85671bdc34382b3038e1e5470e8e4b84ee1b6c34d937e9c3b1c5ca8d479580ea09dc02390c508ba433a38bc5590aa616a2159c6f70cfe1a1c0e086690cda31ac1598eb31cae11740598ea7296e38742d59929039a072c0e38e6d1d3e61c471c8e4b05a601e438b87951cf6192c255471789461c5c7584e1d816616a40e681cb038e13d474f8e391c9664a40608e6d1e460cdc25894691d621d4c32584a30eca39ec70e818d25f152de2d186f7038e507624d904d8afa507434d96570abd3c8e2d481cd0396071c27a8e9f1c72211472542b38dee1a9c374846b29821bdc34381c1203664ac159904d1e4610741fb83f30956009c32a82b1325d3c8e0558051009a3dfc7918133296e533ac97d92f08390ace02982b3083a009cc97c3f7325b0fccb9f592b8dee1a1c9ac8271219d64a613293592b6e098c00f802708394aa602892a8b24f11bc2fe592583ea5ae2c91c261050164861b39382b23f446c8be91189deb3bd4a93591d8182474a7a6c299052e3d32c8dc2eb0d014a36016928d2ff9646634e86a10c45645e804812d1f7564560948f66b2271b9436d54198d82040ca0c567185ee59c279cc45929813bbea6286869d6f183c75b4e199dde3ce270ad9131c2a0a5470c5913852e0a6473059118bca1b0c31496112949643e1378628aa2b1a74a8a590d9d8e17ec769590b8dfe4e12c84c18d03c1641e3fe8494a6ab0e5c9aa5905804e0094185590384725c4ac80c9ed0b0a2eeac7fc4ef2ef563f66018585140163ee2c28a1eb1f32ee42c189ec93e727cc5e6858513e127ce2c1858113e5305eafc85850b06305ac7bc39b04720aeab57c3a92d5e5d62c7ac3a92f8e5d62c79c2ab23f163c691b8838b1df1a9c65355a18d261a4421b95a0b1db1b8c34358eb8c62267ac74d6c9162e18d458c58e7815e02b46ea410981760422c72c7ef1035638e94697e0b1c30bac94758b1b16662c2c6fc1f70bad63760ff98db858e0952c6cd2091a95635e25984c8b1ab1fbc3f258d3896a51bac68c489094a122ac62c40509594d36054934d2fc1630e1318278af5f02bcbd758bb8dc6623e0f798ae98ff31fcc4798c50a5603643488695022e148c2d398c32bd1623e63f988d311e62ecb9798c58a566314c67c6e3319b174cc65c1c10bb56316c4684d7317162ee35498bab11f62e435398c508aa119c23684613196623c26b853ab1971aa46f98d2d1bf2631e023929cb11f14ac06c86910d4e1a54c47806f318e6324c6698cb0a4605ac6b9836f04de2d846d98337039a37b2c66c15f1bbd632e0a68ddeb1931aa494e58c78a561a4434a8525029a3782c62c6a7188d) (q (ReplayFast.packedGroup 6 0x7f410a826f0b3e14540e781730a1e1e5c532ca6514de29e4318965c94f3614c5f683a5171529be5c28c31074a2fa2532d70714c729643188a5b94b62d141d98b9c94b70eb41d48b3294b3614c1d68f228f2f586452c95990f2d296667d8cf10c6233da3cbc6f110da1f143cb921917b22f7c3188bda8f2f2ddc5bd863116f1143e28785070d49146628c8a5b14ca0ecc53c451994b2298c1d28a6e8a2b145428c91aa8b3f0aeca3884f5276211140e881c1037603f43cb81250aa25c640aa80910b3e29cc5478e312496385a2cfcefd1c2a167c7878e6100da1c848ed8e5b020e03047984e159cca385477d8f0f1cc6396c0838f4d27ad1e5e15d8445070e07ec1988189035212bc23887971dfa386c7328e151df604c41e34e1b9c8a386c783829b205939167818e730146391270dc0b51c363916730813100da1c8439191db0e5e041c00280c101063ba23cbce410f2e423c83e90891d023c2484982c900ee39d23cbc79723ce39140568eba8f2f3ee485287971fcd391605a91e6923f187ca3893b107f2247c0e08e4529de281403982bb08f2399c720909b21b640fca6090829ccf4064729ce311795391636693991c8a39a435182150602105ca1584af03f60a0c0449524923f187c9d8844528e20fe448f8e671c8a39a4c5a850b0506012c7298fff201240348088ef100f60b3c73ac4b530e9399e30f94ef140a01cc15d84791ffe3fdc8079003052a390248fc61f28e24ec41fc8e6708f211cc73493e929de008c10a80730656609c48f8e751ede049c7e04e75826a04bc794491f857657dcb338181123e40641e3c3c71c625c344b04e6980e23912733c61f28e24ec41fc8a051c8a62d41418471009612ba502d4ef05050f1e1e3894a9243403c72981311f2120e630f83d328e220e4490801f04c60d9409083012731248630f83d307f24ec4a38864710725cec49093e929de008c5029321065e03d42a8811700e605bc0e081bb03de03f4af44e51ae0e5972721d11b170938c6b8483a9075a2caa711cb4307662e6a70bd71b2c361bc2502c61f07a6629c9d8492187f25cec35581212ea651749cc97430a0e14541b38363233656f40fd8187039d10662ff85fd083253bc1338e50923f247c2c089208b3f388c73f8e771c62385c7218e83015206442d8859f248e281437596ae9ccb399414c82951dc5399677082971f35398e167875322b2480c393828d309e60ec1c48ee69cc3015c7308fab1f1e3ebc7d88fa9059201e49f64e61815a02bc7db4e3d9a420efc69248398c3e0f4ca3884f527620fe441c81cb0382142c28a851909aa4a3c135826d02de123420b8e4527d2008c8d58cbd1ab262346f3483987a6187c9d88e3d10724a3a720d80f1519386ea578e1690bb517c4a448398a56187c1e9947104d620e40909811273120e613683d30a56187c9d8867b091a09ac13294710c8e4fa400f8023042a128c41c811702de39040f380fa907313d422280f91cc220e4a00851d0d4920e641c8f6d1d9e38947a78f5d1e5202bc14c813127a520e641c8f052102421473a80350b62634a41cc8391d2a3a347318e351c363a64167803b00b20a6405484b510b920e6017813700d61c8439191db0e5e396c7728f9d053220e2730d88d1ab138f61e983f90c3e51c427a93b10cda1354b4d98e1251e0994135826d1c7a11c428785070aa2144473093e9003e008c8d580f91bba370c6f28d591a4635c46f482cf00f602bc05d8129096a1fca730d3990d2e5cc4257808b07421ba271ec445091a128c20b8e3d04c639460908e45ae624e6271ec0231c7a32f407d811703ce05ba71ecf19210638f47b74e41822e05b271ec0351d2e028cbfe87230e561cbc40780850532415482c84b5099538ee0908e338d9a148a717c91b1362037452643d38c3e0f4c221879387fa19523a8c67b094d0f4e30f866d1ff21b9437f86fd0cf219dc32a869f0d421a641fe8217087a098c19a8121273231741b7826f05761e4c1e98e2f1fc638cc8158fa12092410c81a84710a4641440e381310ea23f62719c44509ea00c40348fb50e42485c8ed8e3327923eb4845900127fa51a423881bb1fc138ce80290a703823912717ce7d1c7638f473243d3888a0ff434c86a10d3e13d403e8e2f07a638cc02c8e3d1cf239cc73f8e7708e212c405a82c90a463a0491f920f0382071c2dd80c11c8138f627a82011ca238f4a34875324064f2474282cf1cbf0e241464e518376071c7438e4588e2454a719ce331c610f4e0188e4d1c8a02b478790a9200e477402681bb07a5391601880691ca24cbc72282cf2145394639487150e42476c728907b210e3ebc0e081c7108e51a47e84e45806201a4390921704023a24997828d038e5bba717c4451c5e4ffc72f8e451f4640b48229037209611c42919055038e04c43a88fda9c8b01f42588e449cbf397c81282c92051397e16282cf2065391602b87389c5f01f47308e5f1c5e399c1628059096255423c9c44509ea1014246850b0f2601f47228e8b1cc239a472f8e2f1cce0b1425d80592aa13a2e03e80331c9a4ffc82b8e51208a12ec167926e9c8b00fc7228e4d1ca2080474480ad200e3edc0dd95311fc93a2602b8069265e1c8485890a3059e5022728c07d20f6424484380ad09760b249374e4d815e4ae4c0e4e45807e391473f85fb0962) (ReplayFast.packedGroup 6 0x385c7608ec327ae3b441d583a5020e01e40be85930e1d3c8e0e481c5039a3b049eb94dd1db93c6639087f71dc13c3e16591d68fef1e2433c80ad268601b49288ed308da11647638edb1daa53bc30f925b1dbe144439e8ec08cf319e43fb4f0980ca01ac057846508b23b64769913b1da91fde76387f70f11385e0de81bb1d824ac476147f78fee383c0188335015a019439091db06be3b3c1a68ec124720ed470b8ec286bf06fc0e481c51d8a0d7c7604f0788d602bc782c4b524dd3c0e0e581cd03823b041da8ec48f9f3b6c3c88e0f1cc23b1409785b31d823b3c0e1826f04ee3b0c7648ecd00f2016c1df80b11d0a1dc40c781e28f233b6c7e68139037a3b12333c667098612f476e81cb1f99199e7818ec905aa18343c88ec11f9a04b476281bb038206fc76193d71dba3b4403c86ed066e0964429878b0f1e02bc8ac882f1db24b1c33385cd1daa19b43e7479185aa06f476280ab0272247c3c88eda9e07015c02f873d1e0a3c1c7608ed1038606f47618ec500f202ac3f18ecf0f4a3c2225ec4c1098612dc25e8ed51dba3b6476b847530fd1e46222845908ca3b5494b8ed28e7b1e440df8ec50e7a04b4770c7f71c1d1e463fb8e0f0f2201e476181bb1d8a04b41da47919c1e3b4416b8791025a3b3c762826b04ce07047668ec71dba02b4338803109861bb4a33926f10461164232846b0cce3b547698ed90c0a44ea3c8ce0f1da20b5c1da8ec5037607047618edd09861e440188ec704ca3b840568ecc8f23070476e84c305ae01648ec80ad0f133c3c766473d8fee073476e84c3038a3b0c03c8e0f01563c1478143b59e1e0ed21afc35f1d850ed678c8edf1c1e02ac7688ecd05920efc791833523da1e2438a83b5246a0b9c149866d225219ac765861f07123b543c88ec30e7a071c76e4f239c1e3b441df82c9015619e4763803124ba0a547659127222e3b54302864b1de63b5a78cce0f01563b447878ecd0ce2211c3d486790e4a49447634f0f84d63b3a39ec0ab08b213fc25f873d059209947664f0984d63b341df91d69dc301e4770924e9e0f06fc0e481c5039a3b147608ec31dba02ac09680791e075d7c7818ed49e0b383c04b82d105ae0b2c7658ed11d9a084c0df81c9038a07347628ec11d864f5c76e812d04ca3b1c018806524721c84394833523b6207c131926b29ba09ac30284f509f23b540b38edb0c32496c7698601321a11944b4864308ea19bc76c4f0380f2502c92784f509f200cc76d925b1da53bf602b82d50c1a21543f18007298539de77e861f1ced3bf627a8027088639de73b8ed49dc300c47704ea1901e1d6a73ac4b107da1242730c0130fef09bc76740139d923a840098e7484af19d4c0e40139d92183c0098edb104a3b4c22583eb03823b7425f842b0fee46fc3fa915904ae0cdc0df8ed084af095c00a92c680273b240098ed308c2398476a83eb037e3b440e081bd1dba3b0425f833710c93a867508ed48f4f080c1668ed31d8e643401f82951c8a1e9c1164e619d423b22009ce61104a3b6c0238075226a11cc76c80131da93bee36885669de30fb4a7b4ea1837e3b440de82d3038206ec7608edd1d860cdc9eb8ef10eb246fca5f8ea09de351a499684f51db611e4a7493cc84b7016419b8ef10e1e483c90a801504b53bc6007801129113ba61018ee7866e096c3ab94689dcb19ccaa847858f0a01a2771c4b524d13b8676782671d8d042e3c591590216041c19b93d7038a3b42750c8391d8d3a2e00b8019020e1d5c12a4e8996f23b5a743c107002a0952742c2c90fc53a0e03d82cf0e1d3a063c282589cff0fe48994e7da4924f4273cc0311cc939de0e695da9ccb02bc0344e1b9c3610aa730c15f1d9d004e73084b300ba399400981c1037e3b7476885b1247e39ca732ce610966399421484fb1ceb06f47604e659cc212cc8fa88091cd23b347328e669ce73b34734c2771d9d399e05a8675099d39962d881c11db9398e30782549cc3114c22784471c1e3b6c4128ed29c8b0a541724e1babb2190a3cdc2d105161e6c3324e1783763b1270ac07b296930860b28ece973b0a5441b4b79893e3b4a48fc60d0f56413241cc2751d9d1eae0018011263d1e5e7608fcd23951e4e3328751a5de095233cc2671d9d167e9bd97c48a770efc3d5451d8a3a3ab422990fe8a3b111c2268eba869314ec1a2d72f0a7e14e44ba41fd8c3e07f422194710f2507f61a481fd039a06fc1a2854909b217521a4c61f27621e4c21e434588660d141a4850709da147412e80288a3b1354c5b4355865646641a8c04f01e90d260fe81cd068a0d4471d847108ea0d2413298ed0cf10d260fe81cd038a0d1407e8e3b08f20d2414181fd068a073471d847108ea11e41aa81c928560d440e281bf0a3a00742cf86798a1e191c25346779842160c506459f8d561b9cb3395e88a3b07f41a4835106aa0cd40e281c9037e147435286ab0dce0bac25780912cce02e46f28d231ae2377c6c580af025a503a28ec6470ea1106629e8c8e87a70bacc7b434589aa07f41a2868705de0eea1a2c6ff077507f630f866d07a60fe49d89471232a191c20c88390dc61b9437f86fd0cf219dc0fe8121280214748d593e883fb187c323947127620fe448f81fd068a143cba1825d04de62d40144515980a08561d48bbc83fb187c48f82670c8e51c432c93e9003e))) (q (ReplayFast.packedGroup 6 0xb4c19b80790e1e1eb48fa9215024a04b470785930c9b111423f92b51da5164e1718ec927ea164a12cc0991db210b476280b309660b8c764805b0c9a3b440e28ec300f2199c12c870f23ea1144217425985c63b241638ecd01323b642168ec5096602cc99e82588ccf0b8c3078ec88c9b026476c842d1d8a12cc05982e31d920b4c307825a885b026476c84b305c63b2400981bb038206fc7078ec31dba3b4405784ff1089042e04c8ed909660b8c76484fb02163b1400981bb037e383c7618ed1015e2112085c0991db2113c25980b30b76042cc22875a821704bc1718ec9294e3c8c39e409982163b3404c82599cd2383a085c0991c1e398476282e31d920b1c058810b088a120423b847d1db63b54769860f07d628ec12c84bf0f1e3b743fc81cb085a13ec760410b8132383c33384db0b5619343d386711dbe042c41c4865866e53fa41cc2e31d920b1c76782e31d9209d476381ff04aa1814335410b824a398476280b105c63b243c587771842079476d83bf1d9e3b440a681cd1d823b7427c810a8c9b199c1718ec9058e0264707913500ea4fd4c868603004200ac76381ff107209543c3877f045a0a5476584ad0c96193476f961f0ce233f241cc6050c1e34d2333c0991c1e398476280b105c63b24163805b0cda20e4763866703fe1e9c89a8075321a180c01088d712d221943d487a5242a1f8c12a82590c0a34d689b8ed490cb3b1405882e31d920b1c42382e71da2074c0e281b114251e9e1718ec90132383c41c8ec703fe0b6413d8e611d8a02c4163805b024a05940a68edb1d821e9c3d488471da207140e68ec31dba01e427c870f0216096425d82551daa3b5c30293b08f4f0b8c76482c70eaa48541298255066e18143078ed11daa071422093d709ea041a333c66d05b2026470782e304f6199c89a87a702ca529476d913b08aa3b52333d90d0ccd1e9e89a804702ca3b6c22a929d1da9199e1718ec91d8e07fc16c827b0132383c7308ec501620b1c76987a7007e112c2308ecb1daa3b6c0b28075003e008489b860504aa1e1c3bf822d05260a422c9d4ff1d8d02661718ec90b2602ac76281bd037606fc7608ec31da20cdc04c8e17236e1d648ac8007237e1c9c784860530b502661718ec90132164c0558ec5037a3b040e08edd037e3b444328ed5015a3b3433387911dbe11d42e68b798cf6136a432c3370c1e116427f8865003247ca2c9c09905c63b242c98ed50c1e116451d82d31da2397c791891fa39201b22c9c2e31d92026469a85931dae01f448f8b790f22397c7689407242a39dc7608511087600941a78ece9cef0b4c19b885304a6181400a92790881397e0df81c91d8a04b47604b79923e164c76b807d05c63b2425e8edd01323bf476f8b79249a49440328ed31d8e001c89d860510aa51d41668ecd054e3b2a5bcc07d05c63b2402d87210e4e1c948ed876328121ddca0382cd058e3b4476681bf039207141af867b1d8a3b0476184db27ae15cc2d5817d1faa07923fbc2e31d9212f476e846d0fed247e2c98ed700fa0b8c76484bd1dba026422284751db61e443fbc06d0e421c948ed94071da207240e28ec109f24f5c083459385c63b2404c8593088a11d42378ed300661c1c76f87890f2f0b343258eca8f131e441718ec900b6476403c8ec3038607143c4470785aa247a2c9c3f905c63b249d8915f0c0a127c769803308ca01a439091d523fe3b2c04fc5ed0c96189204cc099097a3b7425d8ed7013e11945bc409f813e3b7c04c84bd1dba12fc76a85930e4212ec76b806900662de225ec2e31d92072c0e681c11d821c1c768409f8132027c1718ec9098612f476e81cb039a1e263cb8ed084b3027c1718ec90c1e12fc12c8edd03960734760873d866e3b422c9d1d523b6027c1718ec90b2618148ff825504b23b2c00a873d1d820cdc76881bf039a3b1476e926b097613d427c8ed7255a11d476d473d83963b7425d86798c963b5a2c9d1db242e02641718ec90cf23b442c98edd039607047608707aa263b1233cc1bf039207140e68ec51d824f5c76e926b097613d4a388ed68b27026404f82e31d9212ec76b93b108ea1e5c0e18ec30c963b2c1018e5e85c70b8c2c98ec51cc206f40dd81c1037e383c7e68ec31dba3b4433380791dbe3b3c13582671d9a3b1c05682c9006219e476c870724de12fc25d8ed51dae187c23a93b08e0f119422c8ed31daa187c89d467988d63c122c9cee105c604b4333879101563b0476f8ecf0392070c0e5826704d63b447618edd1d8e3b3416480790062164c33c8ed90e0e3b5422c84bf24dd1c1e30f84750a22110233cc05708d612d491f459385c604b47608ecf069a099c76381c31d8601e41358ecd03923b4416481cb1dba199c76f80ab0b5616d476c85932a16211c765866d222e449c26d86051daa111425f87068b27015c3d487a50e4a50249a18e8885c71e2417180b1015a0ed67628e611c1d0b8e78c8ecf04de099c7078ec700ae1fdc78187291dba1c5473b8ed10592502476b82e31d8206f476283bf2a163c3c765864b1dbd0b8e767826f1cee3b441648e0f0fee1ca438a8f031dba1c9402b867904ce3b1c78c876323b61cf41da8edf1d8a06ec2c993d705c6537414a8ed5224e3b2a73bcf1923b619e40e481c51e463b049eb8ed50e7a041c76f8e7727d1164e0de81bb037e) (q (ReplayFast.packedGroup 6 0x332e2c58cca995f32bc2c78cd099a7334c6588ce69c6b11d42574e159c2a25f270bd7331c2e3ca409b8e349c2f04c40958e249c2b54bc4ba4c978d361a8c1ad4c838e020e649b942ed85da0f7a637c51d08be3ad2630c2cd1c292486a4789208f6f0bd4bb3429d853a1edc1884bcd8d565e6240acc61192e1b24361869b102a2f346478bbb1906464c42c87c518dd2f3640a8c8f0d921b0c5e68c83aace556a5e6cc972326215c8908e1718c21ab45e68595190646925e6cbcd10ae448442c87c507661bc4722d8690cb20a14beb4e178d9231da576c21f26b120566308c970d9220543de885910da2bb463b4e0f816246ca576c6ad0da61a7488f8975276e2bb417a898b19070ecc5dd498b867e13e48c7481598c2325c364881513151da6c34921905161da40bc498b8f6631dc542839f1c1e320c4c584df17761ab434e82f9076634d4a0989750bf2486c9db8aec9c1f31dc3e287b30d362eec1d98d3512ea383c57691632f8a03640b997210af1383e34e93b69a6b0ecc17c81030a6e508a40ac7b318c2325c36495ad15da308463b869d1906205429b8d34902b1ab434e919310ae20548b98d35a76e25d2637d219076605cc9bb886898d3464c1d68861224a1f5432c95b10781318e07293bc98c31b2c5ac4c218d3606049bf4a3bad96059a48fc49b0ca9235eaea8a24908b024425648398d421a641ac47f7847a52923e7c4b50fc51eb609280f729150efe05883be8f4f0654c37479781760cdc3c64791866e4a843ab985a8f130e641f1478580864c3239ec67b05e11c1e1ca97f68cf331846348c6318dd10be302842e8c9b00cc22f8e648c2f18348ff4593858a3912263c03308be393225ec0310f090efe165870e876b0b1c25984510c1e399c40491f5242a4b9a1afc4b3088e4aca171c36f07b9096e22c93c684a70cdc12942598c2e5e12085c72b101e213204cc4b325e5004e055813900cd003e19b950330b5000e1718ec901323b641af80030026383c7308ec504b23b740e581cd038e3b047688ec327ae0b4c19b807902161eb4263800e8217096476e81cb1d82004c7078e611d8a000c222810b1daa049409780751db6008496542598026383c001844501323b6412c812500ea011c22e8ed284b3026476c80131c1e398476285b5096a0d7c1718ec900b6096476081c903863b4476182d300f202843bb83bf03c9096604c8ed9096a004c7078003088a0d7c0858ed505c63b2412c81c51da20b4c19b825b0c0a11049d884f51dae01f48f242598026383c1718ec904b20b1c73942599d86026476c84b50026383c001844506be042c76a940b09ea13e421d8edb1d9e00840b280748027000c04c846b1db1000e04c8ed906be000c25a8edd002612f4707401381323b6400184b11dae12d476e810b1daa004c76d847930fd004e1718ec901323b6400184b51dba073476881cb1d820cdc0e08ec5038e4f5c1af85bb025e003e1df92888007026476c835f04b2004c76280031c1e0ed476881c9038a073476093d71dba16d433c800f1db613e4083875b10421502007c0031c1e30840018e0f02163b5423c80991db2004c76283b51da2073476e85b506be096400782e31d924fd403a8ec7008e07fc769885505aa3b7c32685928cf3003c04c8ed906be042c76a82e31d92049409798351db611e49fa82771d8e388476643b581323b641af82590006383c00780131d8a042c76a82e31d92016c16980a10eee096c76081cb1dba16d41df81e5024a0ed423c85110ccf10ec216c02100e90efe1df8e72876b072c3e78edc84b70b8c76480991db20d7c00782d32525003e04c8ed906be042c76a82e31d9201f403c809b1dae3b0c1fc81c3038a071c7608ed11dba096c27a84f9087611e476d400380263b1404c8ed906be0b8c76483b500f2000c0078ec3038607147608ed1025a543c99a43b580263b1404c8ed906be09641718ec9097a478c76e82d31da207240e28e5f1d823b0c9eb806d0e4e063c758401381323b641af825905c63b2400981bb037e383c7618ed100f20b4c8f1435f815e02cc1da42598c0a042c76a80991db20b8c76482591c1e3984762835f08e611e47698edb0c1a16ec76f842d01323b641718ec900b6164c8a0864d85c61e5c764459381323b6476b83ed0992201c3fe849086bf042c76a8099087a4ec49f342598c0a042c76a835f0b2610f49d883f11dae3b4c03e825886bf0b8c76482d304a23b4472f891f06bd164e2c98edb0f221fdc00187888b27042c76a82e31d9211c4769870700663b7c937842d80f601f433c8eca84b300cc937410b81323b640858ec1037a3b1405984b303863b0c03c82e31d92016c0e48ed105a61f8c40281cb1dba16d412c92611c1d09661718ec900b6026476c810b1d8206f476280b30966070c761807903923b44169870f242a47d42168259029e164c03a8335008e609476984f50c27111c978425981323b640858ec1037a3b140e58edd0b6a3b6c2ea8259089e13dc4b38117189910b604c8ed90966042c76081c31d8601e41718ec900b606f476280b303923b44169870f23ea072c76e84451dc619b43268edb09ee10bc30986050cd63b7a12cc10b1d82072c76e81c91da2026476c84b30f9d042e04c8ed909660b8c764805b02163b6c2168ec50166096427f8edd039a071c7688ec327ae) (ReplayFast.packedGroup 6 0x19dc79e8f791e5e3e2cc7c83a502ea51a41ec859ca8631114034542ba78a4f4c1cd8b0d8b062c329e2c39f073627149e9839f072e0e6c513890714024f149e78a24a8470744bc0540fa7a60e7c1cd854b281e508ca1589c5144a241c9e2d8f90d5e1b4c42c87b322c64f14979856d1ccd50aea11940f0a960e6c9e9839f285624bc0e98af520ee2b02a15d42b03a60374b3898f8a85750acc5193a9278a05d44b9542b92fa5f3c4a75423a7a6508ca13c583191950962c18c8aa8470e7c513540f8a964f4c1cf83970cee0e5c1cd839f266b28044ac8acd172a4cd4605540b8dca06ec2eb5409875a2aa61d48aa8a80f5dbc564540181ba25fa9ffce1f245a4bba9fec08d00a94fc62c289faa2fb45f488d53ef874a0e329f6c3a9074a279a9f3d5d113894f5e0eb9758a7ab573c51353d389d2169c9b853d186e250529e3c1d72d5d4f16ac592eea76f130c4155077a0ee464a9d4c9ed01ba253a9d0c5a122e54e1632c937785b21a029b9c26f06c14da67b39009024e3eea9a4c0bb1ded4cf616982cf20b54cd6357977c942324144ff81db14214cb627480fd03861482991d7cd1c3d4c7e10f953ca61b062cbac52f3875221a2537c50d038603f252dca5b14dd4bbe1d497c4a5cf285451f4757871a0e2cc26875723fd4b2e0698186a43b0ecc90e52b98766463a95ac6b50d5e2daa959cc9519d145060ed91409dc71b247714ec784823b1a129c2d304a54ac635c95d6892f125cc7f529b815a01b28f4c69f23d1384e25c8e129cf311ac73c4f038d263c0a94bc70131bd184e25986128f0b056c3c2529386f6640a944d895314149e62a698baa4eb028cc1d526b805a5ff2934c6c93029498609597e4a4bb13dca39525183165f72923c36b30090f1636883c4a473120476b46f5a93e1bd291ac0bb2f6148ae02e9322a3e70c24ba2424d824e09328f6c0a7278947a6277964ea3cf02b477951e5803a49d21e2c6af078931de63b96d2a3c70c1caff51df8dee56e2415c82b1cb5281650282808423013c10851d9814a64228ebc2c71cc5472e0f683dca38b12ec2da94fb2d5621328dfc39f05210f261e483d10dd146ae097922aa34f029c8f48080a337112ca5b50fb8d365442637c6ed284d1476637851d08ae113c2248eaa98df31bc87d846308b63aca87dd0f908d23a9a637cc6f21f5462ea4c90ce9e071a643508f02a30b134c20a84a6a2e71bf4ade5141aeb2462c7fb5137874a42a2888c7bf0679441e1c29606a1631b0ca52826728f542b624692bd091542ae0b9857ca1530be4a0850a78d720ea491794830de5428e0e68c82a143134c253509b81b25a0a849c6c9086e55e2848c4152a75423e0e99758a11b0984ac4508b8d861794a5296112c15421e32d96ac845708ac39850858d8645ea841c559070a1b8283ec5372d7d41eebdb8837223141de8c59758a0b31bf4ae0453b816214ea637cc6f220d0bb61cb86ff05d9415e6748175148d4156c8b8e8ca0a7169cb9550518ac213642b1504f872e574c0df9368a097179cb1a85eaa093126cbbd84f101ea01440249452a08b19ac32750438e024e1263bcc770a665b7263bc9630a6e30ea296c52d187e25d429a8c76a06f014420e503586de0d9407b5033aaba42fa816c5e52be140aec8293248683040c1a04f0582063c12814c24b22d540967fd8fa5025a39aa80cc39506f20cac34e9680a00f080cc1c500586561a7436e5003a30e0cf24d8c585136129b61d98a6ca0030be44274fff8966132a344c039080e60bc04145dd8bba1a24a1886509ff3247c34f937e9fcf0ea48c9886910c216bc7f34ff78a7a464a7f3c7d52eb13f96a1291929db7017476d4839907218927f1c3a924393f8688286548a7714ec4234fdf8c7a18ec6394fdb89664cf27ecc13527b53f4609997e69f9b1a841848307082217f27dcc6f732353ed624d977a9f6310543014e339c66513c08f93f09f5f61ec0c34fad873a55ea7d5c0512afe10727d4c07f052e409a7d1d32508753e8600f802301e93e7e011802726de10727cec05125d13e6e510897901ba2bc27c8c37728813e3e25f85b309ee10a4c7285409e9b2eb40ed8b929e630e941d98bfc9e5304d496891c527b53c8e05e93d49e3312ec9f74f0fa6925f82784c0cb2aed206618093cb10313c1606e813b2cde4602781d325087d3bf6355973b0d493b8e2a8929a967f2cb459f4ee18caa128c1604d09992a33ea33cc6792952342431f863919f93426a548d091a053b7e2d1972a9a1317dca548d089dbb009c1484edba96e13048ef4ed9807202940c690769daf056cbd54ed58dee546a769c37b2e253b469b186009d9f1544b454ecd847655ca765d7a92be64d8c20896369d9310048c295709d8f4ea48b44ce7872a4e8265ac3952fea013cbfb436786020d9c077832e98b30c041b393788d63339c35786b119c61ad45ba86b3196a3164761c43704c2189a62cc6af1d86337431f8c589d8b1b94c474ec38d5e1ad45ba86b12c1e338a760c30106ce469a673c6b10d5e338c3348ce69d6b0bac93f4ce78d5e339c3588ce30d6a2dd413086af0d62338c3598cb50d5a18ec3208cdd18b210dca3d4e8986ca0c0413092429cef0e6c11c930e9ce7009401080f29cd3288c06e8af29ccf286c06e8aea9cc353acb11853d18ed397e26984ae9c9b3efc7b681291d29))))) (q (q (q (ReplayFast.packedGroup 6 0xcb418293c103123db480693a91d2a09a41399067213202c4b4c8edd036642040e18fbf024e4c740ef92bf21794ea601780ab02660192382c1891eda0c349d4900d0e0a3a5401780ab0266019439191c301c202ec05e8fbf03863faa382d3a923aa0e74199823f04720cb41828f6d04d209cc833909900b60b1cb4c8edd07d206cc840807b0406398c8679749219200f438280bb03863efa9d4d1d5073a0ccc11f8239065a0c147b68749037a09a413993b71f7e419c84c81a100b202ec16396991dba3fac1f4908100f2080c3828e63007a4ea23a4c39d065a0c1419981891eda0c3474a8057005e1d247df8e4d017603843a3874d0e4e01949ec809321320a9c132908120ce4f14b4c474983863db49c88f6d1fd602f403c802f00ae0e7419683050666083c0c4830d01c21d1c3a480a3015a3c5c84c804b04ca0a9c014906721024f161f494208e933db4186802f03123fac05e874901c14ede1ce832d06660c349e893c51eda3c5c34e86a3031206ec8068127276e09cc84c53d1873a06da9e2cfbf037a06e29dbc0bb014e00d46f280e10e961cc40408297281a42029d4d0cf2e9243229c8c133266b06f480651f180f60b1438751139c264a0cbf0509589ae3fba82bc3652781400e92595429feb1a7435086249fdf12ac93684a69f9f07bcb514f8d8dca155c26c93912d713e2e10f921a9f070a3c2fa978a9eb70a3c10e4e6789364cfa4e9c17313a52ed635b858d0de52cbe80183c2961b160c5844a2783ae05d44f4c3a50f864fba4ebcb291769274ebe383c2925b1604484410982124f4c1cf95e882134f4c27a839f073616ac084852b165e4f3c49689e9074a275c4e98e67144e2b743e2838d161a286c1d2852b15ba1f141c680bd0f66100401d82f91eb615b477a4f5b8a561b940e881350bae038c2c487471fa6476cbda4f3d8dca3ba62e985db0b123e0a513c9d3144e13d473386772801399e57b83a50a5616ac56e87c5071a2714586c6b502ea062c73396af1dea4edc8c449d38dca14ac27a89d31956628c0928b0d31ea3bd47ad856d14652c361d282f90b5607442eb85892a4e521c7e9886d01625ed43e28755071a1dd47ad81e093af24b459789e9074a0be40848ee9279e4f4c27a839f0736275c4e983130f621ecc89087bb24161f6488c838d2a3e415c35d96712e0a549c9c3922f09860b44097974c93af24b459789e9074a0be49e986e5021214ac9e784f5073e0e6c14986b50eb2275c5868f8b03a25d64b578f3d23121f6c2c480ff0f7e174c2939153067a136421b99270c1a5b2458b4f8b8a5662ba56ec6e50fb221b41e194231c3d275e14984f502122cbc49689e90eb2275c35a83a505f21b94295839b15ba14fc31f8f8b1f1a387c2c485d703a25d648c487d90fb61f143df875706793e3658e87f716453e2e17c886d10de1f143df833d0eae0cfa56ec29309ea0424597892d13d21d649e9839f073627964e1858315b9275e1cd86310c725bcc5704759874a0be4a0d83130f621ecc3dd920b0fb258ac1c683c307820b1c060812f0162041c3ab87590c6a47c2496cb2f07363ba41cf93d302124f3c4eb892d1f9e16247c58f8d264627942c18b729f1b3e2c4ed8f8d16c2062c9ff4fcf8dca14ac2eb81d11f16276c7c6cb5702ea63d27c5cab30b0626f27c1c1d11de93d8637286869eb705d46454ee98cee3ba279ec3a92ce20f0c3eb9121234a274a774d3d3073e3ba479ad427144d3c9e4bf8a2701ba2bda774c39b073e042459789e91dd23c9cc518f350b120ea48d288730faa5d6409a8197120d3cd61cf839b31461b34084852b0dca175c09081bf3022454c1b082612a723cae7cd863128c53c9e4f48b2f07520e6c1cf93d302123ba407b86cd066a14ac3728f270b12175ca058121037e38ecc0893991e6a3cac1b084ed09d609bc135825d0052389c7b1802b2b293c9e79e892f1e4e27124e9cb0b0b06274a79ed32312fa4c8cb3881d314493c9e1d481d30b062c2cbe591a4961b2c344ea4ee98dca042429593d09d8b0a14c414bd797ae160c4fe4c01887a528a5bac1bd0bad2cbe1cb93d318020e7c1cb8583140128362c18c00821319dc08449e9a7a60e7cc7c49d7965e160c4eb492d96ea160c4f3471187b227a233bc54d1d891676118823b00510f669f68a0d07662762084c5a5021105f62ce93a9125904261cd839f01ee0f649e2940f27a613d41cb86e70dca502c2e985d7037a06fc0be867700f204247e48f4300b20304c2684a105620ae4252915921de422482390e904021c42084c6e7072e503c1ec940b0dca174c1cf85d7037a06fc1cd93d3278a05f433b91533022149c07b83c7066a1b341b09507059e04247c581911e4a1bae250864e821313d43768f8d1f9e064405d81091e4e1d4c25082b10eca444c84a838928d519de8a998110a4e3fcc7f786ed078e3fd436683612a0e0b3e30f843d09b219aa0bec6e50bae06fc0e880f702fa3fcc7f78f3d0dd61bb406e859d2d5e2b320bec6e50bae06f429381bf0ba603dc27a817d02ea399c7bc83a907662d049e8933482fb16747bc8f2f059e03045cc817d075a5e4a2cec0dd15810b3e7c58f2f0dda15cc7c68f830c9612647b084d3087a0b3c302861f1dd23d6a1ecd3c5281e16ac9e984f5073e0e6c1cb86e528561694a0585d7037a06fc4bf80dd01ee) (q (ReplayFast.packedGroup 6 0x744adc55bd873e4caaadcc58920b156c61ce951aab33165426f9598ab4f040c2ca8fd2ab33504c2fc96769d8b3b1496a559581621c2aac5c70103ee1e22abcc37522a555dec528c46a86b1c04a1a5573a43261a4ab5c173050a3fe2aaec5ed123d54f61d982f90d5e445488d958710b2215c43091a90f8a1eec3ea84c330d20cf491780b118c154ee32c8e66a147428c94b4fdf8cb2448a798c0c1104d31c66338fdf18e12ca64eb8b2916752d4e01894d49653275c7988b9293af275c1d28b2916a52b7e2c28ade9423063c50851138ae6444a918d231036d319663289690a6e313a62dd3bd2b7e4eba62acc5b0b023152a75c39f29d554c602380749767070cc144baf975e2eca7d1d9051f4543ce0e290f2aa5f3e84198517389ae632c8b94f0583a63c12a8dc6ab271d544e24c9036aa23161461f5509aa1230faa4bc1d301ba525aa87c1bb036d542e1e0828505b25132a84c585141d541e0fc8c76aa075a541a454ff941e160c61e462d8bda18b2a7dc3992a952ec61d292d2975f2ebc31d8bb0a4ef013493b54eb811e0b02625c5731895534624d891f0ca617b433554c3893607142bd54c1a20a1a9239ac1a901ed0a2601b82990402020439a8288a97f03c4b9e47c18dfa1f02a5bc69d0db552d61229740a95f0ddc1ca870103f20f82a54c6ff0d0d480638083992401529e09681271a25527e8ea87212fa552662598428a91f0bd435d83ad2ae221b443796ad0f661efc911833ea913074c9af548384824d62a39c3a52eea4462a35c6fd24fd4ebe1cf93aea8bf05749de545dafaa3f02a27c6fd17995116c198fc4a857527434f9370a843503432a541b82065cb285ac5530d8a59ea772c6e30d0114162a6850496071b8c33f46198c3210ea4d6c66f0cea42d230cc06f04be00a4310861904de09b4089826104d25084b228b030a1607340e0816b07ba26b48574b038c3201bc12f861f160600a477286512252023c27681130a424a64af449ad9b3e377c4d68ddc960709b430c861f04d210eca0d86508caf187c32b4afb8d2a1a5c06b4af995f22bec58154278dc6174a053c0a71e2e02d478540a7814e02a484c542188e60fc4a10843c9df30a5477c542188e6011c1f88269281d506e89481090585503ea52841ca8171b3429294a30d46315a609cc131872165460f52b58d664ad2a00c7bb2f6d315ea838c569c2b398470a51f7886a6462205c7f10fce102a3e6c05d098247da1dbc3b707121f343b2817aa7ff00f420553ed8d4a4f6627893d89dc73b8c275956aa7b313bc01453d386ee0f729e8c0cb2a114f1637c84e90d8a16845bacb750a454f06a8491570c010a2e88e8ca68407080c166828aa76f4944bc393a8a57f17d41478650a5036454746520580d249ac0178002a2a70e6ca224257816a117412b5123a2a65b52731c0790fc52c560ff8e628e2313e4c2643d98e220f644fe4afb962a165457d4cb7996e33c288ad11b224655c2857c04330f93b960c28aa38b4e03f254fc0e5036126be49e8b550a6e2d824d5c4b71dc9219e88a8671215d1c166868d0f0c5e341a0bbca9f154618bc54c40e19eda0c3443381c31fd602f44d7839b0e0a4e0c9028f17006a06444d580e10e8e1d8c0e48191017a05da4d5c1c31fd606440de900d02663a541399099039226ac85e470590ce070c7f58f6d0e0a062c99a4705935e0e5437288670e0a4afc0929280a57f072c0e481bd0bb242f4806871112294a064d7839b1eda219c0e18feb017a0c34940832f240a3c5c01a80e10e8e1d8c0e48177a7ee05dc85e838921014a064d7839b1eda219c0e18feb017a0c3418e8303207a00ec07087470ec60a449409080935f3db4382886703863fac199832d060a26bc84c9227054e099478b908120ce00d40c8820300b64afc1f49698a57f02f403c870d0ece4a0697c9280935f219c4d79281839242f24d7c3331eda219c0e18feb288a481478b819113571dac9fb908090cf26ac433833304724812433c9af213226ac4338fbf0e0a0e6c1ca928123f240f49c18e951c9a06ec7f592bf263b0eec85e52bfb0f21c8490b80ad2942419c894908104020a5414449af9356219c3829227207a0ccc197938307360e5493b86a1009a432430081bf217a26b62fd8a5a9357219c3828f6d1e2e4afc81e8333065e4e0c1cd8395060606ec7f581910522420414c89ab135a26bc1d281bf21794afe11c8f6d10ce3efc95f9099054e09948409067276e06fc98e90bca76f09cc72652bfa7ee3c5c7b68867061a420495f819103763faa95fc297014e3db401a8fbf01760204398874b242a03840928e4d02564fd413490db08f2419c867820323ad219e7b68fbf01760c348068127257e219c78b52bfa76e0e6c9029383201a1c148fc8167072a3db47df81272782062c7f581c5257d4f063828906a40b1c1490253b79eda3efc8068705061a0ccc9db8f17009608e404853b7824e02ec433c035032a0294070874b10cd4afe1e390bc98a34b2c24b973a8e93456cc264705873a0cb4182833303123db41868239047e1c143a392bf0e9206f413482731f7e419c84c80bb058e5a641f48edd2102080c62890c9007a0384a68812502564fd486d84790c1e433a628d0671f7e1a7435188252e92103c86d90cf0a4a545422a84fb0c1e314295fc7050ee21c841ce83330472) (ReplayFast.packedGroup 6 0xb24a49470d989e311206dc0db042a18ec40b8bf31445036e10a80db01bd17e692586f081bf18ec63e40db953e085431d883901b62b5c5638215107218ec593863b126a447c43087d510ae448429b88a9114e1acc318907725e60ea491781d90b321bc416587411046199206dc2150c765b9431d8c090c76036c5e090771951036e31d88e711ca25ec6548bc1297221843ea8857224221643d986b32346486c70f83a9245e17e406f80db0446166437883bf09c21c3254fc817042a18fc5ee8a9f31492f7610a863b189e4b9a2fcd21b0bf25eea40bc215102e2f2631d98909327160466f49878c7618fc6224817842a314c4c3863b06d2098463e88171925261e6298c6504c2085431d8c09042a18ec36589870cb260224c3c987224a1c7c1d48bdd0b1e2f224c3c987197614dc4c949878a7a14bc4c34c65842a18ec1b58c530da20a2c8c988572242324c63e8c091fc62f02629c2150c7632a210ac21519352ebe1aa8fa1023e502a10ac2470c8262941e78214975b01cc1b7830904fe39f401493250911137e9528626842b326c1238c790d6638fc3658641042a1b4413083691d8646246388a13175e25a4632977d15c20c045d691a109be314a8d0d1e9279546261b486cb04c25a5c5d68a1f15de459c35989772efa2ef28b3c53712ed3b0e1b58e3f98f238fc3208c4089bf165426f835906ba0e8c07f85009d130c041b292429c7f09843658215189e38fc5778c0512ee518c50f8c9f03a614dc88f96132312217c17983a30e360d8407f813a9c7f0984365830106ca0d740e49322989f5a5c13086cb06de01ccc91827f22ce0c2618497a697ef486c9df922e842b08541238c9a842b326c10a8bf3180a08543208c4f12ee327c63c8bbd0a6e2fda627c36f1882155c8518a9e97ef0ea48c44bf386d20ee46414a9f86de07d413086cb2d2e155c039817101d65cc454f928a842b085464748398d963a2210acc9b142e0854a2c839d0c6a190482b930f258632641b283010d960984b4b835907724cea10ac6351932190410a8c41079f17b461e421584c208541b48bf70c82285c36883cf18e2205c62743cf98f25a841e78aee902f1b2c9a9881717e50f3e13086cb06d20f3c5f4858f0e3e21a440bc659074620e21e7c2f70d665a5c13086cb07320da436991a110b203643d9921b043e205c13f80712e620d641ae83cf2d952fde10a863519320dae1b58bf6842b0854123c635193108563208e3f06de5a8499d8c9f180a08541234e3f8c823b0cb50933b26460e8c71f8247193d4cee3688baf18e22fe48a08968a647098436583592df25a5cb988071324609fc8b3c59d05e13b0e13086cb1d864a2cb8a969f04c23fd432c86410da2459c5d78c7117f24a5e1d49124a2cf09847fa969700e65cc4c91827f0476012c029873d095d3b0e3208a1718822a7e130969700e6648c13f81bf038a0bc48b38a9f0b39091e12381db1d8546268c988610faa44948bbc6710781091e89291930ce2091a761c99d26a644944c286591d8538fe6188e3f12ba3b0c29e8659224938fe61893531821317e13086cb189b0c049214bad86021c1c5d680c506b930f6130963e97ef09841dc8bf5822a0d5a1b3c23f06cd2fce2c7852f0e3d2eb6b4c97f4942f63ec6474a119e1257c2275c4eb2c9527fe06380f493d70e04a1a4967824e58524abc21f1d9107761d9965b0b1a21b477a94872cee1f140ee932f223117762908c468b6f0bbc93f4521aaee16dc29085dd141e544429594ff2742541ca3045dd98922d3c2908ba7232621643e29869050a48640b988570d6a0ecc8d48589224253fc2bc84dd0bba40024a6c395310116de2908b292aee16dc5a78c4912ae38fc1a4955b2c42310409284f5129a283c0eb8c3e92af2ca45d38a0f18822fc42d5852b12ae0be435a83c31dea5abc8c489e9165e1f6431884c309f205d43e2859b30d220a490a91fe92af0744a30494d85f21ad41e19189165e1f6431887c50ead16de2908b29169e1ad44ab86d310b21f142db8125129a27ac90c896731f927ae5c989eb2b0a2eb24a6ca1717fa3dcc62f45b78a422d3c35a89570da621643e28b290776159c2db81fb129a405c508921892af2d3c5948957024a31248c988590f8a2e9c90c8bf112cf560c0c7917692af1ad459485b72326216442b87c50f76253417c9219067e255cac18967031e24124abc17313fe255c0ba948d17e9259eac181d3141d25365c989eb2b1a25322dbca1717fa52244b7452197e655dc2db95032aee16dc5f98b4f18922e9cb4a91a90b12464c42b912112ce1484b18496792ce487461d496792ce34d4626452181fa13a4290933a97e716dcabb8b4f18922e9cb4a8bf30a5631dc2d2929697e707dcadc45b7969e1ad45948c49174e4c8c2db962117ee46a436993530b12163442c8bf317ea1f14a3280fc8b6f062461f914126a645dc61d8c3d0b6e3bd261ec5890b6616344f4959f18794c8e5d3957707762ca45a78c4918822fc4ad886fd0b560be40c48adb2b2a04940fa91770a56175c2c48fd3290e3bd49919677016208a4b0a559595b60e1c4b18ddd29e629ec11395c72e5a04bc38c517785f2446c8d4911520ee45dc42c886109861f143ea98692ee248bc1629594ab9f1eccad655b9ab7246a2290c5670386149c290843927615706ac188692b7f))) (q (ReplayFast.packedGroup 6 0x5cb43d886590b1203fc3dd9029224517a62f48fe6a23f59e45424c5dadf603d25d6c0d106b525ae2f2947b07e2582a1efcac7164e4a5c56b40db87be036c62e911f12d64d641208af315ee2ba431a853715e2036c9ac824326021b2c130960f28f619641f891251e4a5cc41d1811b310925ae8b38bad0c8218d406d9301223e10544b58ae304820d9cc9085ff01ce4d8a88fd11f0c8218d462e80db260244ac20a8c42a257179c8959300a2cf036c2f3930118ba44ae365826128f60fc4ab39790a23f31741ef80db26b2087c5d68ca918fa14dc7f28bc0975b036c98083df175a328431c841518892eb606d930126b2090caf985e718ba0f7c35486cb04c251ec92d83f12e625e445d6897aa21b1c048955053890e51c4253501d84824c3a62ecc5d01b53f36649853d12f5317636686a90bce4d649808c5d2a7257cc77d97f307ea5082792d4a51df757cc1218028953f07e454f83e087bf036c1ef8efb24be136476580251f9a3c9462e8443082a59a43014f259d961b2ca52826104e23c927f9c5a30bb13bee06d96f301b60f7c36885eb1df53c9608d835c9df71bf4354927f05de4d649c7824107410f7e1ef97bd01b538b6039836f0505317635485e72e3925963778c24920b1b3488646ef921e074c0eb899087bf0f7c36880db0bd61bbc62e8efb12ca57ccbcd911f03f6414448290351e4a01d408d8e2c920b0f7c77d80db2be65e6c82886d10bd61bbc62e911f03f6259448280c51fe63c949fa90529fe74d6406d490581b61b442f586ef07be447c0fd8905048203dc79293f529153c964b1863912f1241636880db0bd61bbc1ef8c5d223e07ecbcd8efb12ca180c2ff96c50d3e5e348b38e77039a071403a80910af224844c08ff31e4a3afc80e818d1209459e06d85ff2f1a1bbc350869f191e1b442f580f72f3d447eaf9836905de413c83bd4a90bce6032829ce971ede04cc8074efb98ba0f7c06d95f32f363bec08f905180524d8c7f3c4130bf93beebcd95f30d523004a0591390bf9323e301841326dd317677d86ef8da2036c377855d18ba104c20d97312be60dbc01481111fce323c0b6816b04d206ec87d80d6991f1b4406d85eb1fce08f46478cb9997257a2647c0db1fce1b4462e841b082617acb9898132a664f446474fe781b6317420d84132be600a4088836f0da21bbc2ae85ff2f1a3f9c0df816a9fcf1b442f581cd30ca57a275ac58b19ed323e24f857d2bd1317636886ef01b6157430185fd0d421a64b1b836f26c60c24088826902de06fc1ad46ef81b60f7c08c86a90dde30042fe8413083657cc21e940a980317a460046ef81b60f7c3688c5d0826106cb9895f306de00a49bc84ed0ddd317608c86cd07be036c36886030bfa1a7c35085e918ba1bbe21e81cd27390f7e1ef83cf01b50f7e06d9451294a014c209973100a61794354823518ad0f3ea2885e508265e421e2c6fd1d690dae8c988610faa21643e283a91fca556491740db8dde036c1e783df06d6323c1e24c97a2ce31e21e2c3c50dfa314c638927f0cb214ac16c8c051fce327a40bcc7b0a6e25e2377c0db06d60f3c3778817192e31c429583c50c62329437e927f05b2314c32c8fe7a47a56fc38f4c8f81b60f3c37788178a9231c2377c817191e18e463383cf06d60f7c5fc80db0dde14ac6384c8f86d6205c64c46efa326215c89086af0dfa314c93f84d70cb20b6437791ad24792fe6615863917f1253631f954091ef160464343cf879e323c1e788f7129a327c5de83a926a631e265cc49b1fdd25361e7894c91ef0f3c64783cf11ee327c4a6897722822ef24a6c3df180923de47b8639079e253462048f7879e0dac64c43cf91ee205c31883df06d6036c65c8bdb184a33dcc5486af07524494369865910c21f541e7922e997323dc318836b194a18c41b58c9712f245045df48f78c620dac6528817129a18c41b588f7192218c41b5852f18f523de40b80db129a0dac31888e30cda325c828919310b221843e287d51fce2f6c47b8cb9075241dc9798fe525aa48bc8928599044e0b447074fe78c623f9c5df50518c620dac828945915e14146318836b192218c41b58f2b8b0a288264bc3df0c620dac603494d80e60dbc2a8981f037e0704ae148178c7e18c41b58c4287bf036c37f85b707bd1e566428583143d0f7e1dc881720a6036c37f836b129a0da417795d326aa0f741ef81c1037a562464b912903fa5c041cc86ff0da21e548288e151e563dba40bc81701b5414e9cb80da9d8718e46804cb7996e333a744c4e920a538fe0f483e087bf1bfc7b083de93e35a7c64749ef93de16544f84cdf9f7e04b474a4c718dfa45ca632d3a70785314e37e95ba989f2fc431f8c0497e7014cb1c4bdd82420d5a54fc1cd0bad261e175925e914f1bf4c66485f990214dc4bf4839839205ba40bc2ef248d0f3e16c83ce8e370ee41ac43cf89aa1a0a1b5c0db04c21b2c35e42158f520b9206dc21501b62f2206fcc930b0a288a06dc0db130e085206dc3cf042a18ecc4880db04c21b2c10a863b1d122bca06dc2150c7631f406d82150c765b3c06f80dd06d51c36063818686d714dc31d91a31781037e06f8215027f18ec4bd40df86d6085406f82150c7618fc38696e5042a036c31f863b0e1a5b3c60494b912f6217c43080dd03a61c6c3ea862b247a0f0c09f8229044e) (q (ReplayFast.packedGroup 6 0x41b24a0ceb71cda182c738493f927e252c2ca89408caf099412082ef06ea0db438d867887a30f441ba828319ce0f44bfa8f912e760c0c18286a106ea0ba41488cc9107209fc80c82630bba332ca5796dd0a3a4ab432b4cc98c063e6497148399f3219521e8c3950d564d94119837507a220e40f693d290730db4b3f947e87a307b47eb8cc904ca08e41208ce706ea05c4aa2832110721c041e896a3220a136c2ee93f718d64ab432a56a384825a8c33c483986ea3f5c1ca883907c13f5e6648ccba0861572664cccb2a12332c1ca8ce72b0a5b741ba967f19925b147eb56dd96f253d2b69d06308a6419a488c66b0ca12436488890d0c76244ab67d1050ca143fe8ae83329d5b43fc2358eacad7f014462e437786ee1bfc1ca827303da0f9aac6c377072a56341f04eb78c1a3adab5ed01f1dfe0a6482d5151a8761a749fa832a86ff0ddc1ca91512876056c34e837e86f30de48a84cf986c633e2b5cc3f118d55ac6012802101e95aae97b8332a7a70ddc1ca943527a6157441c547d882651f2b51c6cb25151c6e18086cb0e3533e61ca86ab19f15256017802d000551fe1318280a5c302ac0f24e8f839a1762664d47f08d611747474cc3999218f46618cdb0b2a341a664ccc919ca1654687518ba31652549708e94997707fcc3398da996332c465d4cf98e0e0d5436596fa99a750945124ccb872a0ddca1a87010ab2401413994ae997732ec67c859519a532c66588ccb19a55256a4a84471d1d4536195832d009e45321a8c4370d924e74292832b065a13b41a8563780a240dc01280f4a8ff3a5423290c8848b51fc12295edac6e0cca511c6c306fa1b6a453c4d9114d2836644858314452716af689c494032834500530d8c6e265a601c9590a7a300a977d2ef261a458a5c2c21f05452db652f8b8506d62cca4efc9df0b062db2b50c3b32a855a7e05984c8ad1f2b6c2998ae8976f2e9c2998bb6943328645108427141d46b68d68c40961b2c344e8558783a2561a56fcadf13855a2eb4793b528fe03bcb455697b0260904c0d568f86f6454ab45c4132e755a0e16f8ecead03065c8c0567b8ace5b42b3cc12329152ed6a4d8f992e2d2d665ac8b5d16c62ed45ab51b5859246d2b37ce6912f559a69119386ab231a749ce84332e7554de0cb94d8940f281cac89537184530062f28c00a78b152c9e247ab81261eaa04cc0b301313f6e0558fdaacbb135c25745058b4a14124c5c6b91315595e06198228f2f016c3cb504d8c1a41323c6c05b0f192066355881886ab0c041aa4eb181823ac24d5c2cb1355140e3608502884b00dc2125235805e48d23dbc6b50f6d3ea616c8fa89f3f007c7cf4f23826e3c8a3d5c09b0f553a160588e84ac9f1524c585645902e328ab1fca1d151908de11b9378ac7760845d94a07940e24340ed8a3493b327640ea8b42943b29ec29c8a848a5f28742978a18ac730dd42f282412cbe4e54b1bc05125ed4e06c108123060a4e02b18c94f0a6e2edab11d4c5095d587e2c283d8ac2b022c02a561397965c241d68e4b22822caab08c40f082e3bf251dc0731475583e29f897aabff57fc624560586021b2c1b2826106ba1aac08f968f2d3157fe2998c80abe328642c18c74abb708fc0288332abb32d5c2c189daabaf10e49ce55d58a56176c70a55d380e603b451d55d185be48baae1cbb90b022eeaadfc4972bd156ee03684b125b956e6c878486ab0b0decb9d9584935b08f4174828290cf26b4433559f84be5656178827a94770e641c081f31475563e2f78435081e13bcc2c538d86f64e3288ed11d16ce624aac6c1c902cd5616c0c80232d793b2e26990ac88230904208837b065e039c765552d84be54b42f8558386ea428a208c6a106060c14208965eaaef040c9c35559818e03e2662ccc10c623312aabd8eb133152be0fc94af03925f02673c23f01de339a520ca410c6a61b2912c70124493b8e38081f92d453b3eb728c7c99e72d6429e893c99db33b43188cf2948329043188a3e970f036c5c08631170d27ae0fc963a872f0e5c17489ea96cf1b2421b8ecf0be2103c20b802902263b8a359c6b30d6a2d9aaa2c171018a05baaa0c2f5166d54ce4ce8945075a2572a97cfbb02623a32a88c0db16be18ec5ad511da23a18ec4f85507877607ec0e755038bf64d42a63c43730a932deac78cb6a97318c458e54b595a618c456a54ada436100459953b78ae64edaa54c1c30346059aa44c3c7217d298e5319124a8cb0e6ca5a4a79903e190a52cca5914f151660899534995f32bc2c6955694c7036c531540b81b62e2e5c2863117154f4625794712c094dbe9bc823f04664dba9e5c1810af54efe0459544a74f073429453a185de0734ac5539d8d465b429bcc39d26420ccc078973aa6df0e74a5f973b06594d8e0e681c90a4d3fce0f88ff298df130c637533b860654ba991c5891de94bce6298c710cb214ac88a52e7847a4eba795cf2b19213b4e1208ed29e733ce4a634fd79fae52b474a4b77968a2ddc5c2894522822cca94bd7c310d93dce29c8f728b6f1bfc2db527f8d5e1bc28bcd179094a5e0a925c7b10f7645aa923cb590b0a276a8f4d3d9030a15f28d6c53318f1468632c8c52a313446c43087d5222a130cac18e0f2d75459e368912b8c7e1772814c53f12ed1e260f487888a431b442904fe785ea089cad68ec92cee) (ReplayFast.packedGroup 6 0x162c66643638e0e147c1ba839506660d8c0228071275e4bda383c36306ea1aac1ca833328821a7435083030cae42ba28fc04506ea51041b186ab072a0ccc34e86a1060642bc28f82e90c030a44488451f886a40621b1c37505060dd4a20830305d20a441b1937907a31a841bfc4990ca90d8e1ba8395066603b682495e8808b01140768363072a0dd40ab94350a9a09cc851833328824c541bbc5a53021055e9fa807500860cca022c37501da0d8c02297f5196a09a47608074808b055c022815701da0d8c9b7837706fe5c4c769826919850dde9b7802100ea03b20abd6c101da0e548ae83d106ee0cca022c04501da0d8c1ca86ab22d209049ca912f0d3a1a840ab815b0286149470c860082af010c62e4045808a03b41b183950d5608e49da82e92af21a74350830322ba42bc1ee827b0586098ca36843902b64d8a022c0ed02ae09a4139804523f20d8c1ca851f065a1a8c34e973b24d238448e58ead22621c1a756c117274d38469fa80ec8a3f0d8c28f8e110d9219e2708c0ed02ae01141b182331e120c841ca86ab1c22056cc0c8143264a1492708c0ed27ea055ea2080ed072a0ccc021973b06061a74351915d06c6055c13d83dd04c6072421c93a682af510407683950666010cb9d869d0d4647e41b1826d00ea49a40ad81430a4a136c38340edb21603b4bff80ed06c65fd4b02836d0cf103b60ab80ed0d564432076c15706ea03b411b8395048251f2076d90b02ae0e541ba80ed065a03c4b3083630a3e159c2ee84db1c2225b2076c15706ea0d8c75681f301da5cda756c69d0d460dd41b183950a3e3ab275dd2811f753ab62ee83490ace59ec26d8e191d59330e9348678908b045cbe04157a086055a383d3b11c3212a20abc37506c6055c28fc6c52875055e0ab8e770a3e055c1ba83630d9a0c041ca901d0d5632d497488450e0d2ebe2f9869f2b0a44142b38904908b21149d88eb7175d147e0ab97f52c0a0d8a0abd90b0a3e055c1ba8ebb046651fa0abc15706ea0d8c1ca843919860ccc19683052d31147e0ab8375072a136c28f8333065a489c1828e1909520fe4b4c451f82ae330c9d882e9235e147c120823f253a136c2544cc389b6055c1b186c906ea0e54355942d0bba330c1958f9d046608fc7d6896c99870d8ca1685dd02ae10e41ba83951c325cec6738cc282af642c0ab8f3922d219e279cc3630d3a1a8cb3d8ce7072a3bb6adf95848a3f0dd47764157b2160d8c1ba8395285a17740ab8239046608fc28f832d0d420c14b9d8edd09b620e479c451f8d921aac1908f092c96039cb3d4157a85a0d8c3648375072a0ccca2086a30d420c1418181572cf603bc28f84db22a20ba4148883921fd45460e683dca1ff3ce42ee50cb9f7e42f419b90669f5b1aac2b3850f07fa60627a3d2f71e6f008421e451f8a3e14a2776d4411d8f09fc18182629d7f169c9964ebb86ea0a0a0abc157037a149228fc1470a3d2ebe18086ab0ace2eba70cd5db2e913846b5c841c9987159c4b6cead08da11842338eaa9217242c865844d08be43aa496d1c91cb5242e8738e9d08a6439240cc9070a7e289238dc5ed09d50de670c8e11089a3bb40018379031a3cda275d43f09d600a21f3c92d12150de67a2844d1e8d0d8e1ca836306ea0de41bf915087a34fd487f437986ea0d8c1e883792146480413997130ac50de61b183d10aba0de407680f100e90de61ba836307a20e54199827306f20f9c1ee902f03920fd60b5946c86f307cc9fa436387a20d8c1bc86fb25c63eb42af437986c60f442ae870125c6158a1b1c37907a20d8c1ba83f5082608da1fac3631d8e014cc85841d004a0fd438d88190cf11c6e1ba83d11d764e0438d8cc31c2d1c6e1b18ec700a60f441ba841d07e23aec851990b0e3625b2661cec706c60f441ba8ebb214658949c08053083a0fcc1f883f5321624840cf857d0bba16a475f8cc30c8232c2763c3d1072a0dd419980e9191e0e541b183752bb60f44bfa90a3321610742ee83f10e37136c63543639d8e1c6c380955b06c53aee07698968e370f44ac183d125c631dc1b1d90b1d763ab42ee867906c61c6a75dd90b09b53ab6756845d08ca3aea971c1f301da563286acbe51a0a26645c08d351981432e74f84471d45330e6618ebf08aa434a7ebd6d31cd51c6e130871a99f3269431e899a931b4ab42544989931226342ca89a887a30f441ba839519f20ccc35594410d421a7418190af09323f5a80cc26d2a293f5e7eb837519f21aaca2086a10d3a1a8ca104fd786ea0e5467c833307a21aaca2086a100861a7462e915d0d460ba41cb83dd038a3e469bf95e899f30f449fa8cf907a13ade24c958499f30ddc120837f19f219e2736c41d07e612aa67cc395047208cc02295850bda195e24c973e87a30e5435593650cae0dd4141824107a20e54aa58678999741a40988fa48a3b17ccb9f43d18cae0dd414183d12cfe17b467c83952c7208fc1198239199614742ee4ccb8bda64b420e451d999608e411983d12cfe158c28e92ad0bda5cfa32bc37507a20e5432b97f5267657b4199860325ee008421d8e6d1ce3098c13f4e6d85de59fc2b185dd0a3a332e82184da8caf0f44665865704820bbc1ba904318ee158c26d85dd18d610ec1f890ca92db14844b64ccb86ea0f4437d90432cb13326664860d0c1e4352664d0630c16)))) (q (q (ReplayFast.packedGroup 6 0x3fd2201c0e106663ecc66e93b50d564e3c3508eb7208a0d8c0708fb30d5633749da938f066656142018e5329ea1a841bf8eb718a20d8c1dd9153276a07bc2ee83330472561435586a10d4649240a181cf0b8a449c94e901ca493181492482ab050549261dd84ad253a3c4c746903b217242ec01b97d08807103c35086a31d6e100c21a9044a24f100c2549127055609ea8f2d0470bf643a28b4d039212f19a43e04fb381c203b61998eb701da5614119851c9e8f0ccc75b85ed01da08ccb9f4ecdb126329a70bc2f1288533760708eed066708fca01432b80e6581c2ad8ed5256503b6199832b01de1a8c34e86a101d90cb6894862681db1aac75b942081c303b40708833065a08e48a995ed2d56012472f4c619faa58c21a8c5cf17990cb6070951b065a09041a88bcb92fa04fe09f8976934b2694c4d89a086a30cb411f823306c60eec1a88bcb048233741b180e10b5603b46308b5923f209cc1348e1709a6397c25584730936330caec8ca715025b8c16f8fb29c2f42fc84b8a812d065b8a630c24119ba03842d580ed18c209cc134848108f2425c82f90bd076a42e2630c6ab18c21ba266ed1e50245330e852907321e20ed48764c61a2d2173c5ac4bcb87b2160c5e597092b36217e9ec8fb48e7f5b8c4d783ad10bd0d461968241047e08cc1b183bb01c203b42a48ecd06a229945ac91f91cbe11cca5186008e0b1cfc3824b59aa5e42fa196c36301da5aac0388ce681c3337411f823301c20cb41828cc293b3285c06f862f1e55169e5ac8ca481c3038407683631c2d03862d3836301da337411c823f01c227641e383bb18c23ab670a90be98c3564419689ff18c1169e1b180ed19ba08e411f89d90ac2169ca8389ff065a1a8c34e973b086614a22d3c5a70ac127661ca914c81c33ab466e823906c60eec0768241047e08cc0fd890d22d209cc13480e11e8e2764c5688d69e8f0d8c1dd80ed03f6337411c8241121a08cc11f916904e603847a3832d01ea031c1b1856118c3169ca8340e1a2d209a48fc931523ca048c0e58ecd0a22120414880e1014e41fc82f90c130ba12d46305169a0aa4534190970a9d5b3ab466e823904663ce289fd8a9315618bc7e650ffa1fe268431789a4a1ff18ecaab49d9a8ba5c444ec90169e8f0c849b44ecda29a4794ac881229d5b0d8c7564caf995e18bcc5489a09d5b1c0c9244819878e206266ec36301da0ccc195933b2bda5aac0248cdd1d9a43fc70bc6df209233e6c10870d0b52541a40cc3bb03f6206266ec0710d42597c1b183bb0d3a07ec141827f04c632dcc108cdd124259f41e38e15208e43a480b85fb140d3376038828306c61a742b0919705e132de21b959d0e7a121a486d6131ca1206650390088b9740240978fba86ef32dc66e858119e103b60ab80ec8583114422590e6848b45a467c40ed86c60eec07686ab0b9624349da823922a64bdcaf690050092091416090bf06ee31da160c3c7124244fc2574245848a40142ee92f7009257b41dd81c33042072ca4682c1095a192c70b9505217e14fca1288189c2f0f1c728853f2e9e2f2a486c5cb01da2434196869d1c2e1be436e4e17921a0ccc196823f2e76172c07686ab271e0d8c12083bb1d5a385c1e38f4718ee42fa7a3d12f0cf13ab6182836302460bc48978a04921b4a04b5885cb01da40dc37080ed0d563d1c89f85cb01da51841b183bb0b963ab449083c701da243411f8ce6921b03d404880c7121a507c63b948d2a093d1e2ee896d0b973d1c8a982392bda03b45e692f70092172c25752b385e228127a3c0ed1e8e173c924c6ab0dd13d1e076924906660cb4119823f060a00a47a394390246522c24b95049e8f49241968305066608cc11f8029048203b41b186ab0ac61774959992f1e8d4ace196869d0d46522ca8285a126660fe42944f478386144404894c51e8d49269249281848257b43015249ac6e03b48e4c6ab298a46bc25751698c8218fc4cc50058df240128a8d3c30bb144be34e95d6a1ff0d8c3818bcc9987330caf44ead86c645341908ce681db3ab40769152a15f157c2b386c5232d3ab6756823f072a0cb407a80cb018e3e421cad73b1dba0e5281cd7730bda61843349038a08725744cd899d18d2251280ed0b908a242f280cca590c66296a4c0c3c713013d1e1dd837907b2242a756c36303f61aac199832b0d461a74350830307764bdcaf680430c063ab4a1091970bba159c1a48f4730424ab449083c721d23eb6752844d21d93d1e8cb967b1e8e3ce614897729da70a44bb98e70930316a44c090f49d5b0ccc97b804306c6339a70cc2f13185339e1788282872b1a841bf973a86c70d8c1ca8ee30089330e24b8028872b0d8c67383952b0a125c1b195e92ba6011239fc73f0c6a18ec68043d18be60dfa1b1d04306c50dd623a85d886c70e541ba8cc3065a0d8c11c823f2e7608cc14883d09c2307249d34cb58b5232d2684c6991221333633596ce99870114b4d8363047e08cc07680e9220a330c11c8600998701140768375288e1aac1b1823f04660c8407492c30e361584a7e823919863334bf99754999b1a6c21a84990805330e21a92492c8d32d628f90e08907120c942886696b32d64648965b190d32be7e689a487b70f6cc234c95995e338c2c58cc68e0f32bc67b45a78b4e57a21b1d90b06c5147e64a8d092566) (q (ReplayFast.packedGroup 6 0x38489e82790c3a0e6c1ce8379127f0d8c070839d01a215441fb83bb027e3aec53795e8827f04fc4d2490d81c20e6c76f461d81c20e74068861d00e63e841b1839b04f20ca439f461d86c603841cd82790652187400f8e188c3b0384194827907360e741b18edd01ce0ffc2fa8b5887ff441430043f7921a0f1a13cc27901a203841b183bb07361aac1ff83f7046608fc18e871b127e01cc30e493f8d5603841cd836301a209e41ff83f704660c7411f871b127e32de9c68989837a05b249fc3bb0c3b385449f43f786c60fda1ffc5ed01c203441b1839b073a1aac1ff8233047e0c7438d856100e60bc414091290ca209649ec95e887ff038413c80d106c60e6c1fbc32f19ce01c41ca4379a3f21204257427981c20ca418f80d1227a0e6c1ce83630d5617b4acf827919ce01cc98a81fb05e201c45088e15131109e6070839b06520d8c068831f0bda567c355827900e201cc508856084f317b41b186ab050609fc65b82910ac2194432a80e701de18741ff802881a3038413c80d106f23d1c988839b0d563bb4197823f19990de606883790bba090478d40d186c603841bc827907ee0e6c1ce86e51e864014194823301a21b7434c860081a350e42ac93f512c62ca41dd8ebb0386048c0e580d10af253fa5acc66b1fe90de60708fb3048209e4372867906f24522212d041084a3eb21bccfb304f209041fb86790ab24fd41b180e107763ecc1cd827906421aac120823f063a33341ce83f7065219e4a1c8e5305821564295809106f22d6411f809128a654121bcce5306420eec0e18379143242e27d9c0e10dca3ecc82a94b7065d3e667cc84aaa0ab0fdc7d99005262203841ce86e5206e5ac42ac91489e8f4c441cd8f46a083439474e845721d1401613c80e10736401476fcedf065d40167d9827906c603841cd839d0dca4014afb9239229140761bf8028a00b19ac7fa85f51c313fd632891292d8d3ece7a18f1ba6b209e4070839b1e360cbc7a3cc73206d3d0e13c913d0cf13c6e0708eed87363b7e35083030c012d665ac85cd20a909e6070839b0bda520c13c823f06fe107477683631ca63b7a776c36301c20eec1fb8fb32906177413c86ab063a08cc11f871b073631449568e53089642e2212c46308923a7a1bcc3790b9a3d0a13cd48306c603841fb8fb30bda0e6c1ce86ab04f20cbc351869d060650841ca849b259610940378ce6884b394c2128edf008e339a76fc3bb216d172e77585ca884b177472985ed0776101467391f9095e5654894826d0ca219649f484252da231dc4ddc44b21d9109629585cd1dd628948929769137509e6a41836301c20fdc7d985dd0bda0eec1cd839d1ca60dfc81b8edf01ce03bc014825f05e209e48fc815b095a42fc33b92ad217211248208f1b20de109484f4edfaf56339a628c5ed2ea90fde07083f7063a08fc120839b073a1aac6288ccda5d2107434c837e98a3024432bd4532bd114b624d91e887ef03841ce839b07ee0cbc355869d0d461a8466e942087ef3144070836307360e7429680e701de44141fb91f90cae0dfc01495f3206d0fde07083f706c60e741cd8c510a5a03bc4c0c0e7199a5b1a296c1fb3042157c296904913025eac490498187762602628c3f701c20e6c1ce86e506c63144ae597ab1dbb3e8470c4c51a6b2314275bd04519bb126caf44ccda22e3332628c67907ef0d8c07086e514460fdc1dd955b0aba24fe72990be87ef0d8c07086e514460c7c1dd839b073a394c36486ab294a3e741b185dd07ee18b4077871b04be0bc413c91f90caf136c257462d869242fa1fbc5ed0d9252947ce85670a1e056c316890b16f20a0a190d3b1087a0ff482240e187ee1aac9c780e082af4f642bc40ed88ca11ac87340e187ee55ec070936f07ee17bc07080ed26420904190867881db03840ab929301d9055e070936f0042195c07083f706424dbc18185ef02ad1cfe178826304f5195e11c839482af055c73845ef881e1264850432181c24dbc2f780e106424ed499082330cad172e74690091f76610c789432181c20c849498f46864303849b7832122a63b72190c021060a3adc09183030d420fdc7d980e106c60c842e583f1086a597c2ee8c770ac65e2412293e903d6262462889208b97545419080e1060a3adc091836307760fdc7d9935903d624fc1368cdd13121cfc2e5897d18c33b3c31d8c968e7f1cfc728498987765c44a4483bb217e394452d87170c7641f45a4493f86c63adc351830501c20c841fb8fb3323207ac776812307761aac14182d919ba1224490848b07e60f1c76f85c525ea0a148608989127e42fc63096e299bb038466e83f69f671be45114eeda6b2048c2ee8563048a055c4904edd80420e5275bc0e10d563adc9908233047e1c6a75bc0e126de03841fb912f19bb0084355839509325314b8b43f781c24dbc1fb94f498cf1834305907085830b04872845d21d50fde0708c6719ba576c9b78027004a0fdc207973f04722ed45bc93ae99bb5ecc64ad36f18e717cc1bfcedd06fd31b62b08eac98cf038424c936e965b2f8461483a516f91c5e5968716972f299485f4b3f8d761bc4888886e965b2cfc1d98b2d172d1c1e6368c730c62319a201cc950e0d0cce31c863f17f2340488a8b7e81c303847d9968b01c23ecc11c833308063bb42ac90048ab7156cb3e4c5184da) (ReplayFast.packedGroup 6 0x59b212cc0d106fa09641b18325055a1aac19943519faa27ca12cc3630776034419283270bda0ab41be837b0d560de402896bf01ea27fc3649049018a096477082851ca60ffc2b0835107ee2f321ffc6c907761114245861b0c4209f467c82d90b560ffc4d796e31faa58c45e143ff9d4a43c482390f7096e5ee212cc0d106f61aac2f696bf0d360c6c193836304b259b21bcc0d106f60df41b183bb055a121c24684370ac260841bc835122da2f3438683f78b82073a1bcc0d106fa0dec1568487086e12342b0832523910cce269928686573b3c653431f83d606e218ec39b05850b062f6825f1eb509662f6912904b21942156c0d106fa6264068837d317e177213cc27d0e7a189a070c5bf0b9a073a06bd04919a503561ce8395009a48c2068c0e101ae03540688f8d01c2035c068839b073a090626a8cb881af0354b4b80d101aa035c070839b073a09048fc806f09ae12bc41a8fee8483034406a80d72776187412086cf06c603841ce839b1ca617741dd844107fe104419586ab063e3e72120c0e101aa19dc06b410fa55a618a06bc0d101ae465c34e810f065e08fc119836301c20e741cd86e514464c4406a8e530d3247ac1dd86ab054e333415682630ca2542416080910cf628140b0814f0482112c85b42419eea404c7e28f1d288a5f62087c36301c20e7437280d714460354ae58e5301a247ac1dd832902b639c40138f9f08760ffca8440d786c603841ce839b01a209e41208e530bba03541dd86e50d5640e4153832b046608fc18e8ccd012212b424c802901ae09cc3408659021e0ccc0b581c12eb626ec87443338bba14ac19988d681af10942ae811309da5cd40dd80d686570cbc3508303060a0dfc014806f1da509e606a969701c2035413c839b073a47e4077831f0d56333432b427981c20ca430e82792be639c213cc61d06c603841cd8e5301aa03bc073831f07761aac2ee82a7199a109413c855c854f4ec421e80270a3909e6882850f07fd0356068836301c20e6c1ce86e5054e0cac1fb827909aa4a3c20b840f01223fbcb9d832f09365a6413980d5106657a206ac4d526da191c24d8659081e105c1dd839d1ca657a42d588a70a5615241bc86cf1d763bf44be80d5224a172c4aa894b2b0e258213cc3f706560a9c06880e107360e7437282792cb254c4208873e84f30344195824107ee03841cd839d04f2135c40c91f9008e39b240cc0d10656090413c84d701c20e6c1fb881924ee12ac1f9841d003e08fc7694819a8c241642d2856284f30d8c15380d1065609042ee901904f1090612085ff0d420cba39fcec7065d0fde15380d101c20e6c1ce86e507ee135494784af23f2489c048801f1ce118b6a388443004e0ff4b9f43f781a244f419580e1073a1b941fb91970d3a0cbcb2c84d7095e489ca3543ff87fe3a7422c90e487ff11942258e9e87ef0d8c070839b054e0e7406883f707fe177480c83bb09ae618c9d8890a87ef0eec85783f70c590cae070832926b203841ce832b00a21b940688329127e2064153836307763e8407a89211ce24a7c94784730e7e09b41fb81fb206661744b2900886570384068839b073a0cac486493f81c20e747d08329054e5eac738490d81c20e747d0832901a2180c15383630736243473891f92d252436b5883bb215e47ac1fb85dd087a5eac21242a781c20344486839b0cd25dcc79c8f11054e0c0c197490d81c203441cd839d1f423ce230ec0e101a20e6c81c4411848208fc20e83f321290ffe8fc965c865746bcb2e4279877642bc31640d181a20ffc195855700e6276407080d107fe01cc30e836304f20e6c194805113010cae07080d107fe01cc4868329065626240b8432b86c603841cd80d107fe1044195861d00e6243411f8233065224fc4d2490d81c20e7430e83ff04f2243402880e7220a3ada30ec0d107fe01cc1b180e1073618742ab8e17065227660f781708c3b03841ce839b0c3a3374628461d81a20d8c1ff80e10736385a1ffc36301c21b9406882790c3a1cfc419839b19ce0ca412083fe8e7f11fc89a98cc8c3b03841ce86e50c3a4c4439f48198dca4524511839d06523e84490461d90320d8c07083bb073a520c1fb861d217e44fc46b461d8c3a0344a41881904f211fc49f8560924311fc738461d81c20e74194831f0736187440cc0e110320d8c1dd86ab124208cc11f831d0e3631b2490c36301c209e440c89210bda034419786a30d3a5842490c5ed07760e74355831f00a23e845088c6c90330d8c729427981a203841ce86e5227a09e4419873f9446276230ec363065e3e8439f427984f20344070839b073a187407080d1227a0d8c40c82792d6a0ffa40cc36301c20e6c0688279073a0ca4673861da3f2397a1ffce5306f20eec75d8bca86f31b940e581bd2ac509e613c80d101c244f41b1839b073a18741bc83ff23f201cc1fb81fb077624840e1936921fe2062490c1fb1dd642fc89f8a2487ff0de430e836301a20eec72983ff196e3ab21ffc2790c3a243411f823306f203841cd892102da044c1ff492186c603841ce913d04f2394c1bc83bb03f642fc5ac8921195e20625acc0e1073a070c5ac869f1f212d66070839b04f2187448682330c010de606880e104f218741cd83790ac201cc4868233047e26964d28167228a28124d2c5610c02043c882437981a2))) (q (ReplayFast.packedGroup 6 0x19648918982863f21a489291930986216443087c50faa0f0c1e080b105960b943d2831f323e0e3c4598e62863f2cc446088c323110ab66118c2917362d0c4ad86af1a6a0be4c348c0f0f8e1f2c42d87bf10e61b4c318833f067a4694378852b055a03fc12585891fbd09e6068837d04f2015412083d3050a0bac11c831d06c60dec18f833117de26a45c881db0f864462198c08f27e20cc40ed83c30fb21f5c3e2912130d20e3c7f1858116e62da40b98aa28663244c4a4953f27ad0c7e5a58c3917461aecc3487cb10e6596c37986f101aa307a13cc24100aa0f4c1758239063a03441be836306f60a14175808f04f214f429c85dd09aa1a0c32c86692c36300c483897f278e253a13cc279063e24549af858513cd0c7e43491252326162432c886128561f541e181db03ae0f9a13cc31f04f22e945a6917d07150c7e4349125232616242c6865910b250ac3e28b9930d22d0218ccb2d1c96388a182c669060717b4b214241848203441be837b060a0c0c70a8e892bc50c0e1b180d106fa0dec18280550776090472883032bc61354222866d0ad2126c18c90f121de12c424987e1100a132c05780b51d4a09dc85243199d121582181c0d100aa0d8c1dd837d060a3944181837b0bba0c643198beb134230cc5c48d0d19ea076c35d85811dea5abc06a8ce08633394467f899b1706341c6178cef17ce1afc0ed82f92d5e18345974305860a0d8c068837b2c260f1a182c0d106c60eec02a837b060662b418280d100aa0d8c1dd830306f60c6426a961b0da621843ea8631063e0f041e182d90d06196489289a303b633da18fd61b0da621643e28c25168e2e7c61a858130d20e34ab58c1a86330c14068837d22550c16068805506c60eec181961b06f60df45bb830509aa62ac369904310ae448418c935f18d2076c6784319984630c443491252cb6162432c942b18310c16068805506c60eec181837b06fa17744a6863917f22f8c6809141132d0c0e1bd837d0c0a5dccc3086690bda40e4894849b2c86111426a85a92a4238542b090f11d4a41cc87b90f5096a02bc3d5904c855b30944af8ff71869090602a824101a20df446b80d106f60df41a4836301a20df42ee837b0c7e07ec1dd8a0714b6159c80b4055a906015210ec49b2089015602a836301a20df41568239043a328c6558e510736329caa1886d10e61f143ea83050606568c3178b82860b18bc61743038c5e2f9a156c0d106fa01541b1821d0e0a39446518ca72a8621cc3ea862f17ce2a64ae88c2e843b03441be8055043909e65d282f91699087610e863b1d9908761238ecc81ab162432c942a813f023c2078e5e80ab0ab4068821d00aa0e7406a823906621a8c34e82390bda4ebca75808f2c2209ac04f84ac81ab0154068837d06f61aac06a8233063208741ce823f0e3609e42b085ed06fe1ba4b4c85cf2e5109e635580d50466034410e8055073a09d41b185ed055a0df4b9f86e90e06134c24684a3063d03561568055043a17b41ce8331060a0c0c1bf80d5005201c6038961480ab01541568239043a0e6c198869d0d4617b4068837d06f61aac1bc8279072a1584a62833304de187cb088486872b0de402a82ad07360d8c068837d0d561524943437980aa08e415680d104f20ccc135826f0c3e634418e433380aa08e410e839b06620c1415683030bda545421a802900e20e6c198869d0d4658449fe427981a2015411c821d07360cc418283030d3a17b4156862523ee09ac014808d063909662f686512252189202ac2790a56096432c836301a20df42f6805527ee394c48f8cd3224a3cd202ac2ad04f203441be837b043a01542b083330bda14ac12c865906c60bc413e824b2252247c7298cd3256a44943698bd714025764a008856866747e423f8e5e80ab17b436484370be218a4b9f826704de0ccc20b848709420152199c6ab072a1c6a13cc25906c60eec10e85ed0c0a0ab422280d106f60df41bf83f7066609e413a827127ee394c48f83ff20e63de48528ea5211200bca4f91fe866717b412f826f0c3e5cfc244849f091509e6156821d06c60de4269833304f247e423e865686f303442f6837f07ee0d8c1dd837d06f662dcb9d83310dca59b413b91f9319a12bc70a84731ca60de21fbc6ab0d9210dc9ce943f0be218a4b4c802904de105cc68805484b317b432891290c4e4fdc156836304b20cce23b966c84b359b48fc8473095d087612c80e901e20344192831b064e17b4156837b06fa0d8c35586e90e0617bca5f825f043a0b041dd82f10666531cc1083f708fe588c2e785c10346073a1fbc4d30b560fdc23981eb0baa162420883bb1ca6330a1fbc4d3088a129c72f864b035217542c483f708232a044d796e318c2329c16f948719550fde1dd88671ca643dc823907323ca4d421bcc60521da43c478f9047214a41cc25980770152388212cc2ad04b201c4068837b0d5617b462e869b13fe4dfc1bc84d32bd10de635580d106f617b4156825900e2317434d89ff26fe1b24137827706c60df41bc847f08e60eec7298cf90b560ffc66143798d5603441bd85ed055a09640388c5d0d3627fc9bf86c901ea09bc13b832706fa0d8c1bc98f707fe0fdc3c286270c96129a1ffcc6119a50fde2418ca70776435472991e486f303d40488e5f0ac238542d48483151632c4859433384be) (q (ReplayFast.packedGroup 6 0x17dc29084d30c760e54b4d8a0c8b97126c37486952ef5156e24d90948a7b023420b94528a73277c2c2858113b914de17b95408a5b0bbc92f45298e4601aa28ed1210f76262a287cafd26a62c3a276c8732ae1127632c98828927015459144838c6218ecc748b872b8e2a7218fc0db063d10d655295c7171d1046ac98aee87a71b44383863f1d850e6e00e91e8872b1c047f9437f85f21d5a1bec3a915b90dee02a987686cf0164b2b436585ae31ba1b1c44b1db50cce01d879686630684a544325877a1bba191c70122f105f60c4817c86430e048e542e3acea2942166c7c525a90ab62618f30847f1c042a695ae84675bec9e0417583f20b8a0b6c7b32be9047e06c87b4823705d45844119b1e24bf2088c2cd23c103c68c095d881d307fca7340e7ac1e311206bc4d91e7903461478ee0819731f40818b5e80ab0ab40658c5f00a9032e06b837d01d2032c02a80d101e23b04073811881e303c402a830101a2035c06586c506fa39dc8cb823f01ea13b419040f181ae015418080cb06fa50e498784112bd103be37295b68197035c1be80cb01d303a402a40d181ae03bc02a40cb81ae0df406880f1019657a2078c0d100aa39dc06b86c72b8a0df4078811106ce039c88283ff189904462af965481e3035c077c6c706fa644c8cc40d180aa035c363837d01a103a673b8c9481af035c1ce80551cee415c98780f101d208cc1e940d780aa035c19183651cee0e6c08f839481af044402a830106ca0cc435580d701ce03bc1998cd281af044419880d682230c8c02a83651cee0cc49c18233047e046c1e9832502220994134816c864b158c638852d0ac631dc65a43219f425ac436680f506f603141ad81cd01225c0419084711c690c8e1b180551cee0d94198832301ae039c077910507fe0dfcb4c9594864701541b28e77270608cc21a832309365cfc34c8324886b0cc46694425aa6209f21aac6c701a31be436d40cb81a20c0436395b70ab61b948a6835523320d6c065838e882313a4372945b071e29bc9cc43ff84ba18021fbd48127c90ca60148f09018a148a08cc25d02310c2602480f482331b3418086ab06ce316408c81cd18ae3c2401483fd0a51047e08f8265192a44a4355823f060208cc62b85f30d3e0ffc19480f506120a9c1fb43ff823e0994a3586ab047e0c041198c570d3e046c15390af2ed6072ca51411b89aa08fc119830123323d8413283d3023643ecbcf8356823f08fc11983010d561b3462b835d0be6047cb4c43f7a3321aac1808c570be60decaaa8baf0b823bba184d1990d9a0c041aa914d06f64e640e6852908ea07f4341411187a6044418497a1038a0d5a0b6d46b23321b94947855d022a05b21cdc30118b204641cd80e709da5e7a1cac30126424c3c9c183630d563e8414883ff072a3e8436683f70c8e315cb5f8049095d0ffe328936d09aa135c15390af0242528a1fbd1af09550e5626a97ab07290f9e0e5857887a7441480e439b86ce0c043558ec104ba441462b43958e7a0a0a199d10506661a6cbbd849d005209745fa838f838a07342bc437b803a032c08f89051c660de60e6939886674fb4197c25d24850c8e18086ab2092126c19782332e7e1a7c34c83228663036c02a432584660d9c35593d906475034a68431f970218d45bf431da7de55ac88c42ad86ca0152120c6d10c7e090213cc8f7192108e6b138c9280ab520c1b18e5304720154a278279063a015411c80d106fa0ab468395b101a20dec1be89a9148e2e445f7805522d2343435f85df03a60f0c4f487d902e605d48008ce909ba4dfa156c23900aa56c4068837d04f22d84156831d01a209e402a823906c60eec1be86ab063e0cc44dc938f06460c9417c833303a241642c495271fa621b443981270f8a1f54a398f5086671aec4f48ef52d5e15b42c48659285628ca198c2f90d7616ac0e983c313d23bd4b578b2f0fb21f6c0ba84c30f8a1efcc3490a90b3620a490a8616863f27ec0e98ef52d5a162432c858328562f52156c0d106f60df44be827980aa08e437e8bcd00aa08e4ad8831d01a20dec8b4827917160ab418f8c9f066218c4521433183a64d7c4f486310a6e05cc0ba8cc7291a338a18fc99d0c62268a156cbed0c622fa213cc055047245a4b0d95b1063a03441bd837d055a0c7c42e833104f2074c31889e284f35abc31f827886632dfc4f081d32d5e18e413c431f80aa08e418e86ab271e135c79e852b2b810ab61568b330c622cd2156c31f055a18c45df42ad93ea074c9af82ad2d590c7e4a8863112a50c7618e836301a20df4605431d86c630341b18b3d06c603441bd805504722e541be95b112b20c741c6817330d20a147fc8a00863b1abc3e387cb10b621cc36986f1055b14fc13cc65904831f042ee423986c60154120823905d60c7413c8319011e587a13cc05504820f4c142829301a20df41b1866d04f20ab467d8bdf16f623ec61388fd0d7644647ea87c70f961f143df88730fb25edc8c7957107860b542618e0e855b09e402a824107a60a14068836306f60ab418f8be1132a2df435a8333323d0c7e1b180d106f6015412083d3050a09e415682930cda1abc18f8bbb066233cc199d11905f21f1c3e287bf0fb20cfc09783c2866314ac357898f1286446417c87c70f961efc43986312f6e0cfc8d295711316264412580ff0b12) (ReplayFast.packedGroup 6 0x772068c4350da2032c2a892b50da621643e2879f023601cc02a85f70c6203440ae935b037205cc03f832d0bda5dcc334949d050a1a0c16c82a114d24d5c171432da77e1b3c829840f0946060487981c702fe100c2798fe114ca37bca0640d18aa201cc06885ed0cd252742d48483066212bc238832c890706cc0a383bb2e3103469df85f701a2126c2d48403192240442dc90dc81a30154359827f1ce2445c2fa86548197046c2f780cb0bee0344366805529360b060f580eb811e0e7c9de8657036903460658435023617bc047839f05260154241852b0bee07d407593bd036a0364072910501a2134c29085330dde070c0e398110a4e4a74bd984992762167416080288ddf5b64b478b550eb22eda2f7c0cb0c42134c065811b03d6032c2f784830a5617dc2ea85a518c117be2fb80cb0d9a17ba2f9c0a525d917be2fb91670236032c241852b03ea176c372937d01d601542fb85ef0d665acc251873e8bdf120c29580cb086a046c0fa85db0dca03ac2f7937d00e617cc01491052d661bbc39fc1c703691bbe17884a304fa097c82245f381ca5b2c0b444838be6046c2418055019616ac21a86d10dde0e1c0f5808f073e06249de81b52dd2403c0639827038640fc74b8b531f811bbe08d8483011e0e7c06585f703ea03ac9de81b5018e441406886cd89a6459a068c39f293603445da45f38236120c047839f00aa032c21a86d10bee07ac9de81b5018e070c2f98387304e32f4a4d81c5298a37746c58d711a4604b41e345f3811e0e7c1498189024a155c2f986cd0dde53146a094f91a451bbe25584af2a2606e2359c249041a4b02310c5f722cd120e02a863b2d9a1b4c42c87b315162bcc113873e87bf0394a2c40cb8bee18fc290863b019644747e640cb8236120c04785f70da210d402a863f0a4218c43108387019615a424d94532e2e11ec23790d121b2384c941983c819710d402a86ef0c4217dc31f85210c76032c10f86b306061964af5919f07bd1ace02a86b30da6216457987b30e7d032e21a86d1023601543778387090617dc31f852129d6032c21b86c928ee1c0cb8b97b3225a11ec6f340cb8da2046c21a80550c76120c1c3839f0ac258ec7e080cb12f5188608d8483011e0a4c2fb86d1086a18fc2908189024a01cc3ab849b28a65c5c23d86208eaf17dc08d80550c7e1484241863b0dde2d9c35986d310b21ecc57987a50f2d188631087568f4b087c39f4797811e53ac14787a52f66103c20b87968f4b023c1cf849903ce03ac3cbd71f00511bbe318863b0bee264c67644838c76120c7e680550ddd120e2fb863f0a4218ec88e85f70da210d402a863f0a42120c2f687970936247c628912905e20dea3cbc0550bee18fc290848316ce18ec65895eb2ca646a45e047578e0644b239fc53706211c3691b926a8d9b056c0b093bc8c4f1abc31345f382c6517a21ac05506890e5e3808bcc872b126420785f32cc50d1608d8345072e046c1a283950c762bcc1a2811b0c7e17dc29084d3237a162436683990e0207dca0b8c610c7655348b88483086a21a438f83a30cb2320cac5826b0c490d16366811b068a1c1e0479547073207a4b7443458d9a1c1c31f86312d365fec1a28a7d16a2571c57147078d9a18ec7e686ef8c762bcc2fb95110c76571c54546cd8c7e17dc3668ee30a411b3608d96950c7e18ec2fb8521223a046c31d85f70c7e148451d80d916be52ac579432d865a194233bc0b5015a3a5232bc0c71979189e35a8b628c4334bc4208d4c8c3b1bfc8b840eb81d65a122adc49b279514e60629666872f023c0fb8399072e5ba4aa3439583ee4e8482c4351a2c6426cbe240d184620342120c701153d046e02a811a83bb622c61a411b86a2046c12086b5072a18ec0ee85390bda156c30e863b0b06322230ec5ed178213b4654455b974230dc2c183b3183a527448f8659050a55b229ccbc906a3090431f85f70a420e5426a85390cd217b4bb990970d06527414282d906a2305a29cc3950c7e17dc29081dd0236090431883d90a72156c30d861d19c6289c67b461d8c62160c2d68cd08c372f442c08bda8ab71354638852b0aae52ac6348f268a7318c4795853d0ab50f663188c0683bb046c12082f50d6a18fc2fb85210c760e541ec81dd148229144fc8a0b0bda13b451885392b3228aa29cc6312a7a14ac31d84f516ce3f9cb37875889db0c74276949c83bb18c431d84d50a72186c0ee86692ee60c14341828505b257e47ea89fd13de521a0eeca43145e27dc50481dd146d186e3189097144114e6318849b30c22882120c5f72a2218c431f85f70a42090424d8539212e2d72120c63130c22d7208dc3950c7618fc31885f70a42187430d811b161a18fc2fb8521023618c426a82410c42189c334977306061a0c1428af905b23f54a438ac88c4f160c5834621ace62b42120c63f0bee14843188c710482425c29586591646445456a411b8c6218ec24d86212d922b5c08d8b27267e13b63e5865909d9188624d986115e1187655c8ab70cd217b484b949d2bf5186e4e089d1137e26f44e78305074a425c4ea89c726a6272a08dcad7158e0c7408d93ee8b9755c406a95268a7b135c37e849b0b9645b4255804d05623fe40c28fe0873717b429e849b092e247c147839b00510e561ca863b01be5a6c31f95088c2f100452543958c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c5658aad0d76268432c957110de1efc4d2d7b7157d268637b86809337266c571862f15c1266e31e8637162d143e58c850f18892656133860304ce0dc44c9cf9f04c51a0e1338fb08a1f18f43198b1e8927124c58d41fd80aa07f4591826726b252e20fec0550da2085c135826f04ce4d64c7480db070e52d40fe8ab7162e18fc08d8ae3324a16b458841fd80aa4d64a5a80db222e63a43188639156a2b841d6925f0a1e154426a868303fa122a4c7d7b71585085e1338369042e10d49ac898e842f0da41318217070601545908267132617fc4c786332d362b924c9c49326b22c6a4c7c38300aa2c6c02a8369086a2c5c13598e90c721bfc9478ae093130be4561498396422b949ac86331635260636880db086a0e1a3abc41f0eae09b466447578c163a6a310c66f099518765c68345170118062b485a887ff5bccbde95f306d21d5c31085e70c010ee605e81758ae6209a08ac3b90e020da49aa861d12d205d4177811507fd25a602a825c8c3b0da438093550c3a04841ffc3692b125e3484683fe92cb4c043fb85e91df603940dc84a318a125868c1916292b7040ca088fd30f7e16243ed8c6492ab1f1418e49538d760cf4b7e918e92a355a49c28bf6929b0e0c82749498bda250eab092ad267d24fe3ea87b90f964bba49bd49500cd24a634c86a12f1e5e32297c52f144924865368a6092275254032490f80ba01f425c870e864b06e40da80c7304d0756092890f064a0754612490d8a22048a485c4ab094e022c20e490581b6032a47ece931d3215cc723420d841a015412448fb873223de380936691873e8c21d48c189622132459c4471ffd16f68ed87ef09fe12fc2de94dc90cf26544a183ad12b503b60768ea308ba3a7240cc1d3210d186e7a48e5902523e5a2b2d46d304e4574b7844998dca543c817425d865e5ef406d836904ba169c1b684990ac631dc85180f731463dba24cc36d0aca58941b683691f6a32d212ec32f04ba09a49ac425d865e0da412e89ad2d36126212ec25d065e0db407b85eb07ca126613085e707fd097619797bd065e0db41b4856318ee3dbc06d836d04c20974c5185eb0bce18041f2c2e925cd0cbe1b4861b0e0212641dc8369065e186c380836d077a320c9aa88b305de20641ab81c329b635641f2829123c6072c382866b1ee10f9619a8f551ece3ccc1f28f5c865f186c3808369065e126624c80f6865f0da4433826d065d219e1dc80db0e020da49aa8c8304c20db4c5188b305de09947a7870510ce07c433587ad03963dc2459c369065d186e1b680db06d2186a433c9371251169e34d85a690bb597433c4841804600741244835a0c612fc835481981b6628a40acf6d1ed2111c7b5480dacde3c9c32d8f9a8f8707d463147b5975a1a923d5c0eb29351e9637c95b68eb3559c3ac4797a52e1bc23acc4d3230a10549e84707abe65e6c828424384861c1a3abd5f305de41da383c26124d25cc47f68efa8c431b2c13086210deb25ac98046ef8bce5272367d57d05be447a366cf032d8a17f232bd30d12d1106e3639451294a1794353826128f647cc1f88efa8827104c20d97308c5b1b2c921462793622a12310c3b917b91876177832e84630c1c118461b80aa578c46b87070c36105c7da869b05424f6220bc4170116514a30dcc730bde107424186ff093117be63983990936007c045973f28a612ac34f861d02da451c9b8449987320ee471f43e784c212640e183e70d8e169e3519242893309841ab90fb071d124e592862f1641120e26d916c87bf4ab492c84ac846308c47c143518cb21bd2198c2612b99013e0278248865f07c4c01432d811a105c72f42a1860e0cba068c1f52521032e06585f701a213548b340d181a2032c08d82eb289a5c5c325868281a3032c06884d50c410346065811b0bee034437e863118e2314cc44852b0cb24d842c4871f28162a84ae3849283cf4414a4e41dda4ca01b2068c0cb0da217dc068832d0bee18fc29084350da217dc06580d10542074402a838703ba158495a81e70bda19a4a4e8683038206fc16c90bf2ea20c6491e95968543034406586d10bee0a84196ce1506920c14c5642a18bee18fc29084350da217dc065863f0c62015406883870cda046c0c481dd0ac24ad486d900f0da602cc43087d503ce17b4334868321c6527416c84b70b52132c870880d101616d441187770cca078c16b83c083cf0eec5cb41dd823610d436885f7019618c41828e8914ca586c36988572242169a0b6c41d206e5a12068c11b03ce03442958055086a046c368863f0c6205b4b1f955b2c525d94b10962f1d123f9c62a416d8bee10d406580d10c62189c02a852b0da201cc24581dd0dca4db4c458a650cb218b45ae8af1194a1bc408b886d02da54d20eec07301a214ac246840f0916046c9df80cb0c62189c02a81dd060a0f7c7448af100520a8432c8ca5086a046c718861b0de221b4171c7b30f8a0d42150c435194a2d74065868316065b3c16c82852fda38c41dd861b202a3f5461241dd8a5610d40ee811a81a3046c0f385f722ce032c21a811b00e603449b5917f05420c143188e8904f10a860ee86e5311618b20eed0ad0bda19a4c30949d094616a40da81c504b22054729961881a310d436880cb0bee154495a86d310c21f5406886e526da3d84c45865905b218c45328a630782) (q (ReplayFast.packedGroup 6 0x6dc06a80d300e20a4c06f41b781a626a45de40df8cb241e406f81e6830706dc1ce8182836f03541cc81f30d5206dc9d98bc2836f034c0f981b71956120c1ff8b60836f035435481b683e7034c18681f30d2a3ed20f9c0d501a60e64aa58071052631cc83c80df220a247c014949d0cb2084c10c849b0d662f0c6558fb513521a6c5b0832f06d24a2c1e4827a81bf105c2f740d380aa034c1ce95e303e609e4a5280de83e70e74af180d30c624d64af040d381aa0e64069954b2bc5034e02a80d301bf578406d834481a71b4410f80552c3a03541cc80db20964c04af58239082a467c3208635069231540f9896480e3037c06980710303036caf1407181aa01c41f3839903d2060499540df87ce035403883e50936037c34a970281bf126c1cc84d5011e514c83c86e909da247c1478c2107b6014c73e80df0616103c02243db811e4ebc1ed81c70ab513b635086990bea192473e94ea89ab126ca4e869f2ef50f9603880d507ce0f9406995e3086a57821f3c0d300e2447c5468a6907ce297421a8a87151e120e377865913510f9e06980db15190e76a7d80d4836f0e649d940d381aa53ec0384089836e0a14ac0407180e2034c044439180aa2bba069c0d31816015406a839f15ea2f0c4988caa8477458c3d8920b05ee0e7ca7593af050a0b641c8955302e60744995418380aa2bd2077c3a51265037e9ec97270051034e06a80db01a655f4b79808f09363014255863b0c7e302426a85dc81a7036c06996f301965782069c0db2de6032c5ad8c9f0b5a172c5ec895510d902260388a8d223e29a45398a8f0112162406980db14b9034e9b8869f09d902260388a8d0d5e447c5348a7307521bcc43687c501b60c7452e407181be235c0448a7300e22a240698a5d14d22a2c18e87cb10e65bb454740d395122a2c5478055149a035453483a92dda400c43681d101de0b8a038c8d700e20dc41f340718112235c52e80710936034a038c8d7011229cc52e80d500aa293453483a5047605cc1c687c722ea460406c84ef073a01c40c1439d81be120c46b418381aa235c0c194fd011229cc5348a5d074a05cc1c687cb10e61b0cac7802904be189432c839c89df022453980d511ae29a452e83a500aa05cc1c687c50fb20f0416c818304761b0c353983709de503ca96802889df02245398a6914ba0e9402a8a4d02e60e343e287d907820b643e387bf05ee2fcc125916b151d034e46b808914e6037c2bd858901a6074477a8a8e81a715f427884ef01aa01545268a6905ee0e9406985751752107439f910701f11cfe5d486c303661b94014917b08e217c22bac57d09e213bc06a8055149a1b0c2ba87b1230203640d881b301161b94253802922f6136c23a85f08aeb15ec2c48a69074a44848c78a8e847701545268a69043e10043d8920b0639034e36186a7294a1c1c2f29451043e060c27896eb2df61c642be81d10ae9022646b80df04760354353885f0d8617b4494891f00aa0e7c14780d301124fb2069c30b01a65becb7b4089873e02240e0873e9253156c06a485f8936411434f8fb4847708c4494823b10bd24a606a839f011e4ebc24d94531d125c5cbae983f134219aca4e942b039624a24d0c5ed2b91235e88f96532afa570c1d486271266035206fc6a70dee037c374462780aa58721e7c3a91265037e06f8659079e03541cf95c514ba2a3c4d4911e873b55c454740df879e03541cf839d149a447c53986f701be2a1cad58f1105b256dc52e83a525a60f0410f87d90c0617fc3e2849f0d3e42ac9f740df81aa0e7c06f95c514b9037e06a839f14e62a3c1e783a50d76037ca4282d91e210f3e06a839f14d1037e1d680d5073e0e74526911f0ad2062478882d907822fdc7ea87d904460b443d987c522c6486405e876881ab0f3c06a8a170236235c4d68659135e037c4d08fb90c4d26861e795e927aa491c4d898fd1342172a4d8c9af01be56944d649af935a19649ea95e90cb6399c79549ad879e4f54af49247135264024d0c86d0f66035450b83cf248e56b44d049a98d760ecc378886d0f8a55ca06ad3d5079e491c06a83b3320103561e7924727aa1aecaf489a9231e035437849a9879e491c43687b300aa4f9c4cdcaed0801106e16f95e4879f266c20d93ad079d106e20d83cf81b6235a121d567294a090c1e7441b8836285c06f83712bd218bc1f38f2a8837037c4cd93d506e2106c795865b0d6e01549f3954b31fa64045769568934301549f3499b8dca036cadb88d6931f447caf0957d2c3a57acaf3965293071b0c3648562926b258c50780dd15b524ce49980d922c61ec43d9920b0fb2542c96a4933811e0e7c9de81b703a2274a498c3a9011e24c43ec87b30f8a458cab797c492635d6491781d105b24cac9d78173263d2446a3180cb31451a0e72880cb14b5143e88b8910842f0fb478c9689010507f610b826f00aa143c4c181fd070a0dc4341898f12622bc44998935075a26844ca899a9343076c8018af293372c4c3178b0e932b15549e78eca926b2b4c3178ad692672ad43178ab88d071a0c2874931926224cc3178934931f2c8c593862f1639260e287826b2f2e07f602a81fd15e9143e0fe826700aa260c1b8821704d601544ca8af100aa266c28789a10dee18cc3408055163a2ad456986bb04961964ab8886f0f7e263a4d0c24b00aa) (ReplayFast.packedGroup 6 0x12cc33a8eff031220fc1db43e79f9a329a1f2c08107b706f47fd43b7815239bc04143a5824a1114b61421b88ba3bfc10d8e6b007202047fd83530c9a51bc391872f0b0a54a2121c19106b108e60de8fa484373bfc01c80a9043609cc80f85fb048641b411c88090fd21032121c0811ff6086c1a98eff04e6407c2fd803904861e043f494f71de20064832822d0c965af2121c0a90e6220241219528872b06ec7fd421b80aa3bfc0408ffb20ba086c1acc1bb1fb9086e33a80a901023fec092821b09960d4e25a8301838241aa10dc8070e5e54a40c4819103af03dc7aa4081824a020473581d71f4a04bc09390691eaa1e140f380432472418c830906707d6111c02a80b32ab23f7410d8eff031a1a2210dc1d71f4a04940938f55010239ac021812f20d2079c830923920ce1e14831844700aa55647ee84b300b2086c0eb8fa5024a049c7aa80811cd604bc83481e720c248e4833878520c60fac22380b3096609cc80f94f70fd220242dc84c8843701e482e827b0cea5544162821b20b5075e0e180811cd604940eb8f55026a41a40e581b18362007403a847920c601742409067096602cc222802303ce41847ee8f55017a062c83585b5065e3bfc18083078392417a180c079247e474c82e905b04bb0aac14841b183ce41847ee8f55017a062c03c81d1039641ac0d88445090211e48339063106a02cc2da805d065e3bfc02080550602048c12e81c90b4e417c91f91d320ba416c13982ab31e6407c76882f12e5617ecaa7837686034a6403841b1839641ac7aa81e720c200f47ee818b03a24fd4a368eff0362029410b9065203e072c83085fb06024ab4831844b0c06284a180c03d09ea1444831883507d6112c20592f083cf11fc023978904e65b0a0ebc0811cd604940628055304d02060e8812500be04cc09c90251eaa41a406281d720d602040f38511121a070c3168fdd257a51c4220906120ca11d42b991c520cd079e040805f03a204e483481d702663d54812812503cd086602a80f683cf01540e480c5197a079c09183590d8e14c42b08e5f0ac5079e02f944920c220d483180c51b5e13d4284851307123bfc02494c08103017c0e8813920d2075c83581331eaa409406280ab024a1a8c34e86a104323bfc01681e7066a0d4c183830120be32f483083a5076e418c41a808102f7070c7ee4081805a41ac055818d042e41940b9905f005a41ac02b83950102416c99e817a810301dc148864b052641b404082d723f90ede0628daf0a22070c7ee818d042e41941fc94710422189480f864b0512416a1d2c0c5197a4184016805f088a512428892ad0876070c8328e731fba062410b41e784323bfc02f81d1027241a40eb81331eaa409406281250386608448684f520c620d40f38394873b015407c43959fba41ac1c4906100a203e4b9d83e907e610a483287f10ae6641a1c4c3eb251a10a210cc6a10d3a017c0e8813920d2075c0998f55204a03140558057024a36bc02481c903863f741c49821121a317441a906309ea01e482f80491b5e06240d783a5043200a41f4839d085247d438782c905ae417483682ab260a53ec64183950acd0e96831905b23a63a0c00b91f508520e767eb84a528910e2602480c529e105ee1c480790fa20e2403c817b076e471cc03439780ae12d48f8872524a90d16157820c865f5a34a94431da0ba3fec82f83dd24f50a867e88fdc851f015407d428783863e9213cc4b120c9090e2c284c8847312dc310421b855e4fda109c14f1f49079ea2480551979075e0e59024836f14347d24181893e419206ac97503ae241a069c39703ee023c77180eb1cbd01c60c0807105260354069849b036e07cc10d8c9e836f034c06a80710526079c5de40d381aa594cae195e10c4e060435d80d32afa0e9403881b7050a5f5c32c8ec9052a52120dbc0d32afa2bb4b7a40d581a6060419a8071052603540c485f7036e55f4b2995c3074a0be4109986927de01ec14380552c3a263cad682270e320b743d896772e5a3b242d787bb098615b402c870b226e5a1a109c18100e21f1c8ba95ad0c4d06de0c080d300e206dc0f98c0d063a1f1c8ba95ad00aa2bda0f9c49b076626a432c942b0ca61624142918f245a61a20dbc18101a601c45ca8bc50b96015443695cf158106060c081b700e2084c0c081f316be0b7c14995eb16562d8c5fb822703ce2d6a0f9c1f3042706040698b3c83e7060402a8aaf2bd62d8c06a8071165641e43838b5b0196089c5b096f5050a07ca0c0c181042603540388293093608e413085ed123e5cfc10c86cb0ab6072c0e6836084730354109907900e20a4c63981e704721b1c1b88243082e0a840144243893601c414980d518e6136c485423981aa41e410e9105082e19e2109d6530472036caf183710d8e1a9c069807105261b3cabe82132bc2179c12193010e0e09e420987b50cb61adcb06421381a601c414986cf00aa5874abe822717ee570a0f3c0df26b106060c095c503cd07ce83c849b123e3f8434f841705664dc20f3c07101a6036c6558bc31816079c02a821315ea327411381f32419084e82580d483e755acb7a41e781a62f0c1d48c0a830357140c041838d7e0eb432d948481bf126cbab40d38306034c06d80de836f015455740d381a603540388293093641e4bab8c8e81bf060c21a8b5b193e))) (q (ReplayFast.packedGroup 6 0x6060028eff03523fec03885ab0102062483380b303c21dd4392818124a9067e2518279099106062359066800b01c40c4832f20c2001473581811ff6067c7ee80c7034a419c20b84451fae11a41f89069206e08dc65e854d24b106960cf8fdd034a06047fd80051cd601c46d785750afb53148344575831200b40518daf01061714399906b0eee4aaa0cfc1811ff60014735802d014601c40c485ab01024bac8ec4181800a0cbc830818900e2067c7ee81810471156e8338e6b08d23f5c28890688303020427785c70b9a41ac83487110ea61d94c248573030113be7359067035700b4040846b09d90016038800503d63fea002c00520ce01c4197906109de100c834807f031216ac04081d10bb61b940da81ab20c6113c25984f187ca0e747d243e583c213ec2418770835711cc1f2400580e20cbc83084ef031216ac040847d03ae45747d28ffb03c21dd43aa800520c60fc41f283d503550016197906103ae3e940c4808100e216ac277847d22ba3fec0f087730e5e1dd43aa840320d213ec0838005010513be05480a520ce3fec0fa9134865f01c419780a9014602948338e6b1ff6134c8ae432f831201c42d584f120d213bc91c87851dae419c831844509660cba277c039031216ac0408e6b2616419c2e684ee89e306242788fa50ab60e74735455b8072020423184ec89e313c427c906b0072062403885ab0102020c399877703c2144e0e08ffa89e300e40c493e3031201c42d5808122b21ddcc2681e11fba067c7fd44efa5da3fea276d2750146450a26ac0c500aa4c4a1d3c03300b202040559213249a1c843b187e3039a417c1d381c727c23f72265ce6b010201aa241c7ef23b610a400b8106885f128cadd9064882f02cc040802d26110776059808103b9104e9a3984c873b031402181430739103e735808124e510363a4861288170bd492591808807056c0f341799cd602042528eff093e419422c817887ff01548ab43e580a24a7406383f11e4a10f21eac4f508750e962d8838986023fea1bbd84d1f490d9627b84fb20d6072c7d2433987d61fc48fa87e7101253dc80f827320ba02d433a88b285ff111c22f90630f0a39aa144c3ed080d086e28f80cb06ed075e0a19134835b115c0bc41abb09a3f720bcd8e324e902060408ffb03ae39ac0bc81bd199505e60d68eff03ae39ac0bc906701023fec0e081bd20d63e940d5844508ea11ec831883520c213fc1c441ab81023fec092817920ce17340d581fb03ae39ac0de8fa502523d5402280f6835706240408ffb02f2419c2e681ad1dfe075c735802d014636bc10d81ab0cfa0a24176c44527d50a260bc84db20cd086e0408ffb03ae0e9473541d782f2419c0408ffb024a075c104c4810b9a42bc26d41d7841205e483380811ff6075c2e3906b20d2049489a90610436111423b84d91066418c1f5925d0fe21f9c02a812501ee3d5473493ff0c76628a10dd06901023fec09297ab081508260408ffb03d6075e0bc9067024a02047fd81d71eaa5eac23b805501ee609c062820903825baa104c0811ff60704834906b0a4e39848a486f7229e100c3358cc883af02047fd83ff20d106b60bc906701023fec0eb81a9034206b47aa808b041239ac8aa9069025660a47d241d783ae39ac104c05702f2419c252906101023fec09281bb038206fc0de8fdd20d6417c7d2807902523d54993905d094202b4164906507da12ec39d8f1883af05e483380811ff60494a36848100aa41a407b840a82f308240bc821b01023fec09281bf037a0d5c144946d23f220cc84880551222075a144c0811ff606f47d28179043604947358ccb0252173c7aa91dd179a03da104c1790512418c02e821b01023fec09281fb037607040df83bd1fba41ac82f8079041247e497f8293236a4172104c28920c602047fd812502f206f47d281c120d613fc0dd8fdd00f206fc82f81fb0966017410d84c51cd63f5c05781291eaa47741ea82ed20ba26ac164906d0e1e19ac8fa842e82f3086c0408ffb03523d541b281250512418c02e821b01023fec0d48f5507ca3e94095906903ce41841f581a11fba01e4a368445017a00f40d681892dee06fc835905f09fe184c3f887f50eca1f9c384915927c205e497c94f70812178417f92c70ae2082419c868e8513086c0408ffb024a0a24a36847900aa41a439a840b9eaa0ffe09582388513086c0408ffb07fe3d548ee82931cd60a248308033015e015c0e0906b096a06ec0df8fdd20be01e4205905d0592342a205c2ab267a3c1a1ffc0811ff60d961b28e6a8513086c0408ffb05120e967aa8365825208e2144c3f1024a06a48ee81bd199611c481b946501ed086e0928daf043641841f28fa5051239ac66581291eaa01441b283f108e2496c81b915f087a141c2f28efd2df632f21b2ceff01023fec0dd8fdd038241ac8318289098a3f5c1f28fa509fe444c83281bf20be0d4c02c80a900ee0d9482f8fdd0c9648ac82d428981023fec0df905f038241ac0dd8fdd07ca3e9402c83a50436418477f80a900ee0494412804704e601d48348055203e1114239812b09f2418c1b28f5501ee00dc0548189269a0a24832864b20b50d968368cc90cde0d921d2d05d043641840408ffb024a01541d28281104a41a4b6183e51f4a04ac7aa80f701023fec10d9061104a41a4239906309f6) (q (ReplayFast.packedGroup 6 0x147aa802f0102111423880670e421c9c8ed877720d216ac0028f5501ca41ac2ea9261047103960028f5501020704085401d8b56419c0028f550102418400e80e51cd65ebc05787270eee03d425a906b0b86042e0e38ffb1fba062c0f040f58102419c73597af0e56203c2d5884c81cb11e495684a680875ebc93288c0803b00147aa906120ce41a400e8fa50176010c7fd85d51e5202e60c58051838e3f72021c01d1f4a41a404081c103de41ac27c8970803b06f40e585d4800b0014072805120c200747d280c50086419c98a8e6b0172042c77f84b5009241ac0a0973901e9010e0bc9063003a3e9406280051b5e05bc0c6843b22be145c98a8042831b00140c6416f89a601c2021c21104fd00760bc906300a241840388081008600940638fdd02de00747358033035a419c265872123b6613426983d4835b00747358043018e3f740bc906300a241840408daf02165ebc25b872120da476c94284f5309900760218005043201cc0bc90630192009400e80231b5e10f438d843a82df014483080e502a71184834404380a241840729069000a010c231816e808703fc00281af1fba010c0a9816f835a39aa0a9cffb00a241840729069000a01c42d5808100be06ac0b787270eee47641848efe8087001403881d720d617242e39067008639ac05c8eff235e2f34a0e40438086054c02a80f283af06bc7ee80e520d20014040871122b21c9c0eb8e6b02a608620ebc05120c2001403880812f5e49d48338eff0ba246bc5e69312835f06ec07280ff000a06b40b79049030d06b6021828e835700cc0094179800a05e477f81ab09aa3e920d5c00500e20394834805120c2112420f808109f606ac61d84d320ce121420682191fba054c0e393388357039407f841f035e01c20bcc0e520d201448308449083e01c40bc906709a6085c072906900a24184224800501024c5473592750e421fbc92e81a5839641aa0bcc0e520d20144830844900e216ac25980a9021613247358809073a47d4bf18fa480a30394834808100a2418c0bc9067094a3bfc0d29065035639ac1b281ac835706ac028906302f2419c072906900e211f40eb82179f4a13ec61d81af8b4a149a0d5c05120c6039422a9068834b05e40c0c49f20cd05e6028906301ca41a404084b3089e060440488050e4a05e483284a31dfe49d4735839d1f4a13ec241418180a2418c0729069089e12cc03885ab034a060473541a580a2418c0729069000a08640a980991ff5063602a87d2830302bc264417981ca41a422791f506ca5f8205cc08101ca41a423492750e56203c3938777014601c42d584c9096a41ac0e38fdd23b20d4c7fd4051800a0ffc1f88051000a01c42d580b91dfe46bc2529067028610743fb843c8287020422284731cd602bc21740b9818a3e940638fdd07e20394834808101721114239846f1cd6419c93a81ab0e4206348ed8ffb0e220c0205cc0c51f4a031c7ee80b901ca41a403885ab01020f54083875522b21dd439391d91ff64574735846d24e903960028daf02f206040a180e520c201441f883ff253a03241ef843d0bca50fa072c071000a039473581811dfe00b40518081034a419c2e685bf1ff641ac0d7906509760fb410b8fdd04f208dc3ff4279818e419400284950ad2061a11bc72525f9085e0c68216835f01c40bc8143000a4ab42a68218834b050c0bc800501ca39ac08584b5096241acc3f9064830301c400280e51cd602046d791af0302407c01881a520ce17342df84a1298a3fec8359065056e0ac405584bb00fa417482d82c5249d06962628071000a46bc0bc80e51cd6069483084a7021612d483585c130fe2f342ab80f6834b0604024817907e211c4a079138830301c400291af01ca39ac0408daf244e0abc15c8181259a417482d94c520d6173cc3990671ff611ac1cb417980e200140728e6b0b56418c0bc90671fae12cc05784c9081e20220c0c5c1259905e68318071000a03942df906b030241840d281471f4a13fc0bc41a5800a129477f805100e216fc83585cd1ff602044ff80f5093e3f74c329065031a15cc484418180e217347fd85bf20d600140728e6b015620d40a1906300ba16ac040844d0066019c39087270e4a16f43bb8fa525c2051c0e4887720be1c3c1d7896e828701c400285570431042e03885ab0102042cbd740e582b60862002c08101ca41840a19067000a3bfc0d48ffb03463f7403885ab031202cc0f08779101e1dc40c090690baa129c22d84c9096e41b40e6864b20be4bec82d418181020394830814320ce001477f81a91ff601c42d58189016607843ba87252f5e39ac3bc880f0f0a0bfcc6b90628287039483080051dfe06a47fd81af00e206242d580811b5e050c7358033015607843ba872500ce118c2be4143800a3bfc0d18fdd035e01240c48071247241a40c0847700ea050c7d280c10b5636bc25090650b8a41ac2b984f90976209a0c0d23920d2039483080051dfe068c7ee81af009201c46d7906308921284269906500ea17140a1906b0af6149c27b8c4a81cb001477f84a5000a3bfc0d48ffb031201c42d5808120ce02cc0f087750e4a03940c08e6b1fae49520c0d06701ca418c25980051dfe06a47fd80710b5602040c480b3080641a422784f081cb001477f804907e20604735847300ea10f40728f252539) (ReplayFast.packedGroup 6 0xdde1bb83971dfe06bc835810b1fba41a40028f5501021284251906720c2116c2d883a50a82151c27a84f90da200747d2852f037a062c7fd43a5800a3d5405e8081103a206c8e191db27b649840c583db1f490dde1cb8eff035e41ac83480051eaa418c27b84a10946419c830861331aa5f6a0d7c0051eaa042c7ee81af0316144a0d7c3971dfe128c8308513000a3d54834810b1fba02f479481af20cd042e1ff83a520ce0e5c77f9069000a3d5404085b1075e042c0d08ffb016607841bb8774876f128c830410b875e0e5c77f848f074a419c08590690102128c830845b141e01cc48343af872e3bfc1d2906720d216c425a80051eaa128c830845b075e132440483778eaa0dda1d7c3a520ce41a40028f550b6212d404080b31ff606f47d284f90b0620aa085ce6b015e042a1d2c39709423bfa1cbc0051eaa02041cb8ffb074a3f740e193491f490e961cb8ffb074a41ac0028f55032a005c83481af839606ba1cbc48f075e0e5c18043af800a3d5404083af07f20edc89981bd09ea3e940dd8fdd299a4b24c2643b7a0d200147aa801703223f740de8fa5076e0ffe0e3906a876f13e418443af876e418424f83ae876f418c83483ff08063e9422483b6880741a4040814900ea011c70e906087ff418c83480051eaa020422283af093e41841db8fa5038241ac92e87f1238653340bd43b7a0c60fac0028f55010213ec1db950d1cb61d4c3ad87e710424ffc3188542876f00d4a4887f0875f00147aa819b002d0e960028f55006a41a404080a5032a16cc97643979cd6028c08541ef88ea4ab415b87530e5e0fe423a915f276207bc7fd85cd0d7a136a1c4c0051eaa4ab422280e5038e07040e687730ee21de47ee8ffb20be1cbc407818b03de4bec833905b0c96132425b906c821741a483280051eaa39ac01780810712419c23485b1096a042a150c0051eaa06f40e182a11ff50e268348e6b000a3d5401780810942127c77f906108c6019c27687210322476c7ee8377a4c20a1a1a9d8e300cd0cbe0a782368227028c96b409985360b2c33891a6810702f40bd4017865e419c0028f55006a02041a9906906ee044c00b84ed1cd5005e833832f06a641a41bb8113002e011c04184732762311494e94a504e619d482e4083a0ce418c259832f06a641a41bb8113015200147aa803501061cdc40784c901320e92089c44f0226418a1bbc07f09550d4e83380a9000a3d5401a808106a64b5c7354353865e419c0028f55010220947fd85b928f10cbe83380051eaa00d404090612a521cc43a580e3051f00147aa80bb017a05ec7d24017a0ce02a40028f55006a02041979069051e418422d95290d121cc400b92d8851f0cbc834866d20ce00147aa8035051e41942588467076d0a3e1a9866d20ce00147aa803502260a3c83584b5076d0a3e1a98113065e419c00281c11ff6105c735804708e601d4147816a86cb02042764353865e41a43369067000a3d5401a9063089e12cc1db432f8cda419c05480051eaa00d4277832f09ea0ddc831835320c220940f38ffb029e3e941b297b486a712cc1a94377815200147aa8035056e0d964358752865f13bc3369067015200147aa803500fe0cbc8318479255a419425880830e6e203c2668365104a54747fd85b520d50d9623c898c86a7111c1db432fa0ce12cc33680051eaa00d422883b685ff11c495642b7800a3d5404084f50a22396c7d242138b9a084c7fd418189ea02040c0844508e211fc23d90631cd6419c93a84b30e421fbc214801706a63e941bb83da830313d40028f550102060408985111f4a396c3a991590e5e1c9c93a8e6b104a0bfa0c0c181056e0cbc73542b7856e0ddc1b28ffa86ef00147aa8195082d0d9627a9063056e02a404080051eaa00d403384b30e421fbc214801704720d4e0408f0d22b23f6ca6e8388865f128c77f82b720c612cc27a80051eaa011c03a832f20d20d4c0a48ffb299e48a404c4353800a149c0e0816a865f00147aa8081104a053c7fd8fa5299e120c39642b7898a13d483180051eaa113c7eb9069094620940f38eff1ff6053ca678fa50e621d54bda4113888a4ab427a93b107e600147aa8081065e3f7415b849f0946011c8338eff00ea00d40c880a9010610743988f250eaa044c1bb432f888a4ab427a93b107e6127c2518eff06123e942ad80cd008e3c9420e4309800a3d540408e5b0ea606ec39782ffa99e3fea15bce6b088a4ab427a80051eaa00bc0408fdd093e128c833855b1dfe02a47d281910826020a147c51b255908de0028f55032a00d40408fa501764b6411b42798dee50f211bc0051eaa1cc4a674217800a3d5424f84a103de418477f87310e661d543bb82371fba085c0e18e7f1f4a13d4bda4237800a3d5404080bd23b2160476c4217838e085a10cd7b51f49085e83180051eaa0204835818d1cb60a1a109c0810b560782108c00527523d520f7c0051eaa12840ebd4cf1dfd06be0028f55035e39ac0558f23093e41820d7c1d1000a14ac0b58fa51eaa02f4040913520c24f6c3a391db30a2613483184f51cfd06b60589266831b13fc14341798ae648ca0a0c4f709fe084c83440f5808e10740a08c4501ea51aa0a0c047083a419c33a905d01eb09cc9ac401d803a0fc407a8473087503d600e83f101ea10ea085d2dd00cd03d68338e6b015e)))) (q (q (ReplayFast.packedGroup 6 0x20432c82d702a641840c88eff006a02940ca801705fe0a3c735913502d65f7c831805d07de1f349a787570ee206b482e428f80ae0a3a17fc0051eaa064477f8195014a054c83081b720be0b5c00e906920d602a4832807d088a0bfc735805708ae1c3c831923526623e9217fc44503223bfc00b800502a6418400e906920d6074412bc04700ea05acbef845520c506460a99061003a41a483581d103220bfc735810504ad0bfe2348256832306dc82f82d7003a41a4054906500fa00147aa81911cd6015c01780ab051f46c4009419182a641840db905f05ae0074834906b03a200140f3906300ba064412bc4a520cd0646054906500fa02cc2dd81912441079e239933107e9054e0f3805900163e940a98243815241941f680051eaa00f404084070fd61d340718217831605ea0a9c01d02a5079e00e906908c202a4832807d003a41a40db905f05ae06ac735840503ce02cc058906720ba08243f287ef2336418c23b8273203e180c60a4209815241941f680051eaa00f420341e78152419403e82d707da00147aa803d0e1e07963f484068357015c23180ab236206aa0dbc1cd20d506962528efe8323203c0cf4105a0d20014222845b089e51b4830906300a34cc40b5401da0d600748318051020a1144833410580a241ac00e9063020a112c8304105a0d6014400e9063094a3bfc082832f03cd041622c8e6a80a302040028f5520d60144735802f0156019c390876323b602a4832801d20c612e402e807d034a3e9405d81050fc6071c0e68fdd20be0ec49534051800a3d5405c81e5002e3bfc83380b3032206dc00e906303a201440f3814f000a3d547d280bb0152419425c805d0412073482f831d23a663cc82d420982e600140d98399039a417c1ab8b28802f00147aa8195002d07960db81e7029e077625282371dfd06de0c880a920ca007483183ef097207942158209042e06dc05580b120ba2de43ab41b78152419400e906309720fbc0db820903ba1dcc3a980051eaa017403e80812482072c7d280bb020a07340e3905f1fba0eac90842178152419400e906309720fbc0db820903ba201c0f2842b00ba01f483380b3303a490433686050cba19ac8364209815207be2df84a683cb06dc0549065003a418c1f784b90fe247d440481dd0b5616fcb4f906683bb1ff405490650c0212520dbc01d20c602a4832800503ba3d520c8c1b70321077627a850d2fc20bfc7d241b7888a02a4832801d20c612e402e807d000a3d54040847b08fe419c73580b3005e019c20787210ece476c0e6905f1d0a3a0c0e381cb1fba3e9405e818b254e484c7ea8104832311140549065003a418c25c807d000a3d548308191090239ac0e381cb1fba3e940c583a683230074830844520c6121c02880a920ca419c0028f55007a12e404081b70322407c2fd9244836f062c059880b0eee16e40f041918152419412b827320b9007605490650102547483083ed0212419c258801d08f239acbd7872103031f84248401d8212142c00e850b08760fec05497790b51042e285855c8213142c2df847509b64f0c13c855c8153042c0848eff03223fec0028f55032a005c0549061007a020410b82091cd5042e0c88ffb02123bfc0028f55032a060400b41098942419c0c88ffb06ca41ac2da84b5051e02cc0549061021602046d78339031207941de81dd036e1c8440297af0992133473584450cda01048fc946d253204242a9928683bb128483381911ff60d9483585b5096a090c83180b3021607bc95684c908f2077473543658486418c0c88ffb0942419c059810b000a3d54c3f850b038e111423c8fdd1cd63f442b4925307110ce60c88ffb01660204835828f0b6a0782121c0051eaa06447fd83651fba062c03c83390942419c0408377039a090c82f43778966017405985b9239d0d960e383398942419c0549061088e12cc0c88ffb016600147aa808120d60a3c2da81e10992062c4048fdd23ea063430942ffa2b65ed2147c0a920c2042c04087750ee21c940db97af1cd60a3c831847925590a3e3b881b703de020405490610eea1c94bd78e6b23ea41ac0c88ffb02160014309818d028216f40d8c1b11f4907be0549061088a111c95690628323064477f84a101524184040906703de39ac02b80af2f5e1c840e081bb037e41ac7ee905f096a398c121c2d7267a192c83641ef83223bfc0549061021601040b08075088a11e483183eb09660ce4147842b03de476c04081bd03823e94a6e906a83df0fac0028f55007a1f9440294f70812407c3178273116602d482e41b789ea02a4830810b0fde476c30982b720c5064608580051eaa06440f78243002d06460c8807f0152418408580811cd6028c0db82b722b21c9c92641b79cd613d40549061021600147aa808120c6512449b87210fde476c97888351cb606da104d44909d90646054810b000a3d540dd8fdd0322005c0f78209088a4ab4a244209800a042c0548f5503763f740c8801703de39ac830803d06c907be0b08208835f537427f875b0ff2112c978418183de042a054c10b000a3d5404084a31dfe060417f9063093e419c00b80a9032a3fec4128e6b1fae24dc39081bd1f4a16f4180410b872e3bfc1db83770312042c7ee81af20d600147aa80bd072e3bfc834808127b61d1c8ed92611f4a12848338f2907b5) (q (ReplayFast.packedGroup 6 0x10c830801d00160204028405d8026005c77f8daf05ae0b4482f905b05560f241784051af6a537427a925920c5010e00980a9080a129a00ec00b0026419c2da80b30152419425d80051eaa111400e9061007a0fb426481e51011007600e90630026005c77f800b20ce16d40a1401d888a004c00b8eff0016419c2da80b3015241941f7804320c2014483484f7293247d400e4043815241941f7800b0026419c2da80b30976020402184c91cd6202407291f5293101462228013002e3bfc00590670b6a02cc23f840f003b20240cf4013815241940028f550102004c830803d003a020c0288445090211d473590630156019c392890e80a3002c0028f550102033402e80511dfe533ca3c87310b161d54bda828680a30334041801d0026002c0549065000a3d540289063012e243c0a9875501725122028c0cd010602a4832801320c20fb400584bb1b5e050402882b682a700740028f550026418401e80a920ca020404b890f23ea1c940b8405d819a020c0549065002641841f680051eaa002c25d81531dfe059c831990700b905c603397e101ca39aa0b3c0a920ca12ec6d78141056e641c3a9415387da533cb448494828310ec1fd80250282069c7d74141a98a1ba426d86f70ab9017600e80a920ca002c25d807d00ba025c92040cd81524194009906107da002c0028f551fba15cc928876d10063c6205cd501031a086204bc083002641840549065001612ec0028f55010202940558eff1cd654047d280bb035d020e00e80a920ca004c830800b097601f40028f5520d206ac73580831fba025c054906500fa004c830800b097600740d58e6b07da020422284771f1e418a04bc1c30171020e05e818b0ae63f64a659250803b002c2c480a920ca020c27a801d1cd603340729063087611041fd809720d202e48a781c31fba15fc2b996d71915025e00e8e6b0016020c06684f501ca418c21d802100ea009c6d7814f012e3f7411b81c51dfe417c164933d05ae4174c7991bf20da53145bc4097803a39ac0058083019a13d407290630876008403a814f1f4a025c0549065002641841f680051eaa02040c58eb110023c62072c00b0b12001427b818d09fe05040d89068819b11dc240906309ee41a200ec097000a3d540099061007a002c040801d01ca1114033872102a6418c2de80cc82a711140028f5508ea41a493080cd819a3e92072c01320c21194009805f02a6020c27a8097000a3d54830803d0016074404080670e4e1ddc06681670abe084c0c4805512690336054906503865fbc1504083812e00147aa801320c200f40549065010203347d280831cd603940a9817120c651241a941718a22119461d41539cd641840e88005010241a40b8846312c503960028f550026418401e80a920ca002c25d8081088a019c39087270fde2044978906308ea41a42d98540810702a4832801320c20fb400580810106111423b848120c63e3c8344083819a3e940028f5501060392082c14f20d103960668fa501ca4174082906d05ae0c1a082c0a920ca002c25d80051eaa2de40e185ab1fba062c0ba40e585920c1a066c0a920ca004c83083ed000a3d5400584bb2f6a01463a987fd01521244832401da2b21c9c108401383ba004c0bd8e6b000a3d540549065276e002a009c0130152419400584bb000a3d5489a814f20d216cc028801d07723f7200ec047003a11146d780cd01ca418c1f8983f22be00a428b97ad1f3d039689a814f20d2115400e405189ea13dcc1f9062803b00747ee81c303b9007600e9069001602a483280051eaa020405e85731fa249447358767226a1d540a78fa529ba5ed483184f5307d0076009800b010216cc00e81e1014a069200ec7730e5e129400281d71ea9004e0028f55032a0692005c1d1015241940028f5520d60074834800b097212c4831906700a20394735802f00261c848ed810520c211bc99883f11f4a0f54bda410583a241ac00e80a920ca002c25c90630962419c0289069000a3d540728e6b005e004c39187e705110396835801d0152419400584b920c612c48338477039602e60028f5503a202047d2816b017651b477b8efe80a341a4002844508da39ac028846120c10146028913480170074834906b03a2002c2368e6b0172419c00b81051dfd02e600e9069001611b4735844520d6074400280b904ae418205cc01d20d21184005c15320da06dc82f801d20d241ac0028f55001639ac01780ab00261c8c393872f0eee064407281c71dfe16ec7ee906703163c8c2529060801706dc82f801d20d241ac0e880a920ca00147aa81ad001602e4164905d04e6071c0e5901f1fba05ac05e818b03ce44d483085fb07da3f649ff87ed0e9d079e0028f5520d606b40e38fdd031602f40e58fa5003a41a40e8808120ce005c2dd8f291dfe0f9483081e720c5002e00e906b03a2001402c800b00ba3e948318209002e3bfc0f3824320c1082602e906308ee234a0d6d06b003a074400280810166029405890671dfe41740e5827302d6129480f860320c217ec4bb40b9a0d6054c83681b720be007483480051eaa02e4054906500fa1f8c3b8870f0fd202048e781ad25a216ac82e906716f211f41049060832300147aa8081032a005c9a281ad03be0a4c82e83bd0e79054e0db905f003a41a483581d10152419403e80051eaa) (ReplayFast.packedGroup 6 0xf6e03c807b27461f2c43983a911d2525c2e5887906e622c21eac07900f64e8c3e588732dda238c47480710df24f145e688a30d7254ec5d543b191d20ec41ea83db0a7a01c21edcbcd11510f56473839507aa14f444443d5a92e5bcc1ea853d11e90f56038829311d20e5c11c85591da90ee610f9548876f0e541c3807900f622049d1888287631bdc37c88f8875f1614441439591d20e5403843ab85be060a1d3d2e50c1a1d421c4c07700f60e221d2c05511390e56c16838700aa0e521cbc555114d0e5637c83a5072a2274447889b22e60e5c4544395a1064f3c37c8394874b1be42ac854b072a22821cbc07900ee01ec9ae879d24164e8c4554395919621e446d88bd2a3e1f1c3df91372b6e22c21c4d35d2d2253621c3c07111d24ee42aa80450ab2228443c8389110a03741c388bc87130e64abd4387a6f6547a03ec07d00ee3c84780437f9ac2355c3398d6486ef03dc1b2c911063d0d66177807109ae1bfc0f88e8f07b90d4e2b383491bcd0d1e1fb861a86731524038432f848a258a18fcd590dd10c7604780f6862f06f40e585d6828759940a186a48617016cc204097927a025c4ed40cf819e50fa184cc6b2d8a25b2183c62f0c663112180c05515d10bfe02a8af2848f0bfc31d8247170d0bfe17f831f020632fa17fc6310c6a0c7c123c1031989067e0cf8ecd313e032c12342d78c76328a15bcf951caa04a47a240d581aa2562152ca5f086a29820f6c1ed10890a864c38070851f497c26c88332d52155413b90ac851301541c34287a2ea266a12bc659046d090e31e89628473258c1e282390c66249211cc3c5279e2474361892b0d7251ac62982d90cb2515cae289190016245a11bc3b32c6508660818f2e835719a40d542178d6a5902109c02d09d90846b5489948287033c0a1400f801e0dfa107d5171071082620c8c9c83cf5d648c3913683cb1e7cbeb8285053d077657695e483af2d3c0e3c1af036f036c62341b1a15230ea0d7c7a500e106b63e28ec483571b0c37b95a9106106660d5822705be0a940cc819b062d06663d987d9033253620d5c2270f421e8c8ba87dd2a6e0c5a0d3c5cd09b5069605193dd2409067e06d989e832318d431c8c44831b087c1138fb119b505ee13080ca82f315540384175a79e01c20b8c5552771059e079807082a70744c15414981b610d20a3c1bd03920f8a0a1c3470245050649a8f9b084e25c208ece57024e38e2084d7470bfd0416133896a81eb1adca4240f38dfa135c34382eb01e61aa498d86fd0dd201540f583a081e7179cb1a86a90dfa1ba482c946b00aa0bac17782b320960e82072c6a9205903360a392a88173135c03840b38dfa01c2054c0551571025e06e8aae811313fc48e4083a8da0c92040c6a922c1012602480c7034603ca035d6a900e1019e2f285fd24b642c202ec5ab00e101461cf808f011253aa021c0270042092200ed8e90925005e05693c90062498a009d1ef2435002e1d69484800b020400b8e6b003a11140028f55005e004c028906108de419c05780670e56203c05490650962010c834800b1ff613242d8830080a3007422280051eaa005c735802f010214a40028f55002e39ac054906507da007401784452921010e00e80171cd6004c0549065010211d4238906720c25ebc02e8720803b002c7fd801d00860c0200ec01d20c2005c2328e6a808700147aa80171cd600bc040806b0152419400e906107da002c7fd87210fc23c641ac401d80260fc41ea80171cd6004c0549065000a3d540219067307e00747d284a51dfe01442369069021241ac15b83090ea63f743b2817880a300147aa80bb002e39ac04092750e42476c083404380163fec11c8081002e39ac23580051eaa00bc057892d00cd005e021906700a241a42338013010611cc1f8804301ea005c009808308e60144834804320ce16c461f408380a241a40219067015241940028f5520c200f41f6845b080e1f9402ec7e11ce90146021801300163fec054847902c22094a3684a88087004c0058ffb08ee010c2e68161215e44c2021c01308ee002c7fd8daf008660fc89d8047226a052494e8c012be613ac0e098108087010c8349061002611dcbf58461188e036c980811b1881010e0028f5520d24184054906507da00f40058ffb0102062402181491f4a02ec071874f0fda11842034043a0d241840098477010211844b1401d80160f6a009c00b1ff606f4831800b1ff63e9400984ff0601004e054906520c600743a987fd1c26004c83585731fba002c1ca401d9f4a00147aa80811cb5005e83580138a26002e00980171dfe007400590670b6a16240e8804300b2015c7d28e6b28da053c83485d508ce2352021c00b0026419c2da80b30152419425d807d000a3d540408043032e473a021c013002e3bfc0219061009a007400590670b6a02cc0549065097616240408daf00a23e9404180b9012e41b416582d120ba416c02e94ed0cda0624266969d03c102e600e8013002e3bfc833906301723f5c227810528d902e6054906507de1c948fa801320ce02cc0028f5501025264072974b1cd5025e1f8913908761b2430a85110a2e3bf43528e3b023a503c107830a8107004c00590670b6a02cc0028f5501021dd410b81e080a3004c00590670b6a02cc0028f55010201443aa877529c101460028f550176))) (q (ReplayFast.packedGroup 6 0x1ad4369930126b257cc0388233050e21bc26584cda9fe23ec5f844cba74a4f649c495fe846714ac56596e111ee489424f9454819f311c02a8b4f0d6a179c26586d3032254e45388a7d0bce54e429586a90e0e5b7c50e96db070223ec36480cf046650da265c055169e21643d984cb043e08f430b44cb988e3114a5296f30c6a29f2264ce45046d131ea35807087ab13fc1ea401b8f06006a088d91f28e60444bdb44a9a8e62f02193d027064e3be47854497aa4a013c0014495886a1e52249c125197a59e21d8c3b116f9123e2638e8c890b55c4a9384c3075a0bd43ea87b90e3a0f041e18401085e45aa1acc38306b101ae0d7806a87b301ac1ec81af18150f6606d806b87b230242428c0700d618dc5f84485890a302c1ec8c0900d619045f8448587b230240358bf1090a18f4602448580e21be4241d3cf210a019ca1e406baf7a01ac60580cb180901ae241806b180d120e1ec8c090c5e30121ecc071078a03cc6028a7300aa2b341ec8c0b0906301cae28b3d279e420c17a95ad0d7e2ffc4ac87b102061eec729833e87b330141ec848380e2425c0d58c0b00e203cc6274467a8e61002119c6a904650c2e57383b3157d0046008830a88c70044967445b80225542227c011239d10be00895ee86c700441b143bf80220efa199c011066510b600887ce88570044927442980225a1a20cc01113550d9e0088366882f00443c6441580224742209c01124dd103e0089650881b0044a6f44078022519a201c01128e90ffe00887f287f3004439c43f580221d0a050c01101410f9e00887e287cb00443a0401b8022006a1eec01110a90f6e008885287ab004490743b9802246ca186c30d1bcd0edec418ca2847f168411f43b18b1a16545b243af8a9601c21d3c5bf00e10146028919118b50e96981962a8737127c8224393a10601c21c4c389098612d48854389a21212dc88743878a1259921a7c34f05320a6c6e0434f9b360a5c6ce4327a04e3ea414c9030861b31fc6ac42a38dc61b9c1f192b6853b599c07b414982a211d42888149004a0d3c3538562841346ec19392c4833b00cc9a0414988ea4a520a1c151256e050a04ec13f07ce62b4c4e82088137628c06d891081271a3428040818102427433a90de810319bc338909880fb183c869407b885a10f203cc6bb2a5501de07b808f2dd100460ce80db010223241d7807b00ee01e488c87c722ea06747ea807d0d6a1ef4bdb80930022026c04e86310c7656b48b2409d80f601dc03c91190f8e0a1c4814079833a01e403d80551132552410f80cb26b222da040c8bd010201e403d8077033a1abc5d5865900fa21b470f88590fb2464c917975905b219c42d988b927e622d2040c07900f601dc0ce86af175601f43de8011013a026cbdb83a71fa901f602a83a480ef01dc14e819d071210d4481829d00fa01dc0408055074a21b41c4819d086a23c4bfd88e30c7231049cb852d0cb261ac47a407d8546067414e80770292240203bc2a300fa0154454819d01b64d6445c821f047a01dc44b407d853a0674a19935901b64c04bfd849f2276129447194ef00f90a8e0ce829d01b610d404082a3073623c203bc07700f60f6a151c29d0cda067406d84350c8218d44718055061a01dc03d9359043e1fdc1c381d70546224a1c3c19d0c6a559c471430d861a2292040c19d053a0e2421a839300aa02044528899113622ac579807700f60e1c3e487cb0f4621ccb5088e30fee52945c2888e861b067457986412602105444f408180aa0e4c1c4819d053a10d4040819d00f201ec18688e30c6a240446383b926b10c360ce83b10d5e464c2f683b7061a231445b89010f8e1f2c17c83b30c821efc43986f11316148432c964311d90ede03c807700f61fdca52821f2a9222b444882a3850e1e8415143b180f201ec48188c9077252921c9c19d01b60a741d8839328664d6498097fb29de44e425288e3093601f21d8c19d053a10d41c98c410c725fec4714393ad360a72040c29d10b202041c980550f8a0c340a4819c874b1f1445e951f11410e4e1c9805510b21f14a8f816715e50e4e0b388c681030a741c48859033a10d43e28081116e240c462838780f201ec1c94081870e0204038438790b21f141c38055111e547c4484387870e067421a88590f8a547c1cd88bf10b21e7c03d80770546087c3e2951f033a10d4462866d0bce529410e439b8b0623843548885072b4434038438981b60672186d52311490a760ce80db074a0c34457829d119e0a1c3e383b0853b032c0cec3b7033a0e6c44a419d80e223a40ce908310f106761c3829d11d201e403b807b03a603741c4955f033a1dbc8ba9429072a571407988b6872b1e9445c438780aa228214ec395053a21fc0d788e8853b0e5402a887d070e220c1cd887b00ee01ec14e83d507b7212c20043d585be2234113816711150a761ca839b10f6015443e82f500ee01ec14e821f044e4d64445439b87360e54442858311b90ede1c388ca87632274a8f88ba87370e6c47543af80aa22aa1cdc395070e0ec41d783b10b0a0e541d88881076e1f2c4398fe3110e23a43e287d90752463443a855307aa1bdc44696ed11c60e6c24b8ebe87ab572c47443b1870e232c45e83a907620f54038807900f64e8c3e588732dda238c2f688e9072a4f14b5483db110e1ae45d586591285) (q (ReplayFast.packedGroup 6 0x1b8c35386ab011a06fc0e281c9039a539421b80ed0512362c6b8832f024e56f418340ed81f2023437181cd0392539421b80cf08721a4434a8523038a06fc27a86a90dce49e426d811702d2379418f845d01d905a60e681c5037e1aa437386a701b243cc6f48d8b1afe05a46f24117824a033c35486e70d4e09dc9ad815d022e345c6968d191a62344c0b4c5b5031628e450a8a34822f11ac6c98d611aee24b49d440eda06e377a046c08d005203e435486930d221a9c34a826b04ee4adc93486292c7a033c93c84db022e05a42918163039e061c34180ec830f1aa437386952a2e05b47da818682d3033c35481c10a1625b481b8168811b00a435486a7036100a6090833501f21aa434986910d2e1b8c35386ab0d2a0984ad083312c92621413b81bf039a071493496d50a46159c2ec867b0e7a56f4118903515f600a4046833d06ca0d6404d8d5086cb1aa435386ab0136353a1acc6a90d4e04b4197433d9a22346468a97d91a250c1e07b831e8483348c0968d8a843b1b9c2a6824083db154403981ec81f303e435486a70cf2593c03840f9843a03e435486e70dc61a9c3558277060e0cf408b839d046a0d9219ec0710d221a542d294e50a464a6423c8f36861718fc038964f019d0c1e34886972ec10876177821d01f21a9c1838ca312fa0c2c10f827f256e0cf468e86910d2e04841b08d6b037e04b46c2433d85de087407c86a7060e328c4be830b043e09fc95b81210d4e0c1c651860d01f20874177897d0616087c13f92b7066a0bac33684f50d221a5c1b08359067a34cc68a873d039a34b469881bf038a0a9c68c8d17088a2124750946886b30734a72433d81f21a5c34882ef043a1a9c1838ca312fa0c2c10f827f256e0d84175866d067a35f439e81cd1aee35ec0df846b1cf2359c395880f10910cf607c86970d220bbc10e86a7060e328c4be830b043e09fc95b8361025a0cf40df8d96867b03e434b869105de08743538307194625f4185821f04fe4adc1b082eb0d521a5439e81cd0a4606fc153838f2a9e11c4afe85fb1b1d0c2e17586910d2e0c2c95b82711a3604846b48361025a06fc6c1430b89ea1aa437386e30d5609fc69180051082183c8a58de1061a4e7c18f430781f2087417786a705d61aa437386e30d56036c144827f1082452c18f891121e606c210ec21d0cf6314c03842d18c66033a10ec50500e1071e2a6807081f309b40e3826b01f215440678d2308ca11ac22c8ddf1bca44ec6f040f984d60bbc13686a90dce1b8c35386ab1a460874131801f004603e418f8911046a35c409483bb078e377211ac6e717650876135826d1a46048435380db12fa1a5c9cc8d71025a06fc6c541d79a2a529c68c41c784d6071c0eb8262838f13d40e38023003e1aac07c830c83af1a5c34a8e3b02420de20e3d8b32eed06c63418ddc819f01540d88c43043a033a082c6b907662142067cba703ae071c0678c4915b601c437c8bf1075256dc0828c41046a31145a7960300e2033c507982d14f508d603880cf18924f3c61d86b915b61be44a88227098e0bac53d41d798922b6c06780710df206245d382f72b6e2ca49e79083126a30ec4b183130f621ecc3dd87d92822423c59d41c78362310a082c0cf0d8601c437c86db279e5294082945080a3036402841b789fa10320d8cc490362075c02a81c6836308d40eb81b105a2059c622865b2d4201e4436886f10e601543e287bf0faa292c0db9759047a568c0c7839f13850b461d982f903ae06c435b80cf18820c1c1688c3b00aa0e4c52589631f72040c32c833f2dfa4fea168c175019d075e0d880cf03ae08d4185816718820e4c4b184ed0bbe0ecc17a86b72152569c3de871d0f661f148008873080250a496a84e327f6088c16887688617075c11a83b305ea06c435b8c450cb65a8403c886d10de1ecc3e287bf0802458c96a833d032602f4100825100e20c2c2b48768861753fc1858a7a846b06c453381d7046a0c1cb798c40861760b40674235819e0e4c4a68fb912c62e4c32c96ad078a3d320d8c1b103ad071e0e38aac836306c41858c41060e015419a8293019e0e4c4b18359046a2b2a0d8c30b1882015406783ad0726258c26a957110da21bc3d987bf2b5a01c49e781b1157d135602a80cf061631043178c450dee0eb435b86590c1a1a0416c83c10fb21f6c3d987bf2b5a2692185c6b702ce311432d830b05be002a185c167188a015426a871d10e65a8455f8167188a135438e88732d420c2c5c944d5819e06dc18584d512c613ac276c175187513ae17a83351652504226ac393019d0c2e17a80cf02ce3114a2b86990bfe087c18887b122425a845d341b7819e015456586fb28ae0c2c55f81b72a9a30ec1cc90a915be420c4b144cdadda24fc43944cb844e506a11ac0cf14f601c40358b4f044e4f3cb968103187508ce1d6895a843b59fc06741b7875e4ee206fd46d2f5606e2067c0cf1882311c0db80ca819f06dc0b380cf188a037c16f8055169e4d6410f89d725a62b6a06fc055019e2d3c6229359043e08f45258a7f1d9219c4af240cf988e015406782930466216442b87b3224201c45a78c45046a037c5658401043e52945fd8bfd1652550a06fc5e711f6037ca52821d29fd037e10f80df233e279211ac5e702121334a4e84cb0cd608d4a5242338bce311c0848055169e) (ReplayFast.packedGroup 6 0x1a5403f97b305563ebc15a81f100421aac07d83e9088218141188dc51aba360430f80bd200e36ca03fc1d701da00a495683df1276129c21d807f0d521aac02180908463075c10ec0ed00524ab4349864e83db377c2528d4083af03b4067817f01da048406780290d4e11ac23684591bf637e42b184a5024a04646a3417f80be07a2090c0ed019e00a435486930d221aac1498121008609ccaef82652c1610fc0f44121852600a4090817f03ae07b4c1f80911a4e03b406780290d4e1184697855d0ac6135c17883811a450246076802903da10ec010983f019e07c4232802901da1a9c067846d043615742e6821d024a35146c7809109ae062491d82f0843b03b406780290d4e31dc2b1821b88ca37d20f8c033006236820f6c1d701da033c0f184a503d307a4a698d2883d3112c22c8d2683c7351c22c8d1083af09b413b802703ae12846a041d78d221a4c31480ed0d521a9c33c867b0c9d009e13680ed00521a4c348843b255a110401386250cf60a4497a417f83ae05fc0dcc2771bc905fe0eb812102fe03b406781b91a5a077e22c8df883af04840bf80ed019e06d449c81b981da00a40dc41b581da00a40da81b9a55a24ec25341b584ee378407681b388a2033a0bfc0ed019e00a43548d4b02fe35141ef84ab1a8e0fcc229841d008e34420bfc0ed02db11740674121824201fc149817f02d906c623281a388ba34b20c5c0cf0d5237e422e846b1be2062c694416d81da033c01486a90d261a4435381a302da37c423284611a5237ec136855d0c5221720d1c0ed00520f7a0bfc0ed019e116403f80ed019e1aa4225845102fe37cc696818baa2e3e7c0238f9882ff03b406784550896107c03f80290d521a4c34886e70d4e1aac0b68d271b4237d4136855d1dae17343148db31aba06e46c7860f032a26da0b6c0ed1f3e0a42090c07f01da033c01486a90d2604841ef816d08b23e7c0bf8047041d05fe68f82991a35048603f80ed019e00a409083df089605b66d182991b8d04866d082991b8903e64f88c9c81db111401486a90dc61a9c35580e101da03e4135827104ee04840b680f70136354c6aa8d511a2600c4055812d027201a41b28d630e4207242b091d51ab60b4c58a81cb06ea357a0b6c0e101da03e413b812100521a9c355817f1a3205b40e18d15025e529c69780c70346062c2b0416d81f209dc135817f1a3a03b468c82711a36038409080290d521a4c34886970dc61a9c355985f2afe05b468a812f1a5e15840d885d9036618a423881cd1a4e0d8469285fb066e2d6a0d9c6a90d4e1aac2218d290c1e328c63d80db1302040c5bf41b19a3a1aa434986910d4e11d426c81df1a5105fe07080ed01f20484138826b088a00a435486930d221b9c35386ab02fe360c6c281b302da359c0988d950ac206c4b3381b50046075c0578d9308ea13646c881df8c52183c1238ca283af00c40ff86a726521c848ea82531b1a0f2c1448335257609746c341b180521a9c2b086ab036106ce3738d51036604a40e18d6682ff038407680f902421b9c096813302fe06cc0e18d4e82ff038407680f9024204e409680ab04e209ac22280290d4e1aac0b68d791ad2158401893290b561c9c3bb817f0363031c0d1818b997a397a0bfcd6b0156062437386a70d56599c0da802303c60ef41448335257609746b6416d8dce1aac0e1853882431a9c4be86ab0d5226044bb40f981da1a9c070844500521aa46c580f91a4602ac052897d24aa036c39381690eee06240ef80cb03c20ef4a99898526a62672052cd231b161b9c37186ab014a04cc0e1831f018a0a7207cc0290d261a441368273000a367c07c8de10c1e18a44bc86a90dce1a9c6518c7b102e036c6f381692c7611fc6b88ddf020617ec5bf40f98dc61a9c23b84792baa379a076c0e101da00a434886970d2a06fc0e081bd03760d6c6f4857902d207ac04640ed81c209ac35383d705121a4434b81bd037e0d82070c0710dc63f3a046c6a90d4e086a014c08d02420384046802901f21a4434b835d07966212070c08d04c203e2052c2411ae1023601480f90d521b9c046818b014a09941358d9f1a4600c407080ed087210dc26d80cf03e20874232816902da377a076c0a5005209ac0c58d230d221b9c37186951bc2116406781ed02d207a470883e081c3348c30284f501da37940678343086e3782052c69301f258f4067818b011a00a40528381043a136c07640a58316023407c86930d4e58f406780a509b60d242b38e0708d634ba052c0f90052023434996d50d521a9cb1e832f24d21a44314818b05d21b8c35581f10b4a62c42ec851103620f2c13880e1014a03dc48883651a2604b46a840a58d521a9c19780cf0dce1aac0c4816d02fe073c29884ad0c96029403184651b4237b46a28dc503ae36ca052cd1b1a3a344468c8d251a3e02940ebc2d324e1073e0e7846503ad073e15b8d27026635720d8c6e70d5605a413f96e9094231420c5c029011a03e434986910d4e09b413b963d0c52062cbd5816906a651b4bc1418b819e1aa410e806f09b64a746f2818788ba377a0b4c6a90dce1b8c35386ab06ed02361778029805202340b492b6811b03e404686910dc60c14c3086bd3112033c1368d2308ca127c6ef4169a4f201c208bd1a100e1023604682f081db37942358d22811b00a407c86a90dce))))) (q (q (q (ReplayFast.packedGroup 6 0x190c5c08d050ff61b4c3d4885710c244843dd84852c560b24173408d886a01c42ab92b71a4501de6978445002e34b433a80270d521b9c35386ab0c8a340c41d87ef1a46099c68d81b52d6e11c41618d29094660f46954029802e1b8c353852b2c9a63341454017804e1aa4014808d0232048400b8d21036a09f403b97f91a6619c464d40778052009c09080171a4206d413e86a90d4e052468186710cd634ca00bc08d023204842448029004e1aa435380171bae36746e785fb04fa01dc0a48d03015a10cc03886a70292328c01386a90e0a0b3c32d8dda815b009c6ce85fb0d521a9c07c407789121aa4353843701f1005e014802704fa005c08c84450052048403b80ad00d21ca440f808d09121aa435392892ff210dc0bd86711b5637dc2fd80f989a603e20bdc605088a19140bd864282931a4c06d850e828f18bc16b401782321114014812100ee02b40348729103e1c540468da91bea17ec0a38e03030e05240c086711c1a192c00b8dc883031aa43538d030b26036c88b8dc88293111430297f90c8619c47064147805202346d481211bea17ec08c844500ee02b403487230fce0fb42044121811a048424f8e030232111404681211a5e009c6eb80291b5200c4be987210fde11bc6fd83ef23ce096c302866b1c1904860a48147005204642378445004e1aa435384d3094a04840c08dd11b3a00c47878ef309ea0a2c31780f8830304840c08da31a7212e4016841323ce0b2c302866b1b55060601897d30e421c8c3f0872f2412351c25c83ef092105260a38119088a00a4013849f094a36946e981491a91051e0a3849f1a55051e08c846f1a520fbc25c80291a36009c69084a51a2248240c0872c8233023401480270d521a4c35380cf0cf209f40a38125039e062c24f84a50c9e187c0f181192961073e23084651a5d062e693846d1be9051e01480270d4e1aa413e867904c20a0c95b80cf048a023435581470c3e07a47d581f112220c8c26d4147819e0234c6086930a7e34bc327849f0435023601480270d521a4435386ab011a033c33c81a7050609f41308147031607a430f81d7048a073c07b93af04b1075e35486a70cf2187c34986eb038e0f7a0c5c029004e1a9c354808d04fa19e41308283034e033c349849f094a075c151812502ba062c01381e303e204646908d251a361e9c68c4119804e116408c8dd10536368a0ebc6a9011a069c01480270d4e0a0c13e867904c2051c0eb8381077507c66af84591a25075e354849f0d4e19e4349817f0317187c3274147804e05440e482a2811b00a401386e70d2a11d423d8077074e062c3358605028e0aec325808c837317ec6c141b59a3617ec693414788ea0e9c0c5866b0c0a00a423d80770d221a540da9477011b15dc0dc847509a61a9c34a808d01b65c0428f408d804e1b9c37186a7011a0a0c2a894e5028e0a220dcc0271a6237f46ec91e71c0906d60c3818b0cd61964295802925ea06d4250819a836b1aa40da80db03722a6c31d8aa483731aa435391250a3210d415283b314d506d6353824b0d562a9c52a826114c20bd44908b3e834b155c038419b804e0d3c69f8d39052a34f20c5c02908ea061c34886930c46009c3538283074e1a5432891171c5a0d349cd84d30ac1061e01480fa82ff1a9c2b385630b7e53920b7c1550e69052638692088243009c05680a31a7d03ee013827c80ef07c4693803f1a3500a63498691005201dc0298091093e099c314904480ef05bc03b40ed8c1e328a05ecd5f0c1e355203bc0cf03d202f401480cf004e1aa435384650cf2118413386051a5e34740a48d1500ee5dfc0b18d131a3202ec26d803d024a1aa435585ab0a9a10ec1f48043200e51e468f82af1a2101de06780290d521b9c35386ab048a159c2e681cf00ee082205ec029019e1aa43538d2708da37d405e8149070203b46b940bd819e1aa4353846d1bea099c0a48d73017a03b612281a7025a363a05ec0271b9e36cc056812506de52841dd8dec805300a469180bd0c0a4a2205ecddf00a602446f080271b9602b46ef849f03da4d2c6f140918d5211bc94e407f858e3a04be940298052009c35486e70dc61a9c3558dcb1a4637ac16580330502082c338934308ca524c39080cf05261fbca92804f23360c7c6f084751bce04dc0cf8c9b194e25ecc91979d023500a601382810d521a4c355820b00fe00a4a92407f841601fc20280270d521b9c37186ab318a0244124864b009e00ac6e58d231a82370c18f817f052e066c0d24091804e1b9c32582be80ff009c140861f251100a615784a10ca9009e35486ab005203b405e80fb0876009c1ef807f04fe0ad4021407f81da1a9c014807f004e033c07d809124b2349c2308d2f0ac606c433d83df017a347421d83e908821814138815d0702052468d8d1305e2345401f82ab0176401c68f40278052024407680fb255a0484013867b07be0aac97a412184ee3794076802901f609dc92c8187019d03ee05e809100fe03b435486930d221a9c31486790cf603ec6948df904e606d40c540fb812203b435486a70cf219ec03f80cf08a206e469640bd80fe02f2048c07f012202f6136826b1a45024604880ed00521104048812101da033c35486a70cf236d41758ca30c7e2a5a048c21d2bb901fe07680cf08ca075c0768029255a0f7c49d843b004a) (q (ReplayFast.packedGroup 6 0xe8c3d482f50e4a48549948069000e00bc01998db062a1afc3d887bb067e495c6c18d511b1e03dc075820881f303ec02580170052021402980af00920b1c35386ab15e6009cc7380cf0d5204941b7806d0e521c5417282e70526048407c8589267201c207cc0f91a065adcb3b8d0e82431a9c3548b8d02322e0207cc027002e014cc73804b005202140578049058e049403687290e2a0b9c1b780cf2f921aac57986a92cee341431880f88093009cc738db91b0a0484094802f006600b40248d551b6634ec092815d094601b46dd8db70e5616ec2589306825301a43948715108e36c490392b7069635ac096897a8243361401386e70dc60e041f1804900d21cac4078849039a36f2024c6a90d5600bc01680311aaa34ec6cc80f7009256f410440af804e005c02998e7010a012c01486a90d4e1aac04680af077a0da41c083cd0c3a04a46d882c905ce1ea4392926b00d200bc0904129858e0b9c3d48725242a49ac0348007005e04a46ad8337037a353a094c6ab01ee06f40d48d3704a6350a090c6ab1a761cd46aa40af811a02bc07d8017005236e4046802700a6639c04286a7024a05540b1806d1aaa36ec3958c7f101e13d414585ab09a103ee95b80db31dd038e01693dd24d502be025808d03a21a9c0298085019e005c65382c70d52036c07c81190c1a30b468296ad1701023601380290501014e046804b00523474163805b002e34b405a808500a612d41fc40a58c4a067a029c6a70d52067c04680a531de014c2958029004e1aa434986910d56189414086590e3e02b64c08d04814b014c05680a480a7014c04280cf002e1232056c1631a450296042808d002e00a468e8d1900a6033c0138281091a0dbc1c081511a2a0eec6928e3d066e2d22046c04b002e19d46964053802e34b402586750dce009c0468085002e34b402580b500ae344402980a50052347416382e50f5e203c54582bf2fd249f42588d330c9634aa052c6a905260a5c1068d1e811b023400b8d2d094634ac258804b0052347416380850cea5fa2046c4a300ae014c35486ab05261aca042c029004e09f422286a9010a023469380171a5a577c1f884511a51023600b81a3010b005c2358085036237ca042c01708d611140ef86a9002e00a46dc804b07e224ecaef843d1a96369c3028cba80af00a407d404b802e009c6ea8d2108d6005c0138dd51a42639c04287270eee00a46d680cf00ae012c06c808d0312372c052827d0d4e25f4355892f004e372c3548693043e04fc4c080db2c7a4ad464b862a814b009c0ae81551bae4b446c4408d8096005c35580f7004e1b8c6e5815d02aa176c038404b802e009c6ea8d21005236b4c7380570d521a9c3558d5700960294046809a814b009c69f81890425023600b80cf0dc602b40528027009634fc6ab80171baa3484c7380850e42476c354808d0236327c50f8b5b032a36246e5816302960e046eb8d6f07b2498477a408d804e005c6ea8d21005236b4c738057010a1c9c40886a701c5012e01380171baa34840148dad31ce015c042872710221a9c046804b015e038e5128585019e009c03885470aae375a057c017019e1b8c056404b802e033c371804b015b034403840a5804e0dbc6e5404b804e348400b8dd531ce021439091d5005236b43548dcb06de046c13e804b014a18d48ff83451b8102963548c9a811b009c6ab80570d521a9c355809b004e355c01780850e46470c0c482351ade02ec0714057810a1c8c397872100ae009c6e5808d1aae04cc0948d891ade46e46e682d3085a072c6ec408d824a009c35580f7031202349ef8d3e811b049435580f7004e14c40d480c51b1204b46b74085804e1aa43558085265249ac034806d1b3a34fc01781251aae372c18e8208810b009c3268dcf0d52111423484531bae37441f8893b206e0f7c6ab89130a2204a46b740778052005c0138d2d1b7237546d398e7097a6372014d28900ee009c01482671b9501de03b80270052348400b8dd508d6033c3028d9d1cf21ca41308283103e048203bc0270052348400b8dd508d6033c05786050cde376c30f8dd1090e01dc1338d9d1cf200c43918ef30e5e374c2518d3f0c96066c0424077804e372c014c605002e00a403b86710cea382430f80171bf211640678487004e639c056803126523bcc3918e010e5e128cc6c40778052181400b826100ee111404682cb014a099c090802731ce181441d882d0fde1cac0349329001202b46d5883d0c3e368a052c08d05961814014801700ee11141308de5014a37ac41d882d0c3e1fbc3958de11cca002441e408d8c0a00a400b8077088a097c13086ab15e6009cc7386a9011a02b407c8283014a1fec41687a90e560b94732926b052600bc24b40a5888a181400b86e30d4e190c322830b023601c40c481eb0b5603449b08d8b014a57542c4853b10d2269a07cc445004e639c35380f90243191432181198dc61aac08d807101a2260207cc7fb105a1ea439582e725360ef40928288815b369c1338de4811b00c4be994930e52089c53c40778d52033c0d8845908d637e46f9929d0c3e24ec0298e091a9601dc6d34029802e1aa469686750052033c0d884511a4e34a449d929d0c3e34440298d331a3601de16591ec8053098435580171a5a19d457980b50c0a092c3548445005234bc03b96cd011a) (ReplayFast.packedGroup 6 0x19e431181d70c49012601480270dc61a0401e80170d521b9c3538de71ae2120491c81a7065e0c7c0938d8a8087005c0ad8de6808305846f3403d8086012401480170d261a4437186a700ae0104a72803d0872189430c85670bb2098413781eb02d100f601e93b1094d015e0148027002e111423c8dd11bfe35d46fc83890ce20b2c02c845a8093010c01480270dc61a1434886951c1a375c6bc85230ba6382c7038dfb0596130c02c8673016a32c42bb92ad088a0fe2021c029083e5394aee80431c1a35e4705804789fe182c63d4043883e539400b86a7008211fc023856102ca010a023c017083e5394020847f0dc6176404680438052009c6f58de51bbe372c16580b506c5010600b86e30d4e158c2ae81610bb100a600b802904ea011c00b8041004e1b8c240868708fe11e401486a90d261a4435380848083010c014801700ae010413780688083015c01480170d261a44c87806d0082011c00b807318fe13d435486a70092067a036c0570052009c35486930d221b8c353868700da18a40cf406d84de005a02bc0470086005c23b847300da009c37186870d4e015c6538d9d0cea369a036c0270dc61a1c02186a71b9e37cc33a8ca680af1aa435380828083011c0218029002e009c35486e30d4e010413780571bae36a4034847708e61a1c7038df50cea17ec68140699b761a4c34886a71bf618a4076405780e200a40208053002e011c240847f00ae1aac1ce80f700d206a425740698dc601a42ec4057802e00a4137804700861a4c34886a71ac6120423c847f2b7202f46514053802e059402b4041802e1b9c35386ab00a6010403680f7064a01dc03fc1eb1c2901de00b86e70d5603dc192852b316501b601386e700820b0c0298047008600a400b86a90d261a9c0368e41150209bc92f963d02ed0106353804300a625f4354807700fe01046a980838bf63272020c017008214ac01486910dc61a9c355957f02de609c1ce802300d20ca42eb8e1480ff005c01486ab1aba05bc1ce8d8f025e35ca03bc017005209bc29580470086009c35486930d221b8c35386ab226a11cc3438629013a328c2ed816f0179014e0708047808e005c014805302ca010c0389461318101b60138d531aae0a6c0014053808e010c0148017004e1b9c35386ab04ea51b404198a300a609bc212806c808f010c0148017004e1b9c353815f04ea01d4a36804705862a340cd864b095901b601386e705861aa43538d531aae357400185fb05362a62021c029002e010c0af806d0d521aac4c08c9e80db01dc014806d0cb244941d18017008609d40af80270d521b8c35386ab01b6260495b807f011a02440b78d630f12026a048c0270dce0b0c048408d802e20940464091877a009c35486a70d56375c6a682c90536218c15289230f6e294a046c017004e1aa434986910dc61a9c24084790d0e0216adc819e80ff005c13a80270d261a443718da9104a120423c86872b724a22036c06d0052005c021815f0a56005c35486910d561a5406d8981256e62ac8148c9727264704067406d8382010e03680430052005c01380db039a01cc151406d80da010c2c486590d52033c03f871f0c8218fc1e986691a0901fe2998c7e80db01b403bc0cf0d52190431f8639193619a464c406d80da00a400b8077029a0564a9a407780860734014802701b60a8a036c0430b1200a432c80170d5614ac24081650e3e01b4c1380c500d101b601386e30d0e1aa43558d571ac219d405640698052005c01386910d2e07349b982a280af05646b14053802e1aac0ac80f6808701c40148017004e1b9c37186ab0bb2175c24081651dae09d4137946d01be60c416184ad0c96066c7178d571aba354c6aa80030bf603a2014c02900e100f600b86a9318d00a600b86a9007a379401480cf08ba11446ef98c71bc100a622280271b9600f46f280b5005216ac00b86a90d4e19d4021847908fe37846ef84b3076a133c002880904d247d46cf835f0bf618140a48d028087633c01ec4d3002e00a406785ab0dce1b8c01e8ddf03da011c89a8091024a378422a8de72472069c18f94791b1500f635380290d5219e43028017019e009c37386e30d56112c2308de11bce187c91c800504f65b0c18f854d029e00f489983df1ae20fa402182af0176401c6e1402989ae00a2025c6a7021500ce055842a802f005c05c803280931a9c70a84d918ed00ce00b8029804e63b200bc07100ae0234014804902c607441b78085019e005c35486e301a2509c2c480330236327c77a8b5a8067012c0198017010a014c0468029024a01240b185ab0cea009cc73806d0e4e20442a38e0680af0234014838107b1012600b8085019e00a403886e3252100a60468033002e014c04280cf009600a402480570cea1aa434986e30d4e1aac6c981330ce2067c04d897d2c7a062406d81192baa4cdc892899c80af01240468033002e012c35486ab00ae19d46b080f70f560822024d289002e00a40348db9011a014c04280cf00961a4c35386052c7a01dc03f8d610092158470a8e0680ff009cc7386a90d5603dc104818903520a4c0718d4a80d300cc33a804a80931aa435386ab005e01fc19a828903ee2442019c02700520a0405786a70d562bcc013801700a6639c042804b00521aa437386e300920b1c07c83bd06d20e041f182e70c3a))) (q (ReplayFast.packedGroup 6 0x5c8b0807080ff0db4034407b81ba286a034c06d00d2334a036c06d191a01544e295d9050e1f1c43784c931f101b608d8c8480d301a49dc80710a9657c2034d3b900e21564646806914362d5c4b982f528521ec43dd8105177101a602a89c480af0ecc17c87c70f96216c3df887323264ae4295898b0b12424c6564013866a046c6028013066a046c64f404780aa2c7200ec0b100f5004e19a811b00aa0074368801300ae0b6403f8083008e092c03686590cd23b2410f806906f6033a036c0b30d01011e17a82d90cda0eb435a806d167e2cbc32c80b10d02011c37e88f281070cd408d801d00aa004c02b82d9162e02cca17407f875a0b2c1638b3f05ea262202bc66d075a0cd408d86b5290e002cb5d87db10b61efc88d805705aa58ac577405789860eb435a866510861d5490a87fb0c8614fc2998057020e005417e825522d5015e19d833f05f60952009c3350236015400e86b500ae002cb5d87d90fb61f5c3d9885b0f7e448488d80130cbe01fc4e685830b962c1203fc3ad0d6a0bd4af291812c56085ca71851d03fe04ac01d80bb00fd004e19a811b00aa004a03fce8b08c501ee03b866480af0cd408d8055075a1ad403d807f00ae19c416f927f136a294c43991810faa065c1e1407f866a046c64d407b80aa0cd408d8013066a0a4c08d8055003a0eb435a80570ce249fc436886f10e61f143df87d520f60f0c4fa9681158501de417882307ea101c02d833a803b01c430283ad0d6a1b4402a807700165aec32c87db0f7e18e430680cf2c561f0400e407780ee18e4067407785b2015431a83350236497c51f8af305ea0eb435a80770c1a102c0cb8b2e80ef18e406783ad0c6a1ad49fd9125290a21b443788730a560b643d987bf0faa0f0c0e881d300aa497c57989992302085c039811e80db0bd41d686b5165e254cb1585b30e3a5802034d35902361b44222863907a619e45bf8a3d18560eb47b992f319d5015e3d887b322421f648bb86f0807b190406786350d5e00f461585ed0092092c41b963d25aa30443e387cb10b61efc439898b0da50126b158b3f0f7a19640d6403d8c6a00f441b962b167e010e3df8671233900f696a8fd50f9619c4439927e8027296c5798be50a6e010c5c08af3185a296c3578013290a00f41d2401394b630b45798be5170214dc00988ff0d5e0b6c16e8047007a49fcab4886d052a0b3201ec24b14b630b45798be51702004c67e85ed06d61964b6a803d19821ec429993512959011e59f89530986199441183e480271abc368819100820b6416e804700924cbc009962a80872e0447f8c2d00860644029c053008303d41e0860d0081014e35786d105b2011c1628049167e2cbc4a984c3009702c41dc4049849618341bd821f2ad1011e36892d52dea1f1c10f87bf2c5a0dea021c6af19fa17b4021804725aa2584c8f87c70f961f143df88730fb258ac10b86f1234a262c1e182c7025602ec261840c808f0a1432886592ad22e7459f40438d5e52145fb8fd5290e130c100879a80831f6c3df962a807b2bcc6608b810a6e1472014c4732d89009e31b86411945005e34a86a70d22005c014803d0a560104039804308ee57740238041002e010c01484772bba009c371868100e600f4353832b2c8a36d41378deb0ce2372a021c041002e01cc01e80290d261b8c35386ab008603dc024964300fe5752024c041002e00a401386e30d0a01cc01e86a90d4e027401e852b319d010e00b804100e61a9c371803d008613d429598cd1c29010e00b80410086111401e852b0052009c63f830d1aca35741bf827504de354ca818d548087005c020802908e6577401e852b0d221a9c34a80730086011e27a852518fe0e746b28d5f2716015a021c017008201cc01484732bba009c371868108fa00f4353832b2c8a36d413780808083010cc5c403d8052009c37186810052005c35486930d221a9c01e80411bce09bc05240418052005c23c95dd251100f601e8029002e1aa43538041029e158c28895dd0cf1010601480170d521a4c34886a7008d00f601480170d521a4c34886a7008200f402180478cf218941378de6808700a40138ee4807b00a401386e30d0200f4020804303823652021c029008238340138dd7088a35e402c80170162010c23b84191c0d010e0138dd7005238343538dfb2bba13043059857194605246dd4041807a00a400b80270d521b8c35380410d0257740218047088a11fc07080710b5615242e1813f00a601a433880490096363a034c0270d521a9c6b78dd1048e015e3058ca28093014c00b80491ae235d46bb826f076a35aa024c6a70d5204fc12380491946182c6f840538052005c0138ddb1c1237ac6ff80b5096609bcc2b8dbe8097005c6c98d911b1612cc1f5860b04ea06e470d404980b219c416580b106c637e425b845a808f00a4aee80270dc61a0435486a70cf1010e2df9318808300f400b847900965474c3f81ee807b00a400b86930d4e00f40208043008e12040bf856304de5b5403d40478086005c01e86910d2a35e42918e0b008e11dc3334047805238346fd95dd008d010e0208029004e1b8c340803d002e04940b2815f02b2014c7068dd71af2382c6ca85d701760b2c2619131081a13fc73d4041802e01240398049008600f400b804102d600a401386e30d021aa434986910d4e) (q (ReplayFast.packedGroup 6 0x33c05c864101cd02e605a821f014a0154067864115e6467c5af40b5a6b20112052c167008b032c022409d85ea0eb442c885710c21ecc89087bb0faa1214ab882172d760f0c330866324460b742274045808a033c04e8055014a004c5ad40a587b22bbc00b80b50312049452d80a50a5601c45ad8c9f150e2ef40fa80b90fb20df4b0b938f193502e63d987c505c652b488c86e5052a605c2eb40a594b6029442c885710c21ecc3e287bb0faa52b4ac9803b061e2db41e183c101621ad4b1594e3058e04445f485ad222a21a4261844e816b005c03894f33179027602280cf20520e4464f8977014a21843ea88570f7621643d983d916b64e1ca258127230101160678045013a005c21a9029014a21643d9839528c61042052d1931c85027604e8435014a01c411f91ac814b02d40528435193e46a45de40a5886a033c2c498bd013a0bbc05240b5886a2d6a052c49b0af60714190409d892a10d4b4a98bd019d01ae00b97948093168c0c2815680830274024806b0081026e8c580ce809301540248aea80f70dcc03840698c6e033a024c07b0092059c6424049809201c403d80410df2120c6424049809201a46468c89190e0eac5ab407b80e201ec02086f900d2089c6468c890836026a03dc0410356010403d8555019e18cc643407b991a01a402086f900f60104ae28b5680f701ecad6407f85ea0eb438c406980e22a0c00b80410df244b40344053816210a2024c0710f4a010664680a5013a01fc03480b9017a412c60c8b6f075a012466b8639019e015458280530082333c02bc2d924bd012603f80bd013a02e4024829300d202948258b6f179e0be460c83ad2ee619a499f85ed050a44a41c580572ed9014e03480a500fe027405c904b017a30642d68b6e809302f40248bcf2de6014a024c053017a034402496f30169034605e809d2de63062029c0bd014a01a48258a90809302e405e80492de62dba024c09d01720124068807f0c72033c1d482f7017a029433696f311de014a068c0bd15265bcc66b404987520bdc05e807f017202943029773050a5c3cb7a87cb0f8a087c43987d926b2387c93f922f2eb22dbc261842f009102f603f80cb0173036c03f40b580aa2c12052c07f01b602d40528cd9019601fa05ac07f014a015404e80db0c7618d460c8b6f160a323466b86b505ea0eb42f680b515220b7cb0b83a500161f6c3eb824b0cb2216c3df91212daa1b4c4c58cac816b01fc06d80a50c762dbc02a8b05013a306464683ad05ea0a4c01e8bce814b027403f80a5015e3072052c07f014a02d406d8b70816b01fc057c641015b5ef406740a5991a01540528b09050e1f1c43795710cb25f5c142986917a502961d6807f0d6a5bcc02a8635014a07745278b072c2e002ca5287d90cb2087c0f240a5ade6015416f8a4f050e21bc3389570813b01c400b910d00d1021635d83b32572041490c86f1055a0cfa03fc08519ca01fc0b38cda80ff005c0428ce500d25e545ea808519ca323460f83a900e21bf403f8a9500aa2c2c17b82270e322fdc90d81d105b21ec482c921f285e44842c4835080ff2f5464683a900d224cc03f4085810a336c9ac8017010a336c0348c8d2de62a545ea8071221a087c02a809d161502165ea8085011b18f40674085810a1f143d9808d152a015458582f71f1601a40478c8d29d6551c142970f183d023604287b300aa2c2c17b818d06210216646886d028e18f402a80cf1616021454a818d17aa023404ecc1f01230b7c5fb408d802e01a42f6910d19aa02346598c3d2c86095c5b9408da562487432c980b16e5021602a8b0b191a01a41cf808f010a0afca7582d905d2087c60f8bf717a9021631e80cf028e21b45ea8c8d0cda01a404286590c9608dcb8b97b316e611bc36582612549021602a8b0b191a01a4181980b19662dcc90e92b901de33540698c1280ff0154585406d8cb2196c1db405180a208ea034c06d00d2334a03dc3ad0f621ecc89087d92a4e508c1e1406980e2420c034950480db036c0364069943602140468069191a559406d8b5680d301a41ec807b16ae01c43d28c8a80f7027404881d300f6033c0388c8b2d52323402a9565075a01fa04ec09103a6322c04e807b019e01c42aa8c8d00aa2c24ad984d915664c8caba409d991a02440388c8b0df2559404dd5b716ad02460488c8b00f63234067807100d201544e48a031366026c51880f32b66465451689dd099628a204dc07b191a033c03896a9145e1adc0348a030cb60b7c00589dd0d8e5a9a048c07b019e01c464596a9130e026c0488a31145a18bc517409180aa01a4038807b019e261cb5486f9191a02445678b071612074c80183ad2b6e2aca04dc5550df208f49d5409180d201c437c8c8d2b6e2804ab295d880f701544e2807b19a6286c358853f2efa2ee203dc09100f628bc04d8a2d02ce18dc518409b812201ec3198a2e80f701ec03886f921090246092805501ee021406e807b00e201a41ec81d3279e31d429a8f6f1e960dc40de821916ad01ee03d808d03a6286a046c069140101ee038854b2be201a4092805500e2152c07b808500f60234295837101221d7409d81032bb1024603d87b301e102362228f410f3202347128825279a53a440a408d888a017c9fc92592975021602a8aea80ff400c583406980d201fc06d8cd28107) (ReplayFast.packedGroup 6 0x1ac90080f1190502f680594d51f7901ae9dc854b02e259fc1c1805500d603dc05bc0b71ed25b147b5813b2a62389205bc11508823daa035c5b700d501e61d980bc80d703e402a807903f202dcb3f8f9b00d6061a03cc05501f206140c080bd01f206140c0806b00f2416402a967f1f36061e034966e80f303e402a818503024ee42a5967f00d6061c03c8969012d01e602a8f27056620340c98078830f06149dc854b00d659fc22080f903020e0c4838a192016049c0e58fbc830b03e4013406b80aa03e406c817100d602da049c0931fa506062ac93b882ff05fc80d813b1cb105fe0d9813f1cad047609f81b3023905f678b9099053640f20bdcfbf024e40320bbd0dd0ae63faa0b7c50310dd05ae02a8ad482d32514168894682cb035c168800882bf158c37c815d8ac6260c36d41598cb20b649f9415781a601020aac445081102be22280ae819f108406741518846033a0a6c447019d052e22680ce8293115c067414788be033a031c063019d018603080ce827f11ac067413b88b2033a094c455019d045622580ce8213119406741078892033a080c461019d03f623680ce81eb14d406740f3884e033a075c56909e501062bd804081a7126c02040cb8b42010204cc4e90081023e25f83d4810b00dc04c407780b2118a039c07315e60054013407380e2009c03980cf011e0cb472f8077058101ceb79863d001101160398027810a00f40138009028e032c04e804500e2020c0f980a501a60f641d4804905ee126c02a8e672aba196414296ff12c25dec2c480b70d46530cada408580e20f14022c05500e2011401e80eb0b6e0e82022c09f004e0024024809d019601c4022808303e6029408a819907b1012602a80ac804f032c03880f3007a009caf985e502120124383402780e2032c01384d3010a3ec411e8758804f009c06740db8612033a043c2f705ea021a004c009193901b6004806c81af002465140cb8012334a05bc009314502d60048e50815f00242a240ad80122bd2052c00916c1027e0048a8c813b0024655408780122ce2041c009178501160048a24807b002465340138af20102007d6eb0081002600496f3120a327c038801300120a4c0078905177a145417b80db008a2d6c4c3803d193501de3e180768027020c004c0710026002407980af1951004e004800f013a0f6408a8013043e021c3dc88612602464c29597570e02027c05281f93095027ebde8008813b027406d8009001e004c10f919f1fca2caa04ec00901e6027405680db0c822d7a04ec52b001e0a1c1d687db10de0f0cab8952703a219642c493750baa127c98040139f6202d2004c00f120a2a1c64f88df013e301406d804516b6004c17a83ad031201c42d5809d232614ac05b8c9b05be585c31a948700121f6a05bc0d701d5027e06d8071120a2ef464f86af001e2d6c1d9809f2346464c42c87c52432064c50f839903ee0b8a04fc045120a2d6c0388701177a14aca8c8905193e287c2c181f3008101ce07c807080d701cc2ab89ea801f01544828aef2de6036c2f3800f00aa2714bde891f27ee02d2007c05500d62bcc0578071120a011c02a8ac301f2003c569406b920a01c4079804700aa01ac5698ac301e6003e02a8905001e036c55a40878802486c59540858b4252342a481bb0ba901de04f859d29d6023c26984ab176a192c95f401d81d601c200cc3d10b39005607a8070801715dc02040098d6a216c8c987bf22ea003c1d685ad22d60cfc27c800b07861f643eb87df0f3e448493f84c3002a04ac09881012302002400c82050ad6139c414859a8013130c16a83dd04aa1e1c3c5878f24061cbc3bf8813105e0a342cd866525ca160c2b5863b0cde1d8405b85e30012021c117829e802b130c16a84f90109002e42d91930d6a0eb43df833f09f2538c8b585ad066a04bc00e800b01620b1c03b8e8b0b2e0054c6d87870f16456408380cb01861d143b04015825e13e400a8207020e1d843898752803b216c8c986b5075a1efc19f812f09f245ac2d682d509860074b5d87d7010b02142cd88290eaa4854743408589860b5427c856b0ec208143c9863b1d1609542f1878e80ef10a42c1844e803b130c16a80b100ee4b92007c3ad0d6a021409d87bf2f6e003c0948079243227a416a87cb0f8a21cc3ec91a5245e130c00e400f8d6a04ec3df97b70496216c1d682f9067e464c04285ad02e604fc02081490b1213e42bc80fd0d361a7c63d8625001e19640c796ae82933bd40c7800e827f0eb43df833f0b0615b42b794871dea1d84058812f040e07848e698da82770eb43e3886f03e60e348d2856d008102161d681f3008202143e3886f2f460e32042c1f300820be435a87bf2f6e182430687610ade01e2007c2f9075a5edc19f800f245e0f0c05882c7025e07843ba8773242a1d9412a91ff309200548d59724801f0be43ec87d70f8a448428e8085001d04a603c92190f8a1f64338922e82434c0ca08411fa19a431c2b98fe8823740dc65e85e701c1046672485731d5104464918243124d042eb548c7a802f005c8154105802e230a07dc0170dd103e600b910c81eb005ca7940f1802e0f22076c0171f3903ae00b938e81d3005cc1b40e7802e44b2071c01729ad038600b96fa81bf005ca6240d3802e4582068c0170d4902f60be89ec81731b041a040a5814a)))) (q (q (ReplayFast.packedGroup 6 0x3a540c4802b0382044c78b84a30342028a040c00900e21be401c85d92786433c040953103250206004807100721be42ec93c30136017ea3684ae80730024a1c815e805b0024016805501ee00e436186db0df2157c283805f2192042474a84af011601d202fccbd1f5603240724039805a0154abf843c805b433cbd58192805700ac74a802d010200e49568026807300e4806802d00be00ac7268187011e170c0dd80a381f20102047c081005a017c0158e4d030e04942af4081801200ac02f8e4d00aa0494abf86c5005a3a54084811b2191017e99a8039805a01540158e95024a04e40998cdf21b63db4066809b0a2255fc21d402d80d600240158e95024a20cc016803903f606f47df8e4d026206a486d8471095d00e6004805500563a54092900d0266337c02f8f6d038656dc06280f70dca599a016c009106600b4035805500563a5409281fb01ee40340998f6c805b00ac245848700aa3a540168fbf019a4e447b6402d831200ac74a80ff025a393480681a91e2e028c01682ec80570024042802b007205ec7b681252f5500e60048039075e00240408085906601c2040c009024a00e42af8355304900e602a802b201a049486d812f026a3efc7b680c5304d00ae004802b2b8a06f40e081bf21ba0d5c130826d0cd65c8c0408ca880570024092802b0df250e441981bd2f5601d4a988fbf1eda0084864812b21b60454867815d087d00ae004806b024a07ec0de81c1037e3efc86e90bd005606a4a368f6d0dbe04ac86d8479219e13fc38b402b801204940e090dd037a3efc78b8085005600e401b8075219240f436f847f08e609a486d914f219e001427c860f18f502160358f17037a3efc02c8125037e42f40e090dd03763fac0fd8189011e0014134826d207a4264053817d25460214164876b234e1cb486f90810cda0f9c335861f0c96440a047c009037e42f40e090dd037a3efc19b808f23d6436c8a7812b09f219ac7b69723030e1b7c5b5408f837a3efc09281bf217a0cdc16981bb1fd603040e090dd104a4324052903d04e64fd40538479011e433a052c337082e21941f483eb0f16433c8ac8479087613d4086405f8012017c0928055027204cc66f90db1eda03340629821121a153c0a5409980e201ac00480ad013201845b1805515ee02d4419838512fe394c05240b58012015457b8b63210601ac27a83d912fe5b9c78240a585ea5064a1440618012420c035800900aa02b41ec80612d52019c05280b5155e24bc40c8af0816b002403580ad00aa018403380a52d520f6405e80b48197084400440b5816a25e2033c397001101860358009015a02641ec806102ce019c065893d12ee08e41138ec902b25792065c06b015a0f6405ec1d32aca0374b388b2a80cf01ac02a86b907b22abc49783ad0206074c07a8093289616643ed87d70ebe1efc2819121027a0cfc19d80f300cd0186035805501321ae41ec80ad014a0184557892f075a040c0e980f50126512c80185990fb61f5c3af87bf224204f419f833b00cf55c403182fb05aa0f72030c06b001202b402a80a507b21be404c84f500c202d44bc86c30db645ec05e819900ce25da05ec91b0fee090c4bb40b580d60f64266894e80c301ac0568055014a02641ec81d32aca0374030806916b9018602a80f700c201ac1ec808d16b61fdc52e82df05e23cfa030c0090df21b0c8bd84f50b861734005808d32222d6a005d259255a10ec01083fb279a018400540a580d60f640528af2815b06bc0044099801201c42c186f9013256dc0358c8107b22d540569565060102b6004908312e10266004854b0d8a1be404c80cb16e902964bd956516bd027e1b8800880d701c4004818100d5015e0c996c500ad027604e899905a2267a04ec08d0cad021e01188411ce1018695681bb00c1020e08481151d6501ce09f816d03663a9a030c06100e6020c08481851c9d020e87e85731fe101ce09f816d02310186030813f02da3aba030cebd0212440202bce91004f064c0134051922e089c4a2404980121b0c37a40458c0a19b4c2e947108e24c5c23c90bb216e123c85e403d9322268c2c78c7a804f04fc86740198276018405e4009808a009c02a80ad010600f457680090092089c00c809e8093020c01ed21b0f661f6400c8083007a02741ec95d1013d006602b8055010600f402480732de6039c004870300a2087c90d862f0f62035c90586cb0bda07acade93bd02e603849ab82850031014602883d880db034c255403d80ae00f2024c0490312015c0438083016a00f404e83d9014a01c42d58165073e05c40cf82d905c2068c142806c83475c3cb7a87c70f8a00ec3df87d9270e259cbac406d857601b44ab419f9faa060cb048285093a035a0b2c165013d05c635d829322c61ec489087bb24165bb483d4165ac06106c16f8009043e060c0b8414781a617b499f86550cb20a143cb405787b201540138083015a051c04f80570bd601c48b48164828f0f3c04e4057813a020c0b38009044e2fdc02b8070823f047c0a388fc833731ec2ca8eb4832704ec0d98e94832305340a38e90831f0bd435d8b2e831b38ac07e8f84831738ac09d8f7e830f3efc86d8131025e3a548ae900c830b3ae42b98ebc82ef24bc4a783c70b3d052e8648e950296433a0b8d4a501ad03e60bb90d681e30e1c009406b8706) (q (ReplayFast.packedGroup 6 0x1e620c2d08b0011060613c800882fb0a3c004417b847200220bcc06b03a905d61aa800882e301ac18c416d80d61c5a0b2d1970011058636c800882b73ee40044159856600220aac06b14b1054e03583c682a301ac39e414b80d6394a0a4d82d0011050e0358914827b5a9c0044139ad4a002209bd6a9001104c68ca8008825f477c0044129aaf6002208dd43900110466957800882271b84004410d80d60e82085c5550011041e2ac80088203152c00440ffa2f6002207ec6f9001103e636a800881e31b1c00440e98d8a0022072c6c3001103860358bfe81bb01ac1ec40d780d6233206ac06b11a1034e0358c2c819f01ac61140cd80d607ea064c06b12b903160358ad4818301ac56b40bd80d62b4a05dc06b15b102d6035895e815f01ac55540ab80d62d12052c06b1691028e36d800880f701ac53a406580d629da01fc6d7001100c60358ba0805300249e7810a802300240ba80710012001c018826f1eb201942aa96a91f0a00447bf860f18f613ec27b8f2d03963e1a008c00900620194b54800704ea3d4ca3880291f023df42fd83ed007e00443c387e702a90046004803100ca5aa4003826f1eb209d47a986f9002252cc7c486870cd50196004800704de3d6413a8f5303fe00447b282c7070a51b4001806531ba475c30284411efd019601b829b0f0e48543bf87a9045a02348fd4031801238ac018800904220632008c009000e09dc00886f9279e01940c6908521590196004800700224f3c13b8e2b006315540c5810924b23df2008c009000e09ac7ac82711ea607fc13b838500aa00c4390872723b64754408801109ea019479682531eee06fc1a3892f309a167c4a74065814613d471581bd0a22146c7a48f85031a3e1c03d85b3015d0046004806b000e09ac7ac82711ea600c439091d529663e2403282771c560dc41c280ab039607247c38f770022029425d86d50286191c7c040ab9e5a0024035800704d63d641388f5303fe00c439091d504a63ddc1b883ba806300c4032c06b0012001c1358f5904e23d4c0ff82771c560dc41c280ab1e9206f40fd81bf03763cb40e081891eee3cec7c3833710ca46dc06087870f16018c098876522b23e14c24810d0a9e162c1d840318012001c1358f5904e23d4c0ff82771c5600c41c29431033a01940c6818b0abe3df428884f507e23cb41a381bf037610f47bb8f3b0c0a0b4c77340a782f20022052c06b1f0a06f40e581c91e9201ec7c385d51eee16cc43340a38012062c2a7848a813300241d68153200501860c48060811f0e14004408b8132287a042c09913b5020604c890680f704e409b8f488037015400d807080ef002437c8ee880df01aca048abc803701ac004806f000e0dc400d8aa9155501be004806b000e006c1d683711579012600486f9039606f42ec403ba79e002200dc009279e006a01cd57f023500b60048371070a070c0e580f0805701ac1dd401b8036002403585550df2001c1c2892f06e22abc5748103062e0eec7e3401b8012001c1c2892f06e22abc57481030df203d404985890bb206f40df8fc6802f2524004400780120214004800700f600b2003c06b0036001401680390076053c0ad81611f7e3db480680070c0a1e4498e4007801200e4016803b029e3efc0b0900d002e4264015801b000a154c047844121ae433c25c860f086201bc003403b802e006c14040178012006c00b802d0072154c1398e95004e042486496c507e20124aef402b807200b433b80b102c24032003c01b000a0b1c01c802d0056100c1ed8007219610ac0a78e948037002400b802d0072154c1348e95004e042492c90c8802f002400b82792b8a022c0048039005a02040a78fbf02b63db405d903d0076005c13c802b000a07fc04790d700ee002401c802d002e09e40534017802e092c13f80a321ae40f400b81ff007200b4015814f02b63efc7b6803b0176006c03bd0cf07de0ccc03b90bd00df13fc0e690dc803701ac0528039005a053c7df815b1eda02ec81e803b00de028c86b801703fe016c05a94a5253a432417885fb07da0a4c00d40b5801200b401c80a78aa61102052d801002d028e004802d0072154c95680170496028c047c009005a00e42a992ad219e064c047860f029e056c0b08f1718f63efc7b6900d02a2033c12640a380121b0c26f4017800a0024016808101461b0c1308055014a432408a90cf002e1862052c009005a1b0c130806f00aa03a4a0740a3801202041369099007200b40b0900d029e3efc0ad8f6d00b240f42a9808b066a4a843a987550e5e532478b808f21ae028c01490cf09720efc33590de8147129c047c009005a00e42a984a3255a432408a90ce8117002401680390aa61104867811513264322040c0091d2a00b401c8553004e042422090c9294a4a7402683de807300248a7803921b60204b6281012191020600490b5005900e604090da805b00b486d8039010304a486740398012020401c802d00aa022c74a946d0882505437285650931022e01680fd21b50206004802d229d00e60358039201a00ac06a8009007200b4c15403980d6002401690db03f61be4a1c86dd0d8611048678149020e3a54a9890c8805b01ac004802b00aa00b47b68081011607eca1c803908820504867408b81164324084805f1d29022e040802d1eda209474a802f104a) (ReplayFast.packedGroup 6 0x196c0b386592fae0a144cd87b1241661a401840138026266c17a87b122ea1eec8b586b70cc61984000805b0c22093c0259387075a1f6c43783c30782549c16e82f50b5e01348c087b10ef613f42b58428809b049c0cb844e80970eb417a87bd0e3a1efc3d9884f10e61f6c2009181017e549c1e183c1044a0b7420784151026138427285af0b35004e1d6800105ea196c32c801322d61efc02587db17ca0f04059937680270eb417a86610cc61adc30880130f8e1f148ba87bf0fb24e1c1e192230099004e35b86630cc2000402d8611009e008402b894f30d2004c14a948680af1adc33186610002016c308804f04960cd401583ad05260bd432d8659008a549c0098be500ae02cc9bb8120802716241d682f5243251cc0b987d9109e5d8c26e801280af18145f28bc702620a9c633404f85ea0c4403f972d2cee57943d882dd24161dec06184fd07fe076c214857124322ef2026c3ad05ea1f1c3e587c522ea1d8443987d9230202fca9383c3036e0f02025c7bd0f7e1ecc3e287db08cd000632d86590002012c069815b00f5012e0b396f300c9003606a816701ad000617a865b0cc61adc1d6804b00b20004006809529c65cb43df822d0fb61e0410a83c08097196c1d682f50cc2198c025860d22d5012e3df87db0786012c1e0404585ea21b443788730f661efc3ea83132f7e4e1a002c0ed000900b60168004808307f4002403f828a001201ec26f000900be07c8004804f09dc002402584d6001200fc2710009006613a8004800f121c003400b800a009407f8163007e039402a809f004e03340c3813d0202170c07b800b02ee00bc41295170bda03ec31186290cb2092c00c806d09560fcc07580d105e600d404b801f167e3c9a01ac011006706cc09f8e288033006402682b1041d00be00280e501fe058c01380cd027a061c08085c30016001c13792de804f07ac03840258bca58d400280ff007e01c408080238bd20612010c08f00090066071926c801f177c0078223045202c400c8227075a0bd435d802100b6538c59f87bd0cb6213c17287150b5e15ac2c340218162003c17a83b9014252f43bb85af10da21bc0f087b30f7e59a200cc2f50d76130c2c8957110da21bc3d9884f0f7e46049c3812706ce1dd40f0400f8bbe0eb417a86bb2cee549c4a98fd328263bd41118227045221b412880b10f66460491183670f5221c2003c07301050016002817500e1001605d8021034a006419c8123037a60840e5810b000e060402a8005004600f40cd800f1f3605e47a04023800a00640e481cb000e06040aa90c0800b02ec01081a500320ce40918023000e06041318005004e009422181c90396042c022807d005e003c2c58170805f001c05d8021021600640e181a503960ce40e48123004a009c011818104c60114221800500fa00bc0de982100aa007c0a18f40805f16540ab40278176008419c8019034a001c0c081230046098c0e48c7b02da0112010c0bb0066001c0c08167003202ec02a816501d20084091808705d62812003c019017600bc28881c70672040401384db000d00be05d802f0067041c038402f831a00640918025004606f40e49821004e028c07282630cd6110c0028cc902aa430c7468f672172402426082d5005e04cc0194027822602ec00c80a70043053cc1240078326001c0c88027033100660388021023602ec08584410176041c02a8019009e3c9c020811b021616ac01a805700be050474890b9005e06fc805806129a9017e02a80bb020e006407b87ad037e3aea02bc035009e010400c80bb0236041c08580551f7a3eec0a081bf0f5900d605d810700aa00640278f9b0082042c02b80050c1e02ec083810b0b5600d47de4057a8da015488b826904da0c9c15e8e2e806b51b485c8f15006a06fc8058127032a17ca027c0550176041c00c80f70236042c05b404180aa02ec00c810701ee046c08580b7003f3c9c03c8096803300ac02080210176041c085811b003e006402780b700ae17340c485ab02a63a347dd92db2011013e05d810700aa015c2df80d9197a003c015815300d615b486040198176007c02080570b9a16fc085811b00425b140c485ab00aa522c249849f018e003c00c88fc8083008408d80bb003e041c07e80550082017c0518699029217f403a948b2cd6013c73840758176042c04d84d70176042c083809c80bf042c07e931722a1010605d85cd000e170c00f811b0216017c0d0809b255a047c020405f8176173400f811b0216263404d401f8176042c0839531003d008605d811b020e042c0af401f8176041c085811b01fa00ac02f807502ba008421f801f000e052c0a6401f8176041c08580750042046c07e815d087e007c76b827304da00aca3680550b9a0c9407391bf02a233240aa903b1e264da483f82991249017e01580bb020e042ca36811b00aa017c2df85cd24720c9403a93f5073e008421d814b023602ec0838fbb2ed24da486080892171017e05d81070216017a0a6d0b7029a42e202bc0bb0236041c08580fd02ba015a0d1cca90c5e327a0cfc589033b03f42eb4199a18a54c47484113823601c205dc11300e101be0379407017503fe07280ff031b03f4038418b81ca03fa0bbc0e50be1020e0418eab027643e2076cfab063603b2035c06b02ed05ae035816a801306ac004418780d6))) (q (ReplayFast.packedGroup 6 0x4e000948e800b01c4010800501ee004c01d892f015a000c00380dd18a6135ca358fef0cb2012401392ad001a00d40e88f272d5a025a002c03b004224bc056800302ce02cc00384d722e651ac0178027020a07ac002400780e2019c0014005800e176400281cb0019004e1e28002801f059c001c02100aa000c00780dd0026005cb79892f12560b7c056894b15da2ec44a74017802603740018055125e005c0568019043e006c48b82df17ee253a00dc41b123500669ac800e802f5bcc0074011829201c2007c0710026000c008800f12fd0046064862f016a04dc046400f801e0154001892f00220f3c4a7401180060154497800f002600ec008894f015a0144048891680230bd41d686bb0022005c16f9603290e060c4c28595132e051c4a74017822204dc269810b01322492009c00312f50046077894e801f0204001c055015a003c0018ca900ae004403880fd002604dc011808d193d004e5b182f50f7a1ecc188821f195232940348fb1034500460018b6300ae320401880dc8007003c06e814b00062d7c008957700ae31f2008c00f01ba0114ab8918f09860bd447287bd0f7e1ecc3e287db06220f0c1e081d9059612a41dc40038296003c00180dd002201c400981d1024e005c022957100864e1a00bcb2b010a00ec5aa80fd01ba052452e82df214e2fdc2c4822700321762009c00f01ba052c0088071007603f41e190030fb61f5c3df91210026002c00b85890bb2023400c807f2aee087c9ac8c788033013c5ad40178de6463c35c8b54802703745ae957718f50046038814b001e000c06e80fd007604dc085801105ea0114a5e823318f5004607e80dd16ba400c18b81d1024e04d40ce81cd1f91003e00780ad00dd003e0018011001e004c0e88071027a1ab400b8af701ba006432c85f880332bdc0958335037a002c578800100563f2a00bc011066a00ac00780710216004c0088057037a07447e4810300662c0457f90030051004e0388139001f2bdc0088019020601c401d8017002603f419a80030126067c2c48595005e00b42ec81250056003c7c98fc50266045471b91351f850066038803b15d1005e07a8ae8802701c401d80110016004c00b80691645005e00880710076002c00981d1002e00040b58c7b03ce2b1200bc00b03a201a4b56816a80272c9c58f8aff000203cc081816f27f50046038803b002202b45248ab9157602bc55882df290a19640008b5d01ca0962008c003024a03f407380ad012d000e03880ad00aa004c037802b002e049401d814901ee000c01e80411c4e032c072813b020a3dd2001c017015a00ac02a801300de04940a480f700060064713803b0252032c15c813b07be3dd2001c0ad00aa004c0378125002e052407b802b1eae00447b182931ea209f40ff81290036000c158946d026e342409e401b806e08ac9044011815a0154009806f0056005c1498125004e009400f807101fa052407b8f511c4e3d5ca02877d0efe485c8ea8723040652cc73c8f5f1ef6004415480df031619aa00bc01305fe015400b801b002600fc05e8a53163a0b7c038813d007203c40c18ab4807f18bc0388039827a042c09b80f11646031455b84d300ed005e00d8055015a004c0468047017a2ad452986bb075a0b7ca42818300e2196458b803b002d00ce02a80ad015e040c070401b80aa5ef409280ad0026012c026807101fa00ec00d8a5716022aec16f810326b2013c019801f002200fc7db401b80e200ec07e8125003600ce262930126b2008c00c86cd01b600cc01780388037004c038803b01fa006c027d3010bce008c1cd404d80e2004c02580fd007601a401180c48097004c17f402d81fa00b418b401380ae012c00980ad16be2d5435c814b165625848b182850f62448437895430cb2620c5ae404b802602b45b1401380260372018d1371789004e8c087b10f7601c401d8013020644dc9c38bc4802701c42d591810f661f643d89121190231f446c840b0d76549cab883ad22de550c00985970ad60b5410283dc802746043d987d90f62448420595272ae20eb426182d50782014c1e1400f80aa0412006c00d00660d1a006c17f023a0fda000c659001a04bc00080ad0cb62d7a006c0ad0002196c006800f05a22e02007c00f000202b432d800d01521964beb9359050a087cb7a8b36801b0004056865902ce02cc010860502b21a040068027004a250483a86ed18ce07240df860d0c1605a47d3812d1ff9003e000865b015a003c052816705a202aa007c0010cb61964056812f0149000602a800f0002196c32c80c1025e003c000865b018202cc19a86050cb20564340800d004a41d4376802b18cd003e02b800100aa0084497800f075a196c3028659022e2bfc038810301ea03cc07e80930a0616242ca87db078607440ce85d9005a4c5c020868a801f000402a865b0cb204bc57940018c1a000417a866301ba0eb48b5840b031e1ef43df87b30fb610041e08197001d00063068000801b4ec421e83fd0c9d000601880130cb2000432d80d3004203240598681004a009c00f867f001a198433186050c16181c02582250442013402780e100af00ec038404f85ea1adc30284f5017211043de8941109e018c27084e30829013606987c100ba033a025c2f50622397481187b122761eec81080b9021204c407040318026) (q (ReplayFast.packedGroup 3 0xe0018001194a326406e8005015a2d74a4786590016056c54482272e5a01c4081803b18f5002e06e8001194a2d741d68c99000a3284b0180111511000e045800300e2002c0c684d7000245cc01d946b020e11040138f9b01ee00d2005c00b023201c426b803b28d6041c82c802701ee004c00e81cb001a05ec149810c8027547408740098012000a000c01905a2006400b80030042001400980dd12fe02040008ec9044e005448d4013800602cc0b08019000a005c17a80ad01ba004c640814b28221ef43d995ad05422a3a00cc017001e0084002897701ba004c64f4017815a003c5ad800301660b440b0817d00e1) (ReplayFast.packedGroup 0 0x1c02a800f00120004001802112f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41990 : (runProg 6 (evenMask 217) (s41990,get4 s41990 0) p41990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,Z7428,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z4981 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5609 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u118 118),Z6654,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z268,(R Z4067 u93 93),(R Z7647 u28 28),Z268⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5268 u42 42) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1862,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1862,Z1862⟩,⟨(R (R Z2926 u116 116) u118 118),Z6825,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z496,Z4683,Z7809,Z496⟩,⟨(R u121 Z1265 121),(R Z5389 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z5856 u127 127),Z2212,Z2212⟩,⟨(R u126 Z3306 126),Z6965,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 Z629 79),Z4868,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u84 Z1437 84),Z5496,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6262,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3491,Z7158,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,Z7493,(R u65 Z23 65)⟩,⟨Z869,(R (R Z5016 u42 42) u106 106),Z869,Z869⟩,⟨Z1767,(R Z5631 u127 127),Z1767,Z1767⟩,⟨Z2659,Z6733,Z2659,Z2659⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4275 u42 42) u106 106),Z7699,(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5306 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R (R Z5780 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2962 121),Z6850,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4777,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1322,Z5410,Z1322,Z1322⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨Z680,Z4896,Z680,Z680⟩,⟨(R Z1547 u93 93),(R Z5518 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2428,Z6370,Z2428,Z2428⟩,⟨Z3530,Z7209,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z7531,(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5666 u42 42) u106 106),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u52 Z2683 52),Z6764,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4393 u93 93),(R Z7738 u28 28),(R u1 Z398 1)⟩,⟨(R Z1127 u118 118),(R (R (R Z5330 u42 42) u93 93) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),Z5804,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z573,Z4805,Z573,Z573⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u42 42),(R Z6062 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3388,(R Z7072 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4939,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5548 u42 42) u93 93) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6450,Z2486,Z2486⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3864,(R Z7589 u28 28),Z156⟩,⟨(R u84 Z952 84),Z5220,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1832 52),Z5693,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2842,Z6795,Z2842,Z2842⟩⟩,⟨⟨Z461,(R (R Z4567 u42 42) u106 106),(R Z7763 u28 28),Z461⟩,⟨Z1202,Z5357,Z1202,Z1202⟩,⟨(R u57 Z2097 57),Z5830,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3123 u116 116),Z6903,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z590,(R Z4837 u127 127),Z590,Z590⟩,⟨Z1393,(R (R Z5471 u42 42) u106 106),Z1393,Z1393⟩,⟨(R Z2291 u106 106),Z6150,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩,⟨⟨(R Z780 u15 15),Z4960,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1655,(R (R Z5571 u93 93) u127 127),Z1655,Z1655⟩,⟨(R u57 Z2516 57),(R Z6542 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,Z7339,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7444 u28 28),(R u1 Z7 1)⟩,⟨Z833,Z4986,Z833,Z833⟩,⟨(R Z1735 u38 38),(R (R Z5614 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2617 52),Z6686,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨Z290,Z4095,Z7656,Z290⟩,⟨Z1044,(R (R Z5272 u42 42) u106 106),Z1044,Z1044⟩,⟨(R Z1868 u116 116),(R (R Z5765 u42 42) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2939 57),Z6833,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z517,Z4743,Z7824,Z517⟩,⟨(R u121 Z1277 121),Z5394,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4874,Z652,Z652⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3501,Z7166,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3753,Z7503,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z884,Z5021,Z884,Z884⟩,⟨Z1787,(R Z5637 u127 127),Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z6741,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4303,Z7707,(R u7 Z338 7)⟩,⟨Z1104,(R Z5313 u93 93),Z1104,Z1104⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R (R Z5787 u42 42) u106 106) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨Z1331,(R Z5419 u93 93),Z1331,Z1331⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4903 u127 127),Z689,Z689⟩,⟨Z1557,(R Z5523 u93 93),Z1557,Z1557⟩,⟨(R (R Z2448 u103 103) u127 127),Z6386,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,Z7540,(R u65 Z66 65)⟩,⟨Z915,Z5193,Z915,Z915⟩,⟨Z1820,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1820,Z1820⟩,⟨(R u117 Z2758 117),Z6771,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4419 u93 93) u127 127),(R Z7743 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z5814,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z577,Z4811,Z577,Z577⟩,⟨Z1372,Z5440,Z1372,Z1372⟩,⟨Z2273,Z6078,Z2273,Z2273⟩,⟨Z3413,Z7077,Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4944,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1634,(R Z5556 u93 93),Z1634,Z1634⟩,⟨Z2490,Z6478,Z2490,Z2490⟩,⟨Z3594,Z7261,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z7593 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,Z5699,Z1836,Z1836⟩,⟨(R u117 Z2852 117),Z6803,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z472,(R (R Z4583 u42 42) u106 106),Z7772,Z472⟩,⟨(R u84 Z1219 84),(R (R Z5373 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),(R Z5837 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z6920,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z594,Z4843,Z594,Z594⟩,⟨(R u84 Z1425 84),Z5479,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3446,(R Z7129 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z787 79),(R Z4966 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1659,(R (R Z5576 u93 93) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6558 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7354 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3699,(R Z7450 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5619,Z1741,Z1741⟩,⟨Z2626,Z6715,Z2626,Z2626⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4199 u93 93),Z7679,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5286,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5769 u42 42) u106 106),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2949 121),(R Z6841 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z522,Z4748,Z7834,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨Z3323,Z6988,Z3323,Z3323⟩⟩,⟨⟨Z657,Z4884,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,Z6322,Z2409,Z2409⟩,⟨Z3517,(R Z7192 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7512 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z5033,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R Z5642 u127 127),Z1791,Z1791⟩,⟨(R u52 Z2668 52),Z6752,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4331 u42 42) u106 106),Z7724,(R u7 Z342 7)⟩,⟨Z1110,Z5318,Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z5793,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,Z4793,Z555,Z555⟩,⟨Z1339,(R Z5424 u93 93),Z1339,Z1339⟩,⟨Z2249,Z6018,Z2249,Z2249⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4927 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1564,(R Z5529 u93 93),Z1564,Z1564⟩,⟨Z2459,Z6414,Z2459,Z2459⟩,⟨Z3563,Z7235,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,Z7553,(R u65 Z70 65)⟩,⟨Z935,Z5201,Z935,Z935⟩,⟨(R u52 Z1824 52),Z5675,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6782,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4457,(R Z7750 u28 28),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2056 u38 38),Z5818,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z582,(R Z4820 u93 93),Z582,Z582⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨Z2277,Z6110,Z2277,Z2277⟩,⟨Z3422,Z7086,Z3422,Z3422⟩⟩,⟨⟨Z758,Z4949,Z758,Z758⟩,⟨Z1641,(R Z5561 u93 93),Z1641,Z1641⟩,⟨Z2500,Z6506,Z2500,Z2500⟩,⟨Z3610,Z7295,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3885,Z7598,(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),Z5235,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1846,(R Z5706 u127 127),Z1846,Z1846⟩,⟨(R u52 Z2885 52),Z6817,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z483,Z4627,Z7787,Z483⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5377 u42 42) u106 106),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5842 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6936 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z598,(R (R Z4859 u42 42) u106 106),Z598,Z598⟩,⟨(R u84 Z1429 84),Z5485,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2308,(R Z6194 u28 28),Z2308,Z2308⟩,⟨Z3469,(R Z7134 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z794 79),(R Z4971 u93 93),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1689 65),(R (R Z5588 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7372,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7458,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5012 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z5626,Z1754,Z1754⟩,⟨Z2655,Z6720,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z4255,(R Z7692 u28 28),(R u7 Z306 7)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5774 u42 42) u106 106),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z529,Z4771,Z529,Z529⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨Z2232,Z5970,Z2232,Z2232⟩,⟨Z3333,(R Z6997 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u46 Z667 46),Z4891,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1542 126),(R Z5513 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,Z7518,(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5040,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,(R Z5652 u127 127),Z1805,Z1805⟩,⟨(R u52 Z2674 52),Z6757,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z387,Z4359,(R Z7734 u28 28),Z387⟩,⟨Z1119,Z5324,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5797,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6869,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z564,(R Z4799 u93 93),Z564,Z564⟩,⟨Z1360,(R Z5429 u93 93),Z1360,Z1360⟩,⟨Z2259,Z6046,Z2259,Z2259⟩,⟨Z3382,Z7061,Z3382,Z3382⟩⟩,⟨⟨(R Z704 u110 110),Z4935,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u79 Z1585 79),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u46 Z2469 46),Z6430,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3570,Z7244,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7561,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5208 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1828 52),(R Z5686 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2825,Z6788,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4553 u42 42) u106 106),(R Z7755 u28 28),Z440⟩,⟨Z1182,(R Z5351 u127 127),Z1182,Z1182⟩,⟨Z2073,Z5825,Z2073,Z2073⟩,⟨(R Z3118 u116 116),Z6896,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z586,(R (R Z4828 u42 42) u106 106),Z586,Z586⟩,⟨Z1389,(R (R Z5466 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2287,(R Z6130 u28 28),Z2287,Z2287⟩,⟨Z3428,Z7102,Z3428,Z3428⟩⟩,⟨⟨Z775,Z4953,Z775,Z775⟩,⟨Z1650,(R Z5566 u93 93),Z1650,Z1650⟩,⟨(R Z2504 u110 110),Z6522,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,Z7314,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4011 u42 42) u106 106),(R Z7633 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5246 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,(R (R Z5755 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2913,Z6821,Z2913,Z2913⟩⟩,⟨⟨(R Z490 u106 106),Z4663,Z7798,(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z5851 u127 127),Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R Z6949 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4863 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1433,Z5489,Z1433,Z1433⟩,⟨(R (R Z2344 u110 110) u125 125),Z6218,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3475,Z7141,Z3475,Z3475⟩⟩,⟨⟨Z803,(R Z4976 u93 93),Z803,Z803⟩,⟨(R u65 Z1698 65),Z5592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2564 52),Z6634,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3651,Z7405,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7434 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4983,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5610 u42 42) u106 106),Z1706,Z1706⟩,⟨(R (R Z2612 u116 116) u118 118),Z6658,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z269 u38 38),Z4071,(R Z7648 u28 28),(R Z269 u38 38)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5269 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1865 u116 116),(R (R Z5761 u42 42) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6826,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z503,(R Z4691 u127 127),Z7818,Z503⟩,⟨(R u121 Z1270 121),Z5390,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z5860,Z2213,Z2213⟩,⟨(R Z3315 u127 127),Z6971,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z632,Z4869,Z632,Z632⟩,⟨(R u84 Z1438 84),Z5497,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6294,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3747,Z7494,(R u65 Z31 65)⟩,⟨Z873,(R (R Z5018 u42 42) u106 106),Z873,Z873⟩,⟨Z1770,Z5632,Z1770,Z1770⟩,⟨(R Z2660 u116 116),Z6736,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4279,Z7700,(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5310,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R (R Z5781 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2963 121),Z6851,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4778,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1325,(R Z5411 u127 127),Z1325,Z1325⟩,⟨Z2238,(R Z5990 u28 28),Z2238,Z2238⟩,⟨Z3352,Z7017,Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4897 u127 127),Z683,Z683⟩,⟨Z1553,(R Z5519 u93 93),Z1553,Z1553⟩,⟨(R u79 Z2431 79),Z6374,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3531,Z7210,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,Z7533,(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z5050 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5667 u42 42) u106 106),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6767,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4395 u93 93),(R Z7740 u28 28),(R u1 Z402 1)⟩,⟨(R Z1128 u118 118),(R Z5334 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z5805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,Z4806,Z574,Z574⟩,⟨(R Z1366 u28 28),Z5436,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2266 u42 42),Z6066,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3390,Z7073,Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4940,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z6454 u28 28),Z2487,Z2487⟩,⟨Z3589,Z7257,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R Z7590 u28 28),Z159⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5221 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1833,Z5695,Z1833,Z1833⟩,⟨Z2843,(R Z6796 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4571 u42 42) u106 106),(R Z7765 u28 28),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),Z5358,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5831 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),Z6906,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z591,(R (R Z4839 u42 42) u106 106),Z591,Z591⟩,⟨Z1421,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1421,Z1421⟩,⟨(R Z2292 u106 106),Z6154,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3441,Z7119,Z3441,Z3441⟩⟩,⟨⟨(R Z782 u15 15),Z4961,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1656,(R Z5572 u93 93),Z1656,Z1656⟩,⟨(R Z2530 u53 53),(R Z6546 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3620,Z7347,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R Z7446 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4988,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),(R (R Z5615 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2619 52),Z6690,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u102 Z291 102),Z4099,Z7661,(R u102 Z291 102)⟩,⟨(R Z1046 u53 53),(R (R Z5274 u42 42) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1869 u116 116),(R (R Z5766 u42 42) u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2941 57),Z6834,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4744,Z7826,(R Z518 u15 15)⟩,⟨(R Z1282 u93 93),Z5395,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2220,(R Z5867 u127 127),Z2220,Z2220⟩,⟨Z3320,(R Z6982 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z653,Z4876,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,(R Z6310 u28 28),Z2402,Z2402⟩,⟨Z3503,Z7167,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7506,Z35⟩,⟨(R Z885 u20 20),Z5026,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6743,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4311 u127 127),Z7718,(R u7 Z339 7)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R Z5788 u42 42) u106 106) u127 127),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6858,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,(R Z4783 u127 127),Z550,Z550⟩,⟨Z1336,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1336,Z1336⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩,⟨⟨Z690,Z4922,Z690,Z690⟩,⟨Z1558,(R Z5524 u93 93),Z1558,Z1558⟩,⟨Z2454,Z6398,Z2454,Z2454⟩,⟨Z3548,Z7229,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7541,(R u65 Z67 65)⟩,⟨Z917,Z5196,Z917,Z917⟩,⟨(R u52 Z1821 52),Z5672,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u117 Z2761 117),Z6772,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4431 u42 42) u106 106),(R Z7744 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z5340,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R Z5815 u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z578,(R Z4812 u127 127),Z578,Z578⟩,⟨Z1373,Z5441,Z1373,Z1373⟩,⟨Z2274,Z6082,Z2274,Z2274⟩,⟨Z3415,Z7078,Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4945,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1637,(R (R Z5558 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2497,(R Z6494 u28 28),Z2497,Z2497⟩,⟨Z3596,Z7264,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z7594 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5229 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1837 52),Z5700,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6808 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z477,(R (R (R Z4587 u42 42) u106 106) u127 127),Z7777,Z477⟩,⟨(R u84 Z1221 84),(R (R Z5374 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z5838,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3230,Z6923,Z3230,Z3230⟩⟩,⟨⟨Z595,Z4844,Z595,Z595⟩,⟨Z1426,(R Z5480 u127 127),Z1426,Z1426⟩,⟨(R u46 Z2296 46),Z6182,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3447,(R Z7130 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u79 Z788 79),(R Z4967 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u1 Z1663 1),(R Z5579 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6566 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7357 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3701,Z7454,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4996,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1744 102),Z5623,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4207,Z7682,(R u7 Z302 7)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5771 u42 42) u106 106),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2951 121),(R Z6842 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z523,Z4749,Z7839,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5400,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨Z3325,(R Z6992 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u46 Z659 46),Z4886,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1473 u61 61),(R Z5509 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3519,Z7193,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7513,(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z5034,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1793,Z5645,Z1793,Z1793⟩,⟨(R u52 Z2669 52),Z6753,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4341,Z7727,(R u7 Z343 7)⟩,⟨Z1113,Z5319,Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z5794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6864,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,Z4794,Z557,Z557⟩,⟨Z1340,(R Z5425 u93 93),Z1340,Z1340⟩,⟨Z2250,Z6026,Z2250,Z2250⟩,⟨Z3376,(R Z7058 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z701 u110 110),Z4929,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1566,(R Z5530 u93 93),Z1566,Z1566⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨Z3564,(R Z7238 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,Z7554,(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z5202,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z5681,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6783 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4473 u42 42) u106 106),(R Z7751 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),Z5346,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2067 102),Z5820,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4821 u93 93),Z583,Z583⟩,⟨Z1379,(R Z5453 u127 127),Z1379,Z1379⟩,⟨Z2278,Z6114,Z2278,Z2278⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩,⟨⟨Z770,Z4950,Z770,Z770⟩,⟨Z1643,(R Z5563 u93 93),Z1643,Z1643⟩,⟨(R Z2501 u110 110),Z6510,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3611,Z7298,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3886,Z7601,(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),(R (R Z5237 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1848,(R Z5707 u127 127),Z1848,Z1848⟩,⟨Z2888,Z6818,Z2888,Z2888⟩⟩,⟨⟨Z487,Z4649,Z7788,Z487⟩,⟨Z1235,(R (R Z5379 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z5844,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6937,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4860 u42 42) u106 106),Z599,Z599⟩,⟨Z1430,Z5486,Z1430,Z1430⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,⟨Z3470,(R Z7136 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z796,(R Z4972 u93 93),Z796,Z796⟩,⟨(R u65 Z1692 65),Z5589,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,Z7392,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7469,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5013 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1757 102),Z5627,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2656,(R Z6721 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),(R Z4259 u93 93),(R Z7693 u28 28),(R u7 Z309 7)⟩,⟨Z1088,(R Z5302 u127 127),Z1088,Z1088⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5776 u42 42) u106 106),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2956 121),(R Z6847 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4774 u42 42) u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1317,Z5406,Z1317,Z1317⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R u46 Z670 46),Z4892,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1544 126),(R Z5514 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2423 u15 15),Z6354,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3525,Z7204,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z7522 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5041 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5663 u42 42) u106 106),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u52 Z2677 52),Z6758,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R Z7735 u28 28),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),(R Z5326 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z5799,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6874,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4800,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1362 u28 28),Z5431,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2260,Z6050,Z2260,Z2260⟩,⟨Z3384,Z7063,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4936 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5544 u42 42) u93 93) u106 106),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3572,(R Z7248 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5209,Z943,Z943⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨Z2830,Z6789,Z2830,Z2830⟩⟩,⟨⟨Z443,(R (R Z4555 u42 42) u106 106),(R Z7759 u28 28),Z443⟩,⟨Z1184,(R (R Z5353 u42 42) u106 106),Z1184,Z1184⟩,⟨(R (R Z2081 u72 72) u103 103),Z5826,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z3119 u116 116),Z6897,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z587,Z4831,Z587,Z587⟩,⟨Z1390,(R (R Z5467 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2288,Z6134,Z2288,Z2288⟩,⟨Z3430,Z7103,Z3430,Z3430⟩⟩,⟨⟨Z777,(R (R Z4956 u42 42) u106 106),Z777,Z777⟩,⟨Z1652,(R Z5567 u93 93),Z1652,Z1652⟩,⟨(R Z2506 u110 110),Z6530,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3616,Z7315,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,Z7638,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5248 u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1855,(R (R Z5756 u42 42) u106 106),Z1855,Z1855⟩,⟨Z2914,Z6822,Z2914,Z2914⟩⟩,⟨⟨(R Z491 u106 106),Z4665,Z7799,(R Z491 u106 106)⟩,⟨(R u57 Z1250 57),Z5383,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R Z5852 u127 127),Z2198,Z2198⟩,⟨(R u126 Z3303 126),Z6950,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4865 u42 42) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u84 Z1434 84),Z5492,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6222,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3486,Z7144,Z3486,Z3486⟩⟩,⟨⟨(R Z810 u72 72),(R Z4977 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u65 Z1700 65),Z5593,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2576 52),Z6638,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3661,(R Z7413 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7438,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4984,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R (R Z5611 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2613,Z6662,Z2613,Z2613⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4083 u42 42) u106 106),(R Z7649 u28 28),(R Z270 u38 38)⟩,⟨Z1023,(R (R Z5270 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1866,(R (R Z5762 u42 42) u106 106),Z1866,Z1866⟩,⟨(R Z2928 u118 118),Z6830,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z514 u15 15),Z4739,Z7820,(R Z514 u15 15)⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z5861 u127 127),Z2216,Z2216⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z638 79),Z4870,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u84 Z1440 84),(R Z5498 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6298,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z7163,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7501,(R u65 Z32 65)⟩,⟨Z881,(R (R Z5019 u42 42) u106 106),Z881,Z881⟩,⟨Z1771,Z5633,Z1771,Z1771⟩,⟨(R Z2661 u116 116),(R Z6738 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4291,Z7701,(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5311 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6852,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,Z4779,Z546,Z546⟩,⟨Z1326,Z5415,Z1326,Z1326⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3353,Z7031,Z3353,Z3353⟩⟩,⟨⟨Z684,Z4901,Z684,Z684⟩,⟨Z1554,(R (R Z5520 u93 93) u127 127),Z1554,Z1554⟩,⟨(R u79 Z2434 79),Z6378,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7534,(R u65 Z64 65)⟩,⟨Z908,(R Z5055 u127 127),Z908,Z908⟩,⟨Z1818,(R (R Z5669 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6768,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),(R Z7741 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5335 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5808,Z2030,Z2030⟩,⟨(R u121 Z3047 121),Z6886,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z575,Z4807,Z575,Z575⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨Z2267,Z6070,Z2267,Z2267⟩,⟨Z3397,Z7074,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4942 u42 42) u106 106),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2488,Z6462,Z2488,Z2488⟩,⟨Z3591,Z7258,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z7591 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z5222 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1834 52),Z5696,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2848 u53 53),Z6800,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z467,(R (R Z4577 u42 42) u106 106),Z7769,Z467⟩,⟨(R Z1205 u20 20),Z5361,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),Z5835,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),(R Z6907 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z592,Z4840,Z592,Z592⟩,⟨(R u84 Z1422 84),Z5474,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2293,Z6166,Z2293,Z2293⟩,⟨Z3443,Z7123,Z3443,Z3443⟩⟩,⟨⟨(R Z783 u15 15),Z4964,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1657,(R Z5574 u93 93),Z1657,Z1657⟩,⟨(R u121 Z2535 121),(R Z6550 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7348,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R Z7448 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z4990 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R (R Z5616 u42 42) u106 106) u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u52 Z2620 52),Z6698,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u102 Z292 102),Z4111,Z7675,(R u102 Z292 102)⟩,⟨(R Z1049 u53 53),(R (R Z5275 u42 42) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1870 u116 116),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2947 57),(R Z6839 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4745,Z7827,(R Z519 u15 15)⟩,⟨Z1288,(R Z5396 u127 127),Z1288,Z1288⟩,⟨Z2222,(R Z5868 u127 127),Z2222,Z2222⟩,⟨Z3321,Z6983,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4881,Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),Z5506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6314,Z2404,Z2404⟩,⟨Z3505,Z7169,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7507,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5030,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z5640,Z1789,Z1789⟩,⟨Z2665,Z6744,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),Z7720,(R u7 Z340 7)⟩,⟨Z1107,Z5315,Z1107,Z1107⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5790,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3018,Z6859,Z3018,Z3018⟩⟩,⟨⟨Z551,(R Z4785 u93 93),Z551,Z551⟩,⟨Z1337,(R Z5422 u93 93),Z1337,Z1337⟩,⟨Z2247,Z6010,Z2247,Z2247⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩,⟨⟨Z692,(R Z4923 u93 93),Z692,Z692⟩,⟨Z1560,(R Z5525 u93 93),Z1560,Z1560⟩,⟨(R u46 Z2455 46),Z6406,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3550,Z7232,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z7547,(R u65 Z68 65)⟩,⟨Z928,(R (R Z5198 u42 42) u106 106),Z928,Z928⟩,⟨Z1822,Z5673,Z1822,Z1822⟩,⟨(R u117 Z2764 117),Z6773,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4445,(R Z7745 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R Z5342 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),(R Z5816 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z3060 121),Z6890,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z580,(R Z4814 u93 93),Z580,Z580⟩,⟨Z1375,(R Z5442 u127 127),Z1375,Z1375⟩,⟨Z2275,Z6086,Z2275,Z2275⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4946,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1638,(R Z5559 u93 93),Z1638,Z1638⟩,⟨Z2498,Z6498,Z2498,Z2498⟩,⟨Z3608,Z7277,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3882,(R Z7596 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5233 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1838 52),(R Z5701 u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2878,Z6811,Z2878,Z2878⟩⟩,⟨⟨Z478,Z4599,Z7778,Z478⟩,⟨Z1223,(R (R Z5375 u42 42) u106 106),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z5840,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z6924,Z3231,Z3231⟩⟩,⟨⟨Z596,Z4847,Z596,Z596⟩,⟨Z1427,Z5481,Z1427,Z1427⟩,⟨(R u46 Z2299 46),Z6186,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u79 Z790 79),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u1 Z1666 1),(R (R Z5580 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6570,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3641,(R Z7358 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7456,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4999,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1750 102),(R Z5624 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2651,Z6717,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4215 u42 42) u106 106),Z7684,(R u7 Z303 7)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R Z1897 u53 53),(R (R Z5772 u42 42) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2952 121),(R Z6843 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4750 u127 127),Z7845,(R u79 Z525 79)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5402 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2226,Z5962,Z2226,Z2226⟩,⟨Z3326,(R Z6994 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4888 u127 127),Z663,Z663⟩,⟨(R u126 Z1539 126),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,Z6334,Z2413,Z2413⟩,⟨Z3521,Z7194,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7516,(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1794,(R Z5646 u127 127),Z1794,Z1794⟩,⟨(R u52 Z2671 52),(R Z6754 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4343,Z7729,(R u7 Z344 7)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5795 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6865,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,Z4796,Z559,Z559⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨Z2251,Z6030,Z2251,Z2251⟩,⟨Z3378,Z7059,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u110 110),Z4931,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1574 u15 15),(R (R Z5531 u93 93) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2463,Z6422,Z2463,Z2463⟩,⟨Z3566,Z7242,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z7557,Z87⟩,⟨(R Z940 u20 20),Z5206,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1826 52),Z5682,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6785,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4485,(R Z7753 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),Z5347,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2068 102),Z5821,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨Z584,(R (R Z4825 u93 93) u127 127),Z584,Z584⟩,⟨Z1385,(R (R Z5464 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2285,Z6118,Z2285,Z2285⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z771,(R Z4951 u127 127),Z771,Z771⟩,⟨Z1646,(R Z5564 u93 93),Z1646,Z1646⟩,⟨(R Z2502 u110 110),Z6514,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3613,Z7299,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3975,Z7615,(R (R Z189 u67 67) u72 72)⟩,⟨(R u84 Z1010 84),Z5241,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1849,(R (R Z5753 u42 42) u106 106),Z1849,Z1849⟩,⟨(R u52 Z2897 52),(R Z6819 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z488 u106 106),Z4651,Z7791,(R Z488 u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z6938,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4861 u42 42) u106 106),Z609,Z609⟩,⟨(R u84 Z1431 84),(R Z5487 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2336,Z6206,Z2336,Z2336⟩,⟨Z3471,Z7138,Z3471,Z3471⟩⟩,⟨⟨Z797,(R Z4973 u93 93),Z797,Z797⟩,⟨(R u65 Z1694 65),Z5590,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6614,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,Z7394,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z7483,(R u65 Z21 65)⟩,⟨Z859,(R (R Z5014 u42 42) u106 106),Z859,Z859⟩,⟨(R Z1762 u106 106),Z5629,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2657,Z6724,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),Z4263,(R Z7696 u28 28),(R u7 Z310 7)⟩,⟨(R Z1097 u30 30),Z5304,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1914 117),(R (R Z5777 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4775,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1319,(R Z5407 u127 127),Z1319,Z1319⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨Z3339,Z7002,Z3339,Z3339⟩⟩,⟨⟨(R Z673 u30 30),(R Z4893 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1545 126),(R Z5515 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2424 u15 15),Z6358,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3527,(R Z7205 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z5042,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5664 u42 42) u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2678 52),Z6759,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4383 u42 42) u93 93) u106 106),(R Z7736 u28 28),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),(R Z5327 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z5800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6875,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4803 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z5433 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z6054,Z2261,Z2261⟩,⟨Z3385,Z7064,Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4937,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6438,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3574,(R Z7250 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5212 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1830 52),Z5691,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2832,Z6793,Z2832,Z2832⟩⟩,⟨⟨Z452,(R (R Z4559 u42 42) u106 106),(R Z7760 u28 28),Z452⟩,⟨Z1196,Z5355,Z1196,Z1196⟩,⟨Z2083,(R Z5827 u127 127),Z2083,Z2083⟩,⟨Z3120,Z6898,Z3120,Z3120⟩⟩,⟨⟨Z588,Z4832,Z588,Z588⟩,⟨Z1391,(R (R Z5468 u42 42) u106 106),Z1391,Z1391⟩,⟨(R Z2289 u106 106),Z6138,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3433,(R Z7108 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z778,Z4958,Z778,Z778⟩,⟨Z1653,(R Z5569 u93 93),Z1653,Z1653⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3617,(R Z7322 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,Z7639,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5253,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1857,(R (R Z5758 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2924,Z6823,Z2924,Z2924⟩⟩,⟨⟨(R Z492 u106 106),Z4667,Z7803,(R Z492 u106 106)⟩,⟨(R u57 Z1251 57),Z5384,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2202,Z5854,Z2202,Z2202⟩,⟨(R u126 Z3304 126),Z6955,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4866 u42 42) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u84 Z1435 84),(R Z5493 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6230,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3488,Z7147,Z3488,Z3488⟩⟩,⟨⟨Z811,(R (R Z4978 u93 93) u127 127),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5597 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6642,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3663,Z7416,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7439,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z4985,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5612 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2614 52),Z6674,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R Z272 u38 38),Z4087,Z7655,(R Z272 u38 38)⟩,⟨Z1025,(R (R Z5271 u42 42) u106 106),Z1025,Z1025⟩,⟨(R Z1867 u116 116),(R (R Z5763 u42 42) u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6831,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4741 u42 42) u106 106),Z7823,(R Z515 u15 15)⟩,⟨(R u121 Z1276 121),Z5392,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,(R Z5862 u127 127),Z2217,Z2217⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4873,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1443,Z5500,Z1443,Z1443⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6302,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3500,Z7164,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨Z882,(R (R (R Z5020 u42 42) u106 106) u127 127),Z882,Z882⟩,⟨Z1773,Z5636,Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6739,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4301,Z7706,(R u7 Z337 7)⟩,⟨Z1103,(R Z5312 u127 127),Z1103,Z1103⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5786 u42 42) u106 106),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6856,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,Z4781,Z547,Z547⟩,⟨Z1328,(R Z5416 u127 127),Z1328,Z1328⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨Z3355,Z7033,Z3355,Z3355⟩⟩,⟨⟨Z686,(R Z4902 u127 127),Z686,Z686⟩,⟨Z1555,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1555,Z1555⟩,⟨(R u79 Z2440 79),Z6382,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7535,(R u65 Z65 65)⟩,⟨Z910,(R Z5056 u127 127),Z910,Z910⟩,⟨Z1819,(R (R Z5670 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u117 Z2757 117),(R Z6769 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4411 u93 93),(R Z7742 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z5337 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,(R Z5810 u127 127),Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z6887,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z576,Z4808,Z576,Z576⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨(R Z2268 u42 42),Z6074,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3412,Z7075,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4943,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5553 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6466,Z2489,Z2489⟩,⟨Z3593,Z7260,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7592 u28 28),Z163⟩,⟨(R u84 Z998 84),(R Z5223 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1835 52),(R Z5697 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨Z469,(R (R Z4579 u42 42) u106 106),Z7771,Z469⟩,⟨(R Z1207 u20 20),(R Z5362 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2105 u42 42),(R Z5836 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3206 126),Z6918,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z593,Z4842,Z593,Z593⟩,⟨Z1423,Z5478,Z1423,Z1423⟩,⟨(R Z2294 u106 106),Z6174,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z785 79),(R Z4965 u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1658,(R Z5575 u93 93),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7349,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7449 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4992 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1739 102),Z5618,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2623 52),Z6713,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u102 Z293 102),Z4191,Z7678,(R u102 Z293 102)⟩,⟨(R u117 Z1056 117),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5768 u42 42) u106 106),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6840 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z520 79),Z4746,Z7831,(R u79 Z520 79)⟩,⟨Z1296,Z5397,Z1296,Z1296⟩,⟨Z2223,(R Z5872 u127 127),Z2223,Z2223⟩,⟨Z3322,Z6987,Z3322,Z3322⟩⟩,⟨⟨(R u46 Z656 46),Z4883,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5507 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,Z6318,Z2407,Z2407⟩,⟨Z3506,Z7176,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,Z7508,(R u1 Z37 1)⟩,⟨(R Z888 u20 20),Z5031,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,Z5641,Z1790,Z1790⟩,⟨(R u52 Z2667 52),Z6750,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4319,Z7723,(R u7 Z341 7)⟩,⟨Z1108,(R (R Z5317 u42 42) u106 106),Z1108,Z1108⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5791,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6860,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,(R (R Z4789 u42 42) u106 106),Z553,Z553⟩,⟨Z1338,(R Z5423 u93 93),Z1338,Z1338⟩,⟨Z2248,Z6014,Z2248,Z2248⟩,⟨Z3373,Z7049,Z3373,Z3373⟩⟩,⟨⟨Z695,Z4924,Z695,Z695⟩,⟨Z1562,(R Z5526 u93 93),Z1562,Z1562⟩,⟨(R u46 Z2458 46),(R Z6410 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3551,Z7233,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,Z7552,(R u65 Z69 65)⟩,⟨Z932,Z5200,Z932,Z932⟩,⟨Z1823,Z5674,Z1823,Z1823⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6774,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,(R Z7749 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),Z5344,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z5817,Z2055,Z2055⟩,⟨(R Z3069 u127 127),(R Z6891 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z581,(R (R (R Z4816 u42 42) u93 93) u106 106),Z581,Z581⟩,⟨Z1377,(R (R Z5444 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2276,Z6102,Z2276,Z2276⟩,⟨Z3420,(R Z7085 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z4947,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1640,(R Z5560 u93 93),Z1640,Z1640⟩,⟨Z2499,Z6502,Z2499,Z2499⟩,⟨Z3609,Z7289,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3883,Z7597,(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,Z5705,Z1845,Z1845⟩,⟨(R u52 Z2884 52),Z6813,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z480,Z4625,Z7783,Z480⟩,⟨(R u84 Z1226 84),(R (R Z5376 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),Z5841,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6925,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z597,(R Z4848 u127 127),Z597,Z597⟩,⟨(R u84 Z1428 84),Z5482,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2302 46),Z6190,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3454,(R Z7133 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z791 79),(R Z4970 u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1672 1),(R (R Z5586 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6590,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7366,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z7457,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5001 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1751 102),Z5625,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2652,Z6719,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z4243,(R Z7688 u28 28),(R u7 Z305 7)⟩,⟨Z1079,Z5298,Z1079,Z1079⟩,⟨(R u102 Z1902 102),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2953 121),(R Z6844 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4769,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨Z3328,(R Z6996 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u46 Z665 46),Z4889,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1541 126),(R Z5512 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6346,Z2415,Z2415⟩,⟨Z3522,Z7197,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,Z7517,(R u1 Z41 1)⟩,⟨Z899,Z5037,Z899,Z899⟩,⟨Z1799,(R Z5651 u127 127),Z1799,Z1799⟩,⟨(R u52 Z2672 52),Z6755,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z360,Z4347,(R Z7733 u28 28),Z360⟩,⟨Z1116,Z5322,Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z5796,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,Z4797,Z561,Z561⟩,⟨Z1358,(R Z5428 u93 93),Z1358,Z1358⟩,⟨Z2252,Z6034,Z2252,Z2252⟩,⟨Z3380,Z7060,Z3380,Z3380⟩⟩,⟨⟨(R Z703 u110 110),Z4932,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1579 u15 15),(R (R (R Z5542 u42 42) u93 93) u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u46 Z2467 46),Z6426,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3568,Z7243,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,Z7558,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z5207 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1827,Z5685,Z1827,Z1827⟩,⟨(R (R u117 Z2771 117) u125 125),Z6786,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z436,Z4491,(R Z7754 u28 28),Z436⟩,⟨(R u7 Z1149 7),Z5349,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2070 102),Z5823,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3116,Z6895,Z3116,Z3116⟩⟩,⟨⟨Z585,Z4826,Z585,Z585⟩,⟨Z1388,(R (R Z5465 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2286,Z6126,Z2286,Z2286⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩,⟨⟨Z774,(R Z4952 u93 93),Z774,Z774⟩,⟨Z1649,(R (R Z5565 u93 93) u127 127),Z1649,Z1649⟩,⟨(R Z2503 u110 110),Z6518,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3614,Z7300,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4003,Z7631,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5244,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1851,(R (R Z5754 u42 42) u106 106),Z1851,Z1851⟩,⟨Z2912,Z6820,Z2912,Z2912⟩⟩,⟨⟨(R Z489 u106 106),Z4653,Z7793,(R Z489 u106 106)⟩,⟨(R u57 Z1242 57),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5846 u127 127),Z2194,Z2194⟩,⟨(R u126 Z3301 126),Z6939,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4862 u42 42) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1432,Z5488,Z1432,Z1432⟩,⟨(R (R Z2342 u110 110) u125 125),Z6214,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,Z7140,Z3472,Z3472⟩⟩,⟨⟨Z800,(R Z4974 u93 93),Z800,Z800⟩,⟨(R u65 Z1695 65),Z5591,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6626,Z2560,Z2560⟩,⟨Z3649,(R Z7401 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5015 u42 42) u106 106),Z864,Z864⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨Z2658,Z6732,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z4267,Z7697,(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5305,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4776,Z535,Z535⟩,⟨Z1320,Z5409,Z1320,Z1320⟩,⟨Z2236,Z5982,Z2236,Z2236⟩,⟨Z3341,Z7005,Z3341,Z3341⟩⟩,⟨⟨Z679,Z4895,Z679,Z679⟩,⟨(R u126 Z1546 126),(R Z5516 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u15 15),(R Z6362 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3528,Z7206,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z7527 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5044,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u67 67),(R (R Z5665 u42 42) u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u52 Z2680 52),Z6760,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4391 u93 93),(R Z7737 u28 28),(R u1 Z396 1)⟩,⟨(R Z1126 u118 118),(R Z5328 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z5802,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6878,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4804,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1364 u28 28),Z5434,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,Z6058,Z2262,Z2262⟩,⟨Z3386,Z7071,Z3386,Z3386⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4938 u93 93),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1614,Z1614⟩,⟨Z2485,Z6446,Z2485,Z2485⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7588 u28 28),Z141⟩,⟨(R u84 Z947 84),Z5216,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5692 u127 127),Z1831,Z1831⟩,⟨Z2834,Z6794,Z2834,Z2834⟩⟩,⟨⟨Z454,(R (R Z4565 u42 42) u106 106),(R Z7762 u28 28),Z454⟩,⟨Z1197,Z5356,Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z5829,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3121 u116 116),Z6900,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z589,Z4833,Z589,Z589⟩,⟨Z1392,(R (R Z5470 u42 42) u106 106),Z1392,Z1392⟩,⟨(R Z2290 u106 106),Z6142,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3434,Z7109,Z3434,Z3434⟩⟩,⟨⟨(R Z779 u15 15),Z4959,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1654,(R Z5570 u93 93),Z1654,Z1654⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z7337,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z4063,(R Z7643 u28 28),Z247⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5257 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1859,(R (R Z5759 u42 42) u106 106),Z1859,Z1859⟩,⟨(R (R Z2925 u116 116) u118 118),Z6824,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z493,Z4681,Z7808,Z493⟩,⟨(R u57 Z1253 57),Z5387,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R Z6961 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u79 Z626 79),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1436,Z5494,Z1436,Z1436⟩,⟨(R Z2347 u125 125),(R Z6254 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5608 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6650,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3665,(R Z7424 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41990 ok41990)
