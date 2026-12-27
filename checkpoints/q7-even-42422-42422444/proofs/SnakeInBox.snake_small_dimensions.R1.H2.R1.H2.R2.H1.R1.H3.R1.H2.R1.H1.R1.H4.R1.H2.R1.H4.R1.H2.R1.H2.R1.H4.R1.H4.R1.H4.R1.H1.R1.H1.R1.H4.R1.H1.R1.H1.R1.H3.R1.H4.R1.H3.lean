import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28108 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265096191712208519192) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 8265006136212335362102) (lf 15503646887) (lf 15503646887)) (node (lf 66526426882133) (lf 9371981929517390020684) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 16845226058) (lf 3211553) (lf 3211553))) (node (node (lf 1140957193) (lf 1008892084880883740) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 105558888153146) (lf 12148170915) (lf 12148170915)) (node (lf 15101296856) (lf 9372026973210245202010) (lf 15101296856) (lf 15101296856)) (node (lf 3473755) (lf 828747003763834900) (lf 3473755) (lf 3473755))) (node (node (lf 100065759912082) (lf 8855464061865049227292) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823350956087) (lf 1144042956669141050) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856897071) (lf 1130496974890811412) (lf 62129856897071) (lf 62129856897071)) (node (lf 1035913683047514123) (lf 7969849215037097885734) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 2080595991) (lf 9150503893848021368884) (lf 2080595991) (lf 2080595991)) (node (lf 1477229061188648968) (lf 981896874993221704) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056427) (lf 134701181026340) (lf 2056427) (lf 2056427)) (lf 6715425574329711493144))) (node (node (node (lf 1089541) (lf 8412724187497681911832) (lf 1089541) (lf 1089541)) (node (lf 1450121) (lf 1116992771199664182) (lf 1450121) (lf 1450121)) (node (lf 66526963769369) (lf 8855446078252865290324) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 972852292208558088) (lf 3244337) (lf 3244337))) (node (node (lf 14161191059) (lf 8855301932278463594524) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 128649974579258) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 9371999958209550696550) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 82469680578582) (lf 3408231) (lf 3408231))) (node (node (lf 10330573015638421454868) (lf 8486322028001467220020) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356162593) (lf 918839882871832640) (lf 35738356162593) (lf 35738356162593)) (node (lf 679987) (lf 1130494776001740822) (lf 679987) (lf 679987)) (node (lf 1053942375476805643) (lf 107764488126532) (lf 1053942375476805643) (lf 1053942375476805643))) (node (node (lf 53330676293649) (lf 1116991671688151092) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931085) (lf 119852807929928) (lf 13758931085) (lf 13758931085)) (node (lf 17114808510) (lf 137999850127398) (lf 17114808510) (lf 17114808510)) (lf 7084369463003828371480))) (node (node (node (lf 11074117765) (lf 7084360458003596869660) (lf 11074117765) (lf 11074117765)) (node (lf 15906152589) (lf 1008906378532274230) (lf 15906152589) (lf 15906152589)) (node (lf 1558297154224275530) (lf 1053962166686400598) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 7969849198544423469064) (lf 3162439) (lf 3162439))) (node (node (lf 83418980840616371454885892) (lf 8043699236229295472668) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 1117009263874179130) (lf 12416639157) (lf 12416639157)) (node (lf 16711999717) (lf 1130496974085505032) (lf 16711999717) (lf 16711999717)) (node (lf 3359091) (lf 828753601236353050) (lf 3359091) (lf 3359091))) (node (node (lf 1269787) (lf 1116991671687921716) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 981890277923536960) (lf 46734143692867) (lf 46734143692867)) (node (lf 9224480056518695862450) (lf 138001058578458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026926274868150283) (lf 972885277557702724) (lf 1026926274868150283) (lf 1026926274868150283))) (node (node (lf 12013887651) (lf 8634103146174271488052) (lf 12013887651) (lf 12013887651)) (node (lf 14698586323) (lf 1080987063388209224) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 1103500667773452336) (lf 3260681) (lf 3260681)) (lf 1026904284635545624))) (node (node (node (lf 10201669764) (lf 7527091322972686172188) (lf 10201669764) (lf 10201669764)) (node (lf 1450033) (lf 8486529194683838267446) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 1117021358502264918) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 666609718046916620) (lf 3457357) (lf 3457357))) (node (node (lf 6641530511650192507012) (lf 1026906483659030556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 1035951066443415610) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 137454793089250) (lf 137997836992520) (lf 137454793089250) (lf 137454793089250)) (node (lf 3359103) (lf 7969786163542802956324) (lf 3359103) (lf 3359103))) (node (node (lf 18143888187405) (lf 98961818452020) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114800375) (lf 134703328296992) (lf 17114800375) (lf 17114800375)) (lf 1144040757645852683)) (node (node (lf 12148056197) (lf 918834384642457654) (lf 12148056197) (lf 12148056197)) (node (lf 9003002018649834406036) (lf 1144046255204073544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 16845832302) (lf 3195157) (lf 3195157)) (lf 9150449835259330035736)))) (node (node (node (node (lf 548875) (lf 8855392002071987912728) (lf 548875) (lf 548875)) (node (lf 1368229) (lf 8855301946572114755638) (lf 1368229) (lf 1368229)) (node (lf 53332287348761) (lf 981901273039814740) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 5460866824533992112136) (lf 3195173) (lf 3195173))) (node (node (lf 3288473609) (lf 1080949679992553500) (lf 3288473609) (lf 3288473609)) (node (lf 819754100241744018) (lf 1035933474257109050) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6778806339) (lf 9371981940512506298464) (lf 6778806339) (lf 6778806339)) (node (lf 3375457) (lf 828753600833699860) (lf 3375457) (lf 3375457))) (node (node (lf 12215050386) (lf 8855491083462813499420) (lf 12215050386) (lf 12215050386)) (node (lf 96111964126363120197550110) (lf 918839882200711232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826438324271) (lf 138001058529300) (lf 69826438324271) (lf 69826438324271)) (node (lf 98960878764043) (lf 101166881488944) (lf 98960878764043) (lf 98960878764043))) (node (node (lf 6375596055) (lf 8412670159695316156468) (lf 6375596055) (lf 6375596055)) (node (lf 12175328511995280900106) (lf 1080976068271767624) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2007277) (lf 1103478676869480486) (lf 2007277) (lf 2007277)) (lf 7527082313574408159256))) (node (node (node (lf 4630585349) (lf 9371954879332323426328) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 8412634131997808754742) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 136904298930389) (lf 9150611997831264501844) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408183) (lf 828759097586614280) (lf 3408183) (lf 3408183))) (node (node (lf 14161240211) (lf 954848888547246108) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 954875276826345530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195719848296484) (lf 9372063010803357253738) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 828759098526138390) (lf 3391851) (lf 3391851))) (node (node (lf 119307280507029) (lf 9371765743541136310324) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567416) (lf 8486421113790339317824) (lf 12953567416) (lf 12953567416)) (node (lf 2007251) (lf 134702523662358) (lf 2007251) (lf 2007251)) (node (lf 125351036928011) (lf 107764488454212) (lf 125351036928011) (lf 125351036928011))) (node (node (lf 1335331) (lf 8486484157588052852788) (lf 1335331) (lf 1335331)) (node (lf 1062970472097415308) (lf 128649974693960) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3252619) (lf 1130507971483648042) (lf 3252619) (lf 3252619)) (lf 8412535036313332006936))) (node (node (node (lf 13221798021) (lf 810733700605444124) (lf 13221798021) (lf 13221798021)) (node (lf 129753781928076) (lf 1080963973643943990) (lf 129753781928076) (lf 129753781928076)) (node (lf 137453719216338) (lf 1035951066443415638) (lf 137453719216338) (lf 137453719216338)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511))) (node (node (lf 99516339626131) (lf 8855355975473992138780) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 126450683002938) (lf 12416639129) (lf 12416639129)) (node (lf 16712081637) (lf 138001058430984) (lf 16712081637) (lf 16712081637)) (node (lf 3506547) (lf 101166210138144) (lf 3506547) (lf 3506547))) (node (node (lf 10470252690) (lf 7822284277342989189172) (lf 10470252690) (lf 10470252690)) (node (lf 55530505183301) (lf 1053947873035206720) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007221) (lf 137999044821018) (lf 2007221) (lf 2007221)) (node (lf 1053947873035026443) (lf 118754638495814) (lf 1053947873035026443) (lf 1053947873035026443))) (node (node (lf 55528894275589) (lf 8634112153373526245428) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698569875) (lf 1053967664244621384) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 138000521347120) (lf 3195149) (lf 3195149)) (lf 1116976278525132824))) (node (node (node (lf 614411) (lf 8412535038512355262492) (lf 614411) (lf 614411)) (node (lf 1369155862660497424) (lf 9371972910223507357750) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332690001951) (lf 1144050653250650198) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424597) (lf 7969732107153134878732) (lf 3424597) (lf 3424597))) (node (node (lf 7822230220957683957892) (lf 1116978477548617756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 1144037459110920250) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906726093) (lf 1103472078054785036) (lf 15906726093) (lf 15906726093)) (node (lf 3473791) (lf 7969849213937586257956) (lf 3473791) (lf 3473791))) (node (node (lf 86322065875085) (lf 1035926877187407924) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 9371972915721065496640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114783927) (lf 16845094944) (lf 17114783927) (lf 17114783927)) (lf 7084252369413516525592)) (node (node (lf 15369412773) (lf 1008906378532044854) (lf 15369412773) (lf 15369412773)) (node (lf 52232775721043) (lf 9150539935839179931724) (lf 52232775721043) (lf 52232775721043)) (node (lf 3211543) (lf 138001460740158) (lf 3211543) (lf 3211543)) (lf 83568655663128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857857560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 954863182198407222) (lf 12416508041) (lf 12416508041)) (node (lf 53332287332425) (lf 1053958868151484500) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 666607513789169672) (lf 3211559) (lf 3211559))) (node (node (lf 1812111379) (lf 7527136358968959959068) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 1144019866924613690) (lf 3557072917) (lf 3557072917)) (node (lf 15369789635) (lf 8634112179761805312100) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 101165002440724) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346069) (lf 819754092120686644) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886466742) (lf 1008911876090298432) (lf 12886466742) (lf 12886466742)) (node (lf 202317723713584) (lf 1130522263658627092) (lf 202317723713584) (lf 202317723713584)) (node (lf 1035926877187244043) (lf 7969849220534656024624) (lf 1035926877187244043) (lf 1035926877187244043))) (node (node (lf 35736342732825) (lf 9150539922645040398388) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336231399437) (lf 981901273039798344) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089087) (lf 1103486373450989606) (lf 2089087) (lf 2089087)) (lf 8264952076524132401176))) (node (node (node (lf 2483200005) (lf 9371972893730832941080) (lf 2483200005) (lf 2483200005)) (node (lf 15771984035) (lf 9150503894947532996662) (lf 15771984035) (lf 15771984035)) (node (lf 136354476007636) (lf 9150621005030519259220) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277117) (lf 882806691161735176) (lf 3277117) (lf 3277117))) (node (node (lf 29139004497941) (lf 1026906483658915868) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 1035940071326974010) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003074083391570215076) (lf 1103464381204840456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260783) (lf 101165136658454) (lf 3260783) (lf 3260783))) (node (node (lf 119307280490633) (lf 954862082686664756) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 954868679890862144) (lf 5033730115) (lf 5033730115)) (node (lf 2023635) (lf 134700241502230) (lf 2023635) (lf 2023635)) (node (lf 105557948629003) (lf 118759604600920) (lf 105557948629003) (lf 105557948629003))) (node (node (lf 2886000675) (lf 9371927873127721943092) (lf 2886000675) (lf 2886000675)) (node (lf 16175079629) (lf 1008926169741606984) (lf 16175079629) (lf 16175079629)) (node (lf 3449251) (lf 138000118693930) (lf 3449251) (lf 3449251)) (lf 9371765728147973521432))) (node (node (node (lf 319495) (lf 8486313007608072929308) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 9150566945342316298294) (lf 4228259887) (lf 4228259887)) (node (lf 14832853205) (lf 1035953265466703958) (lf 14832853205) (lf 14832853205)) (node (lf 3490121) (lf 6272559594774731063308) (lf 3490121) (lf 3490121))) (node (node (lf 117108525703317) (lf 8265096193911231774748) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 139646433148986) (lf 106115288703129) (lf 106115288703129)) (node (lf 136355549855972) (lf 134699301781512) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424633) (lf 12348604448) (lf 3424633) (lf 3424633))) (node (node (lf 14631002258) (lf 8412580087702768582708) (lf 14631002258) (lf 14631002258)) (node (lf 55531042086981) (lf 8412697187890150195264) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121147479) (lf 134701314785312) (lf 8121147479) (lf 8121147479)) (lf 126450683002891)) (node (node (lf 1315106070263537668) (lf 8855491096656953032756) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1531272257522516036) (lf 1053968763756265544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326221) (lf 16443179078) (lf 3326221) (lf 3326221)) (lf 7822284261949826400280))) (node (node (node (lf 9887797105876965343236) (lf 9150404801462079504412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174817457) (lf 9150639002936354357302) (lf 16174817457) (lf 16174817457)) (node (lf 12913288357932669026334) (lf 9150612001129799385178) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3408215) (lf 101164465569804) (lf 3408215) (lf 3408215))) (node (node (lf 47830433718291) (lf 8412724189696705167388) (lf 47830433718291) (lf 47830433718291)) (node (lf 483357) (lf 1117018059967332410) (lf 483357) (lf 483357)) (node (lf 1974509) (lf 1103500665357533196) (lf 1974509) (lf 1974509)) (node (lf 810733698323546119) (lf 7969786164642314584102) (lf 810733698323546119) (lf 810733698323546119))) (node (node (lf 120956816408724) (lf 1144013269854912564) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027736542807803314182) (lf 8855491103254022799424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 206716307161176) (lf 1103478676735262756) (lf 206716307161176) (lf 206716307161176)) (lf 8043483061248158040088)) (node (node (lf 56628540137507) (lf 1080963973643714614) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 134703328510020) (lf 3490073) (lf 3490073)) (lf 1080947480969412632)))) (node (node (node (node (lf 1335443) (lf 1116976278525362200) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1026920777310076982) (lf 12416491657) (lf 12416491657)) (node (lf 48933972287513) (lf 8265123246295321624660) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 828744803935240200) (lf 3195179) (lf 3195179))) (node (node (lf 5570224147) (lf 8265006121918684200988) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 119852807815226) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 101165002768404) (lf 3424613) (lf 3424613))) (node (node (lf 18143619751945) (lf 7822239241346715402292) (lf 18143619751945) (lf 18143619751945)) (node (lf 17047216310) (lf 1080969471201968192) (lf 17047216310) (lf 17047216310)) (node (lf 974947) (lf 134700240994326) (lf 974947) (lf 974947)) (node (lf 100059450884103) (lf 104465953243198) (lf 100059450884103) (lf 100059450884103))) (node (node (lf 53330676293661) (lf 1026919677798563892) (lf 53330676293661) (lf 53330676293661)) (node (lf 1495237412451287052) (lf 1053958868151468104) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884563509310) (lf 137999849963558) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8855247886883911794712))) (node (node (node (lf 10000343173) (lf 9150666008041444212760) (lf 10000343173) (lf 10000343173)) (node (lf 11476967565) (lf 8634031089679745056822) (lf 11476967565) (lf 11476967565)) (node (lf 136354476007576) (lf 9371999948313946046548) (lf 136354476007576) (lf 136354476007576)) (node (lf 3547567) (lf 101164197330952) (lf 3547567) (lf 3547567))) (node (node (lf 46732801155093) (lf 1116978477548503068) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 116554004594746) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400242012121219110) (lf 137997836353544) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408241) (lf 101165136986134) (lf 3408241) (lf 3408241))) (node (node (lf 972878684850667668) (lf 1026919677798334516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15235326147) (lf 8634031095177303195712) (lf 15235326147) (lf 15235326147)) (node (lf 2056371) (lf 1130493676758532122) (lf 2056371) (lf 2056371)) (node (lf 954868679756480523) (lf 7969876249829001691198) (lf 954868679756480523) (lf 954868679756480523))) (node (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 1117012562409111624) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 1130507971886301232) (lf 3383707) (lf 3383707)) (lf 954846689523875864))) (node (node (node (lf 40133852274697) (lf 9371756723147742019612) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 8634085132875273601078) (lf 7449468971) (lf 7449468971)) (node (lf 15101305037) (lf 1144039658134208598) (lf 15101305037) (lf 15101305037)) (node (lf 3342667) (lf 7231790286609372577804) (lf 3342667) (lf 3342667))) (node (node (lf 99516339626117) (lf 8855392004271011168284) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 1080983764853276730) (lf 12953526425) (lf 12953526425)) (node (lf 1630363545429098570) (lf 1130522262853320712) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 972885277557686304) (lf 3539321) (lf 3539321))) (node (node (lf 2214830107) (lf 9150449850652492824628) (lf 2214830107) (lf 2214830107)) (node (lf 125908377182403) (lf 8486511185782886891584) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523800631) (lf 138000520839200) (lf 8523800631) (lf 8523800631)) (lf 1144039658134208519)) (node (node (lf 12148056227) (lf 9372026952319524274228) (lf 12148056227) (lf 12148056227)) (node (lf 117112149942421) (lf 1080992560946430024) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 138003206307928) (lf 3260687) (lf 3260687)) (lf 8412580072309605793816))) (node (node (node (lf 13758603405) (lf 918820090991296540) (lf 13758603405) (lf 13758603405)) (node (lf 3959873587) (lf 9372062982216054931510) (lf 3959873587) (lf 3959873587)) (node (lf 193520556818520) (lf 9371981937213971415130) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277145) (lf 7969876222341210996748) (lf 3277145) (lf 3277145))) (node (node (lf 84022336846697872777953286) (lf 9150593952646429409308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1423172670513905692) (lf 1117019159478976570) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 62129856929895) (lf 137998641659924) (lf 62129856929895) (lf 62129856929895)) (node (lf 954848888546885639) (lf 972878685722574886) (lf 954848888546885639) (lf 954848888546885639))) (node (node (lf 2214846491) (lf 8265060178308352278580) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 9372026958916594040896) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130777) (lf 1103489671851704356) (lf 16712130777) (lf 16712130777)) (lf 8633778871607937433624)) (node (node (lf 10847144912192639614982) (lf 7527136373262611120182) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215052822) (lf 9150611993433217990732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293467) (lf 16845094982) (lf 3293467) (lf 3293467)) (lf 918817892639277080))))) (node (node (node (node (node (lf 155653) (lf 8412670144302153367576) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 8412580088802280210486) (lf 126456052375714) (lf 126456052375714)) (node (lf 48934106603545) (lf 8855491109851092566092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244321) (lf 134704670687320) (lf 3244321) (lf 3244321))) (node (node (lf 2214731789) (lf 1026906483658801180) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 981890277923356730) (lf 12148170899) (lf 12148170899)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 101165002129428) (lf 3490139) (lf 3490139))) (node (node (lf 10201784466) (lf 8634112140179386712092) (lf 10201784466) (lf 10201784466)) (node (lf 69823216705591) (lf 1117024657037197370) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826572574767) (lf 1103478675661520916) (lf 69826572574767) (lf 69826572574767)) (node (lf 1053928081825431559) (lf 855775196047982630) (lf 1053928081825431559) (lf 1053928081825431559))) (node (node (lf 4228112411) (lf 9371864822732938641460) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1026932871938015304) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056411) (lf 134701181157412) (lf 2056411) (lf 2056411)) (lf 810731499703140376))) (node (node (node (lf 872488965) (lf 8486511163792654336024) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 1144014369366540342) (lf 1515657) (lf 1515657)) (node (lf 66526426767385) (lf 9150593983432754987092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 828752500516749320) (lf 3309873) (lf 3309873))) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 131948912115770) (lf 34638307581975) (lf 34638307581975)) (node (lf 195719848542276) (lf 9150666050922397696102) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 7969732112650693017622) (lf 3424615) (lf 3424615))) (node (node (lf 10330573011789929414664) (lf 8633895980591412068404) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362477601) (lf 8043699256020504772672) (lf 4362477601) (lf 4362477601)) (node (lf 1666396739890462770) (lf 1130496975025029142) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 105557411708935) (lf 107764488159300) (lf 105557411708935) (lf 105557411708935))) (node (node (lf 87045020344130017658339344) (lf 1144013269855027252) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14832738445) (lf 123151745466440) (lf 14832738445) (lf 14832738445)) (node (lf 3162371) (lf 134701315375142) (lf 3162371) (lf 3162371)) (lf 819738699897421848))) (node (node (node (lf 13221601413) (lf 810733699665920028) (lf 13221601413) (lf 13221601413)) (node (lf 96768433094796) (lf 1026920777310191670) (lf 96768433094796) (lf 96768433094796)) (node (lf 1558297154224275482) (lf 1117012562409111638) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 7969876220142187741192) (lf 3211591) (lf 3211591))) (node (node (lf 86321931657363) (lf 8412634117704157593628) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 1144030862041055290) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 1103478674856214536) (lf 1892581) (lf 1892581)) (node (lf 3391859) (lf 882806692369694746) (lf 3391859) (lf 3391859))) (node (node (lf 50031738724379) (lf 1144013269854797876) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530236715075) (lf 1008911876090413120) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040053) (lf 1130507970409906202) (lf 2040053) (lf 2040053)) (node (lf 1035933474257108999) (lf 972885277960503364) (lf 1035933474257108999) (lf 1035933474257108999))) (node (node (lf 15235113123) (lf 8855464075059188760628) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 1117015860944044104) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 134701986332720) (lf 3293449) (lf 3293449)) (lf 1035911484024504344))) (node (node (node (lf 106507) (lf 7822239228152575868956) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 8634103147273783115830) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690034775) (lf 1144042956669141078) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490125) (lf 828744804203675660) (lf 3490125) (lf 3490125))) (node (node (lf 7822122132367603810436) (lf 1035913683047989276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341787) (lf 1053965465221333050) (lf 4228341787) (lf 4228341787)) (node (lf 1126029664987136170) (lf 1130488178260787212) (lf 1126029664987136170) (lf 1126029664987136170)) (node (lf 3383707) (lf 972878685588357156) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 981883680853655604) (lf 2214830101) (lf 2214830101)) (node (lf 1026937276964839618) (lf 8486529200181396406336) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712130791) (lf 16844898336) (lf 16712130791) (lf 16712130791)) (lf 6641530511643681980440)) (node (node (lf 15369412773) (lf 954863182198292534) (lf 15369412773) (lf 15369412773)) (node (lf 9002984002601856041108) (lf 1144050653250650184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 1103489673596534846) (lf 3227925) (lf 3227925)) (lf 9371810764144247308312)))) (node (node (node (node (lf 286739) (lf 9150539907251877609496) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 9150449851752004452406) (lf 12416589991) (lf 12416589991)) (node (lf 66526426882121) (lf 1008922871206690900) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227941) (lf 828739306377019400) (lf 3227941) (lf 3227941))) (node (node (lf 3288604689) (lf 1116978477548388380) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1053947873035026490) (lf 1482805) (lf 1482805)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 828759098391920660) (lf 3408225) (lf 3408225))) (node (node (lf 1253401) (lf 9150638988642703196188) (lf 1253401) (lf 1253401)) (node (lf 96114251527134608856825886) (lf 954868679756546112) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13503584176538450182190) (lf 1103486372243030036) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 918833285130780683) (lf 972878686393663536) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 6375858207) (lf 8486457135990288580660) (lf 6375858207) (lf 6375858207)) (node (lf 12175328519691929477130) (lf 1117004865827602504) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2007261) (lf 1130500274633703462) (lf 2007261) (lf 2007261)) (lf 7822230218754297856024))) (node (node (node (lf 1409392645) (lf 8486529178191163850776) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 8486421108292781178934) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709622493337) (lf 9371972926716181774420) (lf 123709622493337) (lf 123709622493337)) (node (lf 3424567) (lf 7010555456314998652936) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 85767678918684) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 112155958018106) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789637) (lf 9372063014101892137072) (lf 15369789637) (lf 15369789637)) (node (lf 3441003) (lf 7969786155846221561878) (lf 3441003) (lf 3441003))) (node (node (lf 101715094462601) (lf 864790088797077556) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953567408) (lf 8633995066380284166208) (lf 12953567408) (lf 12953567408)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219)) (node (lf 126450682773515) (lf 118759604551750) (lf 126450682773515) (lf 126450682773515))) (node (node (lf 2617548835) (lf 8634058110177997701172) (lf 2617548835) (lf 2617548835)) (node (lf 1843405) (lf 131948912230472) (lf 1843405) (lf 1843405)) (node (lf 3260675) (lf 138000118366250) (lf 3260675) (lf 3260675)) (lf 8486322012608304431128))) (node (node (node (lf 7231862348606289805445) (lf 8043591149838238384156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129754184581260) (lf 1116992771199778870) (lf 129754184581260) (lf 129754184581260)) (node (lf 137453719216282) (lf 1080987063388209238) (lf 137453719216282) (lf 137453719216282)) (node (lf 3342663) (lf 666609712812425228) (lf 3342663) (lf 3342663))) (node (node (lf 117108525670547) (lf 9150503880653881835548) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 128649974693946) (lf 16711622839) (lf 16711622839)) (node (lf 1974501) (lf 1103486371437723656) (lf 1974501) (lf 1974501)) (node (lf 3252619) (lf 91264163037216) (lf 3252619) (lf 3252619))) (node (node (lf 119857237680274) (lf 864790090273521716) (lf 119857237680274) (lf 119857237680274)) (node (lf 42336097181701) (lf 1080969471202082880) (lf 42336097181701) (lf 42336097181701)) (node (lf 2023543) (lf 137999044952090) (lf 2023543) (lf 2023543)) (lf 126450682888203)) (node (node (lf 1315079680977813508) (lf 8855473082258443518004) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981901281160872082) (lf 1080989262411497544) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 138001461477438) (lf 3244301) (lf 3244301)) (lf 1143997876692008984))) (node (node (node (lf 1155085) (lf 8486322014807327686684) (lf 1155085) (lf 1155085)) (node (lf 1581233) (lf 8634112154473037873206) (lf 1581233) (lf 1581233)) (node (lf 69825498701855) (lf 8412724223781565628506) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473749) (lf 828753600296828940) (lf 3473749) (lf 3473749))) (node (node (lf 7822230220957885309060) (lf 8412697168098940895260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834533905444192282) (lf 1035953265466703930) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1941739) (lf 134702523580428) (lf 1941739) (lf 1941739)) (node (lf 3506559) (lf 855774096536354852) (lf 3506559) (lf 3506559))) (node (node (lf 121506572230797) (lf 1053941275965325364) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276964839556) (lf 8634112159970596012096) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577781943) (lf 16845226016) (lf 16577781943) (lf 16577781943)) (lf 702645109585575960)) (node (node (lf 15369281669) (lf 1026920777309962294) (lf 15369281669) (lf 15369281669)) (node (lf 52232775721031) (lf 1026932871938097228) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 138001460871230) (lf 3227927) (lf 3227927)) (lf 1008889885857742872)))) (node (node (node (node (lf 1204357) (lf 1026904284635775000) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 100061330079798) (lf 1515687) (lf 1515687)) (node (lf 66526963769429) (lf 1080980466318360660) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 828743704423596040) (lf 3227943) (lf 3227943))) (node (node (lf 3422724115) (lf 7822284264148849655836) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 112155286896698) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789603) (lf 8855473108646722584676) (lf 15369789603) (lf 15369789603)) (node (lf 3539297) (lf 101165002473492) (lf 3539297) (lf 3539297))) (node (node (lf 18143619768329) (lf 7084369478396991160372) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650863194294) (lf 1026926274868215872) (lf 139650863194294) (lf 139650863194294)) (node (lf 24696987696) (lf 134700107284500) (lf 24696987696) (lf 24696987696)) (node (lf 1053941275965161479) (lf 855780693606121520) (lf 1053941275965161479) (lf 1053941275965161479))) (node (node (lf 53328528777241) (lf 9371900851529957670964) (lf 53328528777241) (lf 53328528777241)) (node (lf 182524098199620) (lf 1008922871206674504) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438225983) (lf 1130507971215212582) (lf 69826438225983) (lf 69826438225983)) (lf 8412526029114077249560))) (node (node (node (lf 4630683653) (lf 8634112137980363456536) (lf 4630683653) (lf 4630683653)) (node (lf 15704875170) (lf 954863182332723254) (lf 15704875170) (lf 15704875170)) (node (lf 123159866671256) (lf 9371981933915436531796) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277119) (lf 101164197134344) (lf 3277119) (lf 3277119))) (node (node (lf 46731190542357) (lf 1035913683047874588) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1053954470104891450) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 101165136691222) (lf 3285391) (lf 3285391))) (node (node (lf 119309428007061) (lf 98961818337332) (lf 119309428007061) (lf 119309428007061)) (node (lf 5570601027) (lf 8265096213702441074752) (lf 5570601027) (lf 5570601027)) (node (lf 2023603) (lf 137998776385558) (lf 2023603) (lf 2023603)) (node (lf 918839882200645639) (lf 118759604731992) (lf 918839882200645639) (lf 918839882200645639))) (node (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 16107962572) (lf 1026940568519524424) (lf 16107962572) (lf 16107962572)) (node (lf 3482023) (lf 134702523875376) (lf 3482023) (lf 3482023)) (lf 864774695634288664))) (node (node (node (lf 581639) (lf 8633886960198017777692) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 9371927874227233570870) (lf 7449485359) (lf 7449485359)) (node (lf 14832853197) (lf 1053967664244621398) (lf 14832853197) (lf 14832853197)) (node (lf 3162443) (lf 6493920523659648335884) (lf 3162443) (lf 3162443))) (node (node (lf 99516071190661) (lf 8412670146501176623132) (lf 99516071190661) (lf 99516071190661)) (node (lf 136902151184565) (lf 1026940568519524410) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925227) (lf 137997836664840) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 118759604551712) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 8486367063997741006900) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8855419045659984740416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121147447) (lf 137999849668640) (lf 8121147447) (lf 8121147447)) (lf 1035947767908483083)) (node (node (lf 1351843) (lf 9150639001836842729524) (lf 1351843) (lf 1351843)) (node (lf 1531272257522515988) (lf 1080990361923141704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162383) (lf 16845832262) (lf 3162383) (lf 3162383)) (lf 864774697110732824))) (node (node (node (lf 9887797112474035109892) (lf 9371765730346996776988) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 9371999931821271629878) (lf 1466419) (lf 1466419)) (node (lf 12913288357382577635358) (lf 9371972930014716657754) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3424599) (lf 972878683977744396) (lf 3424599) (lf 3424599))) (node (node (lf 30238650343447) (lf 8486511165991677591580) (lf 30238650343447) (lf 30238650343447)) (node (lf 532533) (lf 1144039658134208570) (lf 532533) (lf 532533)) (node (lf 15906676941) (lf 134699570413580) (lf 15906676941) (lf 15906676941)) (node (lf 85765799510023) (lf 882806693175001126) (lf 85765799510023) (lf 85765799510023))) (node (node (lf 120956816408716) (lf 7822338320538517733428) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504384708614) (lf 9150639008433912496192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 25233924214) (lf 1130500274499485732) (lf 25233924214) (lf 25233924214)) (lf 8264843990133075312664)) (node (node (lf 56628540203047) (lf 1116992771199549494) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151174) (lf 9371927886321861476428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 134703328641092) (lf 3195163) (lf 3195163)) (lf 1116976278525247512)))) (node (node (node (node (lf 1597587) (lf 1143997876692238360) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 1035927976699035702) (lf 1515685) (lf 1515685)) (node (lf 66526426865689) (lf 9150566961834990714964) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260715) (lf 7010438362724686807048) (lf 3260715) (lf 3260715))) (node (node (lf 10134659219) (lf 8412580074508629049372) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 123151745351738) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15772442819) (lf 9371999957110039068772) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 7969876226739257507860) (lf 3457381) (lf 3457381))) (node (node (lf 48930482233365) (lf 819754093999734836) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581121) (lf 1116998268757803072) (lf 1581121) (lf 1581121)) (node (lf 974931) (lf 137998775877654) (lf 974931) (lf 974931)) (node (lf 100059450884107) (lf 972881985465417790) (lf 100059450884107) (lf 100059450884107))) (node (node (lf 35736342700049) (lf 1035926877187522612) (lf 35736342700049) (lf 35736342700049)) (node (lf 182524098150412) (lf 1080980466318344264) (lf 182524098150412) (lf 182524098150412)) (node (lf 17114808566) (lf 1103500667102363686) (lf 17114808566) (lf 17114808566)) (lf 9150395792063801491480))) (node (node (node (lf 11074084997) (lf 9372062965723380514840) (lf 11074084997) (lf 11074084997)) (node (lf 15906201741) (lf 8855392018564662329398) (lf 15906201741) (lf 15906201741)) (node (lf 1117015867454554264) (lf 9372026969911710318676) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195205) (lf 101164197462024) (lf 3195205) (lf 3195205))) (node (node (lf 46732801187861) (lf 1144000075715379228) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1008922871206674490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400238163494748198) (lf 1103472077786349576) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441009) (lf 7231979443291280621590) (lf 3441009) (lf 3441009))) (node (node (lf 7969822186296669536392) (lf 1035926877187293236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 124258908405955) (lf 8855392024062220468288) (lf 124258908405955) (lf 124258908405955)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795)) (node (lf 105558888153099) (lf 972881979022819390) (lf 105558888153099) (lf 105558888153099))) (node (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 1144034160575987784) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 1103489672657010736) (lf 3178761) (lf 3178761)) (lf 83568655548440))) (node (node (node (lf 9739988966106397196292) (lf 819740897981153308) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 8855446061760190873654) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 1053968763756265558) (lf 15101304989) (lf 15101304989)) (node (lf 3375437) (lf 666609715362562060) (lf 3375437) (lf 3375437))) (node (node (lf 117108525670533) (lf 9150539909450900865052) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 1117012562409111610) (lf 16711688377) (lf 16711688377)) (node (lf 1630363545429098538) (lf 134699301978120) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 118753161953312) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 9371810779537410097204) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 8634085138372831739968) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798679) (lf 16443179040) (lf 7986798679) (lf 7986798679)) (lf 1053968763756265483)) (node (node (lf 125906229436579) (lf 9372062981116543303732) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311307415701) (lf 1117021358502264904) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 16443179102) (lf 3293455) (lf 3293455)) (lf 8486367048604578218008))) (node (node (node (lf 112160656171140) (lf 954848888547131420) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691405347) (lf 105557948629050) (lf 3691405347) (lf 3691405347)) (node (lf 1585320401457315872) (lf 9150639022727563657306) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359067) (lf 675621310113693716) (lf 3359067) (lf 3359067))) (node (node (lf 84023517438318590189256710) (lf 9371954881531346681884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1144040757645852730) (lf 1564735) (lf 1564735)) (node (lf 69826572574827) (lf 1103472078591655956) (lf 69826572574827) (lf 69826572574827)) (node (lf 954848888546885643) (lf 101166210596902) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 2214846487) (lf 8412634130898297126964) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 9372062987713613070400) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711884985) (lf 134701180829732) (lf 16711884985) (lf 16711884985)) (lf 8855139800492854706200)) (node (node (lf 10847144912193109417990) (lf 7822284278442500816950) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1777753) (lf 9371972922318135263308) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 16845226054) (lf 3326235) (lf 3326235)) (lf 8412634115505134338072))))) (node (node (node (node (node (lf 286725) (lf 8486457120597125791768) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 8486367065097252634678) (lf 12416508069) (lf 12416508069)) (node (lf 53332287348809) (lf 9371999943915899535436) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 16442572894) (lf 3277089) (lf 3277089))) (node (node (lf 3288473613) (lf 1035913683047759900) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1008911876090232890) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 9150612004428334268512) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 972858889278324756) (lf 3277151) (lf 3277151))) (node (node (lf 100065759912082) (lf 8855473069064303984668) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823216672815) (lf 1144046255204073530) (lf 69823216672815) (lf 69823216672815)) (node (lf 69826438324327) (lf 1130500273425743892) (lf 69826438324327) (lf 69826438324327)) (node (lf 98959939239947) (lf 7969876236634862157862) (lf 98959939239947) (lf 98959939239947))) (node (node (lf 6375596059) (lf 954862082821095476) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 1035940071326974024) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056429) (lf 137999716040740) (lf 2056429) (lf 2056429)) (lf 7084360455804573614104))) (node (node (node (lf 1409359877) (lf 8634085116382599184408) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 7822338321638029361206) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 103971162662587912732344344) (lf 9371954912317672259668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3391797) (lf 7231862342004387381256) (lf 3391797) (lf 3391797))) (node (node (lf 14161207443) (lf 9371810766343270563868) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 136347495497786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 195719848542244) (lf 9372063008604333998182) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383))) (node (node (lf 84122774184073) (lf 8855256909476329340980) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691389105) (lf 8265060184905422045248) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023669) (lf 1103478675795738646) (lf 2023669) (lf 2023669)) (node (lf 105557411708939) (lf 972885284000301124) (lf 105557411708939) (lf 105557411708939))) (node (node (lf 87046200935750735069642768) (lf 8265123228703135580212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15906480269) (lf 125351037157448) (lf 15906480269) (lf 15906480269)) (node (lf 3187075) (lf 137999850258470) (lf 3187075) (lf 3187075)) (lf 7822239225953552613400))) (node (node (node (lf 11074183301) (lf 7527082315773431414812) (lf 11074183301) (lf 11074183301)) (node (lf 129754184630436) (lf 1035927976699150390) (lf 129754184630436) (lf 129754184630436)) (node (lf 1558297154224209946) (lf 1144034160575987798) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 972852292611670024) (lf 3227975) (lf 3227975))) (node (node (lf 99516071190675) (lf 8486421093999130017820) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 123151745466426) (lf 106115288719513) (lf 106115288719513)) (node (lf 1974503) (lf 1130500272620437512) (lf 1974503) (lf 1974503)) (node (lf 3424627) (lf 972878684917268506) (lf 3424627) (lf 3424627))) (node (node (lf 85232590831888008332066826) (lf 864790089333997620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 1026926274868330560) (lf 55531042021443) (lf 55531042021443)) (node (lf 2007269) (lf 137999044624410) (lf 2007269) (lf 2007269)) (node (lf 1035933474257109003) (lf 972885279034245188) (lf 1035933474257109003) (lf 1035933474257109003))) (node (node (lf 8338730055520019054755) (lf 9150611980239078457396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916691) (lf 1144037459110920264) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 138000521216048) (lf 3326217) (lf 3326217)) (lf 1053925882802421784))) (node (node (node (lf 221195) (lf 819740899860201500) (lf 221195) (lf 221195)) (node (lf 1369129474381430800) (lf 8855464076158700388406) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 69825498701915) (lf 1117024657037197398) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 828747003226963980) (lf 3375445) (lf 3375445))) (node (node (lf 7822230220957885309074) (lf 1053928081825906716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959775259) (lf 1080987063388209210) (lf 3959775259) (lf 3959775259)) (node (lf 16175177963) (lf 134699569905676) (lf 16175177963) (lf 16175177963)) (node (lf 3408255) (lf 101166076510244) (lf 3408255) (lf 3408255))) (node (node (lf 2214830093) (lf 1008905279020531764) (lf 2214830093) (lf 2214830093)) (node (lf 954875284410613892) (lf 8634103152771341254720) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712130743) (lf 16844931104) (lf 16712130743) (lf 16712130743)) (lf 6715317487938654404632)) (node (node (lf 15369281669) (lf 100061329965110) (lf 15369281669) (lf 15369281669)) (node (lf 9003002017000365523092) (lf 954875276960628812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 138001460543550) (lf 3277077) (lf 3277077)) (lf 918817891968155672)))) (node (node (node (node (lf 548883) (lf 9371900836136794882072) (lf 548883) (lf 548883)) (node (lf 11879637129) (lf 9371810780636921724982) (lf 11879637129) (lf 11879637129)) (node (lf 48934106505241) (lf 1026937269984608340) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309861) (lf 7969624018563054534664) (lf 3309861) (lf 3309861))) (node (node (lf 1204243) (lf 1144000075715264540) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 1080969471201902650) (lf 3557187621) (lf 3557187621)) (node (lf 7181459523) (lf 9150666047623862812768) (lf 7181459523) (lf 7181459523)) (node (lf 3440993) (lf 855785094202769428) (lf 3440993) (lf 3440993))) (node (node (lf 18143619768341) (lf 9371999917527620468764) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251527134608588390430) (lf 105558888218688) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1974385) (lf 1130507970007253012) (lf 1974385) (lf 1974385)) (node (lf 98961818288135) (lf 101166881816624) (lf 98961818288135) (lf 98961818288135))) (node (node (lf 53328528793625) (lf 8634031088580233429044) (lf 53328528793625) (lf 53328528793625)) (node (lf 12175328519691862294538) (lf 1144026463994478664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941725) (lf 134702523793446) (lf 1941725) (lf 1941725)) (lf 810731501582188568))) (node (node (node (lf 2483134469) (lf 8634103130781108699160) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380318601226) (lf 8633995060882726027318) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 136903762026649) (lf 8634112170965712289876) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522871) (lf 7969786148149640167432) (lf 3522871) (lf 3522871))) (node (node (lf 29138736029715) (lf 981870486714122268) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015777091735) (lf 981896874993221690) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906676933) (lf 1103458883646619656) (lf 15906676933) (lf 15906676933)) (node (lf 3457387) (lf 855785094336987158) (lf 3457387) (lf 3457387))) (node (node (lf 119307280507017) (lf 98960878813236) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953518256) (lf 8855355995265201438784) (lf 12953518256) (lf 12953518256)) (node (lf 2056439) (lf 137998776188950) (lf 2056439) (lf 2056439)) (node (lf 136347495383051) (lf 12348801094) (lf 136347495383051) (lf 136347495383051))) (node (node (lf 2885984291) (lf 8855419039062914973748) (lf 2885984291) (lf 2885984291)) (node (lf 1974477) (lf 136347495612488) (lf 1974477) (lf 1974477)) (node (lf 3293443) (lf 138000118399018) (lf 3293443) (lf 3293443)) (lf 8633895965198249279512))) (node (node (node (lf 73735) (lf 8264952078723155656732) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1144014369366655030) (lf 3288719403) (lf 3288719403)) (node (lf 1126020867820241050) (lf 1117015860944044118) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408201) (lf 6051198665889813790732) (lf 3408201) (lf 3408201))) (node (node (lf 117110136283283) (lf 9371864809538799108124) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297241) (lf 131948912230458) (lf 136901614297241) (lf 136901614297241)) (node (lf 2040037) (lf 1130507969201946632) (lf 2040037) (lf 2040037)) (node (lf 3375481) (lf 104465953177632) (lf 3375481) (lf 3375481))) (node (node (lf 14631010459) (lf 8043645206227906461748) (lf 14631010459) (lf 14631010459)) (node (lf 55531042054213) (lf 1116998268757917760) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523817079) (lf 134701180551200) (lf 8523817079) (lf 8523817079)) (lf 1035940071326973963)) (node (node (lf 1315106070263537698) (lf 9150620987438333214772) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1744981) (lf 1117018059967332424) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 134703329247300) (lf 3260685) (lf 3260685)) (lf 864774696171208728))) (node (node (node (lf 9887580933094851559428) (lf 8633895967397272535068) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974449) (lf 9371981917422762115126) (lf 1974449) (lf 1974449)) (node (lf 69825364451415) (lf 8486511200076538052698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490133) (lf 747674508923813900) (lf 3490133) (lf 3490133))) (node (node (lf 1237015) (lf 8486484144393913319452) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 1053967664244621370) (lf 532539) (lf 532539)) (node (lf 16175177957) (lf 1103486371706159116) (lf 16175177957) (lf 16175177957)) (node (lf 702645106632753159) (lf 828755801064947750) (lf 702645106632753159) (lf 702645106632753159))) (node (node (lf 121506572181645) (lf 1080962874132201524) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 8855473088855513284672) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144050661371723958) (lf 1103473179177041956) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 7822122132363240767512)) (node (node (lf 125906229436549) (lf 1035927976698921014) (lf 125906229436549) (lf 125906229436549)) (node (lf 52232775720983) (lf 1053954470104973388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 134703328313412) (lf 3277079) (lf 3277079)) (lf 1026904284635660312)))) (node (node (node (node (lf 1335429) (lf 1053925882802651160) (lf 1335429) (lf 1335429)) (node (lf 1368201) (lf 981884780365283382) (lf 1368201) (lf 1368201)) (node (lf 53332287332377) (lf 1117009263874195540) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260711) (lf 7969660047360073564168) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 864776896133988380) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 116553870278714) (lf 101716973740181) (lf 101716973740181)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3375461) (lf 972878684514615316) (lf 3375461) (lf 3375461))) (node (node (lf 48930482233367) (lf 819754093060210740) (lf 48930482233367) (lf 48930482233367)) (node (lf 17047224511) (lf 1035933474257174592) (lf 17047224511) (lf 17047224511)) (node (lf 1974509) (lf 137998642298900) (lf 1974509) (lf 1974509)) (node (lf 1053941275965161483) (lf 7969876242132420296752) (lf 1053941275965161483) (lf 1053941275965161483))) (node (node (lf 35736342732817) (lf 981883680853770292) (lf 35736342732817) (lf 35736342732817)) (node (lf 1495237412451287052) (lf 1026937269984591944) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884563640414) (lf 1130511269750145062) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8486313005409049673752))) (node (node (node (lf 4630814725) (lf 9150620972045170425880) (lf 4630814725) (lf 4630814725)) (node (lf 11879669925) (lf 8412670160794827784246) (lf 11879669925) (lf 11879669925)) (node (lf 1117015867454554264) (lf 8855491114249139077204) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309887) (lf 101164197167112) (lf 3309887) (lf 3309887))) (node (node (lf 29138736029701) (lf 1053928081825792028) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 1080976068271767610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 972878684648833046) (lf 3309935) (lf 3309935))) (node (node (lf 828746454143238280) (lf 981883680853540916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 2056419) (lf 137998776516630) (lf 2056419) (lf 2056419)) (node (lf 918839882200645643) (lf 12348932190) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 6644097059) (lf 8486511179185817124916) (lf 6644097059) (lf 6644097059)) (node (lf 1728595) (lf 1035947767908483144) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 138001058758704) (lf 3514795) (lf 3514795)) (lf 83567716024344))) (node (node (node (lf 1122313) (lf 8855247889082935050268) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 14832853149) (lf 1080989262411497558) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 828743704692031500) (lf 3195211) (lf 3195211))) (node (node (lf 117108257235077) (lf 8486457122796149047324) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 1035947767908483130) (lf 12416622745) (lf 12416622745)) (node (lf 61030076801099) (lf 137997836697608) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 12348801056) (lf 3473785) (lf 3473785))) (node (node (lf 18143888236565) (lf 8633941016587685855284) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 9371927879724791709760) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523800679) (lf 138000118136864) (lf 8523800679) (lf 8523800679)) (lf 1035951066443415563)) (node (node (lf 12148056227) (lf 9371999930721760002100) (lf 12148056227) (lf 12148056227)) (node (lf 1531270608053633044) (lf 1117019159478976584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 16845832266) (lf 3211535) (lf 3211535)) (lf 8043645190834743672856))) (node (node (node (lf 10537246853) (lf 864776894657544220) (lf 10537246853) (lf 10537246853)) (node (lf 3691421747) (lf 9150666024534118629430) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 8634112174264247173210) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 7231979437793722482700) (lf 3490135) (lf 3490135))) (node (node (lf 47830836387863) (lf 8634085118581622439964) (lf 47830836387863) (lf 47830836387863)) (node (lf 532509) (lf 1053968763756265530) (lf 532509) (lf 532509)) (node (lf 1941733) (lf 1103464382010146836) (lf 1941733) (lf 1941733)) (node (lf 864776894657298439) (lf 101166210400294) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 990878240020267148) (lf 918833285802065972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 9371999937318829768768) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161176) (lf 134702523777060) (lf 206716307161176) (lf 206716307161176)) (lf 8412417942723020161048)) (node (node (lf 10846928735012479320070) (lf 1144014369366425654) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103367511432038939215151126) (lf 9150593979034708475980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 16844931142) (lf 3244315) (lf 3244315)) (lf 1143997876692123672)))) (node (node (node (node (lf 1597603) (lf 8265123213309972791320) (lf 1597603) (lf 1597603)) (node (lf 1351817) (lf 1053942375476953142) (lf 1351817) (lf 1351817)) (node (lf 66526963769417) (lf 9371927890719907987540) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7969669054559328321544) (lf 3178801) (lf 3178801))) (node (node (lf 10403094675) (lf 8486367050803601473564) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 125351037042746) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15772442787) (lf 9372026978707803340900) (lf 15772442787) (lf 15772442787)) (node (lf 3506533) (lf 101165136347158) (lf 3506533) (lf 3506533))) (node (node (lf 48929945329673) (lf 8264961099116549947444) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592305) (lf 1144019866924679232) (lf 4362592305) (lf 4362592305)) (node (lf 811091) (lf 1103472078725873686) (lf 811091) (lf 811091)) (node (lf 1035927976698888203) (lf 104465953439806) (lf 1035927976698888203) (lf 1035927976698888203))) (node (node (lf 53328528744465) (lf 1053941275965440052) (lf 53328528744465) (lf 53328528744465)) (node (lf 14832738501) (lf 1117009263874179144) (lf 14832738501) (lf 14832738501)) (node (lf 140204511772862) (lf 1130522264866586662) (lf 140204511772862) (lf 140204511772862)) (lf 9371756720948718764056))) (node (node (node (lf 13221568645) (lf 6715425576528734748700) (lf 13221568645) (lf 13221568645)) (node (lf 11879620749) (lf 9150539923744552026166) (lf 11879620749) (lf 11879620749)) (node (lf 1794139) (lf 1026940568519524438) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 7231979435594699227144) (lf 3227973) (lf 3227973))) (node (node (lf 83417800140907063963435012) (lf 7822338307344378200092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1053958868151468090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135255434215590) (lf 1103473177297993736) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457393) (lf 855766397270605846) (lf 3457393) (lf 3457393))) (node (node (lf 972878684850667656) (lf 1053941275965210676) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 1130496975293464602) (lf 1859763) (lf 1859763)) (node (lf 981890277923356679) (lf 972881979425620030) (lf 981890277923356679) (lf 981890277923356679))) (node (node (lf 15235063971) (lf 9371954894725486215220) (lf 15235063971) (lf 15235063971)) (node (lf 5839151171) (lf 1026943867054456904) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 138000521019440) (lf 3211529) (lf 3211529)) (lf 981868287690752024))) (node (node (node (lf 79791760533807327459983364) (lf 7084369465202851627036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 9150593966940080570422) (lf 7449468967) (lf 7449468967)) (node (lf 14832804045) (lf 1144040757645852758) (lf 14832804045) (lf 14832804045)) (node (lf 3391821) (lf 666609715630997516) (lf 3391821) (lf 3391821))) (node (node (lf 117110136348821) (lf 9371900838335818137628) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184537) (lf 1144034160575987770) (lf 136902151184537) (lf 136902151184537)) (node (lf 1630363545428901930) (lf 137997836861448) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 1946378261) (lf 918833285130944564) (lf 1946378261) (lf 1946378261)) (node (lf 117111747289221) (lf 8855446067257749012544) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798647) (lf 16845832224) (lf 7986798647) (lf 7986798647)) (lf 1080990361923141643)) (node (node (lf 1482917) (lf 864791188308705334) (lf 1482917) (lf 1482917)) (node (lf 121510330671253) (lf 1144042956669141064) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 16845832286) (lf 3326223) (lf 3326223)) (lf 8633941001194523066392))) (node (node (node (lf 385041) (lf 85767678803996) (lf 385041) (lf 385041)) (node (lf 3691405331) (lf 918839882200645690) (lf 3691405331) (lf 3691405331)) (node (lf 193520556769312) (lf 9371999951612480929882) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391835) (lf 828744804740546580) (lf 3391835) (lf 3391835))) (node (node (lf 84023517546408279848181766) (lf 8486529180390187106332) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 1080992560946430010) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129856929839) (lf 1103473178103300116) (lf 62129856929839) (lf 62129856929839)) (node (lf 1026906483658555399) (lf 101166210727974) (lf 1026906483658555399) (lf 1026906483658555399))) (node (node (lf 4228128799) (lf 8486421107193269551156) (lf 4228128799) (lf 4228128799)) (node (lf 1477229061188665412) (lf 954875276826345544) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1121531563521802424) (lf 137999715745828) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9150287705672744402968)) (node (node (lf 88859811120685952352403462) (lf 864791189785149494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287348821) (lf 8634112166567665778764) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 134704670638154) (lf 3522845) (lf 3522845)) (lf 8633995044390051610648))))) (node (node (node (node (node (lf 286731) (lf 8634031073187070640152) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 8633941017687197483062) (lf 11208532105) (lf 11208532105)) (node (lf 66526963769431) (lf 9372026965513663807564) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178789) (lf 16845226078) (lf 3178789) (lf 3178789))) (node (node (lf 2214731785) (lf 1053928081825677340) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1026926274868150330) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 9371972933313251541088) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 12215058583) (lf 9371981903129110954012) (lf 12215058583) (lf 12215058583)) (node (lf 69823216672799) (lf 1144050653250650170) (lf 69823216672799) (lf 69823216672799)) (node (lf 61030076833839) (lf 134702523645972) (lf 61030076833839) (lf 61030076833839)) (node (lf 864790088797028363) (lf 7231979454286396899370) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 4228112407) (lf 8265096207105371308084) (lf 4228112407) (lf 4228112407)) (node (lf 12175256454401242972170) (lf 1053954470104891464) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2056413) (lf 1130496976098770982) (lf 2056413) (lf 2056413)) (lf 810731500642664472))) (node (node (node (lf 2483101701) (lf 9150593950447406153752) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 918834385313693750) (lf 1400875) (lf 1400875)) (node (lf 103972048137830297584074776) (lf 8634103163766457532500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031))) (node (node (lf 12013756563) (lf 918820090991411228) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 139646433034298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1603336999258325028) (lf 9150666053121420951658) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 7969741119849947774998) (lf 3359083) (lf 3359083))) (node (node (lf 101715094462613) (lf 9150404814656219037748) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624272048) (lf 8412634137495366893632) (lf 106115624272048) (lf 106115624272048)) (node (lf 2007267) (lf 1130500273559961622) (lf 2007267) (lf 2007267)) (node (lf 116553870163979) (lf 107764488323140) (lf 116553870163979) (lf 116553870163979))) (node (node (lf 87046201075363972919787536) (lf 8412697181293080428596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 130305886822541) (lf 126450683002952) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 1130500274902138922) (lf 3195139) (lf 3195139)) (lf 819738700836945944))) (node (node (node (lf 13221666949) (lf 7822230220953321111580) (lf 13221666949) (lf 13221666949)) (node (lf 129754184630412) (lf 1053942375477067830) (lf 129754184630412) (lf 129754184630412)) (node (lf 1558295504352788506) (lf 1026943867054456918) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743))) (node (node (lf 117108257235091) (lf 8633995046589074866204) (lf 117108257235091) (lf 117108257235091)) (node (lf 136902151184567) (lf 125351037157434) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040039) (lf 134702523547656) (lf 2040039) (lf 2040039)) (node (lf 3473779) (lf 7969876230037792391194) (lf 3473779) (lf 3473779))) (node (node (lf 85232590957989897410068490) (lf 7527136372163099492404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1035933474257289280) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007253) (lf 137999044657178) (lf 2007253) (lf 2007253)) (node (lf 1053947873035026439) (lf 118753564753990) (lf 1053947873035026439) (lf 1053947873035026439))) (node (node (lf 1351717) (lf 9371972909123995729972) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 1035953265466703944) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 134701986463792) (lf 3178765) (lf 3178765)) (lf 1080947480969297944))) (node (node (node (lf 352267) (lf 8264961085922410414108) (lf 352267) (lf 352267)) (node (lf 1369155863667154990) (lf 9150611981338590085174) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 69825498701911) (lf 1144046255204073558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391829) (lf 101164465258508) (lf 3391829) (lf 3391829))) (node (node (lf 7822230218758660702340) (lf 1080949679992782876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115755) (lf 1117015860944044090) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906726117) (lf 137998104789004) (lf 15906726117) (lf 15906726117)) (node (lf 3441023) (lf 7231979450987862016036) (lf 3441023) (lf 3441023))) (node (node (lf 10477894764999764770828) (lf 1026919677798449204) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026932878448541828) (lf 8855464081656258527296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114783975) (lf 16442441760) (lf 17114783975) (lf 17114783975)) (lf 702645108646051864)) (node (node (lf 12148056197) (lf 981884780365168694) (lf 12148056197) (lf 12148056197)) (node (lf 9003002018649834291348) (lf 8634031101774372962380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 138001460576318) (lf 3162391) (lf 3162391)) (lf 954846689523990552)))) (node (node (node (node (lf 548899) (lf 981868287690981400) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 918834384642572342) (lf 1450151) (lf 1450151)) (node (lf 66526426882073) (lf 1035944469373567060) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 5534689829625983565832) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 864776895194464284) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1116998268757737530) (lf 29140480991253) (lf 29140480991253)) (node (lf 15772459235) (lf 9372063005305799114848) (lf 15772459235) (lf 15772459235)) (node (lf 3490145) (lf 882806691967041556) (lf 3490145) (lf 3490145))) (node (node (lf 13745439023113) (lf 9372026939125384740892) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 981890277923422272) (lf 140200686117047) (lf 140200686117047)) (node (lf 24696987758) (lf 137998642003988) (lf 24696987758) (lf 24696987758)) (node (lf 1026919677798285323) (lf 7231979457584931782704) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 53330676293663) (lf 8855392017465150701620) (lf 53330676293663) (lf 53330676293663)) (node (lf 1679437) (lf 116554004594760) (lf 1679437) (lf 1679437)) (node (lf 137455329968348) (lf 138001058676774) (lf 137455329968348) (lf 137455329968348)) (lf 8043591147639215128600))) (node (node (node (lf 4630618117) (lf 8855464059666025971736) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8855355989767643299894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136904298930329) (lf 8855473099850629562452) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391803) (lf 855785093397463048) (lf 3391803) (lf 3391803))) (node (node (lf 46730922074131) (lf 1008892084880998428) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107859607) (lf 1008918473160097850) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369543845) (lf 1103463281693196296) (lf 15369543845) (lf 15369543845)) (node (lf 3506539) (lf 882806692101259286) (lf 3506539) (lf 3506539))) (node (node (lf 119309428007063) (lf 918833285130829876) (lf 119309428007063) (lf 119309428007063)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (node (lf 2023651) (lf 137998776221718) (lf 2023651) (lf 2023651)) (node (lf 105557948628999) (lf 12348932166) (lf 105557948628999) (lf 105557948628999))) (node (node (lf 3422855203) (lf 9150566944242804670516) (lf 3422855203) (lf 3422855203)) (node (lf 1974497) (lf 139646433149000) (lf 1974497) (lf 1974497)) (node (lf 3318163) (lf 138000118562858) (lf 3318163) (lf 3318163)) (lf 9150404799263056248856))) (node (node (node (lf 188423) (lf 8412526031313100505116) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8634058111277509328950) (lf 3288719399) (lf 3288719399)) (node (lf 15101305051) (lf 1144037459110920278) (lf 15101305051) (lf 15101305051)) (node (lf 3457353) (lf 6124985642184786214924) (lf 3457353) (lf 3457353))) (node (node (lf 99516339658901) (lf 954848888681562140) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 136347495612474) (lf 12953526453) (lf 12953526453)) (node (lf 2040049) (lf 1103489669972656136) (lf 2040049) (lf 2040049)) (node (lf 3408249) (lf 107764488110112) (lf 3408249) (lf 3408249))) (node (node (lf 119857237680274) (lf 8265006135112823734324) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734143692805) (lf 1144019866924793920) (lf 46734143692805) (lf 46734143692805)) (node (lf 8121147495) (lf 137999715434528) (lf 8121147495) (lf 8121147495)) (lf 1035944469373550603)) (node (node (lf 1315106069256880132) (lf 9371981916323250487348) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933972254741) (lf 1144039658134208584) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 138001864130628) (lf 3293453) (lf 3293453)) (lf 7527136356769936703512))) (node (node (node (lf 81000833945388945089052676) (lf 8855256896282189807644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 8855491097756464660534) (lf 16174817457) (lf 16174817457)) (node (lf 69825364418591) (lf 9150593986731289870426) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359063) (lf 882806691430170636) (lf 3359063) (lf 3359063))) (node (node (lf 30238247673875) (lf 8855419025868775440412) (lf 30238247673875) (lf 30238247673875)) (node (lf 483381) (lf 1080989262411497530) (lf 483381) (lf 483381)) (node (lf 16175177933) (lf 137998105133068) (lf 16175177933) (lf 16175177933)) (node (lf 1035911484024225803) (lf 828759099599880230) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 86321998758028) (lf 1116991671688036404) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027664485213765386246) (lf 9371981922920320254016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929)) (lf 702645110525100056)) (node (node (lf 1368103) (lf 1053942375476838454) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 1117004865827684428) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 1103500669115629636) (lf 3293463) (lf 3293463)) (lf 1053925882802536472)))) (node (node (node (node (lf 1597573) (lf 1080947480969527320) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 1008906378532159542) (lf 1450149) (lf 1450149)) (node (lf 66526426865737) (lf 1144030862041071700) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 675614713043927048) (lf 3309863) (lf 3309863))) (node (node (lf 3422740499) (lf 8043645193033766928412) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296319140) (lf 5771952186) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 101165002637332) (lf 3391845) (lf 3391845))) (node (node (lf 48929945346057) (lf 7527091336166825705524) (lf 48929945346057) (lf 48929945346057)) (node (lf 139650863194294) (lf 1053947873035092032) (lf 139650863194294) (lf 139650863194294)) (node (lf 1974449) (lf 1130488178931875862) (lf 1974449) (lf 1974449)) (node (lf 1116991671687872523) (lf 882809992917844030) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 53328528777233) (lf 1008905279020646452) (lf 53328528777233) (lf 53328528777233)) (node (lf 182524098199564) (lf 1035944469373550664) (lf 182524098199564) (lf 182524098199564)) (node (lf 1720444884563640382) (lf 137999849930790) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8633886957998994522136))) (node (node (node (lf 9463472261) (lf 9371981900930087698456) (lf 9463472261) (lf 9463472261)) (node (lf 11879669901) (lf 8486457137089800208438) (lf 11879669901) (lf 11879669901)) (node (lf 136354006204568) (lf 9150639019429028773972) (lf 136354006204568) (lf 136354006204568)) (node (lf 3350935) (lf 972878683709308936) (lf 3350935) (lf 3350935))) (node (node (lf 46730922074117) (lf 1080949679992668188) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 1117004865827602490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012121219142) (lf 134699301470216) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375473) (lf 101165136855062) (lf 3375473) (lf 3375473))) (node (node (lf 972861642219094152) (lf 1008905279020417076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161584323) (lf 8486457142587358347328) (lf 14161584323) (lf 14161584323)) (node (lf 2056403) (lf 137999044313114) (lf 2056403) (lf 2056403)) (node (lf 954868679756480519) (lf 882809985267433534) (lf 954868679756480519) (lf 954868679756480519))) (node (node (lf 3422904355) (lf 8634085131775761973300) (lf 3422904355) (lf 3422904355)) (node (lf 5839167571) (lf 1053962166686400584) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 1103486374122078256) (lf 3547567) (lf 3547567)) (lf 918817891968040984))) (node (node (node (lf 40133852209157) (lf 9150395794262824747036) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243499) (lf 8486511180285328752694) (lf 4228243499) (lf 4228243499)) (node (lf 15101305045) (lf 1117018059967332438) (lf 15101305045) (lf 15101305045)) (node (lf 3260747) (lf 7010429357724455305228) (lf 3260747) (lf 3260747))) (node (node (lf 117110136316053) (lf 8634031075386093895708) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1053962166686400570) (lf 16711622837) (lf 16711622837)) (node (lf 61030076604459) (lf 1103500665089097736) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 12348932128) (lf 3506553) (lf 3506553))) (node (node (lf 18143888236557) (lf 8855301945472603127860) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523800663) (lf 134701985955872) (lf 8523800663) (lf 8523800663)) (lf 1035953265466703883)) (node (node (lf 15369281699) (lf 9150666023434607001652) (lf 15369281699) (lf 15369281699)) (node (lf 1531272257522401300) (lf 1144040757645852744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 134704671424600) (lf 3244303) (lf 3244303)) (lf 8265006119719660945432))) (node (node (node (lf 13758472325) (lf 85766739279900) (lf 13758472325) (lf 13758472325)) (node (lf 3959857203) (lf 9372026953419035902006) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018337) (lf 8855473103149164445786) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178841) (lf 7969849200743446724620) (lf 3178841) (lf 3178841))) (node (node (lf 47832447000599) (lf 8855446047466539712540) (lf 47832447000599) (lf 47832447000599)) (node (lf 434205) (lf 1080990361923141690) (lf 434205) (lf 434205)) (node (lf 1941709) (lf 1130485979774369812) (lf 1941709) (lf 1941709)) (node (lf 864776894657298443) (lf 101166210433062) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 120956816359564) (lf 8043699249423435006004) (lf 120956816359564) (lf 120956816359564)) (node (lf 40136939708425) (lf 9150666030031676768320) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924184) (lf 1103486373316771876) (lf 25233924184) (lf 25233924184)) (lf 8486204919017992585240)) (node (node (lf 10847144907794593103878) (lf 864791188845625398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511405016791359471638) (lf 8486529206778466173004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 134704670638150) (lf 3277083) (lf 3277083)) (lf 7822338305145354944536)))) (node (node (node (node (lf 106663500726404) (lf 9371927857734559154200) (lf 106663500726404) (lf 106663500726404)) (node (lf 1515697) (lf 1080963973643829302) (lf 1515697) (lf 1515697)) (node (lf 53332287234073) (lf 8412724220483030745172) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 101164196823048) (lf 3211569) (lf 3211569))) (node (node (lf 12013707411) (lf 8633941003393546321948) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 126450682888250) (lf 1499191) (lf 1499191)) (node (lf 8634112179769926238370) (lf 9150639029324633423974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359079) (lf 972859988789952534) (lf 3359079) (lf 3359079))) (node (node (lf 48930482233353) (lf 8412535051706494795828) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592289) (lf 7822338327135587500096) (lf 4362592289) (lf 4362592289)) (node (lf 811059) (lf 1103473178237517846) (lf 811059) (lf 811059)) (node (lf 1053942375476805639) (lf 104465953570878) (lf 1053942375476805639) (lf 1053942375476805639))) (node (node (lf 53330676293657) (lf 1080962874132316212) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906480325) (lf 1144030862041055304) (lf 15906480325) (lf 15906480325)) (node (lf 140204511772862) (lf 134701315244070) (lf 140204511772862) (lf 140204511772862)) (lf 819738698957897752))) (node (node (node (lf 10000375941) (lf 810733698726395932) (lf 10000375941) (lf 10000375941)) (node (lf 15906250893) (lf 9371900852629469298742) (lf 15906250893) (lf 15906250893)) (node (lf 52232909840411) (lf 1035947767908483158) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342661) (lf 855758700689211400) (lf 3342661) (lf 3342661))) (node (node (lf 83418980732527781374738436) (lf 918820091662532636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719541) (lf 1080980466318344250) (lf 106115288719541) (lf 106115288719541)) (node (lf 16175128805) (lf 1130494775062216712) (lf 16175128805) (lf 16175128805)) (node (lf 3482023) (lf 101165404782618) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850651272) (lf 1080962874132086836) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 42336097181763) (lf 9371900858127027437632) (lf 42336097181763) (lf 42336097181763)) (node (lf 1728691) (lf 1130500273828397082) (lf 1728691) (lf 1728691)) (node (lf 1026926274868150279) (lf 972881980499361854) (lf 1026926274868150279) (lf 1026926274868150279))) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 5839151123) (lf 1053965465221333064) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 138000521052208) (lf 3227913) (lf 3227913)) (lf 1008889885857628184))) (node (node (node (lf 9740205138888510980100) (lf 819740898920677404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 9371954895824997842998) (lf 7449600047) (lf 7449600047)) (node (lf 14832803997) (lf 1080992560946430038) (lf 14832803997) (lf 14832803997)) (node (lf 3440973) (lf 666609716973174796) (lf 3440973) (lf 3440973))) (node (node (lf 117110136283269) (lf 1008892084881113116) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622809) (lf 1026943867054456890) (lf 16711622809) (lf 16711622809)) (node (lf 1630361895557480490) (lf 134699302109192) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479))) (node (node (lf 1946378253) (lf 954862082686779444) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986667575) (lf 138001460477984) (lf 7986667575) (lf 7986667575)) (lf 1117019159478976523)) (node (node (lf 1876133) (lf 100060390441014) (lf 1876133) (lf 1876133)) (node (lf 9003002018649834406084) (lf 1117024657037197384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 16443179118) (lf 3178773) (lf 3178773)) (lf 8855301930079440338968))) (node (node (node (lf 9961448981879765155846) (lf 981870486714007580) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12282405043) (lf 954868679756480570) (lf 12282405043) (lf 12282405043)) (node (lf 15101305049) (lf 9150666044325327929434) (lf 15101305049) (lf 15101305049)) (node (lf 3440987) (lf 7969669061156398088212) (lf 3440987) (lf 3440987))) (node (node (lf 84023517546408279781031942) (lf 8634103132980131954716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 1117021358502264890) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826572574823) (lf 1130494775867523092) (lf 69826572574823) (lf 69826572574823)) (node (lf 1026906483658555403) (lf 7231979452087373643814) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 6375612447) (lf 8855355988668131672116) (lf 6375612447) (lf 6375612447)) (node (lf 1477229061188665352) (lf 112155958018120) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2089211) (lf 1103500666968145956) (lf 2089211) (lf 2089211)) (lf 9371648634557661675544)) (node (node (lf 12282290339) (lf 8043645207327418089526) (lf 12282290339) (lf 12282290339)) (node (lf 48934106603593) (lf 8855473095452583051340) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 16845094986) (lf 3178785) (lf 3178785)) (lf 954846689658306584))))))
set_option maxRecDepth 524288 in
private def p28108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x279e2c1857f13ce0bf41808adc93ff160c2bf89ff16aa0c0c541505b809a009c02d42359b6208d46c25059809a3ee27fdc257049a36e22d2c04d0b493fc612f8db09fb301347f886870c2e07d400580051fb13fc602685c30bde3fea529cff103f5279e2c1857f14a60bfc4f3430d8b260c3282bc6b30c6516962d285d2a0ab36e41518d269eef3ddc545463d8d9618f2814c09b2051192e31b864aa023404403f50538baa01fa828d0210345413e2df85caa09b025407c504b88c6321a824c0670451411e179904585da24f2821c2ef20830bcc545462f8dbe18ba7dbc04d010e05ec0d180f91f573fd43014cf79f6e02747e28fab19ee046468d48d791ae1e5c4c680b310a5235e82080b10172235a820c80701761de281fc6870b5940e635985d8a06f0ee420d8fb48b6b16d433650339f1211ea33ec6df0cf91b4636986d08bb7176c03f4d2b9a863f14695502f9f8a35027f6c6750d221baa333c6df0ccd08ae7f69033206e3f148178d2b1abe05ec0278db90b06054400c90391b520934033808b00fe17546e586dd0c32084c11581b11b2540ee1098dcaa073160411950359b9640c61118ccca05f3f1481890390a7214b42c2902ea06314e429685851eee40be15e82b71fa240ba7bbc31b0b0240d48188f76a0730cac2c09038a06f3fb481d90371a7540ee7e8903aa07b0b0c193503b8b0a09141028d40a07340d454550379fda40cc0f7832b1a6e40cc69d80511fda34fc6a182510b0205f4190808b0e923ef2819cfed1fd140be10282449fdb3fb481785390a5a40cc6a1826b206a087c10782b4a06b15fc2c0903505fa0c0c5ba50358afe160453982ff140d40ce10f8fc504d614e429682b7205e15fc2c09033140e2dd41818dcaa06714e429682b7205e15fc2c08dcb05fe0bf4539502f8a7214b42c08f7704d62a2c80e90331f8a087c15b902ea067087c6a05031860227ba817c9ef0602372a809c55708ce16627d5c113021e33e2370c6e30dc23eaa69ed0131a793dce7b98cb4a05b02747db502b84c23fa2814c2ad0201409e3658612a04b348c6808cc12047043c07c50218c0616fe36585bea033014480c501f809e01fc7f980fea03b15fc18a501b8116022465c5019804a016a80bd0171b31172636e85c89f773eec1345017896a37d27e9c5231fa61a52172c2e515ad3fc67f88612a02b0144802501389ae351a808c5d30db6171a807c08504d1241e27d8906a01b16042bf8afb09f62bd2805c587006e00e40ba46458d961912804c6170d0e1922803c1a9046540160d881f6a007021c6ac5001866a0fc41b94fff9f6e3ff600c82329ff7016c00180f89ff301b41328ff78b921b7430f4ff58d9617aa7f9c5eb1fe31b2c2eb462384123fc22d7c5af0c45345e7f98d490312345a7f9c181030a34ca2f3c6db0bcd3fc62c28fd104893f960278027010e044c7dcc05b00fe3ee42dd45f78d6617da7e8c581037d16a62c285811fca16a47e88245037f06fc1194fc38afe0c9415583128b533f0c2d44fef8bae01fa2d4c5a91b923fb62bf826b062916a67f28d851b4a06ac2c2858104c2091411980191f6e352c03285a9011635aa2d4c24f00a215fc03f8fbd0bae0c6c2d483130c260a7c0fa4fd59faa183a7f5c6db0c1d3f967f2823d1fd315fc18c8fcd06293f462bf8fd106293f9e36e85f29fcb15fc18a8fd10b0a1604123824b037208ca320c6db0c813f8e2ff81a49fc3022c7ee4fdf8afe0c5418d8fdd834601fc7dc85fe9fb7160c0a645a58b4a16ec02d461583ea17b62f686b30c293f6607c805b1faf179c7eac6db0b75178636e85e09fa71b8c3604fd1864a37827e7c08b1f793f36161832c9f9716bc30b4fc98dca1aa636f86a89f8f185c03f85af0bb53f162c18fbe9f8735ac2c1817902f6352c7df8d349f8306c40fa4fbf814605427dec2651f7701fc30e8fb98db6174a35ec3db01cd16ce2d986bc9f1f3e3c2cb4fa98a9a3ea42cb4fb78b0605427b2c54d1ec919be2a685728c5b10747c645b78b6e18b22dcc66f0b721a2423c4fb587a63ece33685750b6b16d436b4fb19f3e3ea67d486e09f5f064c23d4fad8a9e15c27d5c54d0b31189636f86249f5316e436685749f4f156c1b683f29f4b15342ba41bb8376007a7d1c47b076e1a347d0c66907a53e7e2ac85988c4f1b8c3134f9d81ee0a9a362c54305b615f233dc6c50a4519a636986688b3b15fc2b0859c8be316d42f8462b8dc619ea2d8c5b10c560a9a7cdc3f30cca3e66371866e893f150400c801b093d3e5e2af84091f2b03dc1fa4f938a6a149c7b74f918b2a3e3e28786e10dc61ada7c6c5711f1711e47c4c6d10da61a327c3c3ff1f0b0edc1e84f838026006c1b24f81813603827bfc57f0b1d3df632381bd8d6617b20ddc1bb037a15021e5c0a107953dee27b858e9ef3150c2b0857c9eef15fc2c08b009eeb15842b384d09ee7335421f8cdc9ee313dc29b85291edf11842c74f6d8ae612947b5c6cf0d2f1b7c34b4f6988b2163a7b3c383088d3d962b985971ec71b347b0c6e30dc13d7e2a8840f0ae93d762988529059a10bc2be4f5b8152052a7acc5530ae93d5e7ab82ed05ea22227abc8a105e22a327aac3c3078a007a7a9c1bf04053d462028f4a9e9f3d3c203840b16213d3e586841d16853d367a68a13083a29027a6c4070816285a7a5c36d06f9) (q (ReplayFast.packedGroup 6 0x17ce00585830b02351c6d6822d9ffa05420a3c187031634cc7e28d488017002c04380891ab2051c005808718ed051e0058089010e356410785f3045a160c2c08619028e37aa30cc22d0be60ba42bf858315ba160456b85350a5a12f456a85051f8117ce00580892006002c040808719cd175604490028a130c8454142e593ce27fa114c32113fd07f616482b4801707f47f4822903fa08b4032804d1882002c7e8906b00fe175436e85f30c320b942848de520d61af2284c2e518820194026822903fa002c7e8906b00fe175436e8655045a345c1728c4100ca013411481fd00163f448358c4485cb002c7e8822d0a12002c7e88da91b623104032804d045207f4835807f0baa1b7432a822d0b0615fc640862280173104032804d20d201fc2ea86dd0be6186400582e51bca08b483486bd9882019463e42e5801637940058d97188241a4172800b045207f411685830afe36c46fc85930656418c6aa42e584521604172400b98820194026906900fe175c36586130baa1b7430c85f30d7a002c1748d93200a37aa005c22d00ca002a35ec52d0a6a12f48348c41045208b4032804d0b0615fc2c086bd1b2637ac25a8c7518f213ec7dd46bd98820194026906900fe358c6c386bd066a36626b1c52d0a6a12f46208065009a41a403f85d50dba195411485811ac60b9617282329ac736c431184b520bd311603f85d50dba18642f9822d18f931060c181791abd0b960d48c40845307f47f481fd1b7a07f46dc818300ca01346e4825f00fe175436e8655045a0b947e88da70452188a620c065009a01fc2eb86cb0c2608b47de81f5053e279a529c4b70d431b0c35042e58a5a14d425e85830afe36e46c58dc91b8a08d62c984b518f108a66dc82351b9107f60fe8a5303fa3f442bf822918820c6414f82b100ca01346d58dfb04b201fc2eb86cb0bd60b92620c22903fa3f4411685099b5637ec6f28df9046b160c2bf82e90b262b72114c23503fa15fc18c829f1fa208b42d48c410a1208a2620c23503fa15fc18c82b11fa208b4032804d1a460964697807f045e36542ea450980ca160c2bf8581012a0fc46208c450a12407a11ac1fd1fa20194026823520ee01fc2ea86dd0caa07f47e88622846b07f47e8822d00ca013483b807f0baa1b7432a82351b52345e6f5822f1bcd08d6032804d00fe175436e86190be608b411a8c7d85d2002a11ac22d0b0615fc640823494a7060c68b4623845a01947038daf045e37fa172cd2d209a358a117c33520dd08a63118dae828f0b946f3400b828e002c11441fd845e07f42bf8315064a294c6e94c778afe0c541928d5c94a707f42d4857f062a0c946c7857f03fa0c6414f8065009a097425a847394a601fa117c185045d07f60fe8d93045a160c29a852d0afe16046f284bd1bd612d463a8c7909f6145c63b41fda0d231f40c18065009a01fc2ec86b30d0a08b42c185350a5a15fc25e81fd1b4236942c9847318f20db45dd41fd83060194026807f0bae1b2c309822d0b0615fc2c08fd9096a2b5463c82e90606164c6d7900703f93f660c18065009a01fc2ea86dd0c32419411a4d9d8c86365636e86549903164c83044738b2611ca63ec22d0b0614d4296857f0b0237e46fd84bd0b2631f463c84f904da32026b7c07f1fe603ea68bc1410afe05e468b8d5f05620c62580c50d0afe160458084ff201a2bda673cd55046e339a67fc1cb05e6099235ec5d50dba169c2e986db0c0e16ec032804d0b0208cc00a8019035206e46b780270022016c0e5805f0122042c145837906ee33fc6ce86bd1b290c2e026830a846b175c36586130ba61b6c2dd8db11fa2369417d9069009a160411a81ab20b608cc0fa810b00320a7c15181011a693f0e1518fd89bd3094412d8d8a8c47381c311825900ca01340d8830b896a3f1a116c30b045a022482e8dc4845b0c2c6ff822d202e37a2311cda11f86188a80bc30b1fd215fc83e8314845f05e46b4422d8616381c032804d0306097c03f85d50dba18641178fd1045a36ba117c30b1c0e01940c1804d04be01fc2ea86dd0c32368480b8daf09ae0ba40d8822ea02f0c2c6d08e0700ca060c12f804d0b0208cc0d48fc7096a37e27e0c21f1bc137ae2d48dea99df008c038430b887e38046778dad04b20614032804d061601fc319c0871ac90c2e21f8e0119de36b412c8185009a15fc2eb86cb0bd6184c1858de706320a7c7e090791b310c2e2ec86b30c66380412c818505d2164c18590171b7e0c846b25017841e380429a852d0afe405a677c43f20fe02240408dbf046e33ba80bc4bd202e2bea83cc2b120f241346b24fc1809a3f0283fc43f1c020614032804d0afe16047e882331b3200640d481b904ba35f403f80270ba6175c36d86cb0b76184c02d81f502160a7c080831920f20a8c6f3507d864a377283dce0707e234d22eec5dd00fd08b617484d7045941e6699843f1a5d41de7f88da904b237aa83ac10f01f541ce026811301f541c61158d3d1a9541be26b838c9fe3095c7f84fc39f8637727dbc1131f6d4136089904ca0db174c03f506b9ff609446d45069a0d2097412f8d92a0d3369412d8deaa0cf09c4195506585d206c4114506386422d52830c2e315b9417e2c1857f1b5236b42c9843f18f1401625a90049f8f3f1c0fb42e589ae0b92361c6df0d86148a82ec21f1bb9) (ReplayFast.packedGroup 6 0x16ac00845a78b4e00422d1c5a30021135e043804d09ad175e026817901120464012815509ad0a6e2a4829a8b4315fc2d0459b8afe166a2cfc57f0b3d0f862a383e089c71604271444b8b06112a226c583089911262c184488963151425843e78a8e0f9a1f1c54707c50f7e2a383de87cb151c1f244e18b02138214cc54905310a762a4829c852f152414b457d8a8615f2093c127205117560058cd88ba7002c66945a9801633122d2c00b1999135e828805a8617126c00f42b58136041211ac4f7048908b612882b4845700dc03041438d0e18d2095c6370cb101fe1158dd50456372c03f812b045601a40a18fd1045a08d41168db51aba061c027830a846b01a47e2823509ad050e03f822b025607dc10e8142870b018c042802d00d908ae03f812b0456002c66a82111b3208646be81ab1bce37a47e28d2f009e0a8c0fa860f0db618746df8d65056b022c19082648457088c15a414386563f1429c852d057a01a40a0822b05ca0e147e281431bd2135c2c18151011a02742d28d531a9e33e415181ab006207d4008903f0c2d16962c18151013a061c6f48fc502860c2c0a18d8b1a0a35cc82a81ab0c2a08a226bcfc51a36349c0be830b8116169215ac0691f8a002c6668cc51966094402781872036169465c423580a634b2114c08f021a03e2105c01b00260da20fbc00b199104ae03f82210255050e02780511a4104ae0a0822b0016160466a8ce109ae3ffc660407f801601fc0958cb504223502095c12b207601fa095c07f02560cac10a8fd1061504ae03f800b03ee01fc005814300fe08340058ce10a2e002c7e88cc105d2135c2c08afd1602082c1008329025507de1068ccc8287083466a407f80fe35040058223196900f601e806080ff01fc0a14147801640c20a1c00b206904ae2c082e9046901fe0a3832b1bd204ac6cc8dbf1aca0144190808b1bfe002c66a8d651c02060c03285830afe164c03f8b551522174c0a186db114a17fc8058229034504ae0a3812b03ed08a608580608257051c19585830baa0ad419082291b4a368421f873d02550ad62d48d6884530cac1148051065604ac19085350a5a12f46fc84b505c62a22114c08b00a237a40c180651c0e10fc03f82b50452175c14f86cb0c2608640fa81ab1b09175600585830afe338465c8f7319ba0c842c98b5483ef0cac0058cc51b1635646e48051025637120cdc05103ed04ae6f4818300ca160c29c852d0afe10fc2c982b505ca2d5415e812b103e067c0cd847100fe40e434245a9887e088c15a45a586423ef2284c5d900fd0c2e00585831982331465c8f7305d2142215ac5390a5a0ad419382e4846b135c7bb41478016051c110852d0a6a12f400585830afe32fc6708cd31ee608d466e42aba02201c212cc85b060221d20a3c2211999002e15581470afe0c6414f83150636002a0d4c6b30bc9002e2c18151011a3f6c0a98fc5001606a47db81891ad106a668d817f1a65002e0a3800b0456160c2bf81a91fa20c5418c831b053e0ac412c86330baa3f6c0a88153011a0c2c26b85a884b3051c0d4857f06320ac47e885a50b061af40a8808d1fb6054c0a3857f06320a7c18a831b061609642d445a583520aac2c18151011a3f6c0a98147205a15fc18c82b1053e0c5418d8fd1009a33dc18580671fbe01fc67c80250b490aae0a381a90afe0c64155800b1a811756043800b1a6d06a60d48fe9028d06a60a3800b0a7214b42bf831506320c9481782b8828f051c6f3800b028e08ac0d48d931fa236a426b8dea8353002c0a38d2b035205ec6af41a98352051c6dc800b1a56350c2c18151013a343408785d5203216ec36d85d3049e01a4026807e828f002c11581471fa21af47e28ad7028e3f4435e858302a202740d485d51f8a3fc402685eb1a5e343c6d68025021e019c7dc45eb828e3f4435e858302a202740d485d51f8a3fc4026806900fe002c1158fd115aa01342e986db0b7617ac26b86231a0117ae2e986db0b7601343118d14828f002c0a39069035217ac2f9800b1a8917ae0d4800b0456279c7e886bd1f8a175456b8ff10bd5195619081a28bd71af42c18151013a02347e2800b045601344ff806900fe175c36585eb15aa195426b907b20ea345232ac04d1a0219546d74ad595aa34d24ffc04d1b5a34bc6878dff00ce043c1f88d6e93cf002c0a381a920d2279c2f9c58302a2027404680191f8a17542c082330be5279e0058d4b1a8e34ec4f3817d1a6d279e25a8069001634fc044804d1f8e06ac69c821b1a8108b67fd906b1b4d06a6005822b035237ac11684d71bcd08b60d4822c8d7b002c83841a9841e06a2185cd231f6e35520d4c00b0456160c2c081a91bf635140a88019046636ac26b8df48353002c0a390690456160c29c852d0b0206a47e28151057a0064046809d046617cc043830b1ad6135c6b2430b8a5a14d425e8daf13ce1af20d4c00b045616046a58d3b1a8e34f403482370466338c0d48081061517ce005822b009a17cc033807f0bae1b2c2f58c4109ae366469789ff1a1d31060268d351a2a27fc6d245f3809a01542f98d871a4601a4151807f1fe6409256bc1871a6a34bc56ac4d71a4527fe151902293cf36c425a8d868d7b15fc6d88d871a46164c1518a6c8cab0fc483a4623804a043c02d46198c8216ea116c00b0b0616046a1822d1b51))) (q (q (ReplayFast.packedGroup 6 0xd1c1ca4ccd8cfa1a2c2088ce30ec2119423c444799c61d84032806900c633143a9844708ba115c3a687550e3b33742224447998a1d4c671876107c20ed422387510cfe194433e855708da198c375868b199a0fd42cc871d08f21d5238ec53102ce1d7c2be81670ebe339c37780f705961c72677c4c90eb9339e0b3875f19c61d847ae82dd1a6a1c72666cce30ec2155c29881670ebe101420687550dde3d742be871d05ba1d141808598998b11441e083e082cf059c3678ce682cf059c3ab86a9198a33043ad4cc58d52357c66285810cfa01940348ccd0eaa34342c785471a963402666c6a91abe3314666858119dd333633e865d19c61d840328069199a34ea6afc1671a9f15bc2684cf98cce1a5c251851d07a1059e0b38ce70d9e19f46a787551a1a357c3a68cf90d52350c6a9c5450b1d33e603280690b06354c3a9835b19f1358e1e083e49abf339c36786a91abe350e671876100d2019c27684e71a861d726afcce70d9e19f46a787551a1a19742a2816700d2018c1cc833d1aa6163a6aec1e90535354e03280690a6e160c1f28d009a9f339c367867d0cba059c6a7874f1aa635743a683470e9535760348ce70d9e19f403281670cba353c3a786490ea6114c67b8d5980f205da6aac2d10539354e0348ce70d9e19f403281670cba353c3a786490ea6104c33383d1076a354c69f874c9aa7339c367865d00d2018c1cc4d4f99c61d84032806900c6111c222875308a20f9419e835b072a1d32673cce30ec215343a5857508161d42357c35b0961059e67b8ce702ce1d4c05580dd019e1d3c377841b1a6d059e35781670eaa352e395844f0b060bbc3888d498a92163a6a3cce30ec201a403384eb0eb613ec26e86a91a8b1ae42874d438eb6137627d84dc9a83123c2704d3586021d120b3c1671a6a1d3a69fc453089134f630b865a9a1f199c23385fd8d1611e20b3c1671a7a1c040c98d0e82cf02ac67187610a9a019403185fd02ce1c0406886ef084211f4349cf890ae917f62fe869308fa101c3a84d3d81ba339a687c2f71a1d34ee3a9844588ca1112223c06500d20ed41e084469a6b02ac2098d370ea634d467b4d398dae15d269bc06500d219241dc8fa10cfd34d620980ab19c61d842a6806900ce160c22a872b0ae21b3c33386a907a6147417784df0e221d6c699c5491a5f13ac2c74d2d84e20cb2695c6cf0ae9349e0cf847c8923124c248801e9a47104c1e980ab02ed34861e084489a3714c42244447888e1d4a68bc0dd0535345606883e09a1f1bbc06b87109a1b0194034844f08ae3402682c2d9065934063a98cf98c921d3a666c06900c6114c6664cf78e020bc43954ce399c61abc2bf8cef8b1e1524673c71105de1caa671c72b00ca01a403182f10e02117c22a84610e9e1d4c3a6864919bb1a0431883968d5f1abc66e4ce180d2018c1cb4cdd99ba13d43ab4cdd998213ac3ad4cc180d2019c66046af80d2018c357863b09ee333266cc2cf0539335636886aa99a709ac1934ccd872e1d32664c6d10ae93316034806709da13943ab875b1983121c26f46498772111a003c0510c9219147e58fef000e066a65fc45308991a8635084b89973010c03d40ff809e0fc48008f7d01fd32d60b0806c996712542704c8188b605da1b8c02906ee0dc430c805c806f00dc03d460189ee0ea226bc06d0c020692053c0a702910536190817d09ad02a60a4814d0152112263ec47f0b1d0c2e24e830a98ef11742a3858e98eb117c2c74c459faa066a13fc27f052d3106827806e864b0c941884b558c0e072a580c0810046016a56bc16d0b1d2b56277858e93ff038c075809f052d279e197836e8dc7026c08446df8b66176236ec1a500de18062e486008db7178c2e546d38136040a365d02103491b2622e83e08d8f14542c746c182da0e8c03d46bf803a0d9a35ec5430b1d1ad623b83ed034a3eac07d45ab8ca63f8a1a0c341017d06a60d485aa8d6711742c746ad8a92150c17046a780760182352c4eb04891a8e274858e8d3f193c291469b800a16fc02d469982f2055401284d686730ce419b85408d23196423c42bb810a00b434342b3856614cc15d468f83f6186e80483708613186c82b83088d0f018c7fc42ab80c60aaa342c0511f8d11ce02884728d0700e4030467b82f63f92117c069045d08a60bd82288cf305ec839467580c633ba02fc04d00bd016e026805a80bb013402e41f580a207d2038c06300e101ce0318072828b01940a2437180a60dc2036c06300d90e26034838886df014c1b7437380a60dca0fcc05103f107ee02881fa81ff013c07f40fb809e03ea07ec04f01f903e602780f8870f01a41c3438b80d20e2a037c06300dd0e36034838c8ce71b4c33d466d8da61a8a331c6d30ce5198636986988cbb1b7c32e460b8d96182a2f1c6cb0bc5194e36d906c8b471b6c2d146398db6194a2fec6390bf91966348868e8ca31a44341464f8d2219d231fc6910cd918ee34886628c6f1a4432846358d7e1ab2319c6bf0d4918c635f86608c471afc327461d8d7e1a6a2d6c6e30b59185e37186a68c2b1b8c34f46138c6e18fa307c6870d691836343860c85f31acc17c46098d661a12302c6b30cf117ce35986048b4f1b742d345eb8dba18ea2f2c6dd0c11148e36485228bb31b1c29145ad8d82148a17cc63105f100462d680108b57) (ReplayFast.packedGroup 6 0x138281fc45b0d8d1d5e0128756a077100c204840f184537a62a784851bd215ca7f9cff30ae53d7625a8f5ca07311840bb503588ba0f92818c4f30a8a40be22c8f7ea0530ee41e8500b8056402a812cfcb0335408e0bd808b0ea940862a38543086139b603180691cd9407e043802500b6058404380250eb5406e17980bca03306241f880fa857706ac12782bb00da0c6c2e5860b204e34ec0fa828b053e0b8207cc18901f13f0e12780891f853d061a683ff1e811b2e0bd80870d95405e1d186c6a0230584808501588c21b1a808c08300dd40362f185f495ab116456a500b82c21b7236dc02b01061b6a804c53b07c9401e671850e8d97044c365805aa00b16ec02d5003835607d2800c4ff096d3ffe27f83011a693ff62a885749ff7338c33741b183621a1212ac25520293f0e0c38fc2836b1b8433741b3836a06cc2d64ff98ae23fce2d686cc8d67151c3594ff18a923dba7f2c0231f713b3e75781131d9d1b6e0b086da9fc715342ca4fdf83563df21c3c335070d3f6e228858e8db701bc36d80be9fb312142514fd788a635227eac4f51efd3f4605c83d683e7416c2dd81f30ca50dc619783709f9338dc08a8e189f8f043470c4fc59f8a044c08c8e7c9f8b3a0c0878e9c9f83044c76a4fb79e5a12d479a4fb18b323eae34886ea8d6713bc3594fa388aa163a6dec4f503d2340414b45fd9b7a17f27d0c55b0d3e3e9a2dcc3b70b723e9a7cec0b90ddd3df612786849eef14ec29f81c49ee70cbc1ba836e9ebb09740cd4e0784a602147f74e01814a04226ffc5491ef537ee0b98c811bf302740a84df58aa2154c6fa8b4b05da2b32340c6350d0137d66df8a489bd737ac6fa87750172234a6fac0b10176200a6f5c793109e02cc4c44de98d9e1a5c2514de78ace166a6f2c3c306cd37562b282cb0af9372e28f82929b930d346e2c487094536fe2b4830f0b3d36be1a484a28e9f11943a7851d0a3613647e485948e9f11943a78dae9b7b10446dcc34d19f136d635c85128c7718ec34e4db18506033414d4daf88ca11026d6c4f9091613626d5c4f700f2091a6d4c42b1989369e055829c9b4b38ec1bb8f2e9b43389c77983771de9198633086ba9b3307741214d9783ba0a72622cc4500bd364e0598d649b17148c6c3c63f07a113b6276858e9b0b3a0c74081571ca935f61818f649ae70e0c2204d6f882a35ae1dc83d29ad3157c7ce4d65876e100c1e94d5f8706137a6acc61d094516de15385b70ae5352e24384a48db3154c36c45b18b621b9a6a3c5b7054d1b6615385750b6f16dc36c41c39fae03e20e0c1c1038615026a1c33506e636741c64d3d80a206ac2d14d3b8356072a69bc0d3053934d62aa85968dc31b843664d2f8772110a686c4a919ef3dac2b94cef99aa136a673c51119c716cc36a4cdd92460bcc503476185e61e023afc43f070d1d7602280e68eb7413c03647578112016a3aac04f1add0126024801e8ea73fdc1344751814604223a7c6510dd61a0431a84fb09b214642ca474d86063ec23a5c4611ab11d1617989428e57115c240471d90f60bd453f471187fa3e8a380c48509491bbe1db83fd07a51b1623d867f8cb21baa334c45b0901196e135832c8c93077414b444588ae163a075c45707bd0396075801301c90dae27d859682cf33dc1b5865b0ea6059c222875482cf059c3af865b0ea619a43a283fb19c61d840328069085e10a437787510e9e155c23686491a6e194405c86eb0e22166416982fb065119a60b3875f19c61d840328069088a1d5421487510e9e155c23686490ca21bac2cc82ff0e551116671876107f601940348465088a19f42fe465f87820f7a32dc4550b06059c3af85430cb61b1c3ae465b88aa160c0b3875f0a86351c2c7461789ca163a223c2dd0af90dae3a58ce30ec2019403480630cb61d541b586690e9e1174228874d0e3a1d4a1b5c36b088e059c3af86170e9e0f7c38085310d8a1d1230bc65b0e96059c3af85430c2e1d4c2c1858f09ee13c41d9465b8e96197c1b581670ebe150c33f875709ea163c32d853707be1d3a33fc74b0cbe059c3af854300d2018c33f858f09ee13ac3a6875b072b0d241ca467f86d61d2c29b867f07be0d343a7465f88ae19a43a7436b86d6197c3a7835b0eae111c1ee84f7067a059c3af85430b1e19fe2c0875b090e330425186610d55197e1b584f70e96196e33481670ebe150c30b87530b06163a30bc06500d219fc324436b888e1d3432f83dd067a059c3af854300d2018c1cc865b0c2e0dac1ac875719821d6c26ec5811a5d0dae19e806300d21d34223865f0732196c30b83dd008e0d9c1b581670ebe150c671876100d2019c2c785810eb61374677470185ea0bcc38080dd0e21197e3a6833d0e9601a4031865f0e9d0dae03480631a8634f41cc436386c6005c1b54395872a34f466044478e96111c3a7866902ce1d7c2a1806500d2337432487530b06339c2c74d018a7a12c2673c74b088e1d3c034806309ee340266ec4470e9e19fe34086350cd2059c3af867f069a1d5c6a18cef0d0218d40b3875f0a86338c3b0806900ce13743ad85810b1d19fe673867e999b0b7c2be4669999a1d5468684590cfe1d34334834719b93336032806900c63334324875308a634063a683470cbf0e5432f8ce78cd233767c38750999b01a403186810c6233343a984530e9a)) (q (ReplayFast.packedGroup 6 0x101420f87fea363119c8774dad8776118c7cb461589f6441213ec3831b5909ee30a86b683530d1c7c340bd84fa09ec0d480bc9adf02e46b7463187720e0c208834707a20e4c318866aa35f0d1c81451ad81721fca8d5c4fb0a1d0d9600a801d06c946a61ab84b0a34f104c20b841b0fd533be6778572a34b2cf41798990a347154c2a78a36a343122c28284daa33f13ec7b250e1a1c22cca8cec54f139d421e843896f137610444c85087a33a421c20e895ea33b259420b8986a1c3107458550ab891613e48a84c23984642ac870919ca077308c855918d101640ec60a4c23984646848cf4c239816308c2058b92a343100420b8ba2a33f2f0c1ff8c4ca33b30542028b9ca33715342a9854f14d9466624981d70961465e2038960a32b122c27c84daa327154c2a8891aa32346443c3840912c1464620f84050f1926564ca89b108c6268a4cac46708ca26528c7c4070f1946362108407083a1fa28c5d18b081e108c5d1518b8fd6102c40851898aea461e2a9855113f945be22f916f07bd13b62a284eca30b154c316518389f63f8a3a7c3830e9d07f62b581fca3030ed41ef517f99ce19ba8bec4ff0a1d45ee803866ea2f311b42ca4faf88ce3eba8bbc36d2001242e48582f516e545d6203841d175130f62328c3ca2e70c0480944998ad612642a0517188da1194626516f87ca034421c516d883a2e928b5c46d188d45a67b58570a2cf122c8a8516581163f7a7c5cf8b1f4933de67b8dc4a2c7361c6e25161869a37246c3cd870d39457e1dc915d876e310a5c3c351069a2e1a8adc2f316113fe613a8ff8a2b30d4467c515785e62d5a8aac0b30f3944de89b869ca2a7119c2ca515186da102c2ba86d50c6612da8a7c4850a9e3db28a6c2750aba16b28a5c659228d452620b8413115d451e2338478a28b15ac15c514381721daa8a0c2f3109d07f610081fca27f15842cd513d8a9e15ca89dc201097944e61db8894a26f18fc1eb513585ee236a899c2f3113944c642282f5128d44be2338998a25b0d447c250f7a1ee2752895c1df048944a62058570a087410c86851278332064441051258a6e163a879c2f1108543c687990f0a17342e444d5123a2462ef42118820a247107421087eca24306643bc46938d2611ea61ec46718794206890908099931534664512185e60bbc53d511f85de2b8a86bc2ef21ad447600d801701cd446e1768934a23301e488bc4131a4615da88ac2ed1275433e49b82ed129d433686682ef219d444e179911185de2a0a56ec2ef15b9443e1798b3aa213104c884429384ea0a4a886c4130ae21b3c69186970a3a1294885c1c720ad442620b8bbca20f02e481b51058ab20c042cb510388da265a0bac14102e9440628c85709a47118436786671a45212e178884a9fe7122c2a78ff2a1ff18fc34e50fd882e22ba87dc85105ea254a860d0c10dcd43e627f8fa8a1ef0c0449150f5867a12c2879c2f705e6228a878c85705ea2562875d0eb2189439e17b88d8a1671b3c2bb435fa1ce0d7a848d091216542ee13590baa1df155427f8594a1db0bdc45d50e985ee243261ad0e9186943ae17b82f3114143a627f8c2ca1cf0bdc17988a497a713ec2828bd2985f13ec2828c2e981311942338c08a1cb02ec05c877ea153105485450e389f614144e550e1880e10745c750df88da312286eccf90d9d436e17b885ca1b33ecc1eb50d785e62a3a86ac41307ad434e09f813ca1a341144aa50cf85e629fa866c93105da25227c4c47d1f1215da619c4f918651b863708574a1970db425b50c9869a3e1a842d0952109415e135824a97b3415c5ec4d398c7e154469c50c789f63ea2862c85505ea255a861c6350dd2165a1afc85905ea256a0f5c35f03d612c2860c6d10cdd34d627f8d34a17f10442098bcca17b0d3468650bb83be092a845d093211542e60c987d8a16f254417a884ea16b42d417b82f3112542d642382f5129142ce42982f512a942c60cf8762a15f24fc1788854a15b027407450ab8822104c1fe8baca15310441fe87e8a14f0bbc3b350a5a1420bdc851c2ef1101428649b909f85e2213284ed09921370bbc17b887aa133211c1788930a12f272c28289d8a12b0bdc1778886a1270bcc17b82ef10e9424617982f7113d423e2a685531251423649c82f1109d422e841908985ea0bb441f50878822104c4b75085927a0bc4429508390820bc44955081928a0bb4496507f90860bc44964dfb88b637ea3a6c5590e99135e04184d68d6b05fc35a4687810a1a1a805c083201540062aa90009c0f018c70340ff831203fa831c55120c501c601680708e9f13ec3a7507d88a60ea269dc0271a7532d60158cb48d33046434c50118056404283dc3011f3d08a602782288ceb020433a4d4189ce3502360c03f0d8141e617d832aa0ef0bcc1778724a0eb16d47af507384d60caa838c0b91ac91c2e289826106591c26214857c872b1c24034806309ea13ac27b870f0e2a0e54385506f867a03aa836c51319c615da835c53f057104fe08386e3027d41a617782ed0f091c7638e82ed05e2224a832c2ed05e22252831c401076e0fda830c76d0ed6105c3be505f88ae0f8282ec55b0aa2155c6524bd7a0ae2f5c27c8bdca0af13fc27d8bd08eb7008c3ad5055825a08aa828c03901360494071504d878211323adc0810eb6016a24dc4e90936) (ReplayFast.packedGroup 6 0x412447b42e7a07a23c444c830310ce0b9c6d2504989fe130c47942e783c60b9a804c2fb201140f644c904911ee0c243668f610daa09ac85188f5110240f469a8cb311e540f644c82fb060640f443350a389f61a02824d1f71b4b428c4264309861223dc33788f9098e0b6c26688f311e222bc24284ff2092098411085110d721a5c6d284a2a09319bc8f788f88613133c33788f885cf0afc13f41b785ce06dc18490488d03121c30e86350d0212928bfc4fb24a60cac130917e9faf160c7eb52898d2e199c254829107a94a1e012809102aa021c0a28fe700b94a1619a836ea50302440bc8144a09b1144826464d8cce19322d8c5570b62404a7e0ceb71f8238e293fcf1f096a3c6268ac45f1a2949f61db83f299c7338c2b9525f9dea48ae1f88efaa38f389c25a8e32a35f09cc2d650898d2e1aa438086818d02071c1138244a0fb01ec125500984c20c9a7aec4f5201212c20e0c1c104650d2e086834a9d9701e49154cb588be471a276c57f09d907ae27b81ea8d5f13cc3574a7185e64222038c08500e11c86274907c8e3f020c65a465f88a2197a166c565059a49f215dc081057507ce02881f28c3712d430d8f5c869705ec92f405980b228b422c857f25020bbc4f7433f8a8e10dc6eb40f58b66143a078c9ef05de248a02cd27f0e421c7c1d7859b227e379c50e8a6f148e14c42a58a7114d610341b685710d9e1b5436686670c4616cc7cc91af1e960dfc287844906960cfc02c8501149e0eec1fb80f501e2044c8298ed10b4e084c0d98ecaa4ff4a1493f8a06a35f113c22b8a4f235e28e293fc7ad24fe0bcc16a8922a50b49fc16c87aca4ff28743d6927f14e2291c2a8840b250a10ac51c857107561b3c516866703514a164f7848108b60bc443652838a4a166a940cdff124549fe2b0927d885e15f293dc57f0d8d49e6215905ea4ef21b417a8a06a4eb248c17b886ca4e710ac24052719d2a38dc0878eb49f3f11947cf526f887e0e1a936c53d0a5e0ada7f3cfe70b7949ae17f879ea4d3421c1798b3ca48b0d84922526787820f140a8522382ee05cc04e875c98df011c0734c09a2e2302463751e5a3ca2dea82ed05d244549964c390291349483611982489f8f4834200841716193f167e28e1f1f8e384a931c35907860f92930c2fd1251494e17d8f649d3f028c0804e8582e640b40bb4e7f9cfe2a6c20b8aba9cff104c9294e159d3e3a1470a81131cfd497e04780faa4bb09bc1254e9f9c42387408c8e9e9c4304340878e209d8f0d1c5e145d79db2390c78a8e9b0bae3b1a92dc1030571479658382fd14f145768f2915d1835351e2a68d471f4949062b5924b0a8148c69189240a4b30bfc4ef525795ce49562338acea31746348c55253883a2a52928c2b9014a1502927c0c9003d49361408283003d49161ac9244a4970a14143801ea49349243f384211725492620d84130fd5491e28d83d0a48b037491d524388be0f042268169198949065478303141530262338c4290233024408523f88c6305a91eca9105de256a91dcdb105360a0400f523995fe141457c523781ba0a7290bd209242d3e9e1dd846d1f4d48d6067829ca36711b454b50e185fe0c044f24b3da1522c6c59e841116bd42a6870841708262c42625c78f08da1e3260ccf1b1e160c84769481d85fa1f2a408cc0b08da3062407c80f103a11b44084c21a15246ca40fc81f08c6206a5e0cc2118960ffc5e0523394fe0c0c4fd523186020bfc4f9522f88b61af204fc09f014215028f8c54d23e148b622f8176a4571184300522988aa1122913c27704ea27a2912c09d02e5488e2a78c5ca33b15cc337919ca443244c181892aa43f13ac90ec5812437116c2c75217a42e2cf2904d2090802482420d87d2a433103c40452099662103c3e85207a412481c20c84031759485e5a684030fc1467e180919ea42b1e2c211895ea423484420b841b0fdd484e20b84230ffd4846608840f100d483e907841708022ea2907cb9908163042906cb0b08162cc2905c3ff08321e32904cc15101610345ce52078fe60ffc40c5205961a27dc07b87cca407281c3ee80f7169148061dd8ff8a3ff121c6d751fd8a9a154463351fb8a9a154c53b51f98ea205c27cac46d1f2947de1678d2ca3eb03dc75a51f3a3b20a5a7cac3bb1f2947ae1a891eaa19713e48654d458d2e35128f8c5570ab2292a8f7c2db065947b67e98700a3d70d345c551e786a2479a8f4c63f1f09479e1a68b80a3cb0ee41dd8c14a3c7117c1f051e1880e30328efc4210f0d460619e9180a3bb313c2058bc4a3070d541f250c19fda0fd2664d0c123051b862a686e08dcf404c66486e6a3b710e41f051d983aa078400f51d785b234b28eac5510aa6290a8e9c2f3123d18ae3158d2e9a7b18e42e34b559a7a06ac5aa4f6b9ed615da7fcc5531ff146263679188a3a315c47b5cf6b1a95472634b86671a9647241e951cf8abe09d429151cd869225922fec4110bf918de31b869c8d8b1b142cc51cb87fa44b28e4c0ab038e0a6a253c33d094d471e068842d07c1203e2328467101d430e8618681890e136a26cc68109b147161ea90ff1b89470e05583d6a3830ce41b351bfa1fe12a28dec35122c546ee01f80e6a373156c1db8d8aa36746cc5c784090fcd46d68da8ba308061faa855c551215546de27d917ea36b0ffc20c8810a367)))) (q (q (q (ReplayFast.packedGroup 6 0xeca1c5c2ef15890c9619e8eca855f0c0c13c80f7081e351a156c401225908be8fc813484230bbc57441e783ce037c14d41fb821603947e241b1811606c2051c7b1103a0c0418187b280130a8c11485ed2555001e2748cb28003396c00081fb1c9500069248e4f0012401412791a71c124c2405180070212040c14f810b0001001e73090052492393c723824f2612001c1f88e5e8363094c7f741a7891e12c20c2c4eb049503fe19081a68147397c05192491c9d028e0d88e531cb6398425a80a31c8e03fc14f8184800f12d400341b1a612028c72381891cb60fc49838007001312d47304007800e00241b9418585460c9472b40ff9cb6028c723808d1cbe03fc72e4183854607d2051c22f030639441088e4f014639249838e5b1cc2397c25a8185036108be8d38e09011240120c1c1831cae08bc72a82ad247908be0518e490422393c00c82331cba019498380510bba04ac2698d41045e10fc72f422f8036004c1c6838b06620e3c1b38e588307028c72481830422393c983808d003239841578e5b1cbe397425a8593087e11c435886570a1608bc26982331ca111c672f8e5d087e17dc304814508e2065c72542af9cc2028c7248065260e060c1088e4f00a2176c3078e5f055e12d472d42af8b264c1c28584d3014639240c182111c9e4c1c00c823303623942108c2af1cb6028c7249307042238249828e4d030a397a726c2111c12014c032930f1c9a3ee2987c10b020d4c1e73093071c9e0974730530d8b364c2e29784e0a61302248d38e08a60b0224982530784a64c12726c0271c994c161078e528423084472a50059ca6087c72a4325864a3952726ce55040a393219cc17d04a2194a024c33900910abe1578e548363019c0d841fb82fe397a000c1fb08e63fac0009004a493084c72a523d9c9605e43a88e48a34f088c72a4ebfa492469c211841d10011dce3b6877308261df23a2d23d05da1d126c2c2ef14fd2bee278826d25c5056e0ad8d8494db3afc57d82fd14d94c0e5348b6905fa2bca980d30114060c0c543530186020bfc4f549ed9d7e0c0417f89ec903b1ec440e87e2a2ab1e1417b87688f6345543d852ff9da6387c08b8e9ca3cb48c48f252fd94020c0c5424e7b822e047408f8e7aa4d743944065069a0d21ecc17987829d9f3b3c71848d58f820bbc3c940e9807e03a2428c04701d10036006836e8eef1ddc46a80b910a1455693587a0a1cb43948aa8858a5f70bfc18089e8a4b30c0c7d84b4f8602496251fca3f15860bf459f4ad195a2293417e8b4ea5f30bd41768876a5ef0bcc4b452f5876e10041e952f3877202cc1e950bb88b63dfa26cc4f5217511061c184d908813dbe27b8f6ea5e33b340898eac894f0ed428e84a705814bbe115824aa5db077491a52eb8aa245a2974c3c7089145a68b48dc4a5cf03443a54d5389ea354a972c07b04914b8e0ee8244a5c30d446e252df8a8a149c292854309a2083c25e504fa09e19d23c0c7810f4a02ec3b252dd8a8a150c96dc20109a14b6625e84d0a5af06ac0fc52d58d2e12a2221c6410ced0b8e17184428c33186494252d3882e106c3c352d185e61f427e9cfd309454b3e17388faa59b09741278dc6a59706ac964c24f03354b1e2e49010a58b0e841b15157a2ae26ca961c3a119714b062e4806e8407080c1124139827237b46e683790446333a09cc37506f637441118cd0826f04dc1118138a57f0bbc73f483591b602e442b4829934202e440c481f906a02e44e647ff8f1a1dbc05d87fe901f203c40f8828a57b13ac24a84e299df122c27c8cee99a70b6c66952bb89f2143a95cc2610d0131d62a38c74a4a30ae49288102a56f33e469546bf802a1afa95ac08920b54ace22e835b07bd09360268089049a14227edc5470b063f6a7f1c4651fc54ac62a884631f1943062ab90c10b314abe6e4841722d14ab602383de9f373e141db8f9a9ae70eec6b94ce389f6136a0add2ad02b6338a67fc611204e17943108cfe81430274050844c8583117c1f2427f858209fa7c8c4ff0aaa3e42956c16119c54aae12d81fa9d7f2dbc544830314090ba61748ac09ccf11741f34e658a420fda671ce6702aa39920adc15b1d7d183667185128b9f18342e752a9804e01727e4cfc9023e044c75a52a78a8e1112952c0530ca54a8e011806ca543025407d529f80460172309c01300360d9a144c01d00360a2419c45d18c26174294ec4eb245d4a6e4798777033e227294cc7910f1a119c3ce5297917622bc23288aca52b028c0814f8180723e02342c03901cd003e0098060801300240078684a527119c948d291033e06643b752918fa6064c44a477f8efe2d843f1819311491dfe3bf88fb032220a23bfc19f03321dfa947c04f00a20aa2946c22b04494a2e2788244a4a7113c22650718cce41c28f7c2610a25428e06b829c9a7334e47c246e7880e1b9a062d24d003e031414c5049861e0ca22cac54f0a0a165281ec58109d21af26d2c34911ef143c33084a285cf22646d282e711f2133c47b88f304d60b6c19382fb01eb34d407a86e885cf369447982e709e223dc804c4ff200e44f26d2c4c505ce23dc26388f90cde1b542d984eb235623d2184c6330dd103d627f80f485cf226418486d50d9a16cc7b082e7098e0b6c47984cf11ee13fc69a90090a210b9e440903d11e223e41738f650996) (ReplayFast.packedGroup 6 0x2b1a819d033208b24cc1788848a0670bdc177887c9f630bbc56549af85de26ba526c5530a9a2932349d1f10abe29e218fc6e1063e1a4a7d1c4651f15320e6048c8281ab031c06a801e861b062c1864f9587fe452a72fc1791cbd060e12d8182849b155c8a9406780ce09327c4c4e509c114b622c852c9f0313dc7eb4e2188ba460a700c44f0891348616a92ec99cf04947c04ccd8b024a725ddc081253d2ec6137928a93ab0fac7b949d382aa4a024b5c56f12d52746278925c9393114469049c189ca32ca4dbc4f1241926ae2a89150933b0344916498d8aae3e52088c1111c4125ae2a6905c927b1fa49034499850a12623a9cba11776119c5d841bb808a06ea325c0e101ca011c32f418183024a822e2c64b0b8a016a186c25f06191ad608a86b480db02143a9806c8b1b09742c649238a6241aa348c48508021a42429c8530326067c44f4853a2421f72368c35108264ada346c41d08f21a2c34686970da244046d7479786463e2238ac5831f451c4e86e85768d130edc69141b5836a434231bc6371ea117fe24291cb21fe3112223c4671f610b762788c7484c70bf437141b5836a26dc4ce8263080e10244e984470f2d098e4b585ff13aa098c4e981b5136e267423385570c59098e2ff89d5133a0b744e881b5136e119c23c86891ec246c41314447933a17fc4ea81b5136e119c16e89d1088e25aa2ffc1b505ba0ecc2ff89d30a8615fc9438f6f10a5194e07b81208bff36fc491899d0aa206d44db840705ba274418d87130e2a15c436a86cd0dae16cc31386590a1e144c23c847d04a6022c23486530b4217fc955893d05e2068a4aac30321f113068198ffc85bb419c84284f105ba26ac2c184550b1e14a491442dd933a13040da89b708c60b7423c46638afe31d216ec99d077606d44db846305f6130434686890da2198c7b0901313aa0c3c4918f970f2e34b47ac82dd13a51a4683a8f84898306d44db840512d5111e0da89b70d221bac8d889c9088e130421689c10bfa2632348c1b5136e101434846e384f235a2166c103059a0422052c45708521adc16681030136029482f46b79c021b8c1f04597885634522b1c4f718e911be673857287e7042c91e434f867a470a0dac3af13a20d3c4ea927107f60fcc4e98fa50daa16cc2898261208a25540da8797133a0cb41618923055e24f21f9d0d1133a0d3c23783af13a227542ab86b71ec20fcc2cb82fb19a511be1d789d1069e275428783f389fe098e26389c8836b26741a792ff260a255487b89d50aae0ebc4e88f8f09fe27240da89d3085e158c66641b5875e27441a789d525fe4c144aa90f70aae3e3c27f89c90a0625ac08587130e2a44a40da86d508de188c2d9851304c63fbc26185bf1382102c1f9842b131a42f41a6905b07010fce1f98480a60b0d3c4ea855707e612041fd842f13a615c436a85b305b20ebc38589d0a5ff0ebc4e882cd13a644a436a85b3208a2554162870aa2530d3c4ea8557225225aa1f9c3f312aa4bc616c865a888f158c22343f388b60bd4429434f869e44fc4e9434f869e248c6df90d086ff401c2b8434f8aa60ebc4e8927107f61c4c38a85a11bce26744e48fad0daa1b3431185b30c4e3e649558797085625ac4c6836d1e960edc1bf83f320c60d3c0c4850f0a26094c0448fb8a557267417d8d6904f224f2938d271090147d620791f4a50f0bc449e527188b64212895c351225a41d687f84a29fcb02cc83a92f49957115c9394ca9890a12da651c4f504d644aa64fcc9f194614146534c9f89f613fc64f4ca5994a32ac27c8ca89daf4bc47174cff9dae3ae40898e3a80c7018c02680811fc91a3e0d58085005a33fa2c6c4b50d1d112e0bf817d0dc102a6054858d261902a6054844aa42713ac65951b583ba192414e824b0a721b046a4500188920f240718047007e1c826a2cc170836206a184c48521de0c248004c2189f635146e24c0b89fe195a3f4c7e90816484a3f4c7e9081e106c5c747e98fce10043f44801984246d45c98801081a302a924c45d07bd48f61ed8e5ca47713fc69a8309097147e67648ea50226389a8d3c2970a6615f223dc67d0d16058c23d41a789ce069a88ec2790d8519b633690008ba300bc1a985d100dd40162038ffc9f932f8c5e28407175d3dee4eb82ef160539860bd81a49cbf04649434e5d808e44741b44e25804600b40178e248eef259c4ae835112bd110e3bb8443016602ec3ca4443900a02c44c5436f88ee0fac1b784430849396e188859e9cb30bf41818b1c9caf0b446964e5589e23f6a729c49103d217b2728c1e92475393e04e814a9c9b00fc03d4d0185ee26f2141c1e90b1a0a0c680829a8eff1dfc7694e4ba1c227f2724cc09191d391e27484e08a5b14942968f7a9c1304c43414dcb85aa48d2252c6970c4a372c25246178b02185a636d24d053531161a884a2987f0d7481a41218aee04842f886d684ff077413f4add89ee092a47bc8f7150526c617a82ed10fd23de1788896903b006c00b80e08f631ec405980b910a91ec646c80b1131d084610889bc8d632b744d8411d987e119c6364117a4e2045c73e811d1c31045e08b81111c25195e24288f68c1f3f2497f46098782153466283e507f617de19e916885070d641b083dd2475032614180c91ab917b627a84b08bbb009c622450b86ce010c0bb44718996)) (q (ReplayFast.packedGroup 6 0x2f548868a9a97ab14a47004701952a1c041db8a9697a345646954bb5a10205647c08b85952a2e145494ba788364ca25c2d31d15391c460ae88768d57475c81d469185e222e2339c2ef12dd18ae85f8bbc837309b49408dab037208cc2bf8f6f0a4e3e221dcc2f312cd0566339857f02b21aaa169c4612079056634883b90a8619cc2bf8f6f02b20b4c23dc2ef21e50b4e1dc869105a6196a0acc57f0a863dbc43b815902bb0bdc49641598a8613dc8178a9b153215fc7b7887705a63de41fd8a9708c605746b587110cca0564315415d82ba11ec6974b7d85de25b21dcc6730afe0ee4355ca950d2b0bbc178895f0d2a22a21dcc6910ce615fc3558b7d07722e0617782f112de1a5445c43b98ce61a443558b7d0afe0bbc17883b912c61a5445643b985e20bbc33983b91702210c03c8dfb222e25925c0c2bf0a920ee4178857f17022e145c14b91838e372a5c2c55305e215fc27b8f6f205e22d4457848708264cda5c1cf6f10bd2e062a483b905e215fc2748ff1205e217c4578553082615c4367911d090a32cc4594b7d954a2a641dc8701125a0bdc43b8079222e37ec54d4701857e277c2a987011542492416791d11b4e3ed2380c2bf13be154c2a4857f09d23fc481788771cfe3ed42b880ab01661b3c3da86971aaa071c6f38701153d1aae339857f153a0bbc178896711621a562a48f6e8d2319cc34a8690849313dc03c82488a2316cc95c85108d2b13dc34a46918ce613dc34846958afe0bb417890811fe2223a348ca7b0afe42047f892f88ce719cc26793208ce74c843398b8115262df43488b09098a2e2c5c2854f170612141dc8dbf141e44743678b7f08023eb2348c2ed152519ce990932f266a13148da8b91236a2ed43488b99173a2e5c2a78dbf142209e49958487070619cc2ec86ab0c3a137c3808227038e2ec2348c69117b6121c1dc83511b8a166c34a854b0ad216b413c8a208d230ee434891bd0b3610042b4932d174d1a461a88bd10d222ea25dacbb5265636fc5088b9d172e12148d1911d0d9e3eb41d78c22976b36fc1a883b926722f54510848504f22ed299ccdbf09ca0ee41a8932d143609e42a98fd32667120c270532d86a212142a786911fa609e450951b597662e548da8bc9265a0ee45e6848b0a9e36fc9998a19266f447469551b589ca0bbc4b3826f059e46d299ad32f26324c84262933506a24cdc58d8b150d222c3299bc2ed265d4cd698b932ea6672f34998c40117494cbe54e8a95263b2a9498e8de7153d4c8689f9320a65b379c5e3532b87762e3a990cde709a14c569909314a6534564859532788022a5a98ec3512639479e16d865a976b15747e94b9197222ee45da91e70d222e82992c4eb264715fc1778d4912bd4c862a4931f85de259a98ec691152d4c6e98b8a9ca6330bb4585531785da2c4a98ac4eb1efd4c4e1788a98a6230bbc4b1530f973a47ac5e643c7878e1122984c1990fd52eb622986a2881310245d65249952e100454a435586aa4922927c0d9249d432e24590caa60f0cbc1a94653881e194a83cd0791ad14c160f4824aa6073cac77c9301896a3cca958c40725614a7e94f829a9a2f037468b853f05814bfe06e8d170a7e0f82079c0f303161b62976c4671e614aae955829aa56f106c05991b09b4f071c6d352ab8a7e417a950c0dd0581358e2288d62a53f14fc1f2529d83ba345a945c54f09f211ba943c40709814a0603c8adc9ab335643354d39880234e26acc4851ab149c62da92f4a4d713c46a44d3f9c8e14ec69f4f5b87823d6a90cc0d72431498610492d8a4bb27844ef834913d548661688d96a40f117c1f351cb81664bd2898c7771312440e1a3897a932b265488189a49d5b166c18c424789c2091a526c55114993aa67aa83e487b33ab41908ea887930fac7584247837e091a1e3c3c9078e007a1e5c3d9079533be2a78cee90a744c4179885290af0bc41778856a2d7108c20588169fcf0bcc4b645c385ee270a116c5c30b5e08b2271c9d31fce329224ec4eb093a08c4271410f821e018a7dcc401243120d6044804d04a63ee212cc259106a2232881d10313793d8e8b58c869b3b11942318bae99ab3d647b191048f5f3eb466a91948ef71ec43bd80bb0f31100e6ce84030f5e1e9e20087a68807100c20d8a4a9b3b1e94519840f147905be0b7817708aa0542652c025010e046402d4409a3162f0c20487f2993f327c6524329870e367494242bf861e0afc19451c38a7e0f0c1e291d91a2d46c61a8913718892eb68c58819175a107c6264f8780f21802326c3ff1f0e19341be5183890a36ba880d2b30a761aba7d0c4050776118c7d050e5890a403e1a68d8a9fef01c47fb900e9c1f2d3c5534115822a383a439d0e524d62374058899284b3096441ac873114a0c0c42e480b901644043c1480b816202cc498477d8efa20d405980b113211df6405877d01761e6a8a9c30105fe24428a5d261128521ce17f82fd10e544a64d9884f03322542890c19f03222202880d10110f602e43b35101817602c43dc50ff96ce0bb457750f9841e06fc121485385ee22420c1c24f03561a3c0c1482590a62d6c47a8191104943de17f86e0a1bb4c0498150d1950e0bd444150bd8a6614ac29c853f038142be85782ef05ee222283ac2f1116141ae20e8914a0bb052422650138606404a82dc99905de) (ReplayFast.packedGroup 6 0x2f3c5cf93291f022e32691c54901522a7454a932713be154c5538aa31f4a2f443678a9319f20cf4691858322fe2eb45504d23954e08ec86380790e422a825a7c4591bfd22ee55382f11175284e88689de941f284420d87a285a336ac16848ad94224ca450742d185a20a222eecd2311510b462ee82d501520b446e580cf05aa116c0b88fbf043a04d22eec0a904760c4c49e84370bba3c6a11dc23b115a27da168cc2308620c4c16888ad1e351776268821f0426088c10d84b31e223c047208ee9049e06ac04485dc915b08ec72c8a7a85a3288c51089f713be2854509846d21ed08ee70782fd169e288a054c23b099e0b44552823b015215fc16e86908ce31a4455242d185a219c411d80a91caa4c4a338c23b05a202a42bf8e5505ba22b2168cf971b7e19c411d82d1015215fc16e847a8ce33ff4168914305e208ec7cb80a91ffa486473f82d11f6a22bc7bb86711155450e11d80a91f2e486473f910d85e2217a168d10d10ee05747fe8a9b221a21dc7cb80a924321ed4210819305a22a5a886c23b015241d62bf82dc9ffb02a42a3823b08ae49ea7daca9d263e2a747cb823b015248647da8e7f20e93ed611d80a90afe115c9354f978afe02a411d82dd05113dde11d80a91cfe1daa7b5c40f152d39fe2a3857f08be03742c784ef08720902388ca21081e284a338c55f08c60eec7cb8671223a121c24288b5242622ca285c47b0e2108ee11d82f105ee142c496423b8476142c23d88768a17142c6d5c2cf0cb534ae19e8d0c96fb22e43b58421115d2676050864a8a1708ec14443a787ca4a7c1e283c323b10a2697c8d2b14f508ee89f80a904760a24065857f08be151c2c783a5221a05ca144c57f08be151c2c7828908be0c3e1e083c502a205c2144c45f05820e9c0bb424188be0f841f383c30a1508ee7ba80a904760f04187423b81520a24065845f133a08ec0a88172847702a406d857f1cfe117c2a3858f048208fc11d8f55065a084c7bb499d81520c3e14480d11b562df473f857f087236fc7fe42898152117c1448531058205c40bb807506ce006c88642899b5615fc73f80a908be151c2c7899d07820b040bb8075047e0d9c195830f05112676054845f1ed605c40a89267003626727b5cb7d01523dac21c92069ed702a422f81771b5615fc73f80a90a8e01d41b38dbf05112df605491430cd23dac5be8aa29ed702a48a18da70afe117c2a3858f232e3ed41fd857f1cfe02a422f85470b1e13ac6d382ef154a2a5c3da8aa11ebe154467b8f6b0d9a0a343138dbf04d641e492e4fb589d643cc0da8fb50daa16cc95d8de712d1465e054914322b74c7c54e51438afe117c2a3858f01ba32040b882411b6244364e48150a1e725bc3c3840f12c142fe5e687ed081e2e9281ec19d1f7940162078b7e9ffb117c2a383e107be036c14483668e171c2c5524fb592de3ff44b04fada32e25924cec0d108be0f943a5899d00860d9a7ced29502e108be10e822e9d3f3a7c0b84e7f9b564202700c22b190137ee3398aa49b5702a406e81dd053614cc2cd4da788be49ca6c3c62b228535564af82f7115116d67ce85b52009348e45c84011155223e17a88ae8e030bd4454462b817602cc3c344c186a21f92168c46309810afe17a88b4855b0ab444782f712890ab617982f5108505661a888a681530b44267815905a202a422984ef0afe3524380847b015206e416840a985a21c040ac80a90c5611542789322815302a46aa8d230e0241d4178847b1172229c45588b5057e0edc1568551090e217c33282790b5902a66aa80a902b135560ac82d10e020ebc611843108aa0d8c2bf84f124d63dfc6f782ef0eed34be935931e9a471c046918d2a97ab2f545844d2b85da0bc44474d1b9a36166a691c1590e020b44695931708aa15fc278926b0b1e0d8c61184311a4637ba695c2d10afe4a0c81f4d2386a2456c3bb4b81890a156c8f6462b85e222a2168d13f0e0215fc168862b17012e2e27b8f7e8e170bb458d4695844e09846d5462b85a21c040ac8b8b0c56308c6df857f05de1a5438585531f022452385c2ef1a4615c47c0870b08f5348e7c089648e1701e4229870b1a452e2e1d582d08c5705641688f8121010b4638081591a560b445cd8b9d1716308c17782f112be22a415f84550c552e2e1688b9d173634ac3808159089e2e2c6df83fb0c5728442a985710daa16cc9928b991bce4aec5cb42d1876618ac0ac8b8b07f60b445c48bdf1bea2f445ef4b8b889e1202168c159089e34ac31587010afe0bbc17882d1171625bc45c8d4909d62f6c33483fb089e46f4385c3b508910b4616883fb080219a445542d19b7e4ca450788a70aa619a42b886d50b661c2c21b82d112b934ae38093190c561c0469582ed16122c6c59e86d1162134ae0ac862b0e02113c2bf82ed21022c2458d8d4906a213ac58b8dc50d3a18fc5eac2ad16192e56067874a8c571c0498f81590e022e541768b13179a2f2c15f8a190aa62f54315857105e21b5445885b308aa143c98a8bc91bce13e45e34bd58e020bb45898bcb172a2f3499882bf1432154c38085710daa0bc42d988b10cd210dc168870a976b14746224701a27e1c025c2cf8115251b461a886d10a32146c6c384a28e032a9454e8159176a2e143808dbf13bd1c062298a950afe154c380892d09ee0bdc2c7887700f2))) (q (q (ReplayFast.packedGroup 6 0x23420ccd29b032206644114b859c6e3a5408c8ed29707118c644467190be19c25bec2f11135220e17b888295e70bb45794b1b85e6266a471c2f511c52a86227858e953b3d8c635444d8782114482e809d08992a6e17a887c9533151c2c183c10a812a4e2a38f552481285e19e8f84892f478460f40cd81be033206ac45d07863d5406a835d07cd03ae22b853b092e28541b380ea942b4ab41f04a1388462eba4efd2d3242920366a28401081e20324b4c2ef150125561778888927f37d48fe492d85de1f1a48ad10f131d22de45b88bb85e60bb449f48b7951a0bbc4ab48b385e6267a066c0cd003d185e30b884f05de220a457c2ef15e522ae385889a914f1e4c17987d890bf0bcc3f5c2ed127119c63388a868f47071c940474da282226a385c2f505ee2542355cb6506d62da2338c2ef12a1185e17882f7127117de1778aee8b87170c480459593ee0bcc48a42d185a227da23dc09d01c50f9645982f712d10b4617a885e82eb05740ba8aa5051247dc33942898e160576120817505120b441f285950ce211ec2fb82f1153610843da921902b917de23d817504820a2416883e50b2a19c42a982f107f62a7422b85470c2e2a84278858f0a6e41bc67b447b82ea090414482d107ca165433888770bee2df490c847a8ce302a435582f101521aac72a8fa50d9a3e6454c867112a91aae43b874d0bee395494b45f799561dac15788aa8b2b05d414482410b2a17dc1788a9508361ed4338c2f71cae24b22fbc8a910ee106c8308e5708f516561f282d1048205d42ca82f102ea090414482d107ca16547d286cf0cce2a7454a82f7125a395c3da80b325e60f5c54c8351170916562a980a9115222c443b874d09e2165445792970da2229c7eb847a8b2b0ec45e888a687cb090405488ba85a30904509428985120906338817501522e0c35582d107f63f247a683e5231a034468a82410a6e1aca1f2ca9b0bee48643f542d188be151c30b82d11f4a1b347b087a30b2a0c0c5c488b71f3e0f9472a931087cb0c0c7d286cd1ec23e7c367845f0a8e185c72a854d176e121c1f2911c916f3e942a686cf177e121c88e83e50bef0bbc4b243e5876a117c06e85f707c916561688fa50d9a3d8422f85470c2e2a6c5508e55153211942ca84c5153d1e8e72a8a170a9a28542328f8c85a3117c2a3861701522a9c5e78a2317ba154c24385750d9e1a5c88e89df01ba0b4425346ab970605d433886ab02ea19c45c188b715261e8c8eb8b1a97130c0c7d286cd1ec22ef47cf8bb30b0611546974b1b8e9a02a458d845511592c6e3a68fa50d9a3d84456858324d61fac8098b1a8fd71fac1578ba28f4705d43388b831526419c17d87a297070ebc0ba4b1b85de2582549c0a9154e47dc4efc2ef12e122de338817513be0bbc8fb8914915b1d4c232846d17451a4606e91c320bd19c6054823b0ce222b434882ed16221b9c586469182ea02a41898690915b05d40548313047619c434887a395361b9c54b4691a102116c278807f1a9119c60548aa705da2c72277c07908c205ca167c4ef1fe105d61678aa50d2205d41678671154916c607b85b08ce30bb41778b1b0ce225ba388c0d71b5119c606e8b82859f1c4428580a90e2222ec14486710aa605d490c87a305e209e418188b71afa19bc27d86cd116a189c27582a503de0b3c0ee826b251a415a3d1c1750e220a2490c87b51ed602a438888bb0ce205d414492190f6a2a8c33786cd1f322a5c4c68a991fb645fc2758aa08e2319c40ba80a908be1c443d182ef12e225b445683fb0cd225744b280d123bd22b61818547218e13740da47a38e224204338817501522a8c55388ad0f4525761208079245922b617d90728f4719bc3668f6108be154c2a3836b09ba2a82388c17508be19c42a980dd0e221e8c45682ed15260fec4ae4a9381ba2a4c5c18b1895270c0c06e86e1218e2a4c4e48b83161d2a4e2368a9297070b3c6cb4a9388be2ea42c08d32915b05d433887110f46154c54983fb115a272454c4a9381ba117c4aed2ff240e071c69548ad81523e943668f99115a08ec90c89558f6a263454b48ada3661b823d1ca9d263648643f682af17491c460ba80dd08be19c42a980a9154e2f3c1768b1d074e0cf41688d0c8ce305d44ef8a1305da0bbc4fb891524321e8c388845f01ba0e9c19e80a9144628647d286cf0d2e12a4168c1c719b105d60ba8dfb02ea02a4168847b05de25c44af896712da24542a683030ce22f444aa90c712ba25a4372c007036919c61fd8669210d0b460ba80a9153a2a544ef892d154e156417b866f10ee1b3c9938bd119f20c94549417582ea19c405481751176284c16886e505e222a445b88b10bba0c0c2ac8bd1218e229c45a845317051b9654e8a9524924ca45c2451189f614420bac2d102ea2a9445686e4970f0fec33446e581522f8c51083030ab22f7c5e68b9d08aa160c6a48f8109d647ac5ed8cf90dca0daa0bac2d11a4605d4456c3fb0cd2348481d417588aa2e347d286cf0c5e2f1c4568a11173609e41818955218e2e5c0ba8b98915b15342c1854917a222b45c38f6f17112e1e1818fa50d9e33e422a85830a92431c5c18f6f170d2e0e2c18d32915b054c2c18b8311592f1e7d286cf0c5e11545e58a1904f20c0c4aa90c7178e2f240bad2bd093a089c1e382eb00ea03640ba4b8d8152) (ReplayFast.packedGroup 6 0x1cf644d8775033e23c237bc867033e1d9237ac6f510821e140c9894e8deb0bd4858884c877f210442a89cf10b10d7e35584b30986424415683bf0e7a15dc36786970daa130c2a38457098a0d7a1dfc5770d9e1a5c36682f305ee461c44a86f50dee226c42e876925d6121c6a58275077e3fe21afd0c50e1647fc42984f71efe14441af48c7938e247c4e189cf12a122664bf8947122e273c4c148239046104c3a0c407119d1cfe02389fe8d5736ac21ac0af086a0b542b784c303ba09fc69090a30e3a105c144448da0ca2a6c60b4435815e0b542b784c303ba09fc69090a308061c745be828902bb4abc28d916082433d5c17a82ed0ecd02de06e91c323c502be090918b04fe231c0ee84c3024212cc2b785710d9e1b343338f99113210d40ae89b10d562d5c5a287d914061d0439f8f4d16ca2cd454380f71b5a02ac05b80af04f22d4424684551d3e3a8a355c9b102ba048425984c304fe226446385710d9e1aa434b86cd1bea1aac6e28d4b1982121c5f6803514fe27ec3e887371f711aae46385710d9e130c2b78ac50d5537d613f88c70ae21b3c261856f16622b166dc8240936312cc09084c304fe226446385710dae196417689b115be349c3e049b185da231c2b886d70cb21b3436789b1158a2fb455d8d270f712fb62438bec958b0bb45718d270f8926c617687bb1a4e2b120aec4b30242130c13f8899118e15c4367856f16fa1c746dc815c913315bc39e80dd0872257239ec8c70ae21b347cc86cf0d521a5c5be84031b8a352c6608487067a00d44d88c1711323d5c7c08dad1cb637d439e4f8193ba0bc442e4f578ed20bc43d94e5b8ae21b5c2f886cd0d9e03dc3298123032601347dc8874913322641788a84982f419454049b185ea0bb4440885b10fa1d9c6d69121136237d43294bed876e46bc8e44a838846305a4f2c767081e21f2463c5510aa6461c17689e491232a0c28d85510aa6458451946ab957a0bb459c4121898a04842b3827f1cb51a464638a7d05e22242201cf5715160bc444f4121824209fc0ee84c30d22100c3558af39fae1f5610f92808807383c20192108d5715bc1208a4d0ae21b347b087d50d562a0e2b886cf0d2e45a46dc91ff155220361768b1e8fab29342b886cd0c4e1b3c333880d0faa36e40d48c528fab30e45418a388d23048413f8a4d03ba130c2b79237253a1a4468b87d502ba0fec19e85730d9a3d845f68cf70d5743fc86e86ab06d62bca5f6ca4d0ae61b3431384c3101a3e0486e882d18a62bb43718a62901b30143fe8bed15660abc516412184fe2934261856f16fa3f6c090871d255e0572201c56f101a100c8cf9216824313141d581209fb73d5c3ee8b7515162d241578a068243130c13f856f024205d4211840b20ca1eea7abc2f505da221a40ac42308162052090c45709862df413f8a4d03ba15bc090829b253e0cf48b4815d1f023f6a090c27f149a15c43678697098602ac7ab81209fb7231c5954f818a7a14cc2b886cf0cba0d241cd806b21f212f27abcf5709862df413f856f1f0247fc0ba4f81918e2cbc7c089f8918f0bd41768878824329342b886cd0c4e1b3c32e86970ade04840ba416589e24a9a090c165024249da0b2c8ff05ea2d92090c8c70fba2cac901889f06920e6c0b28120918f0bd44638779121a23946d783010a3e35a25f2c34d069228943fb80f717c93f5e27b81dd1b2e1924140824913fe01dc9064249846609223eac53f052a1f52053c53f014e494a7e4c66f0a221b527b5c34d06921fda61fc54903ce4702554c34d06922aa260bc40b0fa528fe51f923306020bb44f143bf877e00d42464b4196822ebc2008b9e9683102c20b8c1695073dac40347d59c4230fa39ec55316822a0c3ea873d1f7309e488e8fb5877e123261fc281019a30fc9264f818aa63dde2b886d50b6646aa7b5cabd18220c0c3714e6581ee39946b44f63982203dc40346aba1ba1aaa72cc2d5249a39625becb7d21a1229e45384210ade0b840cf8ed29e9b2d1497a8b3499ab33546234e7f91860bd45934b7d85da2df266ac82116ae098c56f448d8c4e03dc6b482a90356096c0cd86110b4e12341de85ac939f13ec66a4615836a254c30a89ce9cb3031400c91f283db01ac1cd41db81ba345c16081ed03b5395e84b81b48733041415a83c520bd057e0af83989c1f3ee4609841b102d37d60558d629b97247420989189a8b234c97a88e09a73064c23e4d2f86a234e264ac4fb192930f687d82f72265238e4718b46916722cc5a5406d849e01b254ecc3d153934ae4d984131311348e88a895295130bbc1798a889a1b154c2a78a6099b30bbc1798a868e9b2b4c2318ac689c710fc271470b8e161d32635c01503a641f2536c0e51bd63a524f6c9ed14d924ce4a582ed1265125e884849697bf153c5ef411d823a119486f4c1f85ee273a0eacc2b0826321a06cc0d903c2075460f40d9852e0a7406c924c983f493c926829897c7106c46847bf958a103c3df4bdf8aa2154c5224bcd899605725e5c52f0b35076e0ed8f54979311346624bc789ee31da5dfcdf523f52ede0f18dca976724944f8c2ef13e12e96180836a9747113c82e4b9b8ade05725cbc539207d2e361a38bfa808b474c5014041808201140bb47b585de1ed20ebc3c503ad07962cb916e83af07940eb801e971313d49824823a1fa)) (q (ReplayFast.packedGroup 6 0xcf46e28a4306da374c795903f08710f2e34b8a4323fe3b2c51343bd8d2e247c6e291ff067a3b2c48b43a78db237148ff833d1d961b42172c09303e23372154c09303e2004449082f3140907c6082845f00222f7c2b886d50c661b3c34b85470ade470c06e80ad05820f8419e84391c0207c41548dc50f0a1b62154c6d50c661b3c34b8a4714c60db435591830ba62b5451641f194c2371453540ad83c60f2a049c10508be00445ef85710d9a189c36a86330a8e15bc05682e5162e2c5458692050f9a122c1d382e1128a09d48a682a9077a07c438684f104da132c0498b130c361a02386cb9b16320fde0ef8358874f07741e58b9a85cb02b4082801117be15c42b782e5179a1b543198bdf0ade2e6c0ef83cb05c20cde97b83591fcd0b965cd81df0796411a056c10508be00445ef85710d9e1a5c36685470ade0b9419b83a705c20fdc278826d099602b4245870d06da4544049850520ea1f8a386cb451a9647fc0e39281164102b65ef857112a602b45b143f78ade00445ef8571020a0b9419b83a70daa18cc39e827507ee3fcc1da868f03920eec9148b528d1f20cc5a543f780222f7c2b886d50c66041417283370ade0e9c544873c874f117c36a86330d9e1a5c06e81dd0f0a0e9c1e5833d1b8a1a3a19bcbdf0ae21b347cc86270fba480c5a48b6b06da39941fb83f905f614748a885930b422dd2172c10508be00445ef85710d9a3e6431386d50b6618cc36786970a8e15bc3b4882b05c20cdc278826d09961c3424582f30f460db44d58505012641d43ce40939f32189c2b780f707ee39941dd82e52436024a3d1c999105e1e8c6a5482f933247fc4ba470d85e64452049c439012647d219bc56f00222f7c2b886cf0d2e1b5431985b30d9a189c7cc81050ed220ac417833705e61c3219bc82f0ade00445ef85710d9e1a5c36a86330b661b343138f99020a1da4415884105e6122c3668f990c4e1b5431981c906da26ac73283371cad210641988b28d2b33bc34a928a906715c436a85b3257520be2b7801117be15c436786970daa18cc2d986cd0c4e3e640828769105620bc1798794905f20bc008856f17be15c436786970daa18cc2d986cd0c4e3e6408287691056098c179893a905f15bc0088bdf0ae21b3c34b86d50c6616cc36686271f3204143b48b1b1057470c06e81dd0f0a0b041e5833d1b8a209441581c906da2bbc41782fd1cc920ae95d8c54904b20ac628826315d51f3e122824b1ea64a323c2c45f238603742b691da8ed304140088bdf0ae2411c36686270daa188c00891c301ba077416083cb067a1da46f48f4b18a51da662d883304c62bd239ec94b12a607244ab470d8f3207243c646f79f32189c44f8779120623941b68e6505f60c042d0890c8deb21bc43281c910d50cde17d85a0820b0cdc265801117be15c436786970ade0414170870d08723b4c41286930dea121c6e2833d0e7a0bdc37b885c8e7b3fe41da83e3056a0bdc1798eb5112a03dc3b4470d820a0cdc0088bdf0ae21b3c34b856f02ea1c3493a9093123e47fc1d889168e1b15bc19b810505c200445ef85710d9a189c848870d038e474466c89391332254413187928e1b09b4278824b254e08ac0fb4105866e0774136856d09e2092c115856f087217546d8810518ee393470a81208adb13c42a38457254e3dfc25cc31300fd0cde2b7833705c21c340088bdf212243ac0ef85710daa18cc61e8359891633bc27c928b044e12e4130824303de4a3219bc70d03be00442b783370872079c1ac83611ca249341ee8297044617546a941e79b62394c2f6853d03cd0cde0ef84f50a8e115c7bf856d0e7a0d641b084ab1ca2493454c83db066e0a5c2a082230ba91cf66d88e5301be4a7a386c0111a9d1b665328a6114c6072452146d1945e4aec51546ab94d629bc02c8a47090a45dc53946938e7a449c85c8b568d1f2d8c5b381c91689194e20986d08be3160c5d645df8aa21a4a2d1c08125450f2e92281da866f0cdc1e5455b88a64ba2253c5871d0912260548bce86870f0c7104339849e1a3a15dc0230575096e229900084af022c19c41b784ae06da0e4c55b219506be2bb86cf0392048a060c6ab06be00442b784c5098605d406085770d9e12cc0d781c905e62cd43ec9071168907260568576835f15dc367812385e62ce43ee9071169103062a985770d9e1a5c0da80b51bce231a05acdc523fe4abc19e8ecb12e5024e15a8e9e8023131426180110d5615dc1af856f096605d40498671015b0bcc8c386cf0d521a5c36684871b8a352c8ff8cc103920cf41468ecb0d8627e43e78b210e663ed2049c577232602b40498670815b02b44e1891f0f2626644a88653064641b2056c5770d9e1a5c6e291ff067a3b2c056409381561b347cc86cf0d521a5c1e68153090e37146a58cc106860cf401a82c1076a16b40d780930182177c2d1804f00a60fdc38640ad9bce2262008c4c30d5606d42bb86cd0c4e1b3c34b835f0ade0b84259817505e6461c5b8920316ca1f74503834304ea0aa405680ab052202d425381b3002102b60f785770dae17c436a85b30d9e18941498123038e01548f78224802315dc3668627230e480c3ee8a070e921d1c36c82a9015a004412d902486870d0c24484a286bf1aac1af80e50ade0b8421b8e95098637ac46b81750aee1b3c34b8dc92169) (ReplayFast.packedGroup 6 0x445c130826d14b229bc02c846f09fe29ca091c07302462d241768aca8247004403980c9015e2f7c2b886cd0c4e048c0f181750ade10dc0c787dd05da1f120c7c3b70ae21b347cc828b01ee418c172821f0446084c0838e1d1d463aac7538089004e093c0d98d3b0c0e17947f585bd03360db402f4175900e2ce460882631579048e06480af00e600440c7812318b62ea4629834d1bd1048e0088073019202bc0c78bdf0ae21b3c33381230fde43244164123802201cc06480af031e15bc21b8bdf0ae2048c36686270d9e199c13191cb01ee05d437b88b4831f2f7c2b886cd1f32189c36a8633184e201c6088b99185a3d8c1b68ca91cca0fe42c982fb0b4230e20bac1dd02ea4a04083821f1d6905d657691591565048e3678bdf16722dac5a48b65090a0edc88e8a8a819301cc2bb86cf036a00440914073831e03240578bdf0ae21b5431986cf0d52199c039801109ea132c0f98175035e07e452481cf148907e60f181a903f21eac51591cb0faa1bd20fcc1a9076e13d42a4848b135607247f98505145e09cc53b8d5d205e02ac3778a5a83e7286c50f81cfa5164654130822725c5063e06480af17be15c436a86330d9e01cc008818f17be2e6c36c92af02e9063e0ee86670d2e15242b7843709e209b43e7824b044617540c781cf1b921ea452191cb035221a49408a28839f28d48ff90171449063e50d80a9143242242828a22819301cc008856f05c203242618bdf099612842bb86d50c66077c27a818f14920d64522418f8aee1b543198bdf031e15bc21b8ee30f9e08841078e371df2009c0d581cf0c0e3fac0fc90030916141c4d5418f8552286a0baca11146628dc8558a3a81930e9c2bb86cf0d2e00440398b9b0c36372448f87a920e2290a060c3b70aa60a82039c3a705ea00440ba818f00e602bc06080c91eb21b3c33381af09ea078c2b784370446087c109824506be089c0f988e719de238a0f9c0f7024103262a98f590d9e199c17686a9019106be0f1829d069e36f2064c1e3035e087c06484f51712091403a82271ca60cf47c283d10a3a136c56484f9159906be14e8dbd01560cf486c4073831e05d47ac86d50c66154c008856f086e0b8406084c300e6039474a83f70ef501ce008856f086e0e9c17080c1098612840c781751eb2077c27a8ee3035e054c2b782e11eb21b3c333843705e607cc1c780791ce600b403985cf03a107ce2b7843705c2375c2a983b308b63dfc44c81a91082266a0d7c6d50c66154c19b40c1831e15bc06084d0831f06bc2a48175074e3d642a980110ade10dc0ee84f104da092c265822b0baa063c80b86cf0cce0bd45cd92af11c206a473f418f835e077413680110ade10dc278824b045617542a4903f015e132c57d8f53044e05d41d38f590dae196436686270d9e1aa42a98b9b255e3354412848b09be01a423e8323033e063c0d08ee11c5a07cc77841af82ea154c008856f086e0b8426581af01ca29b474a92af079718ac6c38842835f00442b78437074e0b842658dd71bb205d481f90150ade0b8421b83631e4a154c2b7843705e61ddc95788a722ad05d67ac86d50b6600442b7843702ea02bc0d784bb079603dc172821b0446087c10984d106bf0a2c27a92e3044e041c7518eab1d4e38740d5824f1a760224303860b1fd618840cd8cef04d106be0ba83a70022077413684cb0e3a15bc21b84f1049608ac2ea8f590d9a3d840f8928106be2e3c5c99173035d0d7e7ac86d70cb21b3431388911006349c66a41af81522e7a0bacf590daa18cc2a980110ade10dc17081750e1a06bc072835f1d2a13441fbc3f7088506be00883a70ade0b840ba8f590daa18cc2a981af0986077c368470d8ade10dc40482e518251b4648a82f306b2262a0d7c175002215bc1708f590d9e1a5c2a984d117361b4425981af016905d600883a7099642d42b782e10da2154c34785530ade0b84368817522d11b462b7843710060b9460641758ade05d41768aa88d570bd4431468f864a45a230dc2f3123112ee60992bb181d0f2e40292bb10110e9e8c380110ae21b3c34b83a713f627dc6e48a03098627dc4fe91870ae21b5431983cb14090e9e008856f230e15c436784370d2e0e9c21a82e109862e6c25d82e50ba72cc46e48b4489771f446e487d8874f00441d38b31168e461c2b886cf0d2e2c346e48b4509961a3a1d3c011230e15c43668f990daa18cc1d387d10fb61f341db82a189163fcc1b684bb0542418a1d3c011230e15c436686cf0ade10dc7cc86d50c66199c07b82e5043e086c1d383bd076e472c83185d3162a22740d492811651174e8c385710d9e122c1b6911d14f50ef659b8b3b03922c2a1d3c4cb01ee15c43668f990c4e1b3c34b83a720c60ef458a8dc916c50ef61b68b9a874f2cd459b8b0b090e0db48a88e650a0a0bec2d08b3e85cb041c8fa41f18a92486a082c2f505da216a056c2f305ea20f2049d1c325410046082801117be15c436a86330ade024c0f88a1b143a2e6c05682e103be132c154c359143d07c6049810500222f7c2b886d50c6607c415482e5074e0ef44fe83cb8392132c50443bd81260aa4172801117be15c436a8633020a07c41d382f3123607242658924874f122c2b782e117be15c436a85b30c661b3c34b8547074e0ef42e983cb05e64544501850523fe28340dc89f88ba7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4421580d708ae0f841f387110aa60cf41e183b501ae15cc67b86cf11362d440af835d01aa0764636415f8cfa1974593838302be3d9a0d9c3bd015e154c2b986cf0d2e22ac24382a9052606cc4a442938aa60a4c2b942a98cce154c154894b25ea25221dec34f002202bc1de43d1890e128c8c085ac877b0ab42a985730d9e1a5c22b842b115633dc8ff833d10a60f7c27b8537254d0d8633381e91b7a0a7419e80ab07ae1c721a7c0af091a0d3c1ab80af0aa60a0c0f48f4f0ae21b3c33383611aba14f438e8a170bd90d867a785710d9e199c05592f50e390d6629e8d5c850700440f3c0d7050607a40f38d5d24c60d84926434f8aa63d3c1de85710d9e1a5c1a785d316190d3e05783bd06ae154c7a783590ae21b347cc86d50c661b3c33383d116ae2c4c7a68b3502c60304943834f16c50f462b886cd0d9e2fb438e43bd86ae0e9e008837f81ae0dae16a8d9686b315cc36686cf112a226c5f6889286af02bc8499082869f119c6f38b6885a3058c23e42a984ea0bdc361913921690a4e367869705230a446a541db86ae49320d9cdc91289032622d817700ea1d2c2cb842b1bca481a057c0af0022154c2b986cf019204dc0ed8fc709960a4c5db845b02ee04dc7e3806b0cba154c27a874b03be06cc5868b21068e0e6a0d9c667076e3e1487a848303661b0a149c5530ae61b542d986cf0cce189405580cf25ea4364586894b16960d1c1498b21038e0a820edc1370aa615cc36a86331662132c26183bc826f116c068842b02e21d4409b40c98aa615cc367867d0d2e02bc00881db01920aa43a582bf9f8e0afa154c5530ae61b3c333869701563d3497a8dc506a20c9459040c9802202bc2a985730d9e1a5c33e81db166a3f1c34780c883b7116c2cb80d1085636a41da817702e2481c0a0833d1b8a2d447b383a1164d02be05790a90aa615c4367866703b62ccc5a18b1103522c9497a80ab0e95076e0ed8553015e42a42b886d70cb21b3431386d50b66054c008810b05a20d3c2658079222e14841db928f0e762d2c154850e869f00440ed8bb7069d0aa628984fd08fa022c154434f8aa602bc85485710022042c36a85b30dae19640ed82d102a60d3c4b4894a869f154c2b886cd1f321b5431986cf0cce042c1db834f035203042618b28869f154c2b886d70cb21b542d9834f128a12fc13a8ff316290b460a98b310e721cdc58584cb05a22cea0f2cbb70021076e2a980af215207940ed85710d9e0afe33382bf166a2d1458981a9164d0afe3338697019205745ea41e58aa642a42b886cf16662d0c5ab83b7090e447454241dba1521a3c03c8b35168a0edc88b40af9e9e00442a981db015e0afc26581e516ba0dfc27d8b60857f117c1ac41e588be13b41d940af962202bc5ab41db88be151c008856f057e132c0ed835b09e644940f242bf80220afc068874b0aa615c436b86590d9e19f422f80d106d602bc5a2914716d10dae5868b1316122c7423386091ae62c3a15fc45f057e13b40ed835986b63e1a0edc5530ae21b5c32c86d50b661b3c32e815302160d3c0ed873516421ccc59682d18c5a143c289847d08d20b420edc45f01a2154c2b7817700d60e6c1cb833d070607940ed8d63129a0ed45a98ff909aa0dfa1a7c72f0e622c6423e850f08f2144c0bf82d189fa3f8215fc0a9015e2d1495889c916a102be2a985710d9e1a5c22f856f090e474467b91ff038e0cf40f28d17076a3fe47c38946802302bc0089211015e0afc3ee801107f60b4417a8778857f0d640088423015e0afc1a74359815e004420d835908462e621acc011084602bc1fd80b7036a0bcc1a7c0af162d0b4605b9046815f0b440578011069e1e9c3d2434f815e0b443d0834f05ea1d921a7c2d1015e00443d083fb016e1d82172c6ab13f50b461728011084602bc168433785ea2192172c011084602bc507801107f602bc21180b70b2902be17280af066e004417a835885cb02bc0088a830f9902be05780110836108c19b8701015e482400840af86d60044211834f0a92154c22b83a705da15cc3668f6105ca13d47bf80af0ada2a8c5538fff153d0e9e0088423081e2c321b5c0110842108c19b888f002210842118b1086bf1fe420587e486b31dbc205876a869f0d3c19b915505ea0bcc3b1434f8022108c15683378ade00441fd8337016e24f219bc0110ade0b8419b834f06b20d7c969878a86bf0bcc19b43598aa615cc3668f610a8e0d64179835f0f2613d426590bb0f322e943ce435f8ae61b3c33e83fb19ee0cf4903865f1d960ad43c6878f0f1235cc1c183ed1d650d66179918f0f210d3e0088337084615bc17990f2866f41a4008841b066e36144a443378022108421185530a8e0b9427a8b112176132c2b985530d9a3d8458c823b06d62c72172c01108462e6a0d9c27503650b3e2c1844f24d50aa623e8f8d02fe3f72065c0db01961242150d1ef250109ce05690db1225098e129903c83f330b45f39183173107ce3bd87b11011073e72b910513b106ce13c892a835f15fc167418f8aa605d695780a882473fa403f40c9963e47fc585407384da13c43e74011802201cc064812314721eb45238f5f1fca1b3c436866702ea078c51c8a1d03522bcc51641758192048c0398a47002228e43d68fe510da3d7c36783b7015e29ac5ef8a6322b228b40ee80792502) (ReplayFast.packedGroup 6 0xe0a064d187019206cc4fe41db815a079402240ad809209cc056815d009207ac2b9874b0d9e02ac33381e6815b057402280ad009209cc2a284f5217629342b986cf0cce076c2ca41e783ce0bcc48d92f51231079e4fd92f513f9076e0ed82f31236245c0d4891883b727ec4fe81a913f1057602280ad0092004409b81e6819327ec20089fc808b0324022804900222e5408240c98092032450182ed13d5032602280c9009200440ae81db0aa20cdc8c341db8ae633dc367869703b60fe417a835110c10576022801107ee121c5c88f6c808b0124064815d008a09cc0ec81eba30e0bcc8c941db93f24b844fd415d808a16540ae84170c3627ea0aec57702ba1b3c512869723fd0326008837f0022012405680c904e5034e0f581e91b7a0a5c06981da815b02b4156804900220d3c0f580cf02090d3e05682ad009200441d3834f07f2104c201434f869e100e50082f51a42219a1fcc9fb05ea3484431434f8aee1b34367834f07f2100c17a886910ca15445f644039406461c5f689fc87f301e488c86890a360764521434f93f628d451982f50aa2076443140ad885610d4156804907f20d3c179919301590d3e23489fc815b100c05682f309960d3a234c91313f60bdc1db911910b910d60088049055a10ac1ad8ecb03cd10ae215804907f210742ca442b855a01242bb86cf0d2e01146e2833d1d9609ca156c049020a0ef40f282ac88070fe46e5841305e627ea1fcca0105e624721dec049077a244c17789dc83cf079c1394105820a3e021fbc43517bd0ab61fb8049055a0fe417a886710c221a4329886287f328044fc8a030ca627ea156c3a705590fde0088d2105590f9e4f189e913d6194c4f043bf923224743298916855b0ab402483bd85e60bb4488431f88ce0c7a156c04913f2280c50089fd230e101c8b4834913ed012602482ad08050e0e20081b39f6606ca1b5c41308f90ab60088d21055a01248234361976a4a22156c0490aa600445a482ad0e9602ac068857324e22ce2156c04916920ab45ad801116560d842a284f5026e42ec59c8b7508023e94367866703522c5a1b0c04916562d241568b5b0aa600445b280c916720d662008bd0855b01241568b710e921d1c0a985530022042c20385710daa1b5c2d9865906af11f423c850f02fe144c1298fe0855b01240088b49055a132c6d38b651672483c1a283b116550d162a98bd0855b01242a9801116b6101c2b882ad165601e4973868916710ab60248b5b05522dd483a8b390ca6132c5b242a9880e119c7c54283a10e0c9481441eb83d213dc14d81eb0a7a46a20f5c1e9053631b429e81ea83b30c9467b40d7929a0bdc44b40d58a2e3c2a060c2ef14f902d6888894c815f13d42a287148093004405780b5055a03040248b9505ea0bb438e840110f9012606a80d707f6417c1e2853f0a6e14c473385492556076402440d587f615bc06a8c2301ae0d6c73340d58aa6035424b8cf7067a3b2c17a882281ab0fec2a985730d9a3d8406b82831ccd030600880af016a0ab41548d2103ce0bb421a80d505ea0302154c0b5055a154c05785730d9e1a5c008835705520d1417a82ed10f6100445f92e111c10d5e15680b5015e004415482f506fe208a0afc2d502be14e432442ad855a02d415483590aa60d5a0d9c1e9036503062a985730d9a3e6436a863310fa21dc060888486b32df42a985730d9a1b3c38e8bed09190d5e2b986cf0cce07a438e848d036706cc7c2434581ae49e429f85370a62115c2158c3f07cd0ab61d380b48553004469080b5855202d40578011039e0ab415fc2bf0802105c4b042ad826e0bd4156840b1091073e7d6841d0816265a06aca9508162ae205ec56f119e102c2ee40b5816a02bc05e80d508b2073c15484cb0689073e05780b5017a035415484cb2062130c2a985730d9a3d840e786950c29035606a8553015e15cc367866706ae0aa41ac885305ea21240d4884286b30bd44234357815e02d406a80bd0552132c22d85450aa615cc367866709ea3dfc44c8357139e268c4b881a913250d5e4cf8357131d0d3e1ac869509860d3a1acc9b9133e263c1db911886af06a44b6434f852626d21a2c54505ea3f541df40d5815e02f4008813714e102f615480af017a154c17688bb052624da05ec4cb016b02bc00880d5016a0bcc05e89990802262205ec5530ae61b3c35486970216121c67b8f6d19820cf401a82bf080231144ba8ecb01790afe4c2840b12bd02d606a80af0022042c05a82a9216e154c2b986cf0d52121c8b491d1198200d405ec5530ae61b3c33386cd05ea42d437880bd109102d605a8670817b0edc1a292f5017a16b205ac0d50aa602bc2b986cf05e645a419e86971d9602d43bb4283867a33dc14140c981a20322154c2f3015d0a4e3cb860c85070a0c8b68c468507102c14140d581aa29c40574283977a45cc24440d5815e0354008424181a2257206ac5530ae61b3c17680d10e961a5c2b782f310be09048ff892e815f02bc06a8357050600442a985730d9e3f1c16a8360814f160c2b380a70a8106ce97a833d01560d642f6415f8a9213c46cb81dd04da2b54069907c81ab057c5a280d5166a154c20085710d9e199c97a80ab03660dac008415f8aa615cc36786d501aa06cc2a4834f057e13dc81783b117364abc59d8511167d03560d9834f015e)) (q (ReplayFast.packedGroup 6 0x5c14d85330a7a12f200bc017003a08bc6d582d705aa10dc1ed82b506260a24075804523ca033403980d923e2100c48540eb8b0215242758c7c81b307a441c40cd9d76386c1bb8ebc80e731a412a883a802f007410d821f045e36ac16b82d5002e4aac144831300e603341b180d8819b0a6c06690bd04690336274824b00ee126c9264017803a084c10d821f045e0b5416b8dab052a005c1898289019a03ac02291e504b61afc06c425b9b56007416b82d5045e086c1098295043e005c06680eb1c9a08cc6cc40eb81d61652066c2890626033402291e501b20e7c0e2c3a10495033624a80cd0462071212ac0f714f103361fc83550199005e189828900e6005c06c42499c4a39a40138e0c845f007416b84d1003a088c259801d05ae36ac16a821f0436084c1d9822f207610ec2ea854905160c4c144824902a611847f88537002247947808f111dd2390415d83a51ced092618980731e023c447748e410397093c0d58027033618442f281ca845f11742a483131bfe14dc2a085a482b322a40ac88b0841b1f9c26087ec802f005c1b440d9841a0364276420d9e6e38f41bc8f3881b30dec1ba8e3e80e7096451f80730869033e1a48aa9069a2032056c0ad06060c0453e40ad93c20bfc4fc40738166028a00ec1dd015a00742a48073172e0a5a039c0ad01b2365c324801d015a01cc29c922f019e0e7c12d40cf80e602b429e853f01ba13341b1833a80e701cc06780ad1b5600441898398819f1924056801d199a14f406781d189ce1382067c4d100e702b400e807308b6033c117923480e7365c05684c7098636ac06e80ab062610dc49e8289086a3c6a00ec0ad01b202b4039801c839b48e45834073898a01ca00ec3b3093602b400e81cc81a7034c6178c34839b07741244005839a00140e8420396ee0bb458141e18cce437451f91591ad62c8c55682ff17e501ce0ee8d2100e5057e5748b6105fa297a08ecad11c960c0c8708a8081bf319c1d38c6281a730ec6198c38818b047424b40ad81be02b46a081e103ba034c27a92e50c920a0411940ad8c92037c0f080ad1cb214e46ff853d0a7e0e7419d40ad81be077405684cf076610bc8d340ad815a192429c8b4f015a037c0af80c4838300dc10140c59b2e02ac06f81dd214636ac1898363051210d40628045053a134432482810a6614e429f8d9703ba07840858549051612cc0e0820d1dcd070672681c0841b01ec1198e751e0e00b40d681cb0c0e17947f585bd04aa2c0477f820d1c79031690984d0815b19240568dab01be078414080c503ba428c6cb80ab06260a2421a846f008a10c461184911e7911be06f81e108de02b221ad0dd23ca28fc2ad834d07ae19ac31f861d0dae15c428c84a2815b037c0ee8649050207842cb80ad07650a7614e84351851165e324853d0b2b13ac270455ba3ca105c51f41e183c234da062c55b018910d61a3834d17f10a761a4834d17d10a660c9819116bd07a653a80f718c9037e14e8dab06260a6406f81dd1b2e469c15a81e9127a3c6a0f4c60f0145037e14c8d970156192429c81e907f636ac18980df086e131c15a8b4f086a43744f684850e3a46c43484541808a479229bc5810d4514862c18aa08733479464f8f1e853336ac06f82990732183c09042998532037a28ec7e105da1f2214ccdab0852365c15a8313053201148f284359dae048214cc6490a72115c69940df9b56037c02286490a660a6421a857d0a3910d621982998c920a641408d97019a10d429f8355076510d66cb8649050203341ed81dd0869147681d83131e3648c43bf44dfa6121f3221ac29704b714f429f833a81bf36ac6cb829d0532037c21982b50c1e028c189880109be096c1d9429983ba131403940df8c920a046cb80df086a0a6228dc58118ed13b672083771e75137e4078f3c89b7412c63944d589f2325225fc4911e6112ee6b588ee823b047463c846318b9125e08e8c88892330247248c8308c631a2246d19b0ae50a76353806100720a720e0c243049613ac0e04483865640ac2d44409a0c2106421188da87f314fc1e180cd05350d3e1fc840883d70d3c0f54299a49a0a621fcd18b07f111be24d8e5888d313ac82b443589360eca1b4c04706d10a8e1ce836280373c7475b82a31df5005e00d801701c510ae24584f914a5107e45687531b3a2f121a7cbd7069d100e27d8f8e87f30fe420f840510310fe6413840d18990fde0d5833925910ef62798c76874f13ec27c8c5c8707119c7964299819a0a62156c2ad1e490dfe26680a8869f2f4c5f04337903231340c988e885cb13e448342ad9c6e0ddc7954293869a46fc86441e99b7a07a439f829c84e744dc7ec41eb97b22f720f3c3470c99079624291b083b70d1c0d9c36d0c9906be211840b102504de2a89166819302a44b84049964a0d445994045808a012493b8011802203245ca83bc819301140248a2d019201645398011148e04dc51c84011f4a1b3c33381a9143903260248045019229bc52c8a07148e1544203829282bb0bbc0da40c9808a0124523855114b2101c2b886cf0cce1b5c50e80c9147206a47ca8a2d14e606bc07840c9808a01245238a1d14b200440688551080e15c436b86590daa188c23c92b108ce293c5398d631bce0cf47a88a6a815b01ec4db404583b602b40ae804500920b9406483370aa2) (ReplayFast.packedGroup 6 0xcee34b81b523fe46ac4b643118ec60bc43c1430b908a0bc449743078b0213ac222430586a2491c5e842fda306107423c834923fe119423383931a860df217cc35106c107c626181f085d713ec5fe41f1899607c41d9429b8ade49a20f8c1f108b60a6c16bc57f1aa50a6e14d84cb002200143a28005002222dc4b585730daa16cc00880052356410a16ac45b1aa50a6e14d81f085a30bb44a342c585de2a8a15dc2f710f10ad615a840f08161fd215aca13103507c600881f0852b4774203841d175d036e22f80db02ed096e2268d62837f06fc1124259858a0cb2078c35f08464012008c011015f09ac7e6401184b600142a280af056a117c15d8011099613d47bf825901e22ecc14a82ef13ea0b3e7fd91aa852b0a54835891c8577160412d82b509ce31d214ec22719dd032e17789e8815f096c00285450aa60a7427a8d41002202bc15a845f09963dfc2b986cf0cba130c6519057044e01ac065833d05760b3c677839b12fa0bbc55842cf836a0e6c1778ab28577154c2b986cd1ec20aec16782ef13b2438c6be42cf95ee2b645728b050a0a3f8a15dc1b505de2bf215ac25b1a82004427a8ca304660d948cc429d84b6116c2a284f5053a00442c7807f055f09ac7f440af815e096a14ec4e704b6151490e429b8a8a139c90e40cb88be17b40658f5c8533261c4bc8965068e499214bc3031f3d0a568478f7712510a2636b86590d9e199c20982d121a90a0617b82ef10b5099e2a7855314ad096e26583b304b607c427a9057006e09ac2618ca31ea6132c11282d9000a1514290826703e6383c5df85710d9e199c14082f709762362140c98f1ad626b2133c00503e213d482b8ca3098609ac01b8f5304b60a0411282d9044e15bc133921119de0a2417b840907c90a26969898a84cf001426181f11946089c13584f520ae00dc7a9822505b2096c2a28521050215dc367866704ce06d46778443131635ac4d442819972069a13fc005215d099e17782f7212a33bc442425b83e2132c1d9825984d613d42a281230889095617b88cc847745ac5d5840f0fe108be8278b008407047411d836d13d907c6002908a816f01d405b41e9882e40a20f1d2b7083614645e841e18206183a0eec3471f3507360758f24828f157c0a341cb8ee610845f141af8aa609e42db415f95ca2ad45778653157d029e1e08bcb014d05160a287be828f1a7c6d641458842101c3dd414186da1fca090d15f07a9041660a8c3106da2e72077c613174503ae14e930e81bb15fc22b8d5281b3133c1d9400584fe00146d583110b41033e6a08044816f0c2c27040ad8ade06bc85f40a3a3062e6a00ec4e9205d001600e84cb0009024e0cf819111f100766d580ad000a024c00e82d723ca0114272858103e2096416a80a3059e15b45a78a3f0512106405981e1216502b600280931b560c4c00e82d505ae15240ee826d09e2092c2b680ad04561c741448b7d024216941a6841915aa0d8c63e8f38815b051c0f84093800a007416b8dab012601148f280d915f6089c05682ed13e62bc45838559218613140e640ad812636ac00e82d7008a0b5428e91e514162dec54780dd16bd024e00e82d71b560b5404991e5014603ac21085770dae19646938dab003a001416b81dd04da024c8f290dd015a2a44178825925022cbc0778de9138227b2056cdab003a0b5400282d703ba09b404991e521ba03ac14580b70606041494080ad019e1a3414440cf81d6119c08e40b7a3ca03ac05184210aee1b5c32c89dd0e4a1c8c05b8305060e054c17c8509033a11f205bd1e501d6028c21085770dae196412c8faf0239024e00e82d71b5602dc0498ae705da2d7a049c0b7000a09b40ee801d1b560b5406782ed05ea2b7c4409281155e024c6f489c115c1024e19e835101262aea067cb61150a28043eb82af168502de00e82d71b560b54067851d02820bb417a819f13e62c1c445855924aa1b141fd8415016e2b020a0c51d14162dec54780dd84f216c45a640cf803a0b5c6d580cf083a0a22067c01d05aa033c17680dd0f9627d47ac86d70cb2349a06ec2ed0dce3e9436b86591a4e1eea067cdab003a0b54002826d03ba061406e80cf16d22cbc54882f1114a03bc6f489c116dd03be6d5833d06a2024c59f40cf9b561b9c4fe8dab003a0b54002826d15f607740c286e10dce1f4c7d286d70cb21b3431386cf0c5e1194235854d1f520b5c06e82270626143414580cf02a62a0413c8d4705d60a94077825d028a17d42fc860b0b5e099c76f8d3b044638aa067cb7d02be0bc413c889705d6050482680ce82bf34e443a40dd80f2048408284211eb21b3436b8f610cb2349c06e8f9f1a7e23da075c15f25f64bf2067c28908760d8c0678f38819b2e3424440178fc20a644514005803a0b5c6d580eb008a080c6d5801d05ae03ac0668dab0626005c0f1801d05ae03ac02291e50396327c77584a10516001410f82130c0e3c4c7818feb049e400c2ac8f8e8397130c00b40eb9a82005a06eca9105e2229206ccb7305da2bfa066c045160e0bb45bd4017803a0b5c00b84d080e713a428d4017803a088c0ee8017053614cc00e853d042612f200bc1dd00e6005c00e80dd0faa0d8a039c0171b560074909801103ba024c25982d70516087c109928106260a248f2829d1c7a3b9c77f81cb1e1d005e00e821b0426))) (q (q (ReplayFast.packedGroup 6 0x7a2144c66f04b61b3c34b84a11736372484d884684fb096c33786d5031a13dc28883b1215d096e0029085000a06342c084e918ee34fc2508b9b25e2096a132c87f038221ea12dc66f0d9e096c177909913be36e212dc54d04b60bdc2229099062240dc49a425b8a9a20fc43f887b220e1d9a077c28101dd0636250818c83d323cc43588ed052e22120c6c005031907061a681e8831b07040c6825a83830c2c0c6c18d05ee070405181c7232615cc367869709520d24064418d8146071c13282810aa60632132c83d0aa6028c0e3818d831a15ca0e0c0a3038e19bc0c6c6cf0d2e12a41a48b9a81470014051908a814f3e5c58e40a383e205640538dbf1bce028a077c91105e220f2051c1f10ade028c16c826b09a203bc2788bb118d608ca051c005014606348528421033b0e64188418d84d6029c0518265000a0c6c85290af0b36152c2b886cd0c4e063417782f705020e640e0887c831b1b5c32c86d50b661b3c32e80050622401c1858ce10a2611f41298193031a06743788fbc84cb029c00281f1015207542bb90850d9e121c34b8daf0616096e17782ba83ab13c49864159800a185a053c0a7000a07c430b40a7814e05640ea841d21da096a0eac0a70146001468088fa814f0564132841d080e2dfc144815904ca101c20e826b03aa0fec05381f104fa0b645cd8201044a2f2401b846917562e843a79174851307c42b781d509a109f60ac826508420e6412d426584b6028c18d82f705cd096e0ac80a3000a073a12acda512c907560ac80a31a5a0b648c5415982b20f540ac800503972164178894282b3028c18d815905de0bdc96781cb10f20bdc1778fa50dae196436a85b30d9e197418d827f19c211f4289850f0de6112c1298fce8397028c18d815905ee4b3c05381cb1caa3e8c4604159800a0c2c0ac8fa50dae196436a85b30d9e197400280a306360cec269827f08d24294803806b08fa11e42898503072e0e6c045846504ca0cc41c68d950c3d056605380050146072c0ac897883973e9436b86590daa188c367865d0d2e001405181f11a5a0b0c85282fd1735056672a835e814f072c0ac80a702160014051831b03e20954695825b03a909560e581f10726072c051800503e226cc4e3884f13123e948988288839709f4051831b039609f40518159014e042c18d82ef05ee4b3c15f825511990afe7d288790dae196436a85b30d9e0be446c86fb0df20d5a13ec0050ade028c15f90870a9a001413e42bf937a264c329898283970bdc96791490e8105668eb80a782b2072c161800501ca028c0f8856f057e0014053854d06090afe6958deb08763a5212ad32911b9072e15f815981460c6c17b92cf0ade072c00281f10aee1b3c33382551bd6234c46190d5068e056212ac56f01460bdc0e585770d9e0c6c967836904aa0be446e436983e20bdc2bb86d70cb21b5431186cf0cba1a5c1b488bd05fa22a21b4c5770d9e1c4c6dc8158857f00148478005014607c42b986d70cb20afc4d98d2b0f2634e442742bf800a0c12121d0450aa241fc15f85710d9e36e484c420d8ff6200c1a387ec83c73dac10640a3a5e2078c05181f10ade0b0c135824325b60892121c26b006e01842348243002a08ca0f1c1e301450d16881896683c70b0c69640a79326260c42c81e30f39028e97881f10146475413585730d9a189c05382f70eea21a447081c184ea41e2053c0052119028e1a282f705de028c0e08547060e0da40539095050221fc4f2887d090e48021b4c1f1038229342b986d50b660ebc1a2830707860bdc5df88c90ae60c1c367836912110d160f881c1000a464c2b986cf0d2e0c1c0da834506150da634b8345a3fe2e6a0e0d2f103810c16226827da1322f4418541c1800a07c430b81c105de0bdc140841b21360d1443c41c1800a0c2c1888ba7213103be13584eb08d231ac0e040a3860a4bc40f880a3092e0c1c0778bdf0ae61b3c354848905ee0da447f88fd118609f4475436985ee2f7c2b986cf0d2e1b3422b83fb06d211bc6a544898146125c5ef85730d9e1aa40f88005060e03bc0da8489137e25ec13e89a68913125c0518bdf0ae61b542d986cf0d2e122224bc30525e20014226841ba136106c1cc444d8622106c84c40a3800a0ebc0f88bbf0ae61b3c05185c2860b00141d781f1060a0c1c2268d0d0ae21b542d985c3092e0bdc47e92bb11fd125e2b886d50b6626fc95d81b4889b0ebc0f88305060e00142bb86cf0daa1a5c2d980a309120bdc842844d17351226183800503e206d45cd92bb23fe25f2237c28d07a1113695d91ff11890f0e1ea91ab2129028e34b83c305ee241405188c88787272c051897e860b4bc400281f10aee1b3c33383051bd60f0c17b8d44878737ac3c989891aca2662182c00525e215dc367866707860bdc177909b060a21e21e1c66721320c143c48667060a21146c9897486ab0f0c1aa419986360662223c557088d11160a9880a886b11444ce8cc4882737147ec8ca088130ddc6f743f982e637e40bb43e58aee41b436a86d70b6619641ab850f08f211f427e817f20790f5617b82ef11190e9e1778aba84b719bc36b86590daa16cc17b88f10dfa1bfc48088d308260d5a077c3c101de096a17cc69705f10e6617b90a687270bbc44143078a8e0c1a1b4c779081e23921b0d1ff25c2257a1afcfa312ed) (ReplayFast.packedGroup 6 0x8541078f0b0412375c10084d1015e13c4018824b15ae01da018c56f0872462c3bf8ed3089600c407282bf0ade10e48c58f2b1da61dfc798841f018a2654949836d071501de74a807701260a9a03bccc508be0f841e2805f9e62078440740319da63c2c71b8e95022e4a541588ec518321a6200fc201015e007c2678439069e00c4795801720ea06e403b4031803e02bc13684f10062133c21c834f04da3c2c27884bf0a1a080471b8089020a050418a8f1b04a209a431085bf0332397479282ad0052017a0ccc30b2486091a0a0c34f0872005c7954105897e331474a877d012711541c9407786c60732039ccc51d2a016e08282d9103e0db44144017869e10e47698017066e024c0a08198803f0ecc10084d1003e02bc1a1908a803f007c1d9404b82323b52018c20725dd007e10084d10aca02bc10782092502007c40e86d315ba00fc9258315056d007e057820f04124a0410a820103de007c21988010efe3b4c74a8b851dc638dc7858693088607cc018808900b61214116835e803f082410a81ff08ba007c03b804a803f0804107820925020a2426885650a8607fc1ae8f55003e01cc1c643939f3a3ad408b817b1da50e36143849e8097012c75443398672400a153cf31101e265405c8811183a48fc61241c38a620a9a08bceb51c6e0a7c08b8e950eae023c0e1436982f605e475a92951d890d9e0f98c0b08850d8694081f085cf0b9c86b894086bf155491d435788c616e21a1c54306850d562318440868715fc7b741dd86da077219dcfed21dd0cce2b2870883af0d5488081d725650c96233831188f219fc877430b854a0c54936430589fe326a17ec32518410be61d483b285cf0bb4177895885c3093c34342d9a35a25ba144c81d06850a162b580190402117421c8355050a3d5400f826305110afe21c8434857715942a182a78a7614fc92842a5a52a413214dc4191fa10a5e1a4863723050a26364836707c5098e143809b04c50a160098a150a7e496a140c3ff237109f61db83ff22c1099e42b894105ee222a0e4c1c9257509962338308839309ec0e442638402451212dc66d0d75091687181b4846308c40b9407780ee3aa206dc07501b5090e110821d250109061a68349163d006600c828503fe496a0dfc1bf0489073e04186dc835f0eac00281af031e12840e78b9b084641a20e7c1af01de063c02284e90b0215bc63a81ce83f32a2469141cf85c2160421d8dd71edd06be07784a1035e0fec120818f053506be085818f008a1604077815300f23dbc0fc81af19d61d6c0e78cc683f3375c67882230eb6335a0e7c1310e9506be099874a831f001400a417388aa0f1a064c07909d2415c23092228187118403c8f710892118481c81730186054200ac0c901de005403c84a70ac505d6030815f83ee087c241401581de032400a80f389ee3e4c723401588c213dc03c874b02e60274978922301ce005490640cb881237da064c1cb019203cc07783fb0cd212840af866309d6032c20e80a8819705d42b986cf07f6032c88f41759bce099a065d22701de117c34b80cb0aa615cc1e886cc82bf03bc1358d0507f619a475f40f381920fec0778669039d032606485770d9a189c079826b25e20cac17d82ef0f6e278413a8d69155503ce06481cb02ea057c077866309d615dc36786970daa16cc366862722b206bc36b86590cba0c6c0a9818f0aa609d4947824301e60bbc0fc40f388f2144c287847d19c203ca0fcc6cf0d2e12840fc8ae284871a5c17784a115fa07e68ff80a8831f03bc0a989f105de1c6c38c89e907ca27ba0afc175039603242bb86cf0d2e1b542d986cd0c4e45640d786d70cb20c6c077815303f2154c13a928f02be0bbc55d8727031d057e25082ef02bd07e625082ef07cd06be135859109424bc419582fb05de06bc18380a91b5e47fc28f87c504b635a456541af93c61ee413a8d691571063e23c85130a1e11f4079c0f306ad03260e585770d9e1a5c077818f0cc609ac27581b5090e352c6e280c9122e154c01a8663072a1b3431386cf125e09e488e833306560bec0d782a501322d52064c1cb0aee1b3c34b80ef031e198c27581b50b2212848ff80c881e703cc131418f8aee1b3c366862704d64bc419582fb03f2063c48b41f9a2b22464498878b0dc626120eac6d70cb21b542d986cf0cba33841ab41cb84d606320bac1cb01de41d40ba41cb82ea13141d791d70ade1284054903b20ce0bec0ea82430aa615c436786cd0d2e189c0e58275054e07e45f28dc483f315bc81d85710d9e199c34b81f9069a2f447e887fc848712841f382ef077d07a62978f8883971a5c0da83611b7225ca0c7c92f0f121b8c4ba418d86320caa0bac31920cd03be002908b000a0634077845d0a8e07a427b8f7f07aa072a077c0ef048607a425082812136063c1ea40ef8486128407790990aa605d40f481ca848707a40c684f70486151c22e8f7f04ca43a40da426584fa090e121908504ca154c0774265852e063425085730d9e199c14482f705de0994054429783d20f52144d2830be109f6039818c84b7016453941e9800a096c33786d5031a13dc28890af03d219bc367869704b60634250826f1736372413e81230d6509f617b909883d3096c33786d5031a13dc28886cd1ec209f414481e912aa21520f4c4f704de39543408505098a)) (q (ReplayFast.packedGroup 6 0x3bd41bc8bbb0b7a17242d140039dea00bc779813d1d4a054c114806f08ea039c7648e610c063fd40bd80971df20fbc07d800309ad03a677e82531ddd00be01780e781063b22017c02f1df20cf4037815308ea08a477d8e091c4e3b240bf81a504d2180a017c0e91d4a054c77a8375065e0934017822901ce174471383cd00e103a607483ef1de903a607486471ee63bd2074c15300de11d411485f31cc23b22073cbbb0102310204cc09b000a03a2038c09b00720494073406f9d9205bc70480991b4205bc114806f00e236ac124812903d63a92124c4df0ed507ae77a816f0452382471380991de600a4043805d0b76003477d407180de05bc704809900e203940948ea51dea3684915810480df09240b78d8f1c12389c04382631d8201bc0b681eb0b7618e414483b31df63bdc77a838f24dd0a2627886bc83d70264779816f1c12389c014822903d60172037c0991de605bc7048e270052054c1148e6b049a01bc2e582698b7e36845dd426381323bcc0b78e091c4e00a40a9822902d239ac126806f0b9616fc0f58bba849b0e4477b424982de01c421841eb813236820b7c0711df2308c77d856f1df23b2404c8ef3045211dc0b78ef4813301c419e8ef501323be46118f791df60fac76484c7099a133c23b8c47178231246058c4e813302641cf839d04c50266038843106c613241d94097826200f2011ce2704520e847358ef7066a0204736838f00460dcc580817b0b764a942f386390cf203f41c480970132157424585070d41008e7138081004608a42e2414983d63bf2038c0711de63bd477d89c9029238246d08105083e0fc489f8ea5025210e20a4cefb1dea3be41ba83eb020901c603883dd049901c677a82691df201c41448ef280e33b241348ef9079a08a477b833500e204f47138379054d04f6092803c818f0de415240719dee0e847358ec904d23be41c783cd1d4a0fbc156807106f20922038cea50452031c068813d043a088476e8eef00e2172c7fa818102910ab619a8229054f0dbc77d42a58c322eea134c38f079a0f6c7798e091c4e3b246d0826885133bd41ba8105050b0fac77d4269810e00a4114805d0b7a17ac9838ef4845308a476442639b1a363c2c7424d9b1a363c36383b2849300f4713424781360502114c10b0452389c1238ea5021a1a0c74442478452389c085800f801e040a114c0550451039e00280e6846b03dc42e4233812a3a92118c1571d8108b60968ea4829305247604229821647e408c86d31d11081e0ef81f0840313ac12586a500ea08c20ffc3cb0fce22a4058895e83df07bc249848f03be07340ff8233046907fe00281f384d6422a0f7c54509ea01fc0ef85ed073a163a00fc01f00ff01fc0f0c2af203907362a28079094e3dba0e1caf905de00144e641bb8aae13ec8bc41b9895e0d8a0ccc871017628f20b7c3eb02dd05c62338fab049905be1ba89d50c8e181421341678b9a1c7a0a8c02301021d7c69e806e82830f6c637411b92a61e540cf89b4822f0eec1aa4111858a00144b64105820a044208ac26b03be0d82088c00512c104161778a9681f325c41778aa681ab023c07c40c580a601a47f74093849e400a03bc09302ed01ce0c7804480bf017c54e8c5880db0d2428786610951007e2a2801e801b179c32083f1001a406202fca9d09b5010e70a8e7b0086044408d8e16808739ec08a8e10804315fc25c401f89e63da200cc04d00a638ca00bc0af003e005c2b7918b08723be4036801901520084262804300be3974156405f850a0eca021cb8520d1008621c8e371df20144268850d1e56035412780891e6612d4769816706d23eea00cc0170ade10e48c5801f1df201b471b8dd703860a7c01084b3098a126402181530032098c02f8e5d0eba46ec1248ee31ce606641c783b280bf098c21c811700bd00668c5856f08720062021c0210ad6005c8c5856f0872007c77c806d1bae070c00c8263103a03940dd82850145008600b918b0ade10e400f8ef900da02bc268850d00860082036c29f0456088410e8e731e163b8c02dc24f0671010e21c8ef9053e010c72e8f251e560ab4197858d1e65010e21c8ef9020a3cac7989301018900862b784392316008477c40318fea20dc1b6881a80433b4c74a8019045608847398f0b0056058403640199d2a3b4c14f8e37170a009465285bb0b7a179c2f082291d6a4a5476280910d32055480d4017815e00840548017098a131c21c834f0766422c142801904c6397434282ac80331d2c1d94017804202bc00b801900621a0c268834f087202a415682dd1cb900c626783430765006689f8140802f008400f80af00323de41a78dd71d2a070c795801723c6016a00cc01f08720aec21980310582117c2b480190686184c039815102de010c1e3407388be05c2018c0af2115008600f829f006201cc259856b098e00641a78ef9097e375c0e1807704c6192c0a981171cba039c3ae91bb1e4a00847718e7301d60e3c0cc86851c6d066696b80812582184208bc455142a0f1a03bc4c7069e12fc2628e95098e33143be8dd71ede0eca039c031003e02bc0398077069e12fc0828e5d1bf61a0c1564105854a0c541594077806201da049d2250d0901ce03b834f097e01cc79540778aca15f2018c439099e10cc5e383b2803f007c2b4859a803f007c2b784392316) (ReplayFast.packedGroup 6 0x4a643c587910bfa1e1a04bc08d098e1e6a04ac4290e550246046913f0f350236046818f20d102360579068807f1c841e08d63007e32fa043c78708161e32040c561086d01f60ff844306da1ffa038d2d10f1501be13a828080d304a41234067816602c448c4065839a081a00ac065040e0052032d0af039a005202eccf7036900564e18015015e22da00ac015116d00fe01f809d02d20382023c1ef0f2500de2638794806723a41b688b88047471c71d400f800a0e9c4c3400d82162002001cec9008e3bcc77b80031d1200347358391202217240328ef4801b00dc03e800f008e3bec0bf8ef700063a2477a8081018a00347fa80231b41003600780031d12011c77980331df605fc77b82290102031432285bf00ba4a140068e2680cb003c77b8efb02fe01a4029808120a500de01b807d1dee011c77983311df6000c74482291d8210fc4e985f50bf63fd4095875f07220d1c7358e5f1c4e4154752925f030100de0018e89008e3bcc0198efb1dee08a401b8ec10122055421f806f017d00de03e80471de63bec0bf8ef700063a241148d8d1b1e00dc23a80871cd6019404580671ddd019611480031d123bdc77d817f008e3bcc01b8475010e39ac03e80651d4a415403840878722402a038c00f00063a240238ef300663bdc77d817f00d208a40384065801e000c7448ef71df605fc0348229011e04943aa403780fa003c77b80471de60cc40018e8900663bec0bf8069006e0ecc1c78ef500a602047f790531fea18f42e48353202236847358023a0aa008c0324081810e022c04c4037801e000c74480471de600cc77b8efb02fe01a41148081011a025c04d803700e3389c02680711fdd00de04a8e6b075a00da04dc08b032a065c77782711665025e0408047011a234404b808b03423bbc1388892812f08a4023808d0eda01f404d88a9001e3bdc77980031d1200cc77d817f00d23fbc2f180bf011e3a940968da0812b01f400780471de63bdc77d817f00d2000c744808302c20e4404d80a0811b3bcc77b80031d1208a46b18f5b029640d4009808d00f6038a040c0470006025404092670581025600780031d12011c77980331dee3bec0bf80690452389c0439058810301f40238ef31dee08a41d680951cd60e44040812d0fed02566c68d8f02d61b1a03ecef900fa19dc0018e891df6011c77983cf08ee08a407d80c7084901f60238ef31df619044ea8ef480df40344e9400f80de01f47138ef5001b3bec1f8800d001d01f602a80471b42011c7798ef5045201f41b88efd0a0203a4088406f80fa000c74480471de600cc77b822900de389c77a8da1012901be0818096808f011c75280031d123bec092834b1fea180c0738229027a01f4730847500de39ac1d0814881d309b4074413d9df6011c752812500063a240478ef702fe01a411487552046021c04c412587e23bd2023c125027a3b04023843d1f7d011e77a81251c4e021c0018e89004a039c77b8efb02fe01a41148ca520b216ec2e086390be60e1c023838f02933bf41d982530a2e3bba09ece2700063a2477b84e31df5049677a8efb007a04b477c847701ce3bdc0bf80690452014c1108eef011616ac081c2531df903ee1f58ef481cf000c744815302c24b0c73540e39cd60e4436d40c786ea3bd2050d2c720a5026e114804f009a1bb4752812d1c4d003e0078ea48133389c04bc2211ddd025630c805c81033a9492f806f80063a241a581bd02cd01961a58ea4808f08a423a81a502fe3bea017c08b0ca9008e1f8800d252a3a92006c3eb07e208b477c40039dea000c011800d079a3bcc1978ef906ea08a41538ec88007000c0238e6b005e0264752402f801a3be40118ef306ea00ba023c00d1df2008c7798375008e0194037802300d60ec422c800d1df23bcc1ba80030452414471383a9010213cc2748371015212cc0a44065801a3be400182291c9a39ac77b80951d4a414403240959dee000c7268e6b00463bcc1c8800d1df20dd411483ef13ce0ca4323843d037a06047278ec08047003477c800304523bd49618e6b1dee008c032ce27050a031a011c0231dea003477c813d008f3a94017c3ef0209008e77a8003258639ac023800d1df201bc23a822906f2389c09e821d1d4a00147648edd02f600b426b81571d8242b44e48e4e801b3bd403780031c1211fc7648efb001a3bcc02392c307b639ac0178129085e3a941f880231f060d941e381b90146053c11888e8805f000c9618e6b07b6011c0378efb1d9211fc114847b01c63b040508ef702ae10fc3b8400d9d923bec7048e27010e3bd41148377005201742dd800d1d4a026c0948102800700bc77980031cd63b240b48ec102f201bc0a98475045201947138029010e069430180718b7e368402e40659dea00bc779832f1c123be41ba8053000639ac76481691d8205e4032815300de08a404a823d046e3b747768efb006a06b44ea836f0c860f342d380710465025623a82291dde022c0d286030c8a275477d402f800639ac76481691d8205e40a9806f005e389c04b8221027a3be47778ea50116025435a8efa805f3bd423a82291b1a363c04381a50c0617cc2df802f1dba4aa495a83791dde3be4033c23f18f900be11e82391dde019c77640038006389c0178ef300de36346c780e71df20f6c63e839f095a0d8a073c1530452)))) (q (q (q (ReplayFast.packedGroup 6 0x4332020c49d08aa0804020817282cf114c5c5415789161b7c95d4155933226240ed897a829f43c4077870a8297063c30b41499e123c641908ed0828b118484540f19a0e34242c740dda3e2177c63440db868e0a6a05ec2ef0205019e3c0806710c602e441e40ad873e0eca051c4671f21023604680ad1956028a056c0db0816100405680bd01ba36ac6aa40db815a036c46780dd1b56426c4c240dd85ea3f1a06dc417020902b65c380a3814600142b792bf210d017602e80108147001404683fb015a028c22f830f1a2902b6046800501a2028e8528407206502360518149011a0ad41678144814702343f480a301ba02b2051c3fb2246077c06d408d82921fa4046918b000a028c2a89033170e462a051c57f178e121c1fd8f6d038e19a4051408d8fd2462c22b808d090e01cc14f83fb056a153433784fb236e332436786cd1eca1a5c35483d103160c740db8ce2811b462c243856f0fd20fec22b808d127e15cc7b686cf0d9a1a5c1e8828d000a031a046c7e908ae151c93d808d19ee153415a408d876202341a480f082932054046c08d081e04120a2c23b099602b209ed291032608d209bc2f3002104ae202809c820704ac08887c30206133c3e34103820602fc09b87cb027a04dc7c887ca827b119c3dd4103827a04442a1814507f610a43dc808d1b561eec1db8047033a116c26e87c522c21f0426581cd0f8e1edc1a38102828b0014334819c826f44fc08841039f0a19940818f610afe160c3e581bb0f7904ae263811182561f2c0888149028a1f1c0a584ff0f8612542b5913a82231f2408887c1026e1b347b087bb02561f2c3cf81af031e1edc3d98d2f20f61ee423689c90f79052e0a287c7200e04da0a4c1370daa16cc0a287c702561f2c8d587c4828b132c0a287c1015e05220a2c7bb0f9204ac3e5854d0f66052c05f8145063d052e3e0814b0f8a04dc3678697076202348ff87b6829713942c087c120d21eec3e48d49169e115c3db8d2f0f71052609b86cd1ec21eec09587cb0f9201cc3cf80ef035e063c2c087b70f6634bc8b987b9017e151c81f413d800a41a209bc12b0f9619bc3e4412b8f92001408887c120d204966df818e82231f24002804720d204541cc410385aa0e6207dc2ef0f8103a64968046811b1ed404640dba20207c2017c17d005d031e00a89d6818b077c0f781f0816f02dc5898dab22b502de00283b880bb0bbc05f4011802226ec86780071372132c4d9818f098a02da008c007099e26e2003c007136a131c02e4007818a26cc00890cf1376001c0c74011a19e004437482db19a60bec69a89bd1ef20fec8528543002219ac06381b509d60b4c33180fa818b031426689ba818b004436a913c8023433c06d89bb000e063c4d980c503be0042062c0db219e26ec003818f03de26ca02ed0cf1376001c0c784c31365001e4dd850d219e02fc06289b51b7e26f426189b300ba0bc4003884c818b433c259854f0189036e06d80c7036a0b4c85040db81b625e406381b509d62594073c61d01c34ccc6d740c7a19e031c07089bb058e41244de84fb01d226cc24380e704aa25e2073d0cf018e03844dd82c7209226f407480e71365038607489b3018e433c2b7805d09ee3f2407040e9898603a44da40fb8e2a0a62074d0cf194613341138cef1375031e86780c7136603a44dd84c319460a744da40e9818e036e26689b2818f247428690cf031e26ec2a189970abe031c1d9845d171626f405f83030805031e4cb800f04fa2592062c5730daa16cc4dc89b51b7e45f44de40b79b7e26d48ce86d50b6602fc84f914f038e15bc02e8079054227444dc40078cde1b3c333854d0ade07640da8581098a125400389a5016e036c24d849d152502de2b78283001d01764dd805d1b7e26f433786cf0cfa02da02ecdbf12f203144dd89bd0a9a473402e40c58b02139426280bf136a0bc4063884d06a231d400740b79376265c2a880c5016e06d2062c9b9018a13ec070cdbf137902de4dd89970aa215cc3668f61137225e41ac800f1b7e02fc4de80b7134a26541dd82e30b31001e4dd866f0d9e26e405b800f000e25e48439158816f13ac2a384511efe26f480489b5092a391c275854708a23dfc4de80bf12f20bc4426866f0d9e1a5c24a856b15320a1c27591cd095202dc88540c79bd226ea062d0070ae502fe0638ae7017e001449b82f71102031408a8a84817f001449b80bf000a2b7c0638ae7015e0382063d1e7018d039e17e90a481c702e48d840e1926e063c05f40c7950a031600282f3126d02fe1798a848167113c68d40a1a3060d2431d839a813b13ec0b8409b8d5e07c204cc2f3008d025e177808c81230bcc046c005008f011c3c981ef007f00fc3c98047812200da01fc207013500de01f80370f3a02743cc80470f221e348c88324810f09ec2874047808e025401fc787008e1e7404e87990f3602343c982070986021c1ad87950f1a13fc09b80a1007e06d2023c79d0f16011c3c480990f260d4404e87991816025c3ca4099899a1e6c103804781321e6c046804681331e343c58787241613343c9834d013247a434e40998f3a02643c384cd0f261e2c2a184591b9214dc0da40a18f1a02743cc879d0f1e312c19d8fa6813b132c3c9808d099e1e6a04cc78d0aae164494c879101321e4c3c3862d013713343cd40998b22) (ReplayFast.packedGroup 6 0x5401f921f211500562b0801d000a159c0208015038626844c081db12dd0076024800f0a4a007402c8033007e012400785690a4a487c0778cd880b3081c019c567002a012402c800f0ac2139c0e180410a4a42ec17b88e9119600cc0f388b880b301240f48f74802b0054024c0590ad202040248f7480b3003c1d885690102012405480a70ac2159c0e18157001e02cc8ae80410a9603ac03780591fa609d41478293149501be533806f18ad029e2b08569010201240208005014d01660598081069a04848e28665229a0162053c9a104922712040c03f008901262b0800f010200142bf82d521e1010602080c500910206007857f05aa15a42b0800509b24bc41158107012e03940408042809315840028991001e15fc02082d52269010600780b3000a15842b485670a9601040e1915d1322305451e8c29090a09d436185230bb218a432886350092469461b899104ea306c978852d012e2fa411c8d6905d23d9a024c0050ac2003c02089910a4a487c89a4041807e05a200ac00f0a4a0072007c00f007e05a42b4800f009200fc022823f0ace152c0028591027600542ba86d50dae16cc32c80a7019e00444df89990a2611e423e815504c2118c894804101ad033e002800f007e15a402480a722ae003c2b48049014e0bbc563800f0ad2012405382f7002a152c11f85750276033c17785b507ce1b343138275251e0bcc0ea40cf807e0bcc59340a7801e00fc2b480ce802b15a40078049014e00fc002801509961fac4a840a7847e003c2b4804902760bcc2b4803f231200fc2c88667028e2c9c5a281a9014d051e01f84cb05de2a3209dc00f0ad200fc12a8044801f003c09d852502cd04ee00783b30ac2149400284f10e2a099a007c1b30ac2159c0e1823f0ad2152c297915d0276003c6268c1518862fbc08282470c620744630400f827615842b381c3047e15a42a5800f147a29745288a3108c60774510400f827615842b381c30b22003c0a3819901ae0a5c5f841998ac2159c0e18147090a128400781b304ea09020a3c1b30ac2051c1778af0828f04ec238400f836604ec2b0915d0ace070c11f854b001e2fd40a3848508e232120a3c2751d8e362a09dc5610366159c0e1823f0ad2152c12a813b02ae06640a3800f190a322c13e8bc28333457460a8a4b04ea45346c58665067a0f4c05d8ecb11d1051e2b085670386095409d8157036615a40a3819904ee27ca0ccc5610ace070c12a813b02ae051c2b48a3d22ba06cc11f854b0a46362c31f833d0dde3b2c0cc4157890a122c64c4147836609d409d856122ba159c0e191cf0c7e051c7d08c1b219231c20a3c0a90277158412a915d0366159c0e1823f0ad2152c297859109e610c40ab8b9d020a2f6c06b8a211786122c2318275239e051c6c5863f0c9e025c19e86ef07ea12c405580ed043a086c09d41578ac206cc2b381c3047e15a42a581570996095a0abd15d02ae313452e8c8b06da09d42154157a2ba07245258c6104ea055a0e4c1c9186e0d5c63d4257994e323453a8c6518fe122c13a8fa0848f292c62b827521c909067d080a88367158400280111322091c06381b3048109562978e46848315842b381c3000a26844e28569124e152c120424d9ab23e120d9c0050ac226444d08567038614bc0ef84f5096225bc19e81b2848f15840028991047e091a124c1b504fa25ba123c5610ace070c00284cb138a12144d083b70ad2249c2a5894104f2403c0544241928209e41db84850bfe2e0488e8981038e099c35c82a0847f1584611408d93020bbc55b403f818a00fc275930b1b7e092201fcdbf049236fc12392f1011a00142a58241031e08fc2b886cd1f3201747c6874d05de247c4d389991b5a00fa120c24108c201e411f83f8848f36fc12382499d5a167a123c2410afe149481f8f7482b3063c0ac4241800a36fc0a5423f818a36fc0c780050b3614c49148616847b0ef40f8423b8466123211ac005046a266a11ccc370386122c5f48c371abe306a017c17d04a200bc0dec5f3037908de168892e846b0bbc5644233846615cc2a8823505de0bcc6df8a80846b15cc11985511b7e001449942338aee19bc5a0866f0aee023418382948463149c2a292d882df05bc41a422d82de4592114c16f04ad06c60b781b0840305bc82c41ff82de3f7a0f7c16f1ef907ae0b785a6837b05bc28441bb82de414a0dcc16f1fdd06de0b785da835b05bc23941a582de19ea0d0c16f1f790676232846d1481065e002911a832b2b6c00289ae8327269c1778ad2824b001405a40d78326065c0ce8207000a065409281cd01ad0676054819281af0bcc06b4125832a0314177812515a5065e0c9837f1771065600289628327001435841818a8e150c21b41798232407a088c0791901025e04b811082df05e4002818102dd05e6179816f82de05e40ca818f000a064c062870e832705bc0bc8195031e064c062816e832b02bc0bc419385de1ca20b7c16f000a41dc383818185da1c120bcc72505de0014383416fa3ce001438b82ef0e59039e07780730092151c22f84dc809305bc0d78073031e15bc59e804902f22c7c4fd8b0b09d6154c2ba80e70da905e60d7818f0ca62c2412087128093063c2b78b3d035e0124389800e82e72a041778005129505be00282ed05e606bc008892f031e194c8664169800a)) (q (ReplayFast.packedGroup 6 0x24003803501ce03bc90f8044806b0074003cdab0296001c026818f006a030c891804905de02fc2a68f8d08ce2b1a01ac033000e01340a9803f031e0c6c01a8a69190e1d645fd8553083a15d47c686cf0cce017c08591d703aa327202fcbfb006620c406d8c2b1392017a01ac009009a063c2a6806909e2475c38a9123001a15d43668f99006a2954410898d188d01a61d9804d8012056490f804d000e063c1778aed22fe2bbc137903f1fd2419a031c00902223dbc81684ee809b001c024c03f031e22ba003c009031e00fc6d58033123e271c2a98049138601342b886cf0daa199c2d991ab036a13ac00392f1243e0c1c2908047109e2624979800c800f063c4e18007007e063c4e3912f000e063c8c2891e809b108c20e8417008e00446558988809300cc6d5818f009a00441388049007e271c01a8616809b00240198dab031e00fc4e382710cde1b347cc804909e2247c8eb8521008e00344c689988093108c6828046806b00242788fa30e2a00360068035024900368f3800c806b0bcc0cb402d89f606d2006c005005a446c0069112805b001405a800d800a00340c9807f032900a62a6866f0dae196420e917b0c5a183423e850308d6022c0d0400d832a04540064027869a00ca006c005001a0bbc425400d90fe0bdc49a4009804e00cc0068009018215142a38ddf1b66094c6e883751b9a00b410e83630a1a35d41c78ff7016d0036004800d044600a409680a8801b002411180a9001208741118035001a35d201ac0090262375a006c009009a00340858215044600cc060832d00c6054c024858b0b12377c6948ddb1b9a03c40018d5b04a6013c0c48035011e06ac04581b1037607ac2f1834080c700242a285430a561494111821505720412026c009043a01a2024c0c11b6500b600485250a86085411840298012088c6eb402784460022006c5450a8e4b12004c0090b16151429285430a8e14a40138033001a00a4016833d06c60e841c783b10892308c6fb8dfd19e20cd42cd807300be124411986750d9e171c34b86391b8a0e22016c139019500a60248008801b00b401380291a6200340ab8e02801b00cc01380090a8a151c1bd8df106c60e841c783b1001a33ca014cd67022605ec0608dc31c0a094c044804d1be200a4100404d8182370c12985450a8e0d8c1d0806319e500b6004802d00930ebc810402d8066009c6eb83791ba10036006822e804f162c2a18547004e336c0168cb10a86151c2188cd107e20124663402d8a86151c016804d086e335a024ccd100a6030466180090a8a151c1d88363196e333c0bf832f19be06c4322837304260122026c5430a8e24f2016ccc70b16150c2a3812f004f335c2408c228013035c0198009004e335c0168ccf06ea3342016c0c10a8a151c2c48146804f15142a180d7001213442598033018215142a3813b02aa0212004c5450a861344941802d0012009c06b80c109660134196822525ba0c5a026c0c10426055c0268d711aae362469292cd03490136026808901f235346c18d6d1a3a05fc0d881ef02261a6a07cc08901f2354468c818903fd03e6044817f03fe368c68f8253034901a60608589049500b6004802701ae03042a285431bb636046e18d6709a2084c2598d9f25963fac2dd92b5194a044c68981271a61009e65b8cdb004e05fc2a2854309a212cc06b8cbb018200b466140098012035c65d8ccb0182330c09084b3196e05f4013802d845a32f2013c213198d0026034802d024212cc0878027204211d4004813503010026060832b0a4a14ac10982bd0d5a042c07c800901124ad42dd85c11fd617cc9658d9f1aa236440c580fe801303046db8d571b1200246924027806606040858133004e0ddc6e840278182009c6db8d571b8e349412f81a4804f013495a85bb004e378c1148d60804f15142a3854906c6082c1d0885102a64ad42de85c9004e0e14676814d19c9043e2a1802d0a8e10dc0198069004e00b409080c10a56042c0fe812f0252043c6e883771bc636ec6f98d6102fa05ba087c0c1064e150c2a285470a920d8c1d09039029d01a601680d70a8a151c2a48d77006635ec1bb8d7906c60e84674810f1a3a01a467d81791a99043e0608d7104a215142a48187021e018c1f98cfa82af150c2a3812f086d00b609084b301ae03042a28547006604ec0168cd7010b37046fb83771bde0d8c1d08cf11bae0fdc1098d9a805b00cc06b80c10a8a151c0aa8cc319963344128805306ea333c1b183a1071e32b40168085055605f465b4155806603042a285470b120dec1bc8ded028f07141b1413b997635ec1bc8d7e824315142a184d0820b15240a740f982160304099812f195e340c67e8d0b1f8633d206bc5450a4e14942a19260819f0ddc01940c18a2e4b7a05bcdcd074233aa054c543067d029e5838b0309f62bfa039c5450a861244073805e80b3016428284f9193901be64884d5192501661828c96809332f466884b519bd00ce03991e700e6012402c845b00de16040198d53016e01fe057818e80e700148404059800a01cc02c801080e70bbc05f8059820a00cc1548059094202a400280f880df01640198073000a02bc8404059800a142c0198065016d0126002850a808301fc16a4033954a0014339401d800a19c200ac005046e0bcc060400f8b360014292800f0092) (ReplayFast.packedGroup 6 0x1a081c5b325760302007c4eb001e001433180b482030ecc1c7822e81ff08d42368b8281f3001400e40f39e2e033c78c40f1808202d2077c04123ce03ae00280b4813f0bbc04f406d80da0832073ce13019e3a42022c303008a040a051c0a300e902a6059817080ff001401f4079815201e4231807e80670de401940e186f600ca06ec4190065036e1ba8032818f103401940c586da00ca059c405006502ae2088032801b115400640a388a2003204dc44f001902162c1800c807f00fc062406d8942078a00ec01d007e031a00ec059003a003405a80b7008200440428465005a3e442758cb30181007600e809b0b06114c27b8048803b14341c7806d0146484c00e408f87fa05c2036c09b011e001c02c80c109fe01b2051c08f000e01b60368032811f016401f80b5016e031c26180c100820044051809e810b00cc095809e80db016428786b90cba0d24610802d00da071c04280ab011e09ac0f6818481570bfc04640859b4a14647c7407b806604741018a3f1e824372031ced10af63b6a02bc0bf0142045c0374043899e001401fc013016d00e600280b680270ebc009826f09960c6c27892f1012e10ec81d803902a6018c029804901660d8c01f816d02d608ac2eb403f84de3c5469680330636274473c8219040a390c782805705c100e66d592f1002640ec21d84cb09e202ac0728d11009200e41518e9a807336ac0198007069a021417b803e802702bc137801302460592009d2f120ce025c06d89d1045600e427881e100922f1c360807b0026040421c804281b7086c69640d785de0202034c301088d001e0038068814f001c05340d1800e495a065c00701b903160038f7a8183001c0e140b7800e0b9a05ac00704cd02ce00380ea8157001c3be40a9800e45c2050c007159d027e00389a08137001c4c0408f800e2562046c007128102260038926810b001c4c84081800e2c1a03fc00718d101e60038c8e80df001c55b4065800e2c0a030c0071581016600389da807f001c46d402d800e2bfc002815c803b001c4ed802d018d001e00e8006805f0164037401f8782003200ec065003a02bc00f4007818a00140038616803b001c00e4015811600ba003c007015e00cc01f84eb04661b3c34b80e1002900fe01982330d9e1a5c002801523fe410a00ac07f002900ee6b1800c8073018c16e40078942001a00ac015010a020401c8fb101020bdc0d782330d9e1a5c6e2833d1d9600e443e82ef010100e604081af04661b3c34b803b00f200e46e282f3067a3b2c177888d007e21d201cc03b010a02040d782330d9e00e425282ef00c100e601d81af04661b3c3338033219200e404280810156022203cc03b035e08cc36786670066432401c808501021a5c03c80ab052202261778abd00c202346b14079807606bc11986cf0cce00cc86485510072021404086d50b661294177806103b246ac4448e5521350186044888680770bdc040403981020bbc04081af04661b3c03080ab094a071c042803909ee0bcc01d8a810586023a01dc03b00c202ac0d7808104661b3c24384a5001a1b342a883bb00f100ee04081af04661b3c042809b00764252030c1af04661b3c0408085013600ec145869701420204030809b035e08cc367808500760a2c81a9085090e02041459033076a02040d782330d9a154403cc28d0b5901860d782330d9e0204042809b00760a2c34b8d4b210900ee22e807902ee01e422e869709ee02ac25283a9067a37140444039810200ec01c82ef0136027c0688060813f02140d782330d9e020401d82ef01360a2c34b809f01430cf46e29084813f339c22e803900c20b2409883df042a248a04dc1af04661b3c3338033001a07040428081001e2af4561854d03b2426a01dc1af04661b3c34b803b067a371404080850516090c842403b835e08cc3678667006600340e0808501021a5c04f81c70076074c6a582ef01362af204fc081035e027c03c822b059202841968081051601e484540a1851607ca04fc081051613dc82b81450c01026e22e8ea8811f09ac0df408d867a4b52044c1c7250209ac8204081810200140d782330d9e1a5c04281b51b8a0cf4765908a810b001404080f32115020605781ae80eb1124006406b868e00ca031c57f04d6018c12c818c80c7018c2c2826b049601d40ba4063843a057a020c0410cb60b6c057800500c6116c019800700d2020405983f9011a01ac6f380a10385020605781ca80e70ffc019406995e20bbc00289c480bf3c9c791843f1d85017617a8172801300245c5405380123dba026c009013d0126004858e808b111443d80b9107d00a6002805c803f007c0ef8006803f001c0f881cd0066001c0028029008a123c04d81a7067a07c484e8a71003e105c2bb90a50d9e1b5436b86670c4616cc32c836b0a1e144c1be838107ae013423c817f0232022c0d1825300a606f2022c04904fd00a60038029013614d411e4029800e130c0408049005208ec36a85b301a60014287856f21ce031a014c0070066012400280810986466c20b85710d9e1aa4022856f0052031c17b8ca3121224144878227234100a604084c32336105c2b886d50b66011418d81f1003e328c113805f036a0bdc4868703005223d202fc4170f5e143c27d8c1f05c9013617b816308fa0042024c4cb000d00d6004921e800f))) (q (q (ReplayFast.packedGroup 6 0x74012800907f6042c01c80d90192030402180c51d620ecc003802d027900e600e808101ee02d40628eb0806f0bcc081402b9a1e3e12012c01d001204bc05780050072010402c84750056013402a803700fa38cc0128ed10d9602ec0464055800a0024057803903f50136015804100720024057812f000a3ac40fd807c8057002409780af000a00e4020804d00720024057812f08ea3ac411580551ce200ac0ae8ed1021a05840bd876d00d6073a026c443018a40ca020c041000a0024057812f0072039402c83191d1901060028059001204bc05780390082039473e80451d223a5c7e283f100f600da022c22b0002087411082151d0e3a2c0c18002808321cc02280668073002401c802100820014097804d00b23f1405e80368083007401c807900860084020805f006a00240578059012a33fa02fc009025e02bc029806c8083002409780591d9e3abc7908f2707e200c411a88131816205a01fc009025e08ac0578005247a40e41b14039801204bc115845b015e001403b401b81e638ba00acc03180e14145ff400982660022007c0ab004e33e41918db4801300e400e8139024a0054004812b016a02cc97640098086005401c8125003a003c03c8139000a031400484ff013a3d22004c139002a00e4092800900b9005601c8125003a01e409c8005003603b409f80a50282041c110808d0416042c03983b7007e02d407080f90246017c860802705ee3c5400a8ed8807f00e4092801b014a031c046401b807e010410a8039024a007409c80b501b2017c18c801a807f010410a8039007e049202fc46d01361202020c039024a003c03c801d0272434c30780eb0222040c062848509fe096c287403982720284020801d013200e403c8139001a0a8c0308f1680830104240801d0132052460c8039001e01e409c80cb0a62085403a805f017e0fbc1f583d91d4102fe11a8003096a3edc32b80a880bf032c298807500f21adc08487510416017a04cc22100830014869813f0c1e0262007c0bf003a010c0028041008600140618043001e036c05f81391e56055c633830101423c6206dca491476031e06280731e55003e0218005001e030e0628144801f0034065853107be3b44795800f0216047c0ac400f819614c40218139000a030c01b8135001e2152061c2f3017f0074021800501b603c405f8125018a3cac03980c7011a043c6d382f7022d02fe09c8043017e007406d80c3024a03141c1409d813a04920aecf2102b300f4719415780e602320aad27f0005028e051914b01dd0466231846d00b901ee179812480c7009c0358118800f018c003406180c201ea0a9c061062904f6030813c80e30184038411b80c2046a0a7c333000d00860308020823b018408e414d80c2422a0a5c0610ce1051e03088b6828b018445940a5814a001a0a0c2cd000d04ee030874482733de40034135996a001a099cdd5000d04be2178006825701845ac412780c22daa092c06102e5048e030874282430184596411980c22c9a08bc061114104560308b66822701845ab411180c21f62087c0610fbd041603087d6820701843f140f980c2254a078c06112ad03be030895a81d701843ed40e180c22d8a06dc06116d903660308a0481af01843d040d380c2280a068c57b000d032e2be80068193018450040c380c22d72060c061141902fe0308b78816f01845b440b580c22dba058c42d000d02be2148006815331642328c46814f0b7c00340a380c2454c91040a180c20c4a04fc06103f1027603080b300222d745ab805d14022d64184855909fe09d424283e914a50256017802701a501360a0923d000e15e4255804c810f0854001405d800a0842007c2f5000e0184007913f12b5003e00384cf00c201740038061012a131c025800f0852075c17a895712a6254427f80c5090a021c25b4095801e004404f804305ea0184059846712ae0c4404e86e512a5003e0038095001d027e030805c812f06440588e82811f0b2c003408d80c205a2044c0270499020600385611d5a167203fc02704e5012e2aa85570469004e009804b1c7101e6266800680df16142c381f7045600f417c406588da119446f4061a3ce001a02cd13f000d015e28a80ac80830bcc4e5403f80064c0c7db83ed079100ce019803f1c7e038479d403f81b6033c72040339e7238f40198f368073052406d8c18803b131c003400d800e117422b80d8801302cc79540078072001c00480ef0019004e74b86d31f810036002800d013e0034002801305de0162009c00d003a01e405780cb000a0bbc008808901664962006c013001a02fc05080810152484c053401d8146001a006c0070012001400e80d7000a007407780c1007e0bbc0204009801a1174004404181a23e42003c00701f20014006800908c202d2003c28b016a001c006802d8afe014a003c07f0072010417780bf0102018400384c3018213fc04780a0800f00e413580071a0a025a003c00705de0184016806f06a200e40208081017e10547e886670d16034423c402d800e0bbc040803900fe0a2c06180c905fa00b2006c00d08ea003e02183b2801b001405b8005001a03c4008400d85de00e40778005001e0234037804300ca00b405f80eb1bce0304081848b09f219ac9788097001a018402b80a3803e028a006c0b9082a35bc0f2800d05ae) (ReplayFast.packedGroup 5 0x8d41db916305e6049a00ac01509fe0baa012c007029e00fc1b1802383ee014a00dc007029e3784794805306c500660058007003a00d40088079029e00bc6f0805306c63ca40358bf717d603147974017806a001c0a78005048a378402983631e52009c1a24011800e002c0a7808c80170074005400f800e0a7c745800100b63a1a005c00f002201e4005804302160ecc00c8101002e39bc0678e708033002400580b1015a0a8c0244011802208740088209042e38a40038003049e38e414f8e1f011605fc01181ac8023001c021829f002208840fb8e231c7238ec107800300a206ac12e81f5204e387c0bf81b90106382c1d9801787460e940244011800e0024007810b053e004471d8f0d1e6a3b9409681311d723a6406a85ef1f96024c043401180f2001c14f80111c7208947148253002e0ac470f8e2f011605fc00c8321036e050c18640178086002400780b10216386400b8e31012a134c0038e3103120a7c71983b3065e0fc41c780fd0bd236541c48e34802f06240278007053e0d8c71983f101fa3fd470383a11c1500460078009025a001c10a81530565003e021800700de003c2508005002d003e03c8007000a003c00b8ddd023202a2007c007000a021400b400780860024003800f02520014008874b02990046004800f025e0eca007c107000f01e4002801d000e003c0218011046a051482d8013804e302a008c025000e010c007801d009600140088137002200241fd846700260c940628f9b24fa009c3278a650dd645ca009c00907f6004c0348a60802700241fd801a802300241fd80130022038400dc027005500462338325018a004408a4013825600e40894011804e3e6a007c08d0086003c00480b1000e0074012801100260494075810f020a03141324013801e002405880908023001400480b111aa003e00480b1000e1644012800f1c1200f401d80111daa11b40ce812506020c647664011801202c40078e09000e009401e803b045600447318e7d1d6e058491680648023001c2c88025001202c4007803d1c1200ec00e810d1d2e085402280ff06320552007c009000a02c47e2923d000e164418c801b19fe164c009400780b2001c179800f000e009400483fb000a271c4948011008e02c44c980891345004602e8005033e00b44d1400f800e0074012804100860bcc00483fb000a00444e589bf008e02c44c5802719f21a2c007847c8083001c00e823505e6001408580251242046c016c0f71d39001e092801d00120fec0028007005a020405a80ef016e040c13a84850162023401391b8807300241fd8088805b0fec06c80d701a602c4044808c800f)) (q (ReplayFast.packedGroup 4 0x64004800b0036164400380030086011c05180dd01ea263a005c01b0b22000c051800b0022028478080151dd206ac0078f11049e00047208d3b0c0e3fac0cd80171e7d006e02c813a8033445407c400d811a002602c80030022006c00c847500ae0034004401b801a006405083df003e0004019811d0166118c7228f43019e3d1a00cc029015e1caa00bc00509fe010c0a340018446000200ac21b000100460688000801f087c000400b84260002004c0210091001e05380008007023c000c0590086000400182430045000e005801d000200d4007801100f200241fd8003003600bc209869d0c7e001c89680de800f300460384f9180900060078011000e002c03c814f001204bc00280e510e600041b18e8f0007009c0664001800e002c0a7800f001204bc002887301ca004400e838f00063a447478031007a384c9618e971f8a00047499295066a056c0a88e80801f005400583ab002d000e0028009025e001c0a780e500f2009c6f580e70456088410e8215001e000a00bc0050012002c0978007029e03940088079002e01b4013806b00c6230c04b897a802f0024005800700f2053c1b18005025e039400e8e8f06ce37aa00ac011001601e400e800907f600d400b8019004e006c0128dcf00a6005401584850a0a13fc8958c5e8057) (ReplayFast.packedGroup 3 0xa007404f80070022000400785d50086000c00482f305ee014c08b40098006001c02180790bee00240058007001e010c00184850032023407181208017001c021800a800f003c0088015002e0034009800900f2001c1b1806d1e89004e00f80150022000400785d500f2004c00d401f801200340038070801b003403c800f000602e403f814a8037014c30b4015801e000c00a8079029500661798002802b002404680271fb21a7431f8fd100b2001c01b400f8086001c001800d01ba002c0078059006d003e00680dd00f2001c00980fa8017001c0744003803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28108 : (runProg 6 (evenMask 217) (s28108,get4 s28108 0) p28108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28108 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z5436,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2245,Z5746,Z2245,Z2245⟩,⟨Z3470,(R (R Z6672 u101 101) u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z335 7),(R Z4972 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5836,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3738,(R Z7058 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5044,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1560,(R Z5583 u93 93),Z1560,Z1560⟩,⟨Z2832,Z6124,Z2832,Z2832⟩,⟨Z4103,Z7601,Z4103,Z4103⟩⟩,⟨⟨(R u7 Z716 7),Z5371,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5655 u100 100),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6390 u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4784⟩⟩,⟨⟨⟨Z35,Z4883,Z35,Z35⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5452 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2261,Z5771,Z2261,Z2261⟩,⟨Z3547,(R Z6789 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z422 65),Z4988,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5528 u93 93) u100 100),Z1355,Z1355⟩,⟨Z2560,Z5865,Z2560,Z2560⟩,⟨Z3786,(R (R Z7199 u80 80) u111 111),Z3786,Z3786⟩⟩,⟨⟨(R Z569 u28 28),Z5322,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1614,(R Z5599 u107 107),Z1614,Z1614⟩,⟨(R u57 Z2947 57),Z6184,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4355,(R (R Z7741 u28 28) u99 99),Z4355,Z4355⟩⟩,⟨⟨Z778,(R Z5388 u107 107),Z778,Z778⟩,⟨(R u104 Z1963 104),(R (R Z5672 u100 100) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z6440 u111 111),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,Z4800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4939,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1121 86),(R Z5474 u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5792 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,Z6852,Z3642,Z3642⟩⟩,⟨⟨Z465,Z5004,Z465,Z465⟩,⟨(R u84 Z1422 84),(R Z5549 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2694 116),Z5984,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3833,(R Z7322 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z599,(R Z5338 u93 93),Z599,Z599⟩,⟨Z1714,(R Z5617 u107 107),Z1714,Z1714⟩,⟨(R u121 Z2964 121),(R Z6256 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4447,(R Z7799 u99 99),Z4447,Z4447⟩⟩,⟨⟨(R u65 Z854 65),Z5404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2115 121),(R Z5690 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z6518,Z3355,Z3355⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4955,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨(R u126 Z2394 126),(R Z5812 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,(R Z6900 u119 119),Z3675,Z3675⟩⟩,⟨⟨Z487,(R Z5023 u107 107),Z487,Z487⟩,⟨Z1443,(R Z5567 u93 93),Z1443,Z1443⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z6028 u119 119),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,⟨Z3880,Z7518,Z3880,Z3880⟩⟩,⟨⟨Z663,(R (R Z5354 u100 100) u107 107),Z663,Z663⟩,⟨Z1758,Z5637,Z1758,Z1758⟩,⟨(R u121 Z3045 121),(R Z6318 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4707⟩,⟨⟨(R u84 Z904 84),(R Z5420 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2185,(R Z5706 u100 100),Z2185,Z2185⟩,⟨Z3413,(R (R Z6568 u28 28) u119 119),Z3413,Z3413⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4865,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5440,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2249,(R Z5753 u107 107),Z2249,Z2249⟩,⟨Z3489,Z6713,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z340 7),(R Z4976 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u93 93),(R Z5516 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2515 57),Z5846,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3758,(R Z7097 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5051,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1574,(R Z5587 u100 100),Z1574,Z1574⟩,⟨Z2840,(R Z6132 u28 28),Z2840,Z2840⟩,⟨(R Z4267 u100 100),(R (R Z7690 u28 28) u99 99),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩,⟨⟨(R u7 Z723 7),Z5376,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1894 u39 39),(R Z5660 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z3204 126),Z6406,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4788⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4888,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),Z5458,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2280,Z5777,Z2280,Z2280⟩,⟨Z3574,(R Z6829 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z431 65),(R Z4992 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5532 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5871,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7238 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z576,Z5326,Z576,Z576⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5603,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2952 121),(R Z6194 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4399 u93 93),(R (R Z7747 u28 28) u119 119),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩,⟨⟨Z811,Z5392,Z811,Z811⟩,⟨(R Z1975 u101 101),(R (R Z5676 u100 100) u107 107),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z3322,Z6460,Z3322,Z3322⟩,Z4807⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4943 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5478 u107 107),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z5797 u107 107),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩,⟨⟨Z472,Z5009,Z472,Z472⟩,⟨(R u84 Z1428 84),(R (R Z5554 u93 93) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2703 116),(R Z5992 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3840,(R (R Z7413 u28 28) u80 80),Z3840,Z3840⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5342,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1724,(R Z5621 u107 107),Z1724,Z1724⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6284 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4455,(R (R Z7829 u99 99) u119 119),Z4455,Z4455⟩⟩,⟨⟨Z884,Z5408,Z884,Z884⟩,⟨(R u121 Z2128 121),(R Z5694 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z6532 u119 119),Z3373,Z3373⟩,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4960,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5498,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2408,(R Z5816 u107 107),Z2408,Z2408⟩,⟨Z3710,Z6955,Z3710,Z3710⟩⟩,⟨⟨Z491,(R Z5027 u107 107),Z491,Z491⟩,⟨Z1461,(R Z5571 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2806 126),Z6046,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3884,Z7535,Z3884,Z3884⟩⟩,⟨⟨Z683,(R Z5358 u100 100),Z683,Z683⟩,⟨(R Z1762 u100 100),Z5642,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z3057 121),(R (R Z6340 u80 80) u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4738⟩,⟨⟨(R u86 Z908 86),(R Z5424 u93 93),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2190,Z5715,Z2190,Z2190⟩,⟨Z3424,(R Z6592 u111 111),Z3424,Z3424⟩,(R (R Z4840 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4869 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5444 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2253,(R Z5757 u107 107),Z2253,Z2253⟩,⟨Z3500,(R Z6733 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z392 1),Z4980,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R Z5520 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2541 121),Z5853,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R (R Z7130 u28 28) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z550,(R Z5313 u93 93),Z550,Z550⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5591 u100 100),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6156,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4295,Z7701,Z4295,Z4295⟩⟩,⟨⟨Z770,Z5380,Z770,Z770⟩,⟨Z1931,(R Z5664 u100 100),Z1931,Z1931⟩,⟨Z3211,Z6414,Z3211,Z3211⟩,Z4792⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4893,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1056 86),Z5462,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5781,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3602,(R Z6840 u28 28),Z3602,Z3602⟩⟩,⟨⟨Z452,(R Z4996 u100 100),Z452,Z452⟩,⟨Z1384,(R Z5537 u93 93),Z1384,Z1384⟩,⟨Z2611,Z5962,Z2611,Z2611⟩,⟨Z3822,(R (R Z7250 u28 28) u99 99),Z3822,Z3822⟩⟩,⟨⟨Z587,(R Z5330 u93 93),Z587,Z587⟩,⟨(R u1 Z1666 1),(R Z5608 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2956 121),(R Z6222 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4423 u100 100),(R (R Z7763 u28 28) u111 111),(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩,⟨⟨(R u1 Z823 1),Z5396,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2070 104),(R Z5680 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3333,(R Z6492 u119 119),Z3333,Z3333⟩,Z4812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5486,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2380 126),(R Z5802 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3658,Z6889,Z3658,Z3658⟩⟩,⟨⟨Z479,Z5014,Z479,Z479⟩,⟨Z1432,(R (R Z5558 u93 93) u107 107),Z1432,Z1432⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6002 u99 99),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3860,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5346,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1729,Z5626,Z1729,Z1729⟩,⟨(R u57 Z3021 57),(R Z6298 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R Z890 u20 20) u22 22),Z5412,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3380,(R (R Z6542 u28 28) u99 99),Z3380,Z3380⟩,Z4828⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4964,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1226 84),Z5504,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2425 u39 39),Z5826,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3718,(R (R Z6994 u28 28) u99 99),Z3718,Z3718⟩⟩,⟨⟨Z497,Z5036,Z497,Z497⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5575 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6086,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,⟨Z4057,Z7584,Z4057,Z4057⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5362 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1788 u39 39),Z5647,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6358,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4743⟩,⟨⟨Z932,(R Z5428 u93 93),Z932,Z932⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z3437,(R Z6618 u111 111),Z3437,Z3437⟩,(R Z4846 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4874 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5448 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2257,Z5761,Z2257,Z2257⟩,⟨Z3519,(R Z6754 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z402 1),Z4984,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1337 u94 94),(R (R Z5524 u93 93) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R (R Z7136 u28 28) u119 119),Z3778,Z3778⟩⟩,⟨⟨Z557,Z5317,Z557,Z557⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5595 u100 100),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R u57 Z2939 57),(R Z6174 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4313 u93 93),(R (R Z7734 u28 28) u99 99),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩,⟨⟨Z774,(R Z5384 u107 107),Z774,Z774⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5668 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6428 u101 101),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4796⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4901,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1108 86),Z5469,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5785,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3620,(R (R Z6845 u28 28) u111 111),Z3620,Z3620⟩⟩,⟨⟨Z456,(R Z5000 u100 100),Z456,Z456⟩,⟨Z1391,(R (R Z5542 u93 93) u107 107),Z1391,Z1391⟩,⟨(R Z2635 u52 52),(R Z5972 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3827,(R (R Z7256 u28 28) u119 119),Z3827,Z3827⟩⟩,⟨⟨(R Z595 u80 80),(R Z5334 u93 93),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1695 65),Z5613,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2960 121),Z6240,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4431,Z7772,Z4431,Z4431⟩⟩,⟨⟨(R u65 Z843 65),Z5400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z5685 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z6500,Z3341,Z3341⟩,(R Z4816 u93 93)⟩⟩,⟨⟨⟨Z159,Z4951,Z159,Z159⟩,⟨(R u7 Z1145 7),Z5490,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2388 126),(R Z5806 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3670,Z6893,Z3670,Z3670⟩⟩,⟨⟨Z483,Z5018,Z483,Z483⟩,⟨(R u84 Z1437 84),(R Z5563 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6016,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R Z7464 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R u30 Z655 30),Z5350,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1746,Z5633,Z1746,Z1746⟩,⟨(R u57 Z3031 57),(R Z6308 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4689⟩,⟨⟨(R u86 Z895 86),Z5416,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2171,(R Z5702 u100 100),Z2171,Z2171⟩,⟨Z3386,(R Z6556 u28 28),Z3386,Z3386⟩,Z4832⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z4968 u93 93),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u57 Z1248 57),Z5508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5831,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3729,Z7012,Z3729,Z3729⟩⟩,⟨⟨Z514,Z5040,Z514,Z514⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5579 u93 93),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2826,(R Z6112 u80 80),Z2826,Z2826⟩,⟨Z4081,(R Z7593 u28 28),Z4081,Z4081⟩⟩,⟨⟨(R u7 Z707 7),Z5366,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,Z5651,Z1827,Z1827⟩,⟨(R u116 Z3105 116),Z6370,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4747⟩,⟨⟨(R Z941 u20 20),Z5432,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨Z3447,(R (R Z6644 u99 99) u111 111),Z3447,Z3447⟩,(R Z4850 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5437,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2246,Z5747,Z2246,Z2246⟩,⟨Z3471,(R Z6690 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z336 7),(R Z4973 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5513 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2507,Z5837,Z2507,Z2507⟩,⟨Z3739,(R (R Z7072 u28 28) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),Z5047,(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨Z1566,(R Z5584 u93 93),Z1566,Z1566⟩,⟨Z2834,Z6126,Z2834,Z2834⟩,⟨Z4105,(R Z7604 u119 119),Z4105,Z4105⟩⟩,⟨⟨(R u7 Z719 7),Z5372,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5657 u100 100),Z1879,Z1879⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6398 u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5453 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2262,Z5772,Z2262,Z2262⟩,⟨Z3550,(R Z6796 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5529 u93 93) u100 100),Z1358,Z1358⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z7211,Z3787,Z3787⟩⟩,⟨⟨(R Z570 u28 28),Z5323,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u30 Z1620 30),Z5600,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6188,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4369 u93 93),(R (R Z7742 u28 28) u101 101),(R Z4369 u93 93),(R Z4369 u93 93)⟩⟩,⟨⟨Z779,(R Z5389 u107 107),Z779,Z779⟩,⟨(R u104 Z1965 104),(R (R Z5673 u100 100) u107 107),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3317,(R Z6446 u119 119),Z3317,Z3317⟩,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4940 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5475 u107 107),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5794 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,Z6859,Z3644,Z3644⟩⟩,⟨⟨Z467,Z5006,Z467,Z467⟩,⟨(R u84 Z1425 84),(R Z5550 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5986,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3835,(R Z7354 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z609,(R Z5339 u93 93),Z609,Z609⟩,⟨Z1715,(R Z5618 u107 107),Z1715,Z1715⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6260,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4449,(R Z7812 u111 111),Z4449,Z4449⟩⟩,⟨⟨(R u65 Z856 65),Z5405,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),(R Z5691 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z6522 u111 111),Z3357,Z3357⟩,(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,Z5495,Z1202,Z1202⟩,⟨Z2402,(R Z5813 u107 107),Z2402,Z2402⟩,⟨Z3677,(R Z6907 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z488,(R Z5024 u107 107),Z488,Z488⟩,⟨(R u30 Z1450 30),(R Z5568 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2770 u101 101),Z6040,(R Z2770 u101 101),(R Z2770 u101 101)⟩,⟨Z3881,(R Z7527 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u30 Z664 30),(R Z5355 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1759 u100 100),Z5638,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z3046 121),(R (R Z6324 u80 80) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4735⟩,⟨⟨(R u84 Z905 84),(R Z5421 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2186,(R Z5707 u100 100),Z2186,Z2186⟩,⟨Z3415,Z6570,Z3415,Z3415⟩,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),Z5441,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2250,(R Z5754 u107 107),Z2250,Z2250⟩,⟨Z3491,(R Z6721 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z342 7),(R Z4977 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5517 u93 93),Z1288,Z1288⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R Z7118 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z546,Z5052,Z546,Z546⟩,⟨Z1577,(R Z5588 u100 100),Z1577,Z1577⟩,⟨(R Z2851 u39 39),Z6134,(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z4271,(R Z7693 u28 28),Z4271,Z4271⟩⟩,⟨⟨(R u7 Z725 7),Z5377,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1895 u39 39),(R Z5661 u100 100),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u126 Z3205 126),Z6408,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4789⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4889,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z5459,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2281,Z5778,Z2281,Z2281⟩,⟨Z3575,Z6830,Z3575,Z3575⟩⟩,⟨⟨Z440,(R (R Z4993 u100 100) u107 107),Z440,Z440⟩,⟨Z1372,(R (R Z5533 u93 93) u107 107),Z1372,Z1372⟩,⟨(R u116 Z2589 116),Z5872,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3805,Z7244,Z3805,Z3805⟩⟩,⟨⟨Z580,(R Z5327 u93 93),Z580,Z580⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5604,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4403 u93 93),(R (R Z7750 u28 28) u99 99),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩,⟨⟨(R u1 Z814 1),Z5393,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5677 u100 100) u107 107),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3323,(R Z6468 u99 99),Z3323,Z3323⟩,Z4808⟩⟩,⟨⟨⟨Z87,Z4944,Z87,Z87⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5479 u107 107),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z5799 u107 107),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3651,(R Z6886 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z473,Z5010,Z473,Z473⟩,⟨(R u84 Z1429 84),(R (R Z5555 u93 93) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5994,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3854,(R (R Z7416 u80 80) u99 99),Z3854,Z3854⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5343 u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1725,(R Z5622 u107 107),Z1725,Z1725⟩,⟨Z3018,(R Z6292 u119 119),Z3018,Z3018⟩,(R Z4495 u100 100)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5409,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2131 u107 107),(R Z5695 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R Z6536 u28 28),Z3375,Z3375⟩,(R Z4825 u93 93)⟩⟩,⟨⟨⟨Z247,Z4961,Z247,Z247⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5499,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨Z2411,Z5817,Z2411,Z2411⟩,⟨Z3712,(R Z6961 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z492,Z5030,Z492,Z492⟩,⟨(R Z1473 u61 61),(R Z5572 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z6062 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,⟨Z3885,(R Z7538 u119 119),Z3885,Z3885⟩⟩,⟨⟨Z687,(R Z5359 u100 100),Z687,Z687⟩,⟨(R Z1764 u100 100),Z5643,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z3059 121),(R (R Z6348 u80 80) u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4739 u100 100)⟩,⟨⟨(R u86 Z909 86),(R Z5425 u93 93),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z2194,(R Z5719 u107 107),Z2194,Z2194⟩,⟨Z3425,(R Z6600 u119 119),Z3425,Z3425⟩,(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4870 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5445 u100 100) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2254,(R Z5758 u107 107),Z2254,Z2254⟩,⟨Z3501,(R Z6738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z395 1),Z4981,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5521 u93 93) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2542 121),Z5854,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3764,(R (R Z7131 u28 28) u101 101),Z3764,Z3764⟩⟩,⟨⟨Z551,Z5314,Z551,Z551⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5592 u100 100),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6158 u111 111),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4297,(R Z7704 u119 119),Z4297,Z4297⟩⟩,⟨⟨Z771,Z5381,Z771,Z771⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5665 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3231,Z6416,Z3231,Z3231⟩,Z4793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4894,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5464 u107 107),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5782,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3610,(R (R Z6841 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨Z453,(R Z4997 u100 100),Z453,Z453⟩,⟨Z1388,(R Z5538 u93 93),Z1388,Z1388⟩,⟨Z2613,Z5964,Z2613,Z2613⟩,⟨Z3823,(R (R Z7251 u28 28) u101 101),Z3823,Z3823⟩⟩,⟨⟨Z588,(R (R Z5331 u93 93) u107 107),Z588,Z588⟩,⟨(R u1 Z1668 1),Z5610,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2957 121),(R Z6224 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4425,(R (R Z7765 u28 28) u119 119),Z4425,Z4425⟩⟩,⟨⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z5681 u100 100),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨Z3335,(R Z6494 u28 28),Z3335,Z3335⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2382 126),(R Z5803 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3661,Z6890,Z3661,Z3661⟩⟩,⟨⟨Z480,Z5015,Z480,Z480⟩,⟨Z1433,(R Z5560 u93 93),Z1433,Z1433⟩,⟨Z2719,(R Z6004 u99 99),Z2719,Z2719⟩,⟨Z3861,(R (R Z7449 u28 28) u80 80),Z3861,Z3861⟩⟩,⟨⟨Z652,Z5347,Z652,Z652⟩,⟨Z1734,Z5629,Z1734,Z1734⟩,⟨(R u57 Z3022 57),(R Z6300 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4631⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5413,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5699 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3382,(R (R Z6544 u28 28) u99 99),Z3382,Z3382⟩,(R Z4829 u107 107)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4965,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1235,Z5505,Z1235,Z1235⟩,⟨(R Z2427 u39 39),Z5827,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3719,(R Z6997 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z499,Z5037,Z499,Z499⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5576 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2815 126),(R Z6090 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4065 u93 93),(R Z7589 u28 28),(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5363,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1791 u39 39),Z5648,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6360,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4744⟩,⟨⟨Z935,(R Z5429 u93 93),Z935,Z935⟩,⟨Z2210,Z5731,Z2210,Z2210⟩,⟨Z3443,(R Z6626 u119 119),Z3443,Z3443⟩,(R Z4847 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4875 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5449 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2258,Z5766,Z2258,Z2258⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z415 65),Z4985,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R (R Z5525 u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2550 121),Z5859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,Z7148,Z3780,Z3780⟩⟩,⟨⟨Z559,(R Z5318 u107 107),Z559,Z559⟩,⟨Z1606,(R Z5596 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2940 57),(R Z6176 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4315 u93 93),(R Z7737 u28 28),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩,⟨⟨Z775,(R Z5385 u107 107),Z775,Z775⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5669 u100 100),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),Z6434,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,Z4797⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4903,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1112 86),Z5470,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2294 u100 100),Z5787,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3633,(R (R Z6847 u28 28) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z459,(R Z5001 u100 100),Z459,Z459⟩,⟨Z1392,(R Z5544 u93 93),Z1392,Z1392⟩,⟨(R Z2637 u52 52),Z5974,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3828,Z7257,Z3828,Z3828⟩⟩,⟨⟨Z596,(R Z5335 u93 93),Z596,Z596⟩,⟨(R (R Z1706 u99 99) u101 101),Z5614,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4435 u107 107),(R Z7778 u99 99),(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩,⟨⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),(R Z5686 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z6502,Z3351,Z3351⟩,(R (R Z4817 u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4952 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),Z5491,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R Z5807 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3671,(R Z6894 u99 99),Z3671,Z3671⟩⟩,⟨⟨Z484,Z5019,Z484,Z484⟩,⟨(R u84 Z1438 84),(R Z5564 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6018 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R (R Z7470 u80 80) u99 99),Z3866,Z3866⟩⟩,⟨⟨Z657,Z5351,Z657,Z657⟩,⟨Z1755,Z5634,Z1755,Z1755⟩,⟨(R u57 Z3032 57),(R (R Z6310 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4695⟩,⟨⟨Z899,Z5417,Z899,Z899⟩,⟨Z2177,(R Z5703 u100 100),Z2177,Z2177⟩,⟨Z3388,(R (R Z6558 u28 28) u111 111),Z3388,Z3388⟩,Z4833⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4969 u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),(R (R Z5509 u93 93) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5833,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3733,(R Z7038 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z515,Z5041,Z515,Z515⟩,⟨Z1553,(R Z5580 u93 93),Z1553,Z1553⟩,⟨Z2827,Z6114,Z2827,Z2827⟩,⟨Z4083,(R (R Z7594 u28 28) u111 111),Z4083,Z4083⟩⟩,⟨⟨(R u7 Z710 7),Z5367,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R u116 Z3117 116),(R Z6374 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4748⟩,⟨⟨(R Z942 u20 20),Z5433,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨Z3449,(R (R Z6652 u99 99) u119 119),Z3449,Z3449⟩,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),Z5438,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2247,Z5749,Z2247,Z2247⟩,⟨Z3472,(R (R Z6706 u111 111) u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z337 7),(R Z4974 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5514 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z5841,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R Z7078 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5048,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1571,(R Z5585 u93 93),Z1571,Z1571⟩,⟨Z2836,Z6128,Z2836,Z2836⟩,⟨(R Z4259 u93 93),Z7608,(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5373 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,(R Z5658 u100 100),Z1888,Z1888⟩,⟨(R u126 Z3197 126),(R Z6400 u119 119),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z5454,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2264,Z5773,Z2264,Z2264⟩,⟨Z3564,Z6798,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z428 65),Z4990,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R Z5530 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5868,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z574,Z5324,Z574,Z574⟩,⟨Z1637,Z5601,Z1637,Z1637⟩,⟨(R u121 Z2949 121),Z6190,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4371 u93 93),(R Z7744 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩,⟨⟨Z780,Z5390,Z780,Z780⟩,⟨(R u104 Z1966 104),(R (R Z5674 u100 100) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3318,(R Z6448 u119 119),Z3318,Z3318⟩,Z4803⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4941,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5476 u107 107),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5795 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,(R Z6878 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z469,Z5007,Z469,Z469⟩,⟨Z1426,(R (R Z5552 u93 93) u107 107),Z1426,Z1426⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5988,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3837,(R Z7358 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z621,(R Z5340 u100 100),Z621,Z621⟩,⟨Z1720,(R Z5619 u107 107),Z1720,Z1720⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6268 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4451,(R Z7814 u119 119),Z4451,Z4451⟩⟩,⟨⟨Z859,Z5406,Z859,Z859⟩,⟨(R u121 Z2119 121),(R Z5692 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z6524 u111 111),Z3359,Z3359⟩,(R Z4822 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4957 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5496,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2404,(R Z5814 u107 107),Z2404,Z2404⟩,⟨Z3707,(R Z6922 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z489,(R Z5025 u107 107),Z489,Z489⟩,⟨(R u30 Z1455 30),(R Z5569 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2800 126),(R Z6042 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3882,(R (R Z7530 u28 28) u119 119),Z3882,Z3882⟩⟩,⟨⟨(R u30 Z666 30),(R Z5356 u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1760 u100 100),Z5639,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z3048 121),(R (R Z6328 u80 80) u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4736⟩,⟨⟨(R u84 Z906 84),(R (R Z5422 u93 93) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2187,(R Z5708 u107 107),Z2187,Z2187⟩,⟨Z3417,(R Z6576 u99 99),Z3417,Z3417⟩,(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4867,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),Z5442,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2251,(R Z5755 u107 107),Z2251,Z2251⟩,⟨Z3495,Z6727,Z3495,Z3495⟩⟩,⟨⟨Z387,(R Z4978 u93 93),Z387,Z387⟩,⟨(R u30 Z1293 30),(R Z5518 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2524 57),Z5850,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3760,(R Z7128 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z547,Z5053,Z547,Z547⟩,⟨Z1578,(R (R Z5589 u100 100) u107 107),Z1578,Z1578⟩,⟨Z2878,Z6136,Z2878,Z2878⟩,⟨(R Z4277 u107 107),(R (R Z7696 u28 28) u119 119),(R Z4277 u107 107),(R Z4277 u107 107)⟩⟩,⟨⟨Z765,Z5378,Z765,Z765⟩,⟨(R Z1897 u39 39),(R Z5662 u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u126 Z3207 126),(R Z6410 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4790 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4890,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u22 22),Z5460,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2284,Z5779,Z2284,Z2284⟩,⟨Z3579,Z6835,Z3579,Z3579⟩⟩,⟨⟨Z443,(R Z4994 u100 100),Z443,Z443⟩,⟨Z1373,(R Z5534 u93 93),Z1373,Z1373⟩,⟨(R u116 Z2598 116),Z5954,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3806,(R Z7248 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z581,(R (R Z5328 u93 93) u100 100),Z581,Z581⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5605,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2954 121),(R Z6208 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4415 u93 93),(R (R (R Z7751 u28 28) u99 99) u111 111),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩,⟨⟨(R u1 Z817 1),Z5394,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5678 u100 100) u107 107),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z3325,(R Z6472 u101 101),Z3325,Z3325⟩,Z4809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5480 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2346 u101 101),(R Z5800 u107 107),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3653,Z6887,Z3653,Z3653⟩⟩,⟨⟨Z476,Z5011,Z476,Z476⟩,⟨Z1430,(R (R Z5556 u93 93) u107 107),Z1430,Z1430⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5996,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3858,(R (R Z7444 u28 28) u80 80),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5344,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1726,(R Z5623 u107 107),Z1726,Z1726⟩,⟨(R u57 Z3019 57),(R Z6294 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4535⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5410,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2136,(R Z5696 u100 100),Z2136,Z2136⟩,⟨Z3376,(R Z6538 u28 28),Z3376,Z3376⟩,(R Z4826 u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4962,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5502,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2413,Z5818,Z2413,Z2413⟩,⟨Z3713,(R Z6965 u101 101),Z3713,Z3713⟩⟩,⟨⟨Z493,Z5031,Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5573 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2809 126),Z6066,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3973,(R Z7568 u28 28),Z3973,Z3973⟩⟩,⟨⟨Z696,(R Z5360 u100 100),Z696,Z696⟩,⟨Z1773,Z5644,Z1773,Z1773⟩,⟨(R Z3069 u107 107),Z6350,(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4741⟩,⟨⟨Z910,(R Z5426 u93 93),Z910,Z910⟩,⟨Z2196,(R Z5721 u107 107),Z2196,Z2196⟩,⟨Z3427,(R Z6602 u99 99),Z3427,Z3427⟩,(R Z4843 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4872 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5446 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2255,(R Z5759 u107 107),Z2255,Z2255⟩,⟨Z3503,Z6744,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),(R Z4982 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R (R Z5522 u93 93) u100 100),Z1317,Z1317⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3775,(R Z7133 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z553,(R Z5315 u100 100),Z553,Z553⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5593 u100 100),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6168 u119 119),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z4299,Z7708,Z4299,Z4299⟩⟩,⟨⟨Z772,(R Z5382 u107 107),Z772,Z772⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5666 u100 100),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6420,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4896,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1103 86),Z5467,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2291 u107 107),Z5783,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3611,(R (R Z6842 u28 28) u101 101),Z3611,Z3611⟩⟩,⟨⟨Z454,(R Z4998 u100 100),Z454,Z454⟩,⟨Z1389,(R Z5539 u93 93),Z1389,Z1389⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z3824,(R Z7253 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z593 u80 80),(R Z5332 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2958 121),(R Z6232 u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4427,(R (R (R Z7767 u28 28) u111 111) u119 119),Z4427,Z4427⟩⟩,⟨⟨(R u1 Z827 1),Z5398,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2083,(R Z5682 u100 100),Z2083,Z2083⟩,⟨Z3337,(R Z6496 u28 28),Z3337,Z3337⟩,(R (R Z4814 u93 93) u100 100)⟩⟩,⟨⟨⟨Z141,Z4949,Z141,Z141⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2384 126),(R Z5804 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,(R Z6891 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z481,Z5016,Z481,Z481⟩,⟨(R u84 Z1434 84),(R Z5561 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2731,(R Z6008 u101 101),Z2731,Z2731⟩,⟨Z3862,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3862,Z3862⟩⟩,⟨⟨Z653,Z5348,Z653,Z653⟩,⟨Z1743,Z5631,Z1743,Z1743⟩,⟨(R u57 Z3029 57),(R Z6304 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4655⟩,⟨⟨(R u84 Z892 84),Z5414,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5700 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,(R (R Z6548 u28 28) u101 101),Z3384,Z3384⟩,Z4830⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z4966 u93 93),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨Z3722,Z7001,Z3722,Z3722⟩⟩,⟨⟨Z500,Z5038,Z500,Z500⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5577 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6102,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,⟨Z4069,(R (R Z7590 u28 28) u99 99),Z4069,Z4069⟩⟩,⟨⟨(R Z703 u94 94),(R Z5364 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,Z5649,Z1820,Z1820⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6362 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4745⟩,⟨⟨(R Z938 u20 20),(R Z5430 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨Z3445,(R (R Z6632 u99 99) u101 101),Z3445,Z3445⟩,(R Z4848 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5450 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2259,Z5767,Z2259,Z2259⟩,⟨Z3545,Z6760,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z418 65),Z4986,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),(R (R Z5526 u93 93) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2551 121),Z5861,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3782,(R (R Z7192 u28 28) u80 80),Z3782,Z3782⟩⟩,⟨⟨Z561,Z5320,Z561,Z561⟩,⟨(R u30 Z1608 30),(R Z5597 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2945 57),Z6178,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4351,(R (R Z7738 u28 28) u111 111),Z4351,Z4351⟩⟩,⟨⟨Z776,(R Z5386 u107 107),Z776,Z776⟩,⟨(R u104 Z1961 104),(R Z5670 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6436,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4798⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4937,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1114 86),Z5471,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2295,(R Z5790 u107 107),Z2295,Z2295⟩,⟨Z3635,Z6848,Z3635,Z3635⟩⟩,⟨⟨Z461,Z5002,Z461,Z461⟩,⟨Z1393,(R Z5547 u93 93),Z1393,Z1393⟩,⟨(R (R Z2665 u99 99) u119 119),Z5978,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3829,(R Z7258 u99 99),Z3829,Z3829⟩⟩,⟨⟨(R Z597 u80 80),(R Z5336 u93 93),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u121 Z2962 121),Z6248,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4437,(R Z7791 u111 111),Z4437,Z4437⟩⟩,⟨⟨(R u65 Z847 65),Z5402,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2097 57),(R Z5687 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z6508 u99 99),Z3352,Z3352⟩,(R Z4818 u93 93)⟩⟩,⟨⟨⟨Z163,Z4953,Z163,Z163⟩,⟨(R u7 Z1148 7),Z5492,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2391 126),(R Z5810 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3672,(R Z6895 u101 101),Z3672,Z3672⟩⟩,⟨⟨Z485,Z5020,Z485,Z485⟩,⟨Z1439,(R Z5565 u93 93),Z1439,Z1439⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6020 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,(R Z7491 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u30 Z658 30),(R Z5352 u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1756,Z5635,Z1756,Z1756⟩,⟨(R u57 Z3033 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4699⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z5418 u93 93),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z2180,(R Z5704 u100 100),Z2180,Z2180⟩,⟨Z3390,(R (R Z6560 u28 28) u111 111),Z3390,Z3390⟩,Z4834⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4970 u93 93) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R Z5510 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5834,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3735,(R Z7043 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z518,Z5042,Z518,Z518⟩,⟨Z1554,(R Z5581 u93 93),Z1554,Z1554⟩,⟨Z2829,Z6118,Z2829,Z2829⟩,⟨Z4097,(R (R Z7596 u28 28) u119 119),Z4097,Z4097⟩⟩,⟨⟨(R u7 Z713 7),Z5368,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5653 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z3120 u128 128),(R Z6380 u101 101),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4749⟩,⟨⟨Z943,(R Z5434 u107 107),Z943,Z943⟩,⟨Z2243,Z5743,Z2243,Z2243⟩,⟨Z3458,(R Z6658 u101 101),Z3458,Z3458⟩,Z4855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),Z5439,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2248,Z5751,Z2248,Z2248⟩,⟨Z3488,(R (R Z6708 u111 111) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z339 7),(R Z4975 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5515 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z5842,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R Z7085 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u107 107),Z5050,(R (R (R Z544 u67 67) u79 79) u107 107),(R (R (R Z544 u67 67) u79 79) u107 107)⟩,⟨Z1572,(R Z5586 u93 93),Z1572,Z1572⟩,⟨Z2838,(R Z6130 u28 28),Z2838,Z2838⟩,⟨Z4263,Z7652,Z4263,Z4263⟩⟩,⟨⟨(R u7 Z722 7),Z5375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1893 u39 39),(R Z5659 u100 100),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 Z3198 126),Z6404,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4887,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5455 u107 107),Z1023,Z1023⟩,⟨Z2267,Z5775,Z2267,Z2267⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z430 65),(R Z4991 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R Z5531 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5869,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,Z7223,Z3801,Z3801⟩⟩,⟨⟨Z575,Z5325,Z575,Z575⟩,⟨(R (R Z1654 u94 94) u128 128),Z5602,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2951 121),Z6192,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4383 u93 93),(R (R Z7745 u28 28) u111 111),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩,⟨⟨Z783,Z5391,Z783,Z783⟩,⟨Z1969,(R (R Z5675 u100 100) u107 107),Z1969,Z1969⟩,⟨Z3319,Z6452,Z3319,Z3319⟩,(R Z4804 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4942,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5477 u107 107),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5796 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩,⟨⟨Z470,Z5008,Z470,Z470⟩,⟨Z1427,(R (R Z5553 u93 93) u107 107),Z1427,Z1427⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3839,Z7373,Z3839,Z3839⟩⟩,⟨⟨Z625,Z5341,Z625,Z625⟩,⟨Z1723,(R Z5620 u107 107),Z1723,Z1723⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6272 u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4453,(R (R Z7827 u99 99) u111 111),Z4453,Z4453⟩⟩,⟨⟨Z864,Z5407,Z864,Z864⟩,⟨(R u121 Z2126 121),(R Z5693 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z6530 u119 119),Z3372,Z3372⟩,(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5497,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2407,(R Z5815 u107 107),Z2407,Z2407⟩,⟨Z3708,(R (R Z6936 u28 28) u80 80),Z3708,Z3708⟩⟩,⟨⟨Z490,(R Z5026 u107 107),Z490,Z490⟩,⟨Z1458,(R Z5570 u93 93),Z1458,Z1458⟩,⟨(R u126 Z2803 126),(R Z6044 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3883,Z7531,Z3883,Z3883⟩⟩,⟨⟨(R Z674 u46 46),(R Z5357 u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1761 u100 100),Z5640,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z3055 121),(R (R Z6338 u80 80) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u86 Z907 86),(R Z5423 u93 93),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2188,Z5713,Z2188,Z2188⟩,⟨Z3422,(R Z6580 u101 101),Z3422,Z3422⟩,(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4868 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5443 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2252,(R Z5756 u107 107),Z2252,Z2252⟩,⟨Z3498,Z6731,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),(R Z4979 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5519 u93 93),Z1296,Z1296⟩,⟨(R u121 Z2538 121),Z5852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3762,(R Z7129 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨Z1586,(R Z5590 u100 100),Z1586,Z1586⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6148 u101 101),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4291,Z7697,Z4291,Z4291⟩⟩,⟨⟨Z768,Z5379,Z768,Z768⟩,⟨Z1924,(R (R Z5663 u100 100) u107 107),Z1924,Z1924⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6412 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4791⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4891,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z5461,Z1049,Z1049⟩,⟨Z2287,Z5780,Z2287,Z2287⟩,⟨Z3591,(R Z6839 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z444,(R Z4995 u100 100),Z444,Z444⟩,⟨Z1375,(R Z5535 u93 93),Z1375,Z1375⟩,⟨(R u116 Z2602 116),Z5958,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3808,(R Z7249 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z582,(R Z5329 u93 93),Z582,Z582⟩,⟨(R u1 Z1663 1),Z5607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2955 121),(R Z6212 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4421 u100 100),(R (R (R Z7753 u28 28) u99 99) u119 119),(R Z4421 u100 100),(R Z4421 u100 100)⟩⟩,⟨⟨(R u1 Z819 1),Z5395,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5679 u100 100) u107 107),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z3326,(R Z6484 u111 111),Z3326,Z3326⟩,Z4811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5484,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2377 126),(R Z5801 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3656,Z6888,Z3656,Z3656⟩⟩,⟨⟨Z478,(R Z5012 u107 107),Z478,Z478⟩,⟨(R u84 Z1431 84),(R (R Z5557 u93 93) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5998,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3859,(R (R Z7445 u28 28) u80 80),Z3859,Z3859⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5345,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1727,(R Z5624 u107 107),Z1727,Z1727⟩,⟨(R u57 Z3020 57),(R Z6296 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4571⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5411,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2151,(R Z5697 u100 100),Z2151,Z2151⟩,⟨Z3378,(R Z6540 u28 28),Z3378,Z3378⟩,Z4827⟩⟩,⟨⟨⟨Z269,Z4963,Z269,Z269⟩,⟨(R u86 Z1223 86),Z5503,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2420,Z5821,Z2420,Z2420⟩,⟨Z3716,(R Z6993 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z496,Z5033,Z496,Z496⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5574 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2812 126),(R Z6080 u101 101),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4031,(R Z7578 u28 28),Z4031,Z4031⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5361 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1787 u39 39),Z5646,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z3071,Z6352,Z3071,Z3071⟩,(R Z4742 u107 107)⟩,⟨⟨Z917,(R Z5427 u93 93),Z917,Z917⟩,⟨Z2198,(R Z5723 u107 107),Z2198,Z2198⟩,⟨Z3428,Z6614,Z3428,Z3428⟩,(R Z4845 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4873 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5447 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2256,(R Z5760 u107 107),Z2256,Z2256⟩,⟨Z3505,(R Z6749 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z401 1),Z4983,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1336 u94 94),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R (R Z7134 u28 28) u111 111),Z3776,Z3776⟩⟩,⟨⟨Z555,Z5316,Z555,Z555⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5594 u100 100),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6172,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨Z4307,(R Z7733 u28 28),Z4307,Z4307⟩⟩,⟨⟨Z773,(R Z5383 u107 107),Z773,Z773⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5667 u100 100),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6424 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4897,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1105 86),Z5468,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5784,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3613,(R Z6844 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z455,(R Z4999 u100 100),Z455,Z455⟩,⟨Z1390,(R Z5540 u93 93),Z1390,Z1390⟩,⟨(R Z2634 u52 52),(R Z5970 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3826,(R (R Z7254 u28 28) u111 111),Z3826,Z3826⟩⟩,⟨⟨(R Z594 u80 80),(R Z5333 u93 93),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1694 65),Z5612,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2959 121),(R Z6236 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4429,(R Z7769 u99 99),Z4429,Z4429⟩⟩,⟨⟨(R u1 Z828 1),Z5399,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u57 Z2086 57),(R Z5683 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,Z6498,Z3339,Z3339⟩,(R Z4815 u93 93)⟩⟩,⟨⟨⟨Z156,Z4950,Z156,Z156⟩,⟨(R u7 Z1143 7),Z5489,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2386 126),(R Z5805 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3666,Z6892,Z3666,Z3666⟩⟩,⟨⟨Z482,Z5017,Z482,Z482⟩,⟨(R u84 Z1435 84),(R Z5562 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2735,Z6014,Z2735,Z2735⟩,⟨Z3863,(R (R (R Z7452 u28 28) u80 80) u119 119),Z3863,Z3863⟩⟩,⟨⟨Z654,Z5349,Z654,Z654⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨(R u57 Z3030 57),(R Z6306 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4675⟩,⟨⟨(R u84 Z894 84),Z5415,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5701 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,(R Z6554 u28 28),Z3385,Z3385⟩,Z4831⟩⟩,⟨⟨⟨(R u86 Z292 86),(R (R Z4967 u93 93) u100 100),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u57 Z1242 57),Z5507,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2461,Z5829,Z2461,Z2461⟩,⟨Z3725,Z7005,Z3725,Z3725⟩⟩,⟨⟨Z503,Z5039,Z503,Z503⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5578 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6104,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,⟨Z4071,(R (R Z7591 u28 28) u101 101),Z4071,Z4071⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5365,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6366,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4746⟩,⟨⟨(R Z940 u20 20),(R Z5431 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2213,Z5738,Z2213,Z2213⟩,⟨Z3446,(R Z6638 u99 99),Z3446,Z3446⟩,Z4849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4882,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5451 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2260,Z5768,Z2260,Z2260⟩,⟨Z3546,(R (R Z6783 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z421 65),Z4987,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5527 u93 93) u100 100),Z1341,Z1341⟩,⟨Z2556,Z5864,Z2556,Z2556⟩,⟨Z3784,(R Z7198 u80 80),Z3784,Z3784⟩⟩,⟨⟨Z564,Z5321,Z564,Z564⟩,⟨(R u30 Z1609 30),Z5598,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2946 57),Z6182,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4353,(R (R Z7740 u28 28) u119 119),Z4353,Z4353⟩⟩,⟨⟨Z777,(R Z5387 u107 107),Z777,Z777⟩,⟨(R u104 Z1962 104),(R Z5671 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6438 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4938 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1118 86),Z5472,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2310,(R Z5791 u107 107),Z2310,Z2310⟩,⟨Z3641,(R Z6849 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z462,(R Z5003 u107 107),Z462,Z462⟩,⟨Z1421,(R Z5548 u93 93),Z1421,Z1421⟩,⟨(R u116 Z2693 116),Z5980,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3830,(R (R Z7297 u28 28) u80 80),Z3830,Z3830⟩⟩,⟨⟨(R Z598 u80 80),(R Z5337 u93 93),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1713,Z5616,Z1713,Z1713⟩,⟨(R u121 Z2963 121),Z6252,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4445,(R Z7793 u119 119),Z4445,Z4445⟩⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2099 57),(R Z5689 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,(R Z6512 u101 101),Z3353,Z3353⟩,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4954 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),Z5493,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2393 126),(R Z5811 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3674,(R Z6898 u111 111),Z3674,Z3674⟩⟩,⟨⟨Z486,(R Z5022 u107 107),Z486,Z486⟩,⟨(R u84 Z1440 84),(R Z5566 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6026 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,Z7513,Z3875,Z3875⟩⟩,⟨⟨(R u30 Z660 30),(R Z5353 u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R u57 Z3034 57),(R Z6316 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4703⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R (R Z5419 u93 93) u100 100),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2183,(R Z5705 u100 100),Z2183,Z2183⟩,⟨Z3412,(R (R Z6566 u28 28) u119 119),Z3412,Z3412⟩,Z4835⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z4971 u93 93),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u121 Z1265 121),(R Z5511 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2491 104),Z5835,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3737,Z7049,Z3737,Z3737⟩⟩,⟨⟨Z519,Z5043,Z519,Z519⟩,⟨Z1557,(R Z5582 u93 93),Z1557,Z1557⟩,⟨Z2830,Z6120,Z2830,Z2830⟩,⟨Z4099,Z7597,Z4099,Z4099⟩⟩,⟨⟨(R u7 Z714 7),Z5370,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5654 u100 100) u107 107),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6386,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4750⟩,⟨⟨(R u84 Z945 84),Z5435,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2244,Z5744,Z2244,Z2244⟩,⟨Z3469,(R (R Z6664 u101 101) u111 111),Z3469,Z3469⟩,(R Z4859 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28108 ok28108)
