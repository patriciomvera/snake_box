import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s42459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1008900884732313644) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1008922871206674496) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187977) (lf 3490125) (lf 1187977) (lf 1187977)) (node (lf 1044936280432230536) (lf 1053965468308422752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127557309071496) (lf 9150611998930776129622) (lf 127557309071496) (lf 127557309071496)) (node (lf 1908967) (lf 8560199054298754662412) (lf 1908967) (lf 1908967))) (node (node (lf 1243022085866012676) (lf 94568201642028) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819226791) (lf 819754092523339828) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434573) (lf 1103475377260806166) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 8560081966206000955414) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550660251) (lf 1026922976333217803) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 8855464075059188760628) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120885333) (lf 1103492972131467326) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 7453376408669798318116) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1053941279052611636) (lf 12148056197) (lf 12148056197)) (node (lf 11953940561512599404548) (lf 1053962166686400576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041039229124) (lf 8781559980984648679432) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13758472325) (lf 3473755) (lf 13758472325) (lf 13758472325)) (node (lf 129205167022243) (lf 7822230229749414133804) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053955576194228418) (lf 9150666053121420951658) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630361895557480490) (lf 7453178241490100633620) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147925125) (lf 810742494416699403) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 8633913994989921583156) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 1103490771094913056) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 7231871359099246788634) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120957017735308) (lf 126452897726528) (lf 120957017735308) (lf 120957017735308)) (node (lf 1116994424628740248) (lf 7896161326730020814902) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14698569883) (lf 1103512764549021776) (lf 14698569883) (lf 14698569883)) (node (lf 2023663) (lf 7453367402570055188518) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 123155503644736) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172895966150788) (lf 1117024657037197376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 8781316788803793485836) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1103509461182251016) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 8781442893991406600212) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782161559) (lf 837768490630152203) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 8265060178308352278580) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1103478676869480486) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8781442897289941483546) (lf 2007251) (lf 2007251))) (node (node (lf 1302683) (lf 1080980466318344203) (lf 1302683) (lf 1302683)) (node (lf 483373) (lf 981886979388473402) (lf 483373) (lf 483373)) (node (lf 1843419) (lf 7453151213295266594824) (lf 1843419) (lf 1843419)) (node (lf 3260675) (lf 909828291610361904) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 15637880999) (lf 1035944472729141332) (lf 15637880999) (lf 15637880999)) (node (lf 8486466157489704943750) (lf 8855446078252865290324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 828753600296828940) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1103469879568367636) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 6272631657866327261206) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094446217) (lf 1053941277911760948) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 8634040095779488186420) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364884) (lf 1103486374122078256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863905425) (lf 1117015861950873696) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 6125012661583527231496) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 936859785516154954) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548869) (lf 3195163) (lf 548869) (lf 548869)) (node (lf 10773348927599370608674) (lf 1080958478770372652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14161600707) (lf 1080980466318344256) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8781415865796572561416) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 3260753) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1053967667331678308) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 9150666042126304673878) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 6124994653782087483412) (lf 16712016101) (lf 16712016101))) (node (node (lf 1243039680132456452) (lf 10201653312) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076940) (lf 1103489670912180246) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856913457) (lf 1044936278686892054) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073868947) (lf 112155286831115) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 9150620987438333214772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189124053745748) (lf 1103490773510832196) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153058410180968632) (lf 828755801064947750) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 954863186761908278) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 1035951066443415616) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041038983332) (lf 5903624713299868942348) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 253963) (lf 3375461) (lf 253963) (lf 253963)) (node (lf 1053944578930204834) (lf 8412526040109193527340) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 1103466580228128776) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 7453205263087864905748) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7822230218758660702340) (lf 918828887084204043) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 954862082686713908) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1103473179177041956) (lf 15101206673) (lf 15101206673)) (node (lf 141303419117745) (lf 6494019610548032061466) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214846491) (lf 131950455947328) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 8265105215404137693238) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 5682227753418909384712) (lf 15101305051) (lf 15101305051)) (node (lf 140753999085758) (lf 8781559997477323096102) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 131951596798016) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 8855464088253328293964) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 7453160222693544607756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837191354318982) (lf 3162479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739125925) (lf 8855274919476792344620) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1103472078054785036) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 7453376399873705295892) (lf 16175177901) (lf 16175177901))) (node (node (lf 7895918115861830975622) (lf 954862082686615559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 29140480991253) (lf 7896161325630509187124) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 1103490771497566246) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8781532969282489057306) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 1053959969609433174) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1053944574500143162) (lf 1564735) (lf 1564735)) (node (lf 15101255839) (lf 5903633718300100444168) (lf 15101255839) (lf 15101255839)) (node (lf 3482023) (lf 7674755358550294872112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 981902376712224854) (lf 15637815461) (lf 15637815461)) (node (lf 15638077639) (lf 8634112170965712289876) (lf 15638077639) (lf 15638077639)) (node (lf 1621357445551800420) (lf 7674611223571009454092) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5570256915) (lf 3539315) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 1103478675661520916) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090799) (lf 828753600967917590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635278484) (lf 1116991671687872523) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 65424633159703) (lf 8412697181293080428596) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1103496269726875696) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 7453376406470775062560) (lf 2040055) (lf 2040055))) (node (node (lf 2885984291) (lf 1080989263955099748) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 8634112156672061128762) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709890896033) (lf 7231817306008113594376) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 7453376422963449479230) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3326235) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 98966247571508) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1026938369496236096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 855785093397463048) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1207006482449645572) (lf 3424597) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 90068884532267569981440010) (lf 1117019161626607718) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 9150666044325327929434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 7453160227091591118868) (lf 1974505) (lf 1974505))) (node (node (lf 14295408787) (lf 123155503964256) (lf 14295408787) (lf 14295408787)) (node (lf 1369155862660497452) (lf 837768491032854580) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027448525) (lf 1103489671180615706) (lf 14027448525) (lf 14027448525)) (node (lf 1657386792662138928) (lf 828750302701420570) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403094669) (lf 117653516058635) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 837769590544482358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 190221619183690) (lf 1103492972668338246) (lf 190221619183690) (lf 190221619183690)) (node (lf 2007277) (lf 855785095410728998) (lf 2007277) (lf 2007277)))) (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 1116992773347541046) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 1035953265466703936) (lf 15369609413) (lf 15369609413)) (node (lf 61029942616103) (lf 6493920523659648335884) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 3506533) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 9150395803058917769260) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 1103475376321282056) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 7453232284685629177876) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256777031044682629126) (lf 1008900883591462956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282405043) (lf 1026919677798383668) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1103486373316771876) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 7453250302382673575962) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 4228112411) (lf 981896874993221643) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 9150548930943806783542) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 17249018097) (lf 909828291207708714) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 1008918476918358092) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504384708614) (lf 9150639015030982262860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3309935) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 981879282807078956) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 134702523580428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 8781587009179482718228) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954929301) (lf 963869282075574283) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740181) (lf 8486457135990288580660) (lf 101716973740181) (lf 101716973740181)) (node (lf 8043744303020015894674) (lf 1103512761730449446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1108019663920054450) (lf 8781559990880253329434) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297089473536073758) (lf 1026940568519524363) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 34638576148511) (lf 8412670162993851039802) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794255) (lf 6493929528659879837704) (lf 1794255) (lf 1794255)) (node (lf 3227913) (lf 909831590682116158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 145136138895364) (lf 3293511) (lf 145136138895364) (lf 145136138895364)) (node (lf 12416589961) (lf 1053959970750283862) (lf 12416589961) (lf 12416589961)) (node (lf 14027366537) (lf 8486484176279750525014) (lf 14027366537) (lf 14027366537)) (node (lf 132506789404901) (lf 8560081960708442816524) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 6494019608349008805910) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269787) (lf 963870384875814966) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 9150566944242804670516) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 134703329247300) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 828753601907441700) (lf 2023655) (lf 2023655))) (node (node (lf 12013838499) (lf 1080990361923141643) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 954875276826345536) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (lf 3178773)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 981883685014552628) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 1117010363385823296) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727093284) (lf 7453367386077380771848) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11611021453) (lf 3342681) (lf 11611021453) (lf 11611021453)) (node (lf 129204227498147) (lf 6715425585324827770924) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 9150666047623862812768) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 6125012668180596998164) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295441557) (lf 128653062103146) (lf 14295441557) (lf 14295441557)) (node (lf 132503030849709) (lf 8043618184630142189620) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 1103478676466827296) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074417) (lf 8781388854094412939290) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832377997) (lf 123154362794048) (lf 14832377997) (lf 14832377997)) (node (lf 16711622839) (lf 1008906378532094006) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1103496271471706186) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105591) (lf 936849888703545382) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1008908581313708090) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543813) (lf 1053968763756265536) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118798886) (lf 7305577262904345001996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3228009) (lf 1302673) (lf 1302673)) (node (lf 3020251149) (lf 8264961094718503436332) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 1103489669972656136) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 8781415872393642328084) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 100615582834835) (lf 1080958476085461003) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 1116991671687970868) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 1103496268921569316) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 828759098794573850) (lf 811091) (lf 811091))) (node (node (lf 12819112095) (lf 963886877550231636) (lf 12819112095) (lf 12819112095)) (node (lf 102816283967642) (lf 9150639002936354357302) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810645) (lf 5682263782215928414216) (lf 1810645) (lf 1810645)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 963886878691082324) (lf 12416589991) (lf 12416589991)) (node (lf 15503777987) (lf 8855401042256591503444) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 8781343810401557757964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3457393) (lf 11879587985) (lf 11879587985)) (node (lf 1062944631225090188) (lf 1053936877918748716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1103492968776024076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 7453178242589612261398) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715631349911) (lf 1026919680147488820) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319124) (lf 8043744285419708792884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5704818709) (lf 1103489672254357546) (lf 5704818709) (lf 5704818709)) (node (lf 2007221) (lf 7453232291282698944544) (lf 2007221) (lf 2007221))) (node (node (lf 123705863954585) (lf 1035951068658057312) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732412989545260630046) (lf 8855401027962940342330) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008926177661403294) (lf 8559964864919107715080) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3178765) (lf 1071964475802632260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10268778629) (lf 3244363) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 1053962169773539418) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362498449544) (lf 8486511197877514797142) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175145191) (lf 1044936278015803404) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8855473077860397006892) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1103512760522489876) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 8781415873493153955862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404369013426501148682) (lf 102258876825611) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 135802102669463) (lf 8855446060660679245876) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 134705745166440) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 7453277329477995986980) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235080355) (lf 810742501127651372) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 1035940071326974016) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 8781388844198808289288) (lf 6913024035) (lf 6913024035)) (lf 3326229))))) (node (node (node (node (node (lf 90117) (lf 3293463) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 1026915283241828396) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 1026937269984591936) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 828755799051681800) (lf 15772475619) (lf 15772475619))) (node (node (lf 1253513) (lf 3178833) (lf 1253513) (lf 1253513)) (node (lf 1044936280432214152) (lf 1080987066072694880) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 8781559983183671934988) (lf 16175145189) (lf 16175145189))) (node (node (lf 1243039678052057092) (lf 98966248153140) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16040452263) (lf 7822239241346715402292) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 1103478675795738646) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 8781442895090918227990) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550627475) (lf 1035930175722176523) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322663) (lf 9150611980239078457396) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967255) (lf 1103496270666399806) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 7674755351953225105444) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1080962876816883764) (lf 15369412773) (lf 15369412773)) (node (lf 11953940565910645915652) (lf 1080983764853276736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229092) (lf 8781587002582412951560) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835717) (lf 3490139) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 7896017206044386557996) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1053962173398221003) (lf 1103458883646619656) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13355938164155175485482) (lf 7674539170375017906196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295408773) (lf 837764092583575563) (lf 14295408773) (lf 14295408773)) (node (lf 16174686353) (lf 8855274923874838855732) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 1103492970118201376) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 7453232287984164061210) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120956615032972) (lf 126450682822667) (lf 120956615032972) (lf 120956615032972)) (node (lf 1531963) (lf 8412670160794827784246) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 1103512766159634536) (lf 14698504347) (lf 14698504347)) (node (lf 16577847487) (lf 7453376409769309945894) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 125354526933056) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8855401037858544992332) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 6124994649384040972300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1103512759717183496) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 909828289731313684) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985488019) (lf 98965106720820) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 8412634130898297126964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 855785094605422618) (lf 2007219) (lf 2007219))) (node (node (lf 12819095703) (lf 981902375571374166) (lf 12819095703) (lf 12819095703)) (node (lf 532533) (lf 1008908577555349562) (lf 532533) (lf 532533)) (node (lf 15101288607) (lf 7674512142180183867400) (lf 15101288607) (lf 15101288607)) (node (lf 3293443) (lf 7453340386469849055280) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 1053958871238656084) (lf 15637733513) (lf 15637733513)) (node (lf 14027382981) (lf 8486529211176512684116) (lf 14027382981) (lf 14027382981)) (node (lf 66527500755045) (lf 7453232280287582666764) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1103472078591655956) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 6493992586751244533782) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349897) (lf 1053941275965161483) (lf 101715631349897) (lf 101715631349897)) (node (lf 30239992635415) (lf 8855401024664405458996) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 1103489672657010736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 909828290536620064) (lf 7986798679) (lf 7986798679))) (node (node (lf 1008894837821472912) (lf 1035953267681312868) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 17248821457) (lf 6272586614173472079880) (lf 17248821457) (lf 17248821457)) (node (lf 3326221) (lf 1044946176573243466) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 1116987275789402156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1117009263874179136) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7453277314084833198088) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3293521) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1080989265095950436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908965) (lf 6272568606372032331796) (lf 1908965) (lf 1908965))) (node (node (lf 10268876947) (lf 10201071627) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446959) (lf 8412535051706494795828) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099148) (lf 1103509462121775126) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856716849) (lf 7453340372176197894166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981886983952621714) (lf 116557292929088) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651925142) (lf 8855491096656953032756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189124053827670) (lf 1103492972534120516) (lf 189124053827670) (lf 189124053827670)) (node (lf 2105589) (lf 7453250308979743342630) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 963870386016665654) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1053965465221333056) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 3391845) (lf 385035) (lf 385035)) (node (lf 1053944579064422562) (lf 8486313016404165951532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388921925) (lf 1103469878763061256) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7453223277486374420500) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 30238650327059) (lf 954857688062918700) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187619) (lf 963869282075672628) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 1103475378200330276) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 828755800259641370) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214846487) (lf 131948912050187) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 8412679167994082541622) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 6051162634893771505672) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 828759099868315690) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 136349643374656) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 7674521151578461880332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3211631) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125901) (lf 9150422824656682041388) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 1103473177566429196) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026202252887867526) (lf 954862086109429812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557072917) (lf 8043735278220454035508) (lf 3557072917) (lf 3557072917)) (node (lf 14430134419) (lf 1103492970520854566) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7453376403172240179226) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293663) (lf 1053959967663112203) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244535) (lf 1080966172667019322) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843407) (lf 6051207670890045292552) (lf 1843407) (lf 1843407)) (node (lf 3547567) (lf 8560199074089963962416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 1008923974476496982) (lf 12416491657) (lf 12416491657)) (node (lf 14027382921) (lf 8855473099850629562452) (lf 14027382921) (lf 14027382921)) (node (lf 1621361843598311524) (lf 8560054939110678544396) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 134702523645972) (lf 14027448519) (lf 14027448519)) (node (lf 16175194343) (lf 7231871356900223533078) (lf 16175194343) (lf 16175194343))) (node (node (lf 828746454143238280) (lf 100064618348598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512784544503578646) (lf 8486484157588052852788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151175) (lf 1103509463866605616) (lf 5839151175) (lf 5839151175)) (node (lf 16712130791) (lf 7674755349754201849888) (lf 16712130791) (lf 16712130791))) (node (node (lf 2886000675) (lf 1080989262411497483) (lf 2886000675) (lf 2886000675)) (node (lf 4362592305) (lf 8855491099955487916090) (lf 4362592305) (lf 4362592305)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260687) (lf 7674755366246876266558) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 918833290231250996) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1035945568885194816) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 909828288926007304) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 9887797121270128132100) (lf 3490133) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816082665643) (lf 1080992563630833770) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 8855464099248444571744) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040041) (lf 8559964871516177481748) (lf 2040041) (lf 2040041))) (node (node (lf 117110136283283) (lf 125354527219812) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369155863667154990) (lf 7527109350565335220276) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123709085573325) (lf 1103509462390210586) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 7453205266386399789082) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14832328845) (lf 119855827861568) (lf 14832328845) (lf 14832328845)) (node (lf 12416639157) (lf 918834384642506806) (lf 12416639157) (lf 12416639157)) (node (lf 190221619183642) (lf 1103496271203270726) (lf 190221619183642) (lf 190221619183642)) (node (lf 2007261) (lf 882806693175001126) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 102264782454842) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 1053967664244621376) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 1103478674856214536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 6494019607249497178132) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10256777044238822162438) (lf 1026915279751708683) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 1035926877187342388) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464106941382832) (lf 7674611231267590848538) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 4228112407) (lf 1026932871938015243) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454634) (lf 8265123229802647207990) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (node (lf 17249018081) (lf 1044936280029069354) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 1026932875427872844) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504854511622) (lf 9150666036628746534988) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394310) (lf 6493947545257412608012) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3342703) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 1008900880973955116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1103486371706159116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6125012669280108625942) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 981883680853491723) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 8634031088580233429044) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1103478677137915946) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 8781587012478017601562) (lf 2040053) (lf 2040053))) (node (node (lf 1297089473536073758) (lf 1035947767908483083) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 96111964126363120197550110) (lf 8486457139288823463994) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794207) (lf 7231799291609604079624) (lf 1794207) (lf 1794207)) (node (lf 3260681) (lf 1044939579503476798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 145136138895364) (lf 3342663) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637881009) (lf 1080981568514555990) (lf 15637881009) (lf 15637881009)) (node (lf 15637979273) (lf 8855419057754612645974) (lf 15637979273) (lf 15637979273)) (node (lf 15638257893) (lf 882806691430170636) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 1103492969312894996) (lf 1695947) (lf 1695947)) (node (lf 16175194287) (lf 7231889371298733047830) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738740763) (lf 1035927978913873974) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 8412724202890844700724) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 134703463465030) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 7453232293481722200100) (lf 2023639) (lf 2023639))) (node (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 963882476215304256) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 6272631650169745866760) (lf 7181475939) (lf 7181475939)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1008905282778824756) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 1008926169741606976) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681093) (lf 7453376393276635529224) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 13758505101) (lf 3359067) (lf 13758505101) (lf 13758505101)) (node (lf 129205167038635) (lf 6862999537914772619308) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 9150621013826612281444) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 6272586620770541846548) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516071190661) (lf 131951596986480) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 8264979113515059462196) (lf 16174686383) (lf 16174686383)) (node (lf 15101206733) (lf 134702523744288) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363537) (lf 6272640667264605274138) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14832279693) (lf 123151745286155) (lf 14832279693) (lf 14832279693)) (node (lf 12416622745) (lf 1026920777310011446) (lf 12416622745) (lf 12416622745)) (node (lf 14832853195) (lf 1103509465611436106) (lf 14832853195) (lf 14832853195)) (node (lf 2105583) (lf 1044936279760633894) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1116994972370796602) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 1080990361923141696) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 7453151215494289850380) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 3309929) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 837764092986343468) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301387) (lf 1103490769484300296) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 828759098391920660) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118207768879251) (lf 1116987274648551468) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 1103509463061299236) (lf 6107586627) (lf 6107586627)) (node (lf 1666396739890462770) (lf 7231916395095520575514) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319071) (lf 1008922873824018516) (lf 1319071) (lf 1319071)) (node (lf 855786745484361882) (lf 9150666024534118629430) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 6272559592575707807752) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 7674755355251759988778) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3457347) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 981901277200597076) (lf 11879637129) (lf 11879637129)) (node (lf 14430101703) (lf 9150548947436481200212) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 7453205258689818394636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3482023) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693858444) (lf 1080958476085624876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1103509461450686476) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8781343815899115896854) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094462601) (lf 1026919677798285323) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098977826827436180) (lf 8265105214304626065460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531270608053633044) (lf 1103492970789290026) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 828755800662294560) (lf 2023543) (lf 2023543))) (node (node (lf 10805780625) (lf 1035951066443415563) (lf 10805780625) (lf 10805780625)) (node (lf 105015911309487) (lf 9150548933142830039098) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 909835988728627270) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122437) (lf 3375437) (lf 1122437) (lf 1122437)) (node (lf 1044936280432230564) (lf 1117012564556841050) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044949476048404616) (lf 8855446079352376918102) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145191) (lf 7453340366678639755276) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 1958095) (lf 1103469879702585366) (lf 1958095) (lf 1958095)) (node (lf 16040943823) (lf 7231916392896497319958) (lf 16040943823) (lf 16040943823))) (node (node (lf 10404369013426299748362) (lf 918836583665713163) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015642841255) (lf 9150593965840568942644) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 134706147819630) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 8560081973902582349860) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 94568201060396) (lf 12013887651) (lf 12013887651)) (node (lf 5570650179) (lf 1117004865827602496) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (lf 3162391))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1035922482496585772) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1035944469373550656) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3211601) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117015863091724384) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 9150621006130030886998) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145189) (lf 5682272796012252938260) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645083369476) (lf 102264783036474) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040583343) (lf 7896026217641687826484) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 134702523662358) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 855785094336987158) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 1053944574500093963) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322647) (lf 8634112153373526245428) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967253) (lf 1103509464806129726) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 8560199067492894195748) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 1116991673835913268) (lf 15369281669) (lf 15369281669)) (node (lf 13758931139) (lf 1117012562409111616) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 5534689831825006821388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 1053937981860438178) (lf 8043591158634331406380) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1053962173263995074) (lf 1103463281693196296) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407546245323) (lf 8781343814799604269076) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295670933) (lf 94567060209708) (lf 14295670933) (lf 14295670933)) (node (lf 1080961229026328720) (lf 9150422829054728552500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579089) (lf 1103496268653133856) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 7674593216869081333786) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 120957017686156) (lf 128651921014848) (lf 120957017686156) (lf 120957017686156)) (node (lf 4228341787) (lf 8486457137089800208438) (lf 4228341787) (lf 4228341787)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 7674755353052736733222) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 126454038577216) (lf 12282355879) (lf 12282355879)) (node (lf 47834057990211) (lf 9150548943038434689100) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143526599) (lf 6272568601973985820684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (node (lf 130304007577771) (lf 8486340038001930223660) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1103463281961631756) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 7453340371076686266388) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 98960341893131) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 8486421107193269551156) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103486373450989606) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 909828290133966874) (lf 2023651) (lf 2023651))) (node (node (lf 1302679) (lf 1008923973335646294) (lf 1302679) (lf 1302679)) (node (lf 532525) (lf 1026922976333267002) (lf 532525) (lf 532525)) (node (lf 15101255887) (lf 8781316786604770230280) (lf 15101255887) (lf 15101255887)) (node (lf 3318163) (lf 7453367408067613327408) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 3260741) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 1080980469002928212) (lf 12416589989) (lf 12416589989)) (node (lf 15637995717) (lf 8855464092651374805076) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642343) (lf 828755799320117260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 16175194347) (lf 7453223278585886048278) (lf 16175194347) (lf 16175194347))) (node (node (lf 6789122479188201341064) (lf 1080962874132037643) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7453340377673756033056) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 8634103149472806371386) (lf 12819292335) (lf 12819292335)) (node (lf 15101206689) (lf 6493947543058389352456) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 1071967774337515594) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 548871) (lf 548871)) (node (lf 10773348927599370608644) (lf 819754098428919860) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14161633475) (lf 981902372551442496) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 7674638242969750470664) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117018062114979940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 8855464095949909688410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712081641) (lf 6493929535256949604372) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108257235091) (lf 116558434197588) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 8486322028001467220020) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756686) (lf 1103478676064174106) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129454063665) (lf 7674755344256643710998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805797013) (lf 116553870213131) (lf 10805797013) (lf 10805797013)) (node (lf 9076626847213796245654) (lf 9150639001836842729524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 189124053827668) (lf 1103509465208782916) (lf 189124053827668) (lf 189124053827668)) (node (lf 2105581) (lf 828759099599880230) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 1008906382290452534) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 1080987063388209216) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482279) (lf 6124985642184786214924) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 647179) (lf 3424613) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 8633886968994110799916) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1103472077786349576) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 8781388850795878055956) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47832446984211) (lf 954857684640038923) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 981883680853590068) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 1103478676735262756) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 7231889373497756303386) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4228128799) (lf 136348502523968) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 8486466144289054965814) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 6272523563778688778248) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 7453277332776530870314) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 954875281389813836) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 8855473095452583051340) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 8781325796003048243212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3244399) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 954857684640202796) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1103475376589717516) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 8560199058696801173524) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551489900678) (lf 954862082686615563) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7674755346455666966554) (lf 1859763) (lf 1859763))) (node (node (lf 158333969637406) (lf 1080981567373705302) (lf 158333969637406) (lf 158333969637406)) (node (lf 35738356211743) (lf 1116994970222854202) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843359) (lf 6124994647185017716744) (lf 1843359) (lf 1843359)) (node (lf 3178761) (lf 8781560002974881234992) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 15637880997) (lf 1026938372986011734) (lf 15637880997) (lf 15637880997)) (node (lf 15637995657) (lf 9150621005030519259220) (lf 15637995657) (lf 15637995657)) (node (lf 1621361844068098150) (lf 8781415867995595816972) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 1712335) (lf 1103486372243030036) (lf 1712335) (lf 1712335)) (node (lf 132507192058063) (lf 7453232285785140805654) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 828750302635278472) (lf 100059853537291) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107957927) (lf 8634058110177997701172) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667591) (lf 1103512762401538096) (lf 7986667591) (lf 7986667591)) (node (lf 16712130775) (lf 8560199065293870940192) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 9150639005135377612858) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214430625952) (lf 7674539163777948139528) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3293455) (lf 8560199081786545356862) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 954862087250280500) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412128323) (lf 1053959967663112256) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727339044) (lf 1044936277747367944) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1207006484530044938) (lf 3227993) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 129204361732267) (lf 1117021360649863274) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8781325800401094754324) (lf 1925227) (lf 1925227))) (node (node (lf 10268876933) (lf 125354526933003) (lf 10268876933) (lf 10268876933)) (node (lf 1369155863667154988) (lf 7822257255745224917044) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132505178595533) (lf 1103472079396962336) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 6493992588950267789338) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805747853) (lf 119852807749643) (lf 10805747853) (lf 10805747853)) (node (lf 101717107974297) (lf 954863182198341686) (lf 101717107974297) (lf 101717107974297)) (node (lf 190221619118106) (lf 1103509465343000646) (lf 190221619118106) (lf 190221619118106)) (node (lf 1941725) (lf 891813892429758502) (lf 1941725) (lf 1941725)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 954865385785163834) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369674949) (lf 1080989262411497536) (lf 15369674949) (lf 15369674949)) (node (lf 61029808365607) (lf 7010429357724455305228) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9961593105864873558022) (lf 3457383) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3020251173) (lf 819749694476828716) (lf 3020251173) (lf 3020251173)) (node (lf 1495239061920104460) (lf 134702523547656) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 7453250299084138692628) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10256777044239291965446) (lf 1035922479140667403) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170915) (lf 1053941275965259828) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 9445818463007429755056) (lf 8560054946807259938842) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805829787) (lf 1035940071326973963) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454618) (lf 9150611981338590085174) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843421) (lf 8781280757807751200776) (lf 1843421) (lf 1843421)) (node (lf 17248952545) (lf 7453340383171314171946) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 1035940074682630220) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 8412679184486756958292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 7453178237092054122508) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 1026915279751872556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1103489670241091596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929895) (lf 6272586621870053474326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715094462613) (lf 1008905281637974068) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 8855392017465150701620) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 134702523826218) (lf 5704933445) (lf 5704933445)) (node (lf 2007269) (lf 7453223284083444187168) (lf 2007269) (lf 2007269))) (node (node (lf 10805829785) (lf 1053962166686400523) (lf 10805829785) (lf 10805829785)) (node (lf 11732417495893935505438) (lf 9150539925943575281722) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1761487) (lf 7453160220494521352200) (lf 1761487) (lf 1761487)) (node (lf 3293449) (lf 909834889216999492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 145136138895364) (lf 3162443) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637815433) (lf 1117010365533585494) (lf 15637815433) (lf 15637815433)) (node (lf 15638077577) (lf 9150566962934502342742) (lf 15638077577) (lf 15638077577)) (node (lf 15638257893) (lf 909828289194442764) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1103496267847827476) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 7453250300183650320406) (lf 16040943847) (lf 16040943847))) (node (node (lf 10404224882845061103626) (lf 1116992772206690358) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 8486511179185817124916) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 134703731900490) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 7453250307880231714852) (lf 2023607) (lf 2023607))) (node (node (lf 11476983971) (lf 1080992560946429963) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1008918473160097856) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323)) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1026919681288339508) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565911115702338) (lf 1026940568519524416) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 125909316706469) (lf 7674755336560062316552) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 810742495222071340) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 6493947549655459119124) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108257235077) (lf 136349643497592) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 8412553066105004310580) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1103486373048336416) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 6494001596149522546714) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87971266199692) (lf 125353386082368) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622837) (lf 1053942375476887606) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 1103512764146368586) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248936127) (lf 1071957877524906022) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1409392645) (lf 3260721) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 116558433779776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 1117019159478976576) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 7674512144379207122956) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 3342697) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 1103492968507588616) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 7453277320681902964756) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615985504407) (lf 819754097288069172) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 7896125296833490157620) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1103512761596231716) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 7453277323980437848090) (lf 2023669) (lf 2023669))) (node (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 532539) (lf 954865381221597242) (lf 532539) (lf 532539)) (node (lf 15101288663) (lf 6493920521460625080328) (lf 15101288663) (lf 15101288663)) (node (lf 3227907) (lf 8560199070791429079082) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3490115) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815463) (lf 1008922874964869204) (lf 15637815463) (lf 15637815463)) (node (lf 15503843527) (lf 9150566961834990714964) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 7453223273088327909388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3506545) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 1116987273641459756) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1103512759985618956) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666798638) (lf 7453205264187376533526) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 88520954912905) (lf 1035926879402246196) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296204436) (lf 8412679166894570913844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 1103509463463952426) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7453250305681208459296) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 1053965465221333003) (lf 15100813465) (lf 15100813465)) (node (lf 105015911309471) (lf 9150566947541339553850) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510223393) (lf 5903651732698609958920) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 1044943977549987910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10268844169) (lf 3391821) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 1026943870544150624) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127556637982856) (lf 8486529212276024311894) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 7453367388276404027404) (lf 16712016103) (lf 16712016103))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 9150638997438796218412) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1103472078725873686) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7453277321781414592534) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590957989897410068490) (lf 954865381221548043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 8486529193584326639668) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 1103489673596534846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 909828290805055524) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 954857689203769388) (lf 15235113123) (lf 15235113123)) (node (lf 97322144410151951708749891) (lf 963886874261880896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772459235) (lf 828753600028393480) (lf 15772459235) (lf 15772459235)) (lf 3211543))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 1053936881006100524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 1053958868151468096) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7674611221371986198536) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1035953268822163556) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 8855491115348650704982) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016101) (lf 6051207677487115059220) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182981059645083369476) (lf 10201071623) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8781505959783715651750) (lf 8043600170231632674868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078771788) (lf 1103486372377247766) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856913489) (lf 909828289865531414) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698373275) (lf 1116994971229945914) (lf 14698373275) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 8855473082258443518004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189122443133012) (lf 1103512763341062206) (lf 189122443133012) (lf 189122443133012)) (node (lf 1121531563521933496) (lf 8781559996377811468324) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 100065759199286) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295802051) (lf 1026943867054456896) (lf 14295802051) (lf 14295802051)) (node (lf 9003074083391570215076) (lf 5682263784414951669772) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064430763) (lf 8264952087519248678956) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053962173398212802) (lf 1103464381204840456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307900334283) (lf 828750302298767380) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 117110136283269) (lf 94562295316491) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 918833285130879028) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 1103509462792863776) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 8781397861293667696666) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 128649974513675) (lf 1302559) (lf 1302559)) (node (lf 3959775259) (lf 8043744286519220420662) (lf 3959775259) (lf 3959775259)) (node (lf 990912328639266970) (lf 5534653800828964536328) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1958079) (lf 8560199068592405823526) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 128653061865536) (lf 15503581351) (lf 15503581351)) (node (lf 56630151012419) (lf 8486529206778466173004) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526567) (lf 6493929530858903093260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3506539) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 8633913990591875072044) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1103469879031496716) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 7453367392674450538516) (lf 16175177933) (lf 16175177933))) (node (node (lf 6715326495144419672198) (lf 918833285130780683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 9150503893848021368884) (lf 3557187621) (lf 3557187621)) (node (lf 14698602707) (lf 1103489671985922086) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 7453340374375221149722) (lf 2023635) (lf 2023635))) (node (node (lf 1564831) (lf 1026938371845161046) (lf 1564831) (lf 1564831)) (node (lf 434221) (lf 1035930175722225722) (lf 434221) (lf 434221)) (node (lf 1843415) (lf 5682272789415183171592) (lf 1843415) (lf 1843415)) (node (lf 3350935) (lf 7453376415266868084784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 1117009266021957716) (lf 11879620745) (lf 11879620745)) (node (lf 13356277897) (lf 9150611997831264501844) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642341) (lf 7453250294686092181516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1103475377126588436) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 6494001593950499291158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 720660063086346376) (lf 1116991672695062580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 65425170161703) (lf 8265123228703135580212) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653250196) (lf 1103492971191943216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 7453367399271520305184) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 1053967664244621323) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 9150611983537613340730) (lf 12819292319) (lf 12819292319)) (node (lf 17248821409) (lf 828747002958528520) (lf 17248821409) (lf 17248821409)) (node (lf 3211535) (lf 1071984267011932264) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3293467) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 837768496938434612) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 1008923970718318656) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3391829) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 90068884532267570048622602) (lf 1080990364607578214) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 9150612001129799385178) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712081641) (lf 7231799298206673846292) (lf 16712081641) (lf 16712081641))) (node (node (lf 12147925139) (lf 117657945825366) (lf 12147925139) (lf 12147925139)) (node (lf 1369129474381430828) (lf 8633895980591412068404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513271053890756684) (lf 1103486372645683226) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1657386792662138960) (lf 8560199059796312801302) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805797005) (lf 117656804573248) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651826838) (lf 9150666023434607001652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1103512763743715396) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 7453277330577507614758) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1053942378564239414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 1117015860944044096) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 6272559594774731063308) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 8855247897879028072492) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 828753600833699860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256632915856606773254) (lf 981879282806915083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405331) (lf 1008905279020466228) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609906966672) (lf 134702523777060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8892402629997261095088) (lf 7305676349792728727578) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595991) (lf 136347495432203) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 8855401025763917086774) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810651) (lf 6493884492663606050824) (lf 1810651) (lf 1810651)) (node (lf 2105569) (lf 8560081977201117233194) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 963882480644571212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 9150621000632472748108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 6125012663782550487052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 963864884029161516) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1103478675124649996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 8781559987581718446100) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026205551422750854) (lf 963869285364187188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 8412670159695316156468) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1103509463195516966) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8560199061995336056858) (lf 1728691) (lf 1728691))) (node (node (lf 158336117121054) (lf 1117010364392734806) (lf 158336117121054) (lf 158336117121054)) (node (lf 34638576148527) (lf 8855355991966666555450) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794263) (lf 6272568599774962565128) (lf 1794263) (lf 1794263)) (node (lf 3211529) (lf 882809992917844030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 1035945572240769110) (lf 15637717129) (lf 15637717129)) (node (lf 15638077637) (lf 9150666041026793046100) (lf 15638077637) (lf 15638077637)) (node (lf 1621361844068098148) (lf 7453277316283856453644) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 8855419034664868462636) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 8781397859094644441110) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635262088) (lf 954863185621057590) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107957911) (lf 8855419039062914973748) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839052823) (lf 134702926594110) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 8781559994178788212768) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 9150666026733141884986) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 8781343808202534502408) (lf 1859683) (lf 1859683)) (lf 3326223)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 963869286505037876) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 1080981565829988416) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134550210374361710628) (lf 7453340364479616499720) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9887797121270128132100) (lf 3277145) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102815948431523) (lf 1117024659184746608) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 8855473106447699329120) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801067) (lf 6051225691885624573972) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12147957909) (lf 126454038847590) (lf 12147957909) (lf 12147957909)) (node (lf 11879702701) (lf 7896044232040197341236) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 1103473178908606496) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 7453223280784909303834) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832378005) (lf 123151745286151) (lf 14832378005) (lf 14832378005)) (node (lf 12416639129) (lf 963870381587300406) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 1103512763877933126) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140753864851676) (lf 909828290939273254) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 963872585039921210) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295801989) (lf 1117018059967332416) (lf 14295801989) (lf 14295801989)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3178857) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 7896026213243641315372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 1103486371437723656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 7674611227969055965204) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279781031942) (lf 1053936877918584843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 1080962874132135988) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1103492970386636836) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 8781415875692177211418) (lf 974931) (lf 974931))) (node (node (lf 10805829783) (lf 1053954470104891403) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 9150620988537844842550) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832804045) (lf 5534689829625983565832) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 7453367404769078444074) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3309887) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 1117004867975446604) (lf 15637733541) (lf 15637733541)) (node (lf 14430036163) (lf 8486466160781729382484) (lf 14430036163) (lf 14430036163)) (node (lf 8781695141208057757862) (lf 7674539165976971395084) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 3441009) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693907596) (lf 1035922479140831276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1103490769752735756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897103) (lf 6493947550754970746902) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520954929289) (lf 1008905279020367883) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098979476296319140) (lf 9150539922645040398388) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5704933397) (lf 1103486373719425066) (lf 5704933397) (lf 5704933397)) (node (lf 2007253) (lf 828753601639006240) (lf 2007253) (lf 2007253))) (node (node (lf 15100813471) (lf 1080983764853276683) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893667069982) (lf 8043744288718243676218) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1761439) (lf 7674521149379438624776) (lf 1761439) (lf 1761439)) (node (lf 3326217) (lf 936856486981271620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 17716813830) (lf 3195211) (lf 17716813830) (lf 17716813830)) (node (lf 15637880969) (lf 1008926173499752538) (lf 15637880969) (lf 15637880969)) (node (lf 127557309087940) (lf 8412724221582542372950) (lf 127557309087940) (lf 127557309087940)) (node (lf 136905372803303) (lf 936849886958714892) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 1695943) (lf 1103509461987557396) (lf 1695943) (lf 1695943)) (node (lf 131407411994831) (lf 7674611229068567592982) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404368998033136959498) (lf 102263641604154) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802102669479) (lf 8634085131775761973300) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 134704134553680) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8560054952304818077732) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 1117024657037197319) (lf 12013854883) (lf 12013854883)) (node (lf 5570601027) (lf 1026932871938015296) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 7453223270889304653832) (lf 6913024067) (lf 6913024067)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 1035926880543096884) (lf 15369347237) (lf 15369347237)) (node (lf 11953868503918561476612) (lf 1035947767908483136) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307497435301) (lf 8560199052099731406856) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11610988677) (lf 3440987) (lf 11610988677) (lf 11610988677)) (node (lf 129205167055019) (lf 7527082324569524437036) (lf 129205167055019) (lf 129205167055019)) (node (lf 981897982156300482) (lf 9150666049822886068324) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545428901930) (lf 7231817312605183361044) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136316053) (lf 810742499986800684) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 8486340042399976734772) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1103489671583268896) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 828753601236353050) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120957017735316) (lf 125351036977163) (lf 120957017735316) (lf 120957017735316)) (node (lf 16711622809) (lf 1116992771199598646) (lf 16711622809) (lf 16711622809)) (node (lf 14698569931) (lf 1103509466014089296) (lf 14698569931) (lf 14698569931)) (node (lf 2105535) (lf 7453340380972290916390) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 117657945423936) (lf 11745419427) (lf 11745419427)) (node (lf 125908377182341) (lf 1117021358502264896) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 8559955859918876213260) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (node (lf 3288702989) (lf 7896044227642150830124) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 1103496267042521096) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 7674638249566820237332) (lf 15906726117) (lf 15906726117))) (node (node (lf 118208171548823) (lf 819754091852234763) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 8043699249423435006004) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1103475378334548006) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 7674638252865355120666) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 1053958868151468043) (lf 12819095707) (lf 12819095707)) (node (lf 483381) (lf 963872580610555962) (lf 483381) (lf 483381)) (node (lf 15101288655) (lf 7231790284410349322248) (lf 15101288655) (lf 15101288655)) (node (lf 3252619) (lf 8781559999676346351658) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1026937273474383956) (lf 12416508041) (lf 12416508041)) (node (lf 15503909063) (lf 8412724220483030745172) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 7896125292435443646508) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1103464382010146836) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 6125057705276382412822) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715631349909) (lf 1035926877187244043) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 8486466143189543338036) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 134702523875376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 7453277327278972731424) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813457) (lf 1080987064931844192) (lf 15100813457) (lf 15100813457)) (node (lf 12819325111) (lf 8486511182484352008250) (lf 12819325111) (lf 12819325111)) (node (lf 15101305041) (lf 6051225685288554807304) (lf 15101305041) (lf 15101305041)) (node (lf 3260685) (lf 1071965575314260038) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10268844169) (lf 3457357) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279761125512) (lf 1035951069798908000) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127557309087880) (lf 8855464093750886432854) (lf 127557309087880) (lf 127557309087880)) (node (lf 16712016103) (lf 7674755338759085572108) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 98965106622475) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 9150666019036560490540) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 1103473178237517846) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 7674638250666331865110) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 981886979388424203) (lf 10671579283) (lf 10671579283)) (node (lf 100617327796375) (lf 8634103146174271488052) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 1103490773108179006) (lf 6510272597) (lf 6510272597)) (node (lf 206716307161192) (lf 7453340379872779288612) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8338730055520019054755) (lf 963864888458526764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 981901273039798336) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p42459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46760db80c8a33700bc2205199827203f28cbc45f0af9424e8498290a32b1c34286519389ee19728c8c063046d1fae3f580b4a253018c894518f81ba13ac064518d81ba462e27680c8a313079c11a518789f203228c2c31b0191460e06a80c88fef233c3fb51818e16142a8bfc3ed039945f63488734a2f70c7406451798112436a8bbc8690f9945d63408658a20f441c0e950afa15e02d28b9c2e720e945c606e913aa2df21ac43bc8f910ed44ee17980c88fcb017c03ac0b50fca23dc3e68075000e41e2190c321019142c606e916a90db02d485881308fd302d43f287e911ee23ac3e6886d227611328b6c6810ca545ae03582f50191437e03b90df03a545a610383c3061d459e1b29088a2cb0d9486d5163852200540ba516187d60c4a8afc51f019145468a884a6a2bb00d4049515b80ea456686e8830a2af138c3df50c389ba017c861515580be113a8a9c0b50fca23dc441850aa2a300a4064514f85fe0aaa8a6c05f2275452e02f90a4a293017c09851478802129a8a2c6990921450e1e581cca283437444347bf80be1efa89fc2af061d44f63f280b4a0f341e411b513b801201d2470c8fb11c21cea898c05f226144e686e883aa26f236403b513580be01da899c51b0bd944c601c8070a25f0b84844512d80be00ec039512b87da0c4a844c05f217a22944148235002a001c84450bd80be1f5440190bca15f42bc11d4855919e2152847c0b5211e074a894c0e7035e02241d4836502ea442c893d0b5101544964528834a23b06c4043911ca24723ac431512183de0b5a88fc0eb21cd21ce42c8872a23b0f4c0ba911b90ae4466452880ea22f1f9c05a51158752425605a909502e917ae05a850d0bd61f92889c2f90e55444686f81cca21f017c0478073221b43743ee510b81ce04ba145c0890515442616d82d905e60aaa883d0b5102d44164678832a207223442c87e2a2030a3487fc08f21fb20d445287e0a1f707d417d82aa913b23ec44e50f9a16a20c2478c8f311e143de3f680b4911f23ec447503d905a40f418750f583d6433e8679074a1e7198c80150f18992029a877c7f311f21f3a876c67b0cb143ae27780c8a1d31f4403a50e780d2070c1b98146a12702d4849882ea1cb23dc41650e3838e0322870c8eb1049437e40b90dd91d61f4286bc06321ad436e03080b5216204da86cc82f21720c4286bc03700e11f6e47c87daa0df41bc18850d58d221cb2869c7e5105a02d40b98290a0ff1cec83f88a8a1a3022403181eb218a433e1468823219b23e441750afa15e2092855c06321891fbe02a80a68f8f012402581a28f8b21cc05a87c70fdd1ee641088290f721f143e688712155432e3f480b48f7f02d43f287e90f721efc3e6886d215742ac03a50c991d621b2863c829114a21c2862c1eb046d430e1fc844ea1830ab425480a6a17f0bf415550bd80e2001409750bb811e0c3c3ed90b991f220e285bc4e9019142b685680b4a16b23ac3ff50b38cf21cb2858c7ff215f23ac3f450ad8fd640cc097483f8f8a20fa855c009089d1fee47b87faa1530184853c039214b01c446cc0b511b21f32851c8cf1019428681f830ea10b4214410509f835e04ba84ec8f71041426e47c8808a13307bc155486991ee21a284bc177016a4256404909391f21f9a848c813039d423e46c8812a11b03ac0a3508b9002233c4135089825e01c4843c7fb210b23dc3e65083902a420647c87f2a0ff23f446f507d897e128a83dc7c51051230647d88c0a0f320a405a87c50fd941de17e82a6a0eb07ac11a507381e6062a838c30f20df02d441b88d991ee1f923e4c7c911b141b63d686eb0f5121363ab842f0b6e157a3e5c7cb109941ae0fb81f90ea141a63a9867d0f01419e0a0838ca0cb026c26c50638eb20cc41ac506195860ef456a505fa05a00c2424c8fd1091417629c8592a0b71d5c29f85b90232158282cc08308fd238e471873a912323cc44850578ed21ea282ac0fb01f21d4244dc8fd11351a363a9868d0f01414e39d889f11e6238a828c3b5076e0cfc152484591e62112827c02b005a1832826c5bb0136077c0d0504b85fa0a8a824c2fb0549411e3aa86210f2a157a822c1f103de0ee2821c3b5077207bc627c2fd054931362bc857101f917a620385e8989313c420384a6988f311c62486610cce313a624cc530cc63132623cc4b1892199462347898f661e22000c00700020b8411b9041862240fe410903d91ee20da81dc7730af940e63b48786a06f13dc0e285790bb1213e47b884ea06b0024002800109be15bc226813110de40ce46788008c8318ec3208750a0630ccc1ab502f818200c2816c1f103e61d42815c4f3094d40a63958735204f0be4812c4fb0191408e0788550a04316cc26a501f89da40760dd85d8a03716cc26c50198d9e1e5a80bc7530f111e163a987690f09405606c8324a027142443485eb91ee220a2f4c4f1093d178e2f585e90f2d177e2f185df0f2d40463ac82230c51403e20084b9201b13a424f4219845a0864018500b8b761e5a804c2ff054d401e0fa82a2a00b121c34f50038efe1854800c8ef115723ec4554fff8b661e5a7fec74f0e8e0e5c124838c9ff7121c2cb4ff98c9e3fc27fbc5170a520322630cff718c2160463d4ff78b06161462c4ff58a8615140184ff3861a1c527f8c1f505f6093a7f7c5390b21) (q (ReplayFast.packedGroup 6 0xb8c1d49163052220c447587d123b2055403b8e12a3b3018c03b8dc0a2b701a4404915b1bd63c4c8ee91d91d4147761f681ad2383444486b515b80d2458c8ec915aa2c70b8c0f580e52171456e171808903d60ea4148882f11f221440d891c11d51202604482e31e463d640d883a907da456c47c8809105e458a8adc85107a943a604482e3046e024c87481eb22b605640a891db11d620c414883a91e89476e3e88e1321ae3b0a8adc1eb036e0b8c0348147029a007c07080eb21723a847a281b71bd600dc0f580cd01120b8c87f828d055a0abc0538f1703c609b48ad51d58996178a8adc51b0af211fa87fc06322b543a611b80931bfe3c8c87481591f2d43a60db8069028e03ac758803701c220361d481b100be02248748174846f024c11b8f3d101a3e3a862c069036e055c0a34825810e03840ba480d9f5a0bb404381eb07520a4441888eb104a3f04031806902b609dc8628fcb0c663f1c0e28579029908de04982e3101a43fc8ea8f5d07da08dc7d8815b00d247647338eb5007a3cc404390bb057a09ac7ba42379eba0fb479881b105c63ec4034815b046e476607591baa3af1b3c16a4237809209ac7ba81e704ee3ef40658f31010e3ad40728043046e0ab405385bb033d47560348157036e051c07580f5029a3ec40698d5b04d609dc1ad91d4846f018c1879071107623ac3de881f104a006c1058237088e18447dc84671f6d47560f183a10f66471e3b68780a34b018c41891a5105d43fe87f91c6a3a70a3441788f9107246da8e8c2b32391473e1598e74a39b038485c51cb84d639728e4c08907520a4441a88a50fc242e4002808ea36f0b8c8db51c7a38e46d67a281eb01120b8c1358f17055e46d414651c783d60b8c85c80e101ca471c0348ec302a646ea8e3c06902b646ee0e28146a36f0fb418751b5905e23e441c883111d6209403182e304ee08dc171830f06220fb47b686330e1a3da42358f6aa3130acc1578e5ca1ff01a40ab81b7028e03840a681eb05c642e487f510b84d609dc78b8f4f055e18cc86850ff85c63d1413582771e2e3d3c15790d10c66433e2bc8f4aa17302240d883a9236e05d2406c2e31f163c8c0d883a9101a3d64431c3ed07520b8c4318f969fdb022440c8815119e23e4419880922c5218e044826b1ee607a4157903d052120a685c882e901b022403481b702ae051c015801f01c203d40758eb10ffe398c159803d21fe0a3a3ffc0d30112352c0ba880b101a23ac467886310660a441478019000e07a41568f73014e09ac2548359045e183c21884211f41024e3ff80931f3e3f0c7da88291e8d20864108fec9fd30abc1358f7e9053021c3f6c7ed1fa120863198fe88fdb07ac170826b04ee3dfc7f682af21a218cc1468fe9105e11ac47c8feb10721c34188409381263cf47c78fad1dfa140604381b107520bb40f58365052220bc47c885107b1024e17188012216433c7988ef51cce021c0d880e706ca024c222cf7504d63ec2049c06303ce0af401f82351052208445288f70fda1f0c3f08803106e02d400d8093026e0c4422285011f7211ac7dd50cf85c602240f590cf1db239241d48291106220bc47588f9103e209441c8f07056607ac031826b1dca00fc86283110416198413b8f0ea19f0d940f5808900c60b8c8c48e550566433a8c4c36503d6022403182e3075246ea885c2e31f163c8c7768e63011206c41d480e7056641d61478835114a203c0ba4fa39f4a11ac7d14801a38a41d47988ef506ca442c40088cf104e0b8c7d8913f80c609ac8c48f74a0eb0b8c89f8ed906ca07ac044806320ea20944758831051a0abc8d7cf1704d63d1289fc1eb01120b8c1d48291106220bc41a88eb11f222944128839101e0ea40d8806305c641d48d78365236a09ac76e8ee507da44fa885c1b100c60d9488551c5a38a3c8a80fc5e5203d471677680e703623e2c1d4808905c605d440688cf10660a440f48f0b9ee609ac7cb47ff8ffe3e7c7a38fb51c2e3c2c03180772387039c0d791b9810e43d63e688f7100e0e9c0ba47ff8ffe3e3c7c58dff1e463bb404483a90362039c0ba805f07520224171880b101a23ac46787d110660a44003807080e7017c03948579006215c1ec47ff8ffe0bb487a83651db23bf477a808703620ea40f58291105e20d447c88a510a2203c8dc8edd23830fb41ea51b9836246d6043819502ea039474850f585da46d46f58ed9036642223ffd1b90ffe43d47c78f8b1bfe3c8c73182e3011246c61d4805f006a0acc8ad828ea1eb0d948d88ed88fff46e487a91b9010e06c48da8f8f1f1637fc7768e6305c60ea402f82b3051e20c447587ff221546fe1f884470ad218ac26d91bd9f8e11860368460a36b0bb40318087236a0ea40f591bb852220c4475882520e946d617681b1236a3bd28dccf9f1f863d1c7da8e171cf6018c170808703d600d4159915b051943d67918f3d1caa3cc403182ed010a0acc87a51b7a20a0a428dad0891c0943a6874880aa3671b0c16b5105a20a20328d8c08700c60bb41b28dd51dea39241d481eb006a456c14850e991d643a285ed0bd10af229442b5119a23220a28d7cf9706ca3c1a8d6c7d9235723dc40351a9a0ea0a1c85051a7810a0af401f808ea34b23ac47c881f104a20e410582370cc20c428d1c02d088146860e0918ca33f01ac0db8375028d) (ReplayFast.packedGroup 6 0xfb40d681cca1731dec1c44ec586be42e470b8fa320f61f540ca87ed1d8942e61af81eb05c23e8c411907b219a1f5414883a91bd642be0ca8ea10fdb00dc03943a58ffe01dc1af90a90fda1ffc03b835f074a3d747da8fb11e6206a41f682e104d63dd40f38235104e21541eb43a5874a46d47a343a583d60b847d18823219a0a4414683a907491fb63ff807706be1fb4854cfc31e7a3eb417483a903d62006148838f9062438411a4387870e1d241c747ed8092032c3ff807706be0b843f68fb5100206dc0ab8fb103c644fc13b85db105642747de888d106e17947dd870d06224304287480da18e113a3f6c7ff05c201dc1af81eb1f46208c8668291051a0abc3f683a9235d1fb604487ec8fff3c8c7cf8f8b1f1e0ea417487ff1cc60acc147883121ba3e5c4068dff10a300d4039480d9cc63e2c1598f2304d63dcc0f4903c8fff3c8c7cf81b11f160ba41d48f8f00ee0d7c3ff8dff101a3d641f683d310a24334148801522392036406909f832a3ac2406c0371e4603944064863a1ba01ca3ffcf231f3e06c47c582e907523e3c03b91c510c601247ac81951d62039485c81e50ffe0dbc7cb507980c646a283ac05f21bd1fce16f87f2a07b0ba48e45039810a42ea818c06320f13fe603190ae9fe3022c8ab47b980ca1ee27f5c1ab21513fa617490b891fb0b8c89548fb8116451247cc085221d23de3a9903891e701b48c748eb83564522474c1ab225d239e26f915491cb02148ae48e385ce43420bac08702e908d60318234812f021404b428d81120a320bbc08702ed05f6043817c88a30194228444f80ca113a047c085011d1236045848c889b0194226445580ca1152229c06508a505e604381788473018c11c423d80c608f211dc063047504de030813682630184098413380c204ca09ac061026904be030812e8917022c245448f8116123a048c08501210256042809491b71414259429181120a42248c08b09210a3e044828e82f7021c0bd48d38ea6471a468c159233d233e47988e2915b23cc456487d91f621f23dec8eb0f7922e647588b8912b23ac44a481f91d6207a3fac8eb0fe9232647b913c8f6f23dc3db48a791ee232243ac8f710e91f0e45387c29147229c4514893914e224a440c8a711010ff646d83fc918b236c46248b591b622d243fc8db10fd22be46d88ae90b723f442d48bf91fa22fa459c8fd1165216642c88d2917b216445e489990b22262446c8591119219e42c8866914b229446848bb914a22ea44bc8cf112d206646788188f7723e43dd486191f2218240ec8f910391cee474873a91bf239c39d485d91ca1cea42dc8df0e750ff642d83fc8f8721741fe401b8f86006a3e0c7c100351ef63de801a8f771eec00d47b78f6e006a038c05f00e13e8e031917294f3039c030909e900f06a440348358ed641a2346c7b10d191e263a987888c471d54311435b8eb20d6a417c06b1ff1093e035824e8f031d4c3c045618eae15820a3c069028d0536034814c829f01a40a7414b80d2052a0a4c069029118863aa86208c531d5431446258eaa1892313c7550c4d159e3ab85668ac71d5c2b1455f8eae157a2b2c7570ac90d663ac835886bb1d641ae43578eb20d5a3c1c7530f051e1e3a98786905b055488f48258eb240c2410c06b1fe1203e34086548fcf1ebc3cb42378e121c347d48fa5016b0c14875409380ce136c06483051f5213842738fa280ef024c03b8f9f1f8608dc7b28f47016a385c3f38ec522b605547e847f3a07a0a323f3c1a907de470205ac0b502b63f4205ac1c5046e456c0348147029a03d47b28fb51f860e947a381a903d6021c1708063051a434441788f90fce205441c80b5039e0c442818feb189a11d441043a59fd23f4211bcfb503d63d1c0438fc305c2423476282371cf60acc01e9100846f08dc0ac8fd0846f42347628f47046e385c01b8fc301ca06dc7da81eb010e0b840318d8100d2051c0a6802b003e03dc07a81990b4e0e94058857b0ea2435c3e687cf11ee23e441690d30fe60a3453c8101055a0abc2fe8345045e3dfa1d2c0e5010e43d486b4237810e3ed43f68fc280ef024c034823700ee0e9479e8f8f1f5a021c0d882ed075207ac1488835114a203c4128fc1100e3af40aa91ba8fa301a40db8159028d0e9617183a50fa23c8c72a8f311e26021415981eb23a51f460d8907500c61f447028e671eba00d41f68071a22201c23e8c063010e0b8c1d481eb052220c447587d121fe42e40028070a1ff0b8c8e88db0a0eb021c1718f8b1bfe46c473143a5a0ea3cc47c58e05211a3ad40d8808701ca0e9283ad08d05c6022483a8ea11e4637ac72a803703d60acc87f828ca0eb022484681b705c601a40d883a920ea07ac148883111d647340a3815923b5473617181eb239941d60448e631d620acc0729074a11b06dc0348151211901de04980771e7a3e3c7d6808703620ea417681eb052220d4452880f1f82201c75e8155100e456c75e4807810e03940ba4077846e024c03b8f311f1638140d888071eba0fb48e08eb522b605547d850df8bba437a8b1c6090061456e07590e980d246ea403c80702b23ec2403c8071f1520261368fbc900f06dc034814701d63ad407081b1010e0e9686b87cd11ee201c1d2817480ef08dc04990e922b6202403b8deb1e26477475081551e8901de0f580630112))) (q (ReplayFast.packedGroup 6 0x47661d181749d533aac00d809303d60b7c8ec8ea8a3bf1e9c7b74eab8036024c7558076a3b701cc8428fa29d570654755512b855a467a755ceab23b607ac16f912aa3b7057c0ac90c7037207ac03182df011208d41af91350f9a1f3c872908105220e8c1f4830523b603948eec03721a1476e8d587fb1d223b3c0d780e7119204c40bb84e10ad2163c80f8eca9d573aac0f582df032a44ae8ec8ec29d5703340dc81eb05be078c2da81951d5644ac89a87cd213a08d41af87af0f2e47363ac875307413aae0f582df239a0abc75591d981ca435c01b91cf8f9a1f3c872908121a20a428e6c1eb05be45141468eab1062437486b51c79d963e0c0728348a36b09dc74051898ed21e027f1c5e503c53f6e7f186331fb539f61b9910e9cb70fcc2274a03832a3702400c4ed08c1106636182d48037024c16f80770832006c72d8df1056644fc8e647f381d6051a00dc1eb00c60b7c04487f31b620acc471828d0c5620c489290b521c21f8411a835f100242346ea81af01ce04c487b85690896136c70d846107e20ffc00d80411c3120066d891bb1b811fce03380d30fe6280c135826f239e06e40f588010ffd280e0ae81eb05be0b4c8c488e3051a20c487082350eca39f432f82770d161a4c73a8a03141644fc73fc5f1200539f60f591890ffe0b7c14688e3236a44fc74091a50e1a011c73f84711cf91fce3f9826b238d47562938734a38f39d415981eb05be471a8e9c305230d1fce06981eb23121ffc8e981630fe5474e0dc81e3239316d40d147f383d61fcc16f830d238f0a3489287e1238d1fce0448fa70fe60acc72e51c79d8639d48ddc03d011d20068dd8fe28833024c03b841900a206546918df10196472440080a703364734544c2af140e1b043cb879d0d6d20060f582ad11c61ffc8e382d50d861b345448661100147260b08f628833024c20c91c91be1474628e87348fff0b7c3ff51c99d5203948e451cda38e3d528e4d1c706923d528e3c26b1ec50d260f582df055e238c1a4828c90033d8c13b8f6c8833024c03b84191c26370415888009c3f09b470f51c58d821e5a400c0e503d6018c16f808911c60a34866912510720c4440081591baa06bc87b91b98dae447e3d38e20900307ac16f828d219a20e418888e3197a03340dc81e303320d246fb912b0f2e178c3ce8e1d0e1638821a4c1eb05be20c487082350eca207c3fa912500c6022402191a50691106620c808300ee024c15781992372033403381b91efa35d41378fe32376447c40051c39f46422c53c51c1860a03228dcc049019a0ab405384a9055e06e40f582df04d6058c13b8d371f0a078c8ea85db1f061c342878887110a4384866823521560a441af863107463e1c18283e8883301dc04981eb00c60b7c04488e3051a20c486691250fea207c8708839046a0c443b291b900ce03340dc8ec301ca46ec7f1834904de3df21a4c0430036081c10581030bee0d2420c86130a6e41fa8ddc70d0e123f8405a8fe4a3730b7c8668839062209ac13b8ec91d9a46d67c2870d0c663e0c2358f809d9b07ac418881f00860d2c1034ec99d9a1c343198ecb08d63b228d8c89b0b2146a63fd8a78846f0e8c1f44093846e3d6403b80931bfe3e5c87e8eb1105a46a477651af8f9a44d28d4d1c3226943c606890f0a33f0a348c7c83122e7437489a514583d200e481c50fd835200dc785c3ef00e1024e11b82df00ee024c73182b3227e3c2a1c7d0fd0519024e7ac81a9071e3ac40498f969f4f022415781e90fe5024e06582df011209ac4168f731dda0abc0f48061051a433488b81c701250e3e7cb82df04d609dc7b98fa7055e07a4021828d1062433440f883904160c44308838e846f08dc8a2515d86be0dcc53c8eeca28b45147cb438f8e1a0e3a8a2ce63228a3dcc13591551bfd455e8438072a2ab00d48a4c2b311f1451615982df227f00fc0f4913d851a405e89287e1011d08de80b8077046e3e5a202c40508061d42897c05305a21334053512b80a60b4488f80a70d82281c1868a46a23f014c16880a70d8e1b04549423786be0dcc0ca8eed1d6208dc6ff8037223b01cc8438a78a02f405c7cb50ff8e16138428547858f561e1284fc7af1ffd405e80b8dff00ee427c88e815921fe3bb288ec0cd0372078c87f8eed221f171c0a650ff806e03940d791b900e5434e16f8039055e07a481cc28d10c620c280bc077046e3e5a7e1c7b1202d20063cb87af03c508de03380cd03720b7c13582771ee63e9c15781e9046e1ffe86c828c871f3e842388fa480ef01dc3ff838f1e7a3eb47e181eb05d20ea41af8800888b0b841d2c03f057a40e21c7c0770ffe0e3c1d28e671f6a0d7c22290d31c0943d646c90d6a1bf42e40a450d387d600d417082bf2071111622282e1007e079c15e8235104642a63ed808e9d8b218c3ee438f8ffe07ac17083a500ee0d7c1c78e5505660a3441890e11f450e3e0f582e1071e0a4414683a9056639ea1d2c7ff00ee0d7c85483a50ffe01dc7628f311f6a38140d890d31eba0d7c7da83ed05c2437c11a800700e1437e7da83ed104e20640e650d3832a3ad401b80e51f6a06c486b87cd0f9e46ac840817521a30efc08050c1a0f61f540394ec58ffe0e9403b835f1d8a430470b8fa3218f41ec3ea9134a18307ac170835f1f46208c41390cd10320a441d48f132177) (q (ReplayFast.packedGroup 6 0x44ac053480985ce07ac03180730f9a1fec84e88c90f6e04c48df90aa8e4b06a43928efd038620b44048ebc9f7317740e74809806e06a404382e700e61f3440480bb1d051c9607380870e4a00ec7e28fb9235d3f1e1368fca9f730b9c03187fb213a232409890ab09b6137c2b4862b1ec63f1a392c2e703d6018c03987cd0ff6427446487b7026242ac26d84df07e215a439244499e7a3eb484881951dfa3af401b84489f6f04c481987c08893021c0d780e703720b9c0f5806300e61f343fd909d1d061edc09890ab018e0fc42b484490e4b18ac8de47218e4a1c843cb480985ce018c03987cd1d06232405f912482c3141c03b81611f163cc4702806305c2021c8208eb5105a3bd40d780e7032a3d7487e8fbb22163dd4404835500a2066c4168ef505c2018c89a87cd0f9e1f543fd88c910c220fc0988fb903ca0064003915301a2029c11784a90992183c2108fb6a2a7356c1568f4f06221c243ce8fbe9f7315a426d909d00c64644315844b1f72118423183f11f6e00ec3db510b80c6079c89880391fd61f343e787bb09b61fec84e83f1026246442b484490c5611847dc50fd905a3bd479881af010e43d489b50419e62410487e8f5ca08341047dd8f3101ca424477a81af21ae1f343fd91ab026215a4755901ea0833cc404382e100c641047ae81a921ae1f3446490f589c21e9c7df50419e62021c1708063019a41048488ef5035e43d2848c0cd037239f60ac8e7d03c5410684884df00da3ee27a7c2d10f2d05867a7850702c23d9c6f541619e9e05847b3c2b11ecd3f362ee91351e971f4c40c81ce9e1f07ac16f90d70f9a439476445078a0e3c3c7c78fad05ce0124065847104ee09ac2358fc51f963de47e38611008e18cc1f988e321560ab441180a710c212a42104f0f8a0e3c3c7c582e11e953e1e17086310e1241048c84f4b88e209dc135846b1f6e3ef47ba8fb9008e18440f3863307e64644411882b10c221cc45e842308a216043354f0f8a0e3d3c78782df221611ac7a54f4f81263c8a283c0cb00ce01dc7a78f8f1e7a3eb47e4806305ce021c892850702c63e1c7af450780ce032c8928f3d010e3eb417381eb04ee3f2c2838f5f03523f348185125838e44927e6c1c71f05141e065804904ee3f2c7d682e700ce06e40f185db1f06238c85582ad1056029c44684a9224a141c3838fcd204b0c14812512589b6138406483051f993e0e31886331f9a474c7e34f4f8196019c03b8f4f1f163cc47dd806305c2021c8488f8302c63d747c3c1a915113e0e798808705c2018c02480cb00ce09dc1358fbd1eea1c347c182ad014e12a47c38f5d0352454c848c1c709b6138406483051f7d3e1e3868f3105c206e40f181950bb639f475a850f1dea0394442888b035e426c41f8175077a0c4a7c1c1e705c20c4441d881f21c246443198fb908ce3edc0238f818c22082a7a7cf0f1e463d340f5827704d63d3c78b870d238d3c3e03781609d9b00ac1174e5d821e08440184a938ab2040a503ca47061a2a4a0b0c01b012601dc0b080bb0172032c0688e1d035207ac03182df011240e41a4d0f720f6449472e416180ee024c00d834900a206a40f5806305be02240b08cbd140e387476690f7224a3c3c1464ecd997a01447668f0f855a029c0cd84cb1e1b1e7c3cb4ecd83d6238c8dc87fe940f02245038a898bba23248484a0789b6137c2708e1b1c42071c03691c082c320b40288161033609ac13b81a903d6018c16f80891e1a11ac50390f72062449414682af1d99281e16f81eb0352136c503828d055a0abc0538d371f02132c27387970f3a3e1a503c2df106220cc87088192156073c2ed8ecd03d60abc3ff87050a5e02942658a0715121cfc35c4f0d9e1e06a40f580631e1a3e0a787c1eb05be00140738ee51e1e0abc8d2828c9f070b7c04490f7119244944098883051a073415682af061a029c7c1911f8952142a786c06703d60b7c26d8f0d051a0abc7c184e1223e3e1a786c1a9106220cc85a90a310323c328e3c2af0ffd467e098912702ed3c360e781770b1e071c2ed84db0bba3c3409885690bb1447e0e391c0a2030dcc1f44f8586be0dcc8e18dd4869307ac16f83491d930ac41464e1f82061fdc3e04df78d7217f4305822e8a071774541434985be20c487090ab0a063b246e080e5069237dc3d38e210c62387a764c2df10624384855827704d611ac7648ecd9f0a18cc7c04ec985be20c487090ab03d60abc3ff8ecd1d91140e16f8063011206a486691170a06387481cc4e1223d140e0f582df10624384855827704d6140c3ff82af1f0a18c43d38f868a070b7c03180890352433488b88331032073c28191c69ec70ffc2304ea9856600d40474e8383d642748728e5d846a0a441af823680373aa400d80931cba01da740c035207139760f58f6305be434c72e8e7504da3a0489a87cd213a42ac31887a71d053d9e0f582df233d3d8e16f8f5581120acc01a91009d57163c0bb4ea99d56006c04980771d523d8c8698f5500a6018c16f8089105a3b748f082ad1ece03448ef8f6a9ecf20b476e80a70336039c0d78d2303d6018c04491df1ed613242658f670f2e00ec039879d0f9a3dbc3fd909d11921edc27381312156136c1f88f6923cb15a48f1c62b08c1477e0d791350f9a477c46451e183d6467a8efc4e123bd44160ba91050521) (ReplayFast.packedGroup 6 0x44c484282349c37033c17681b122ce3bd4034808700c609941398f751f7a079c89887cd213a23248c884db0c623efc17c81c501910e9e1988356857305e400d8e0504e23ec20bcc161003605e415c83a71e8a099478b82f705ce44c43e681c71d05384e27b8460874f07ac173918f074e0a421e8c0690386032215cc1790572006c0b083d11caa0b9c0f5918f051a0adc78b82651e890f467a38e13035a3c4c1e887cd215d0f4617381eb213a43947d183d10521384e7a38e131e263d1417381eb1c361f343e9909d21ca20647d191430521386e89882651e2d384e7a280cf1e8e0b9c8b38ed9036e05640f181951d4200dc03987cd213a3e8c1af910e9be300d42588a0380e6443404844478fae1056446850c869346ac1a442b9803605840bc84151fa2105422382b88a771b0435c444785ce0ad48a2441585ce07ac1d4918f05210d2607287b702ee024408185f7088e14ec20a832c857309947bf417982c2006c0bc82b905ce07ac1a480b901aa036406e8df11c3a06a45018dd51c2620b470d8dc1074603948824a0383520bdc17381eb0112018c073910507460fa41af8a79206640e43f5434985ce07ac1a48a031baa384c0e1882d1c3637041d182911066428c4038e7d1be1280e70980e7035e0bdc17381eb220a0e8c7c28fc68e3b17f431043498e3a0d245014e1b83860bdc88043498e3a0d2270bc6bd0dca1ada1a4c06703860bdc06484db05ce0d240d490251ece13dc7b78f6b1ed218dc855882b10b21b6c38382751ed90d2603381c305ee0d22501ca0300ce0bdc0e383498192136c1a44a03835206bc76e471d8e3a06e40ab81e300ce0bdc471c5cb01910d2617381eb0112018c1a4471d940606e417b82e703d606bc073910507460fa41af91c282f3058417381eb0112018c00d817901aa033c06c80dd1bd6385c6f88db10e3a38741d48fed220a0a447d681cf000a43343ec911709fe02420bcc01b02f20ae66f582711e8905e60b081eb003605e44718e17057240f2471c2e70a0e099c1388f7c82f3058417381eb0112018c00d88e30e3a398c70b8df1075244a47f682911baa073c41990cd00d2176c851911702f2136c2c781c5206e032470d82f909ce3882731c1610036398c17381eb07523fa4894829101c2039441890e1140609c4761815304ea3e8c855835f1fb615e40a54a0384e23c1a471c16103d6238c70b8db11fd2039450148e382c20b9c0f58f651cf60ea47f49129052203847248831218a43844714f65803609c40b081951fa207ac7f480e51d85398e1388fd09bff01a48ce471d836206a47b241619f1605846ff871d1cc600d403987cf0fb60ae404747298e521c8c3cb4f5985d6432a758c58f02f91c7600d80cf02c237fc02f8f23010e3e2c6a58f831eb206a47dd8f9f05ee3f140198039007600dc7b98fa11d620b34897819b014e1e5c2648fa5064a1c7489a8fa90f9a0bac27088c89f8b06a402f808700e61f3486e87fb23563f1477680e714f205d41af8fc987463f1e0e383e89f8b01a40e180c909b6432c17590251f513f062db87969f773eb43e68073000a001c7f44fad87520ba48d590e51ef200541484f839f063e5a7c7c6c70f5a1e5a7c1c1611bfe006c0ca8eb1006e14dc79180e51f161fec8d58f791f3e0bdc0dc909122ba3bb41f481af23b13de61d481b102e905860b08f969ecf0bdc0e3918c9ebf071c8124f5d8a7e2132785c5dd0a113af61f9844c9d031b9c064416184e2006e0b0801b1f8139be075814e816b070c03480b491c70d7c7d148098fb6205200dc16100363ec2392d1910032113a36bc469050119be1c2837d0ea10ff617086310e121b6a196c3fd10b9024e2fe86b880ef1fd43ee401b82c23d1400d809302c201dc0d482b103d602241708063051a1ffc47190cd222e1b5c3d38fe482c301dc0b0832d1f1e3cf47d68e6f010e1c947af81a90cde382c01a8f0b1d7a20b44048efc8cdf39bc7c782e70cdd1c967d681eb05ce39bc0dc87251c1600d474082b71ef23f1c17380730f9a427474190ab017e02ec7c14f0b81ca00d40f582e7239e01ca392cfad05ce39bc337c26b1ef2141e15b913e865b058404982e10a0e19bc1968f671cce00d40d48f0a865b1c94733832d1c09356e25880908e4b1c9400281eb03520b841d39104940f0d7c1f4472583d60b843928db1239607ac17082af051a46948da4725856644f2283c09305c20584283866f9e6239540f582b3051a20c486e866f10a237aa337c26b227e3c5a283c09302c201dc00d8e670a0e3d7229bc7cd00e5141e1968e05006a06e46ad82e100e61f3c3ea87db210222ec2838ef506e6056441687d1029a3ad4015801f01c203dc07a8101011e0d1415682bd07423dd4136877d0eda08bc7de87510c1e17f450387050cdd141e01a80730f9e42043ed87cd0372021c03181af01ce232487a8fbb01b6112475a815f1fc5112608083c7011d0cb6170826b1eea079c15e803f011e1f743f0881f21c220fc10591910622198413b8fbc81273c8c0498f8a82c301dc28381611f1e3cf47d68e0b08923d7c3928fc90352021c17381eb00c60f247e280730f9a1f3c8d5909d21ca42047d190ab05220cb43b28fcb1dfa0dac416884b1d7a227407281030f6e05dc29b85909f97021c404c0e710113f1606882e703d600cc01d8fc50992)))) (q (q (ReplayFast.packedGroup 6 0x33406c83e90b9e1e9c1d183ab075a0d0419f8dbd1bbe39b47128e451b4e392c72682df0fda1c2c27087cd114e1b7434a869918923922736ce6d007a3adc77b91491bad3ade01e806d1d6e373c6f888f91de60af41ff92071dc13ade01e82df05663adc80b828e9d6f0acc34a8c491d6e376c34c8dd49d6f00f447c4e97a1521f3a736ce8b1b6e0b7c159803500e61f34872920305163a1c0f582531d11377e2b48ddf1cd2021474b8eb71d463b4416f82b3035e039c098886d0ffa13948668e6d1d953a5e0428e971d363ae40d780e705ca395a74bc08505be0acc7678db9006a01cc3e687d50fae439441f888d2406425474b82531d313b3e0d780e7026221b43fe84e109ba43347678e6d851e1a546244e699c5e39047138e3d01120b7c0d780e71caf13844364ddf8ad2038c6ef8e571cda39a472882e509c2021c0d7886c9caf038c04482df1cae06bc098886d20661f4c3f68db309c236d272bc2df1b52395c72c803700e61c2c27087cd114e1b74703c6950d32312472a4ddf8ad20d7c77f8e071e6e378c6f782df05661c2c86c92030516377c0f582531bc121b6030886c9e6f038c78cc1af02ea449c0984e07807a038c7038f191bd93bfe2b48e0d1dfd3c660d782b302ea46b40474eff9dfe3d4c7998f1905ca0acc0f590d722b20a2a77fc03d1dfd3c66792845f049d383601e80e300e61f343ea87d721ca1fec41f888d026202bc0d790951c1a094c7718f1924063cda84acee31e6e0acc0f5828a9dc71c2c87f8311095212b415985e91e61383679390ff095212b42f48f229b7b36f47718de51c1a37447078e01010e03940d7806109c20bac84a4ee3806e01cc3e691ab1dc63ca477880e5035e05d277fc0e3035e218c40581749dc701b487292051e060bac72392031dfe47fc77183ff240f016c0185205914e1fec87280e3026202bc05881af1e82481414886e103d618ac1278f1ca40b1a5434c8c491e79480e0f482b7051536f66de8e8d1d7e38c47608eb31d3a017c042803509c20bac0d790a4a4031de43a851ff9c8e37c477d482985be0c3c414828aa3fb0b7c0f482af051947ee273862f089d47e63858312a3ef06f4079814ea3eb06fc1d782fd07d147ce1d7904a859f0b3c8f8c0cf014d47be2dd80a5034947b62f88614a3d70e741ac51e9822e0d628f3c21b06ad478608b839b06b1477e1e18bc6a3b316c43cb51cf8b62157a8e5c42f0acd471e3a58620a387150442651c18a82157a8dfc6bd0f2d46f6068852ea373184c8dac8ad118546963628734a33b0344053518f8b5615042b05163883612da8aec5410ac9456e114835aa2a71a0c310514586660d6a8a1c187034544fe3bd838aa27b10d42b3512b81b206ec81451258f6a1e5a4f9c08302dd276e3da85270bd926f629f8560936b1d643cb49a385360ee24c1c5fd0d65257e0418480926b268c1de89830786257c19983c5126a26d410d835a936b26d43d789db13460f0c4af87ab13e604942c289bca1f3104c3095041824615924e9c6010bfe00c24dac9b521f2274c45088c520810c8618c8320936b26d42da89daa22b1cf43cb510f8de60322885c1df03ae032287ac12506b5409608c856093a726d44ed89ed0b82274a4f8c22306ad27b6043808b0b29279614d86b4936b409487c8087011626d446388a30b5e274c7e885b9137926d64da89ed204a022c04486a1207a17bc4f289a3078a0f0c49a895f045243d4311868313e144162fe8622936b26d481290f8a1fb0a6c1d950f98f2e1d644af83c3134526d68128087011602142dc85af0b7643d44de89d3136a27c47e886e5114221fc25a84b709fa106c395868313c943d6043808b0b7216bc2dd89bd13a626d47e89091215f21fc450503986660eca812d02513e21b2481c509383de0a92812d0252081424604580851fd9410682089e50d9a40e2820d03d13da1b0c81c503d811602247ed5025811602144638881204a1b3c81cc935078a268a478c8f1118540964da8fed8a0a12d27f4c7a507693f96276852d01913f6e2f986a09fa314d42cb4fcb80c621c4864907b219600448c84fc9811613944644fc5819a03227dfc5ad0b4d3eee1d483d89f6b128c253840120353ec63ed886a9f530fe47bf4fa589ee06d42b885a103be17627d0c1bb01b6462a1e9c2e307da0f4a7cfc6030d653e2e2578041012d3e162da81a49f0700ec7bfc44f1efb45dc0394f758d9e135a404c08f1012073a7b9c3ed035a01c27b7c1491edb0e5c0a74f6b83660d940974f5585ce07ac7aa4f6982de051a7b2c2e703d644f2049c6bf01253d1e15781e90ffd3d160db81e29e0f1c7c1924ee58c16458a76ec6450c961d42761c2651dc93ad62dc87969cfb118423d4e7b85ee0c92731c40b08121d42710c08905d2445270dc08905d20ea48494367a10a46421a4c36501c63e8c845812e857314fc2af4179919e227c2c84161a1f20a4200dc01b02f20ae40b083491f610d8629a859086933cc41a48eb5105a3bd407381af05ee09947ba8039226244743e6835f23563f240ba4349806e01cc3e790811e6203941328f75069604020b0c1791f6205e40b082b900363cc47da8e1b1cce00d403987cf21021f6c0d88063010e0bb43e688c9213a459c77a82651eea079c70e919106be0d841b383491d6a05548ad4e1b9f6a386c7984e1d83ce) (q (ReplayFast.packedGroup 6 0x1e9c27b806d1b62057c31a808d1b9a390c76c8edb1daa1a6472583e906020bdc7698f551dad04ae07480350e921d3c0ac857d1b7a0d7c0af812b065a200e2568a028a0f1f6c048434f8e9e1d240ac81b90afa01b427b80c8865b200c01a874d03721e9c27b806d1b6218d40468dcd1c8615a47508f311ea20bac03987cd0faa1f5c872883f111a0cb41f483a3067e369c706826524090cb679882eb05ee3b8c79e412b86be057c3a7874902b215f46de80e910061d340dc87a709ee01b46d88635011a37347218443064e15a463480af03ba392c1f4830105ee04ac1a78ea11ea20cb400d412b88863ca40958f32869f00d46d4834f1d4a3d0479382b31d2e435a1a7c0350e9a1d243a183270e9e0d7c34c85071b6a3c7478a8f65205a0d3c156834304da007c11784630c421b2c362852e9b6b110c095c463025536a67a98f251e7e1a647aa4da79e62480c78b4c6980be02146348da70fba1f6485a813101c63a9474d8ea105d63f226d3c03508c6024403987cd0ff604c40718e9f095e3a82634cea31e9a3ccc7a980e310970bac6ec48038ad200d43e5c0e7035e372a074c1b90e921d3c0ac857d09ee01b46de8db106be18d43d3815f02c61d342b480e91b4e021c0d780e702621ff440190cd213622946d48fc505ba05dc6da87cb1bf23744634886d09ca122475c8ed123fa212c7564c6980da06e427b8fc505ee0b746d887a71d823acc75f84e50d32179463480a10dba1c142974df989ba21b26ecc4e510d91f2e6da874d0e921d3c0ac857d06be06e43d384f700da36f46d88da701d206bc073856902621ff484d81770b1e390c0af81630c6a36a40cc856120661f4c84087430f3e3c643cb87cb23ba44b47634db586be06e43a7874902b21e9c2be84f700da36f46d8874d1b4e03a40d780e70ad204c43fe909b02ee163c721815f02c618d46d481990ac2420486690b51b6a37040cc87430f3e1e5c3e58a931c3136d603681b909ee3f1417b830105ba06bc04380611b621e9c0b18db51bf6380470781eb0d320a341e082909b6b01b40dc84f71f8a0b740b190cb037213dc0368db10f4e139424484dd1c4638248fe884b1bf12a4e0228a929b630bf40644da98ad2039c0d781310ffa426c85a808700c206e43d38f1902ee0e8c2c783e905ba0bdc6ec8da91c0e36d47218db109ca432a721cc490bd2387e36086b49c0f039c0d781310ffa426c0bb858f20661f4c043886d00e600ec01b8e411c6e13948078e3a9bb338c46d78dd1806e372e8ab81309b671f4c0394da9826240cc3e98da91b6a395c6d94da98fda39a26d3c0e90e9e1d240ac8dbd0afa01b427b815f02c6369c1808dde9b4f369c1d581b90c6a1e9c03684f71b9637346d482f71bbd37362d781a29b9706e403684f707c23f126d3c06106be06e431a87a708861d0c19383e905ba0c0417b82fd0b9e1e7c82d8da903321e5c3e58da71b9a04ac7948f1d1d3a3cec79e808903d6038c01b8dca9b9b01846dc8deb1bc637846f480e3011607ac0228dcb8ab20fd470f4da7898a17a2095c0611b4e3a7c7528e9b1d423a6401d83f5011207ac03987cd1f9204ac3db4da781c600dc6d390d70f9e42046e58a931e59372e0718da721ae1f3401b8061011207ac787832d0f6e3d441fa8f489b4f00dc79086978ab2369c039432d811200dc07180610d2e1a6479190d706d207ac3e687cf0f6e420408185590aae0cb26d4ce511ca6389c6d48e591c9e381c787463581f20eb42e7818a87ef038c0738e2681d306e43a7874902b236f42be806d09ee057c074863507ee391c17b80c89b4f43bc0814c698bca06643a18f0d0997132c05386c90a5d212e0cc874300a61e7c7a78797099646721fbc1590e921d3c2be806d037213dc7e282f706023b9c0b18dd1006e1e9c78182fd1de20b7419383c907ee03940c78ed68e7703941fbc08903d6018c03987cd213a1edc85585f70eca18c41b58f011096119447083f71df518d60dc8e8d1c4a0bdc7e240e98e9e1d240ac8dbd0afa01b427b815f02c6377c16e830105fa1cec7448e251d1636dc3d38e950e860c9c1e4818f03323a1407486351e1903a603980e90f9d18d601c803b1d0e44bc74740e9811207ac03180730f9a427485587650c6a18c41b58e931096238407487bb07ee1194747473b82b21d3c3a4857d09ee01b46de8ddf05fa0c0416e81b90f4e058c1e48e4d0b9e1e7c82d873b119703e40c5473b8e921d3c2be83270e76369c72283fb1c851cee3a4874f0afa1d0c0cc87970e76373c76a80370fda03943e790810206156477987cb87fe015426680a70d9a110239dc7490e9e15f419388cb006e0fec7698eef01ca1fb43e7873b0d2a1a646248eec8e77433484091fd02063b7c2ac912f1dd50fee01b805f21ae07ac3e687cf21ca427484090ab0eca0dac3e58ec901121a542fa8c4918d21a6476d873b01ca0fec3db4c699db21cec07285570205232e3a4874f0afa1d346ed8dcd03d631a46eb870b09c2232c34a869918923752465c7490e861d3c36e88cb219a0a348fe82ad1b9640b4029834f014e1b2c1174c699bb6132c2f486bb1baa117c23484630d3237646e986310ab231a2726c7490e9e05642be8e4b80da13dc1f08dde888f111c0394e498f761f3a6efc1b9019136f63a7874902b215f40af81630ad206e41af80bb01b6) (ReplayFast.packedGroup 6 0x2240f587baa32f16e44de516f807a040a8acc1030fea202a8abc4af012101de01e8076a2ab1d2c2b249d99e0627628a4c36511d144be7a58072a24f0af404b50ef86be3fe286cc1e70469435e4c783c3129d42ae17390aaa153207441c50958d921e5a836c1ab03a53bae0c38eea9dff1dd477f501790de432481990cb001e04c2800c5fb0c453fbe3a587450af93ed617691668cb71ddc79046578cb61d1432b4fb18e421ca41404fa98ff604ba7c1c4970d653dfe36780a509b13d960f38ef09e071dc47814f5587f2122a6eac1af1ba93d4e3b98f2080ef024403b81029ea31b1c35e84a09e9f0e6447b4f4d8032001c7bf4f49895211027a0c6c50c413cfe43087ce9e773ec40484f378d9a1e5a119d1310f9a08cc4644f298cfa11fa793c3f31f053c9689c83109e4301b4034853f0af90e3e3b4838e9e3b08f484581369e331c7c1404f158b5e061c0cf4f0f92960f0c4c54f0380da01ac375865a9e0316bc3cb4eff80d601a41ef833907213bf6035806906620e3277dc06d00d63be62fd86589def1f4c4378ef5a29a1132779c6af0d62194a1e9c1ad07a53bc617090308f731ee48c84eef8e961d3c0ff4eed85563bae19c83b49dcf079c771c2ef23213b860948edf8b72157a76dc44f0166464276bc5091dab218c4434ed3804600a40178ff50ac521e626e84ab0916107c89188789da3130c767c401093d3b2605c85cf029d3b1e07281769d8b1dd43d44ec385ca432a760c5a103153afe0d780e7026d3ae62a48eb3881e1d42643c1510291320e2d185e88e670b9c11e472f8e5e1e34399457581ee15d40a74c73836604da621c08b17b307ac81847378b8e1cda5d7c1a11f0a03b40c549cd89ea1aac20784a08e6f1d7c39b85c118e51cde3af8761175e305c39b83df077a2f6239bc75f0e6e1d6c3b0875d182e320c5d787af0f5217342e586d30e021bd41de8bd90672321c2c789cd07660ed414281711d66310c7fd90051d6f23144504eb38192148c75b82a5013a1b3c7594eb7819200ac12583910712442c04d8f8502aa0522759cfb520413ab645f88429d4b01a40644ea391de22ac3094ea18a7e3a7e3bd8750900311f440084809d3b17cc3094395872a418a74dc1b91b613a663ca81a1033e01440534e698bf639a274bc5fd052a1ad274ac5f323721a6a749c33702260d6a748c6d50bea1a6a747c6cf014a0b5a746c429087200c2745c01f23453a267c48f970d323e7246bc8ad11ad3a1e07f834c9d0b086c1ae4e6d886a11f21b3c36700e539a633986209cb31dc48364e57810605b2729c4871fdd393e2dd84d49c9b020c340845f08f9392e371872c9c8f199c3b090029c8b22bc4234e238eee465a70cc5b11379383e2728e0d8dbe229487b4e0b8be61852704c74d06b5381e243869a9c0b121c2c84dfb890e1a826fcc5410b4d37be3ca81a09bdb13f423f4deb806a37a62718fa891cb00d4039910d11c9379637287309bc7421c09741fb83f607f43a84de189c60fe422a916f0921376e06e852e9bb3018c0f387b69baf13941fc863708a93756073886c9ba7079c1034dd182360d726e7c0cf0586029a6e6c0d91bbd372e06c8dc5837603226e1c2f3058237060f782a29b7f31041e28afe9b7b17cc8014dbb8a6a164a6dcc6670c3236de800877e9b6b06e42e381e29b5312b42558e3691e323c434e4da78e2231a63e488f4941b0f0c50648f99efa1132425c0db019a38f20b9c4df1efa114a074c76d01d100361af800d02e5123e157828a82e71d240b98333091d200e01a84ad01211cee31b8452891f0e841c7c7ab01d10d3e02b8128850f193c127417383720fa42e380bb03c504ae3d980e98d261e0200dc1af01ce05d2006c74d0e921d3c0dc816302be05642be84f700da36f43d386351b6203a40468dcd1c8604ac0068deb1b72378c6f7803d05d61a6400d834f06020bdc6f08de503d60acc1c78096803712b42578ded08c637a2006c16302be05643a787490afa36f40dc87a70c6a03a40468dcd0e9a13dc0368db11c8604ac0068569035e039c09887fd213605dc00d803d091e370200dc1af01ce04c43fe87db037213dc0368db106be1e9c0b9873b1b82381479b809707460a1c1f4830100351cee0d780e702621ff4840848f21a23cda247c1af01ce02146dd884b1b890cb617b83e882e706e427b806d1b6205cc6e084ad095e370c2318dbe82e7039c0d780851e6e0e8c1f482dd05ee05cc702848510d905ce09887fd0fb60214047886d05661214705400d837213dc0368db11baa36dc6ed8dcf1b8e00f4072800d1bae0cb404884af02e50cb63ee87f5020615640b9c4631ba50036272869905d612b404887d921ca21d4246848f001a00647e48173052104ae3a687490e9e05642be81b90f4e13dc0368dbd1b62057c31a80e9011a3734721803502560cb439d8c69100600d477e88f9056e3b0a634c03510063bd239dc0350e9a1d243a7857d0f4e390c8aa8ef91dea138438584ad00e6450428543fb806a23e2196c35f1b7a03a4095832d03721d3c3a481590afa13dc036815f0c6a02346e680c9006a1d340dc87a709ee01b46d88e4302b2057c19383c905ba0c0417b83fb1d1a3c0c773873b1de10fee6348e911dea0fec7764c69806a3b1401a8091011e12bc1598ef308c63bda196c74d0e921d3c0ac857d0372))) (q (ReplayFast.packedGroup 6 0x2ab41e28b348f630f1455447838f621e0a977c2ff0765461619191848f071dbc347839987321e0a969c75d25a53ace2068eb2a5db16042c28c76a5d7149c39552e98e821e5a973c3c325cb0f1c56652e38ef21daa970c3c715b14b7e12486589d5b3ab435052dd87862fea96dc5fb0ce2188a96cc40f0802454a96bc4e909ea1cc296ace8d0c414b4e331877ea5a30c7c39a4c81992a15fc64052cf8eee194a966c40709e21282965c74f07694b2623b804f08fd49862009260a58f103407d902f094d4b162db84b909d2157c2a18541094d4b0e3b98750a5831ddc32e52bf9fea157c2b08401022200c295ec4a709d2136295dc8c3115a3a7295cc585178549de1df9276a56f00b40118128a56b0ef458c52b3877a2c7a958cb1b255f0ef4597526fa4de49c61df9270a55b0f0c1df8bc2a5570f0c1df8bc0a5532c641de8b2ca54f0f0c604516d8ee645b2952c3c318394a8e1e18c22a54305c40d0529f878630da94ec3c318814a6e194834ca42b1d4c90a52998a9200c294bc3c318054a561e18c24a5270c7c16d52918b0a2dd2947c1d501914a3620784a6916314747bf4893912622c2943c4f505fe4a1a945c7710cb94a260fe81ef0c454a1e155802f094d39a62188e68a50b17ec33a8652a507199c388528191de1dfa93fceb9094d49f646088d50e1d49ee018834124f3152c3a8527787862f3293ad23702d949ce3339002a4e30f0c5de526f962a49b61de8b28a4d719d4311526980b61362933c43309b149961158626a4c7233c4615261843e189a92fc21f0c5146d68da8614a4bb087c311525b85fe1cba92cc6810cad495e0418166a4ab160c52c525388ce09f2928c69123a1493e18e82daa49b16142bf8b64a49716145124baf8b6a2eba7b4c1c51ed139761108e5c9c4306c47104e1b8362386a4ddc663137521e61fa8878a48f02147615221838e18d27ddc2e91f750d260d98348a42f1b0c90b51ed81b23d128b7c0e522dd449e01f9126a347018c8d14ea18eae3a82265c0d10995374e01c8dd28e77139c39d4dcd85ee37328eac7b523a9474636391d091f7139447d518989ba488282bc03d01213dfe2dd8f7e9d2f1b0c74b4c87836e321a803c66123d90a1e181828693071afc4c14ec183823b024ebc7ab23110e5608b839492af1eac82b44b785f6401a25ac4b512ae12dc35e86c311fd2706029822e927318dc3dc44b792ae12dc25a48dd89f60bfc06444b7878e491c46e8795010e022c04289c112721b14499903d118e220445184b70b2a104c20d892f238224b24e0c8dd0f2a021c04580850d9a1b244f5903d118e220445184b70b2a104c20d89d723822702923c9f50d9224da4abc957096949161e19005877e25e24abc9570d8627b61e183c7124d255e4ab83c3134d25964b289330d7e24da4b2c6cd0d86279a4abc3c3078e255c366892692af0f0c46e808b0112255c35088c71102228c84883c3010e022c2ca8963933617044ca49578be6267a47fc3c7127123761e388dd0d9e0f0c4c448dd8786249a3b5c33907111a7e33f88f6896b23744b2869f249e256c25a89470d9e1b044908963207a17cc461876b13d912d647f924f12b623744b2869f0116021425a887b117e491a47fd24f12b623744b29005128e141447f8956a00b1a7c46e89650e1a1b3c360892112c640f42f988c313db0aec456861491ff170446e89650d3e022c042808912a623fc4a389ed114221fc25a870b248a231480252458d3e23744b29245118e491e81e89630d862484186894493db27b44a9524591fe251c3ca808b010a2204451924691ff254c47f894d010e022c36586c1109a256c4b18531207a231c451859891ff021c0458fd11142231447f808701163f4445088c510fe23744b2869f010a022425b84b508361c2c802c95b200a1afc4b148ff928e1b2c360895b207a258a34fc69f12ca2376364924a8d3f23fc3c6808b010a0224926896324a2491449a88dd0d3e40f435086d312b617bc3b886cd0cea195432987a9048e412427b81c701923ebc0678e6a91bb4944043808b118e228c2ca89530b82255c46e89470d9e492a922d251249a258c04586d5248a3a42928c76b12b6493e366924a8ed7197c3c686610cce24d44b4876b0f014936361924b92420f144a248dd8a0a424438a888111b9491e25b80870116104c20d894d248e157a924c55f0e8e1e02923c5310a82165c4a952459182235438852438fd2000c00988f8a4831d3432c523f8bfa1afc311523d806e3dca91dc333076948e61f98450a46f0534737816ea46b0abc8db523389ea0bfc35787028f733d343dc473383d61cca918c3bf077a2842917c317045d2f8e333866517c548b62d88560a457033c16683249d8303ec76052298bba1432845d08b0269489e0f382ed046948963a884052447181c018522187ea12ac245504983ea4122880c1bf075e0bf4880521f8d82182424a86b2a43b16d43da9094a437486c6008581185d486e2bf8583181548660f6824ea42f0a6c16a45eb8e1a17aa751c81d104526ee3ae85f11d461dfa4dcd2171376160c4dc52178b0a16044e24ee38c6e3b8a90ac7b30f2d484e2dd81a4a42316dc2b2520f8d961d5484f520d8b1e1762905c6e30cad48261af91f4a40b15443a85203a3f247fe38591dd878a0c428dcc1b31f6946b62a98102a347) (q (ReplayFast.packedGroup 6 0x160c5b1493ba86624ec2c18585278a2a8c550905b13f14f16a19893b278a50d482d83c5142150d62c19398a78b50cc2c2893b27892b962c1858515c950ce1c7893b27514c161c79304a52b4a545b8543187be1dd49a4493ba5ee4784092835b127616e44de82210422160c2b0890f1fe924ee092835b0b724e1c1c79431127650baa18c12506b60e3c2dc9387285e0f144d6542f84420844a158ff5084e1592a16c41326d150ae1088221006150a63bc82490c0a116432c53bf8ef64efaa0ac68728292c2e1e18b0aa84f2bdc1e28c36a843020c23e52f5878a4bd29f1c7ad0dd61cb47b3872aa36b0484110835a856b46d446a88ab1182382c15a9406a5774aeca0353198e160b9483752f7a7c6233ca10858525ee4f8c1c7931d26314bdea10858525ed5096191852b0e5d4bde9f1838f25ed508e37885d8a8434e949f1c33323c24f8c9f2541f8b0229aa90dd21b183150762bf8a74a8371b1c80553e3866647849f1838f0b0a506652583c514154f8e19991e127c542be348827c896742bc2595417a36222a2a0acaf1078a309a9a4c33926921daa9c3c02b270d4ffe9ff85d8a8270f0c5bc5347878e4d1aa08c0a124254c5e19988cfa6c64c5a29ec3290ece233a197c53d065e2382469c67d11a53b3602b8ecc95df2bbc5b75263a4c6501aa07c1710b2546d62f9871105620aec8da9406a81b0f0c9c9540b87862a8aa01d403166d502619987b0a80f17cc34e5405878630d2a01c3c715b550061ce8784a7ff13ec4ab53fd82aa05640cf53fb885e4da29fcc4f30bb1457e288915ea7ef3adc34d518780da461a9fac02f0aa14fce33e89d6a7e3197c4eb53ef87c2255c17f90389127156c4498e9ca5e31a3c4eb4df98b72061c6fc52e1890e12ca3d8d2e107861ec2970d2f116612ab69708aaca6370e7c47b5315a62a4c6c59653eda5c22cd298ac3c326294b969728b28a7cf313c1dc802b27cd4fae39a826708f54fa67318460a7cf00bc2a881faa64f01440944687a64e1a1c111882507364f9652089f1878a2802343c9f10d0e088c412839b27c728f41e289fc93e316144f853e189f617629efc0f702954f763b887a893e30ccc4f8868923c2282a4f8c9f106660f148f08a4aa7b7152496153d9878a29029ebc33323c127c6199839d13e14f561118624a7a715243a853d189d2128a498c3c512614f3e840886a845b0484116835aa64f1a2499353cd80aa068a389c5050e254f2e1298658a7930c3438853c7887218929d8c4f3094122d647a88b50c714c9e9d8930527624c5c3438585264d4f161e28b28a75f1ddc9d753b1a7624c729e1c45f08fd4f061218658a77f0e5c83353bd83d21ef4418828aa777095423e537983de4de29d8d3b10b0a4d8a9dcc5fb0c494ede22f92cea76b1de49d752db8d8a4b6a9d9c6c50c514ec634392e6a75f117c32c53ad833e068c06680a69ff714d47fd52018eaa17ec90053ab844a18a2478c8f10efd4ea698e9304a74f302c1e18b56a74b4b9c993d32716512e963b0875d17494e8e9c183b2a743036c832537d8306410a343c43526fa1eac2dc8686a73f13cc251537da6fa0ccc092822306b54df62dc82b926fa16e42b38119272a28929cec5f50daa1a729cdc7610ebe2c1254cc3c515314e665519397878a2caa9cad39114354e4e55783c5166d4e462c18a16a71f4dec1da81b9033d4e362dc8566a6fb10d49be538ba7060ed29c4d38300624e1e0c18c4ea6e74d840c1936126e606040a45385817a17629c1c33f068200c29c0c7610ebe2e5a9bec5b90abe1a249be537f94e2121c527537da63a4da429f93630786160c51f537b833e068c06681e2a57b4af426b537985e60a929bbc2250c491a2634489d6a6eb0bfc3d44ba98ebe1d845d4537386720f7c3ba934907214dc63c687a8a6df031c2ec536d8206420c0e751538d8a454a9b5c4010941492629f8ede8d0f1a1c92453698b724d5a9b3c779049217ec33a865495df0f1c57753658a62157a828c0c3038e4142734c6cb1cd14d8e1e383c315a54d8619c83df07694d7e142935d86720f7c1d952258ee248929adc40109494d663458620a6af04642b353558da61cb29a9c3c318514d461e18c30a69f096c32b534d8d8e1eb4805534b8ef2181c3a85349a0920eca99fc74b0e8e4cfa9a2c5b726894d1e1e28b2ea68b028421e84d8989f0ee462783b4a57f16e495f5343878e2b5a9a0c3391d414cfe125865ca67b1d341d9533b88264ca299cc6010426188a99bc7770ea14cd61cb92e2a6670ce41ed83b2a6631de491252d98d8a4b62997c33907754cb6397932b8cae096c23f53299b6e3a72993c3c515414c9629a8c758a6631d2832c5bb20c94c1e1e39306a64722944384ad187862b42555cb33078a2aaa98ec3c326394c861e28b2ca60b4c145585317a62e2cba61ec3c318794c7e1e38af6a5c70924971531d878e2b7298dc3c715a14c661e28ab0a62f0f145535315965a4c4e1e28aa4a6230f0c617530f8786309a986c3c318354c261429308a6171cf439f8652a61305c419383b8a60f0f0c56a5305878a2ce2981c8bb10e122ce45988eca6030814879c5f10eba43ca97fc3290eca216a97ec3230e692c363ae8b0ca227444c39a52fb8ef20e3297cc5fb0ef24b7a97bcadd25eb0f1c59c52e187864b82979c32301914bc61e38ad4955b) (ReplayFast.packedGroup 6 0x3a0e1738e8285130a2483c44d380c2405a268c4d30f2a1342406c637101a3b8a47cc1ab28e523ae77b903311d6005c00288f89bab021c6ea54c5809a417aa61d1250d0d53063d785b50bd952de0cd82da973b1dc438087a8961f091c32a4a2f973a28bca5b83c307362c3aa5fc6eb1cb219c47b3872ca97b4f8c72c54bb8c424ce474654b7945e52dc2e385cd010649d2a5cc0db21d552de0ee8a2ea21f1bc488754b585f2372aa59c083028205aa9bbc33d06761de477d85fb28523a349bb937aa96305147f754af8716094c1c854ada6f6515aa55c139071952a618d86ef0e5d529e3a3874901f952269c180310216060c2a59488a94b032c05354a38bfe10b431054a18c02084c120833b03fd527e3a687450715527612081fea937426c3e754998c9a1d42a4bc7790cb1525630082170c454a2694482aaa92706d40c55491834a0684076834ea91f0164094548d867a062a9c5c03103064e2aa45c5490821522609d80fca7a71dec9e94a9b877a2a6aa43c119231d49e63bb9278a90b060c08781a29d3f4dec74f548385e60a9a74fc5471d3d520617982f90d6951fe0de81489ab701046ad42a983de0aa2a3ec33306b151ee0de80f3028d51e60df818aa8ef100401854758262003c464547381c604c2a38ca390b0a28d2a37c699051951b6206849ea8d70e341c494378386052288dc74f0e9a50da7ddc18f032205ba7bcc0e51ef2446c7dd54558bfa1b144c186b903de515286fd0df070d31762d78c5c98eb152c07e4c5d8a9e06149d885a698b7316c63a8c5ca8d31d2477d9382a8cf066c1ad546582b203f2a31c77926f61d42a30c2f50ca9517e7b48164a8bb0e34a2dc0f70ea151669bd8388a8af1dec93c54558d721ba415154538c461d342ff860106b651460878030a8970cd419b8030a6f70cec9bd50f180aa43c2a20c1c502d94dee19e803098870bbc621504da09a4deaa1dc1850b4d506e749835b066a00c2a06c12506b94fbe72b8a4a82ff05fc08581d503394f9e3bd854b067a1d429c4c5b91fea00c40888560a24b16d48925387834a068c0ea818aa0cf1dec833528f814a393a939c11706b949863a78388a487019492152158b6a48528f5c0ef01e21d428dac0bd018a078a8a8c1db251d41360dd819e9eeb16ec7ba4e1b83d6386a5d7d10b019202645d74f298bfa1b0c14d86b51e52061c3d383b69e533ca4361829b014a087c16c502181320b5a794c29b0bfa1b0c35c86b509ea498424f4e57947a160451f4a5b94b616045344523872e395a0efc52303bd2e8627b847e94e3298c2c08a708a470ce434387af26ba0f7c762931d05fe50320efc6870b6a148c3da85210bda1a1c3da941b0e8641340eb81df0e7a148436393070b964544794818f2041148e5d085229c8f0f145244ba18d0e41a48da86870b8e1ebc2da91eb174231664fe858113fd2e869c38ba10be6298a5d0d273169231645d082051c8d4e1e2c083c7142d49ce3af8a1514ca081493951b586664c7434391b50f5e16d428d85ed0b96077c794818d06b20d6c135826d0422120423f842500da4e228e5c4bd0f2d41a68e1944a8a47148c1c793a89e530ed46279441077118368fb81668a471a1c28d833323961d642da87af0b8e17b40ee85230c1a3ca4505460d86664c743ac876927de41a43a8943b004e00a43064f29a3964e1c3ac83330a464c143b48f2927cd4e1e1e28a4a8a474c149c386870e8e148c9f3542f8eae16d4a17544fa1d215f2a26d1f7033d2e1e3318667170d512e2da842f0a3621342b385430f5e16d4a24c5ed032a40ac268543f850a50faa23c1870b4d511615e83faa8871d1c2af5441804e36c2a1fc4830d4150f60ee85eca81b5034a1dc7af0b6a144ca1cc5ed0b96442aa1bc411270550d62f9869aa867149c23f51cb824a1a1c3ab85b50f5e1e5c8e586d0a81b009c1524a9f87862a7a979ce590cf64bcc1f08fe4a5e71bac72c85cb0e5e0f849795403a81a500aa17c6d10fcd5056a158356a81314d42998c0ca7832bfc1028b8ea5770a1495d537583ba36d2828c18120a141363438187209a009c627504d830e0ed41dc904d0b7e170c6d850698f6641a298ec3e3262f06041da530787c21bcc3d451eb83ba44ca62dc5350a72316a794c7590ea21a1c8f580270052019c036860d0a363ca215ac6610daa0ad28f5c1810d0e4fbc8f585130f5e16d40c685ec8a4706043d787470aa200a4202840d0a46238e1f093750765148e2da851309a2026c47145138a46144c06453058b821a1a97bc5b90ac11a1e4ec8687282931562c18a6c9277160c62a468792761a1c4ec940892771a1c4ec930712753ade092919693b33adc98b89d89d6f3adc4ec92f706820cfc3a4874f0b723c842b0855f0246109c0184eb7a60a3adc98289d9066650d275bc3c70786160c56745958d363adc2ca5305871e4c744ec833326094dce3bb87512447181491153638c0e4f024ecc9d928664d8a9b2c45f0c0a19625d4c41326c92766a1b943325ee233c2dc8125137a159c20989bb23c204941ad820106b216e4a19938726e62ea4a17826d1b7227624efc42b0ac927664ec89dea86f50cc1c78b7b28660e3c97b812506b616e44f09387285d50cea19858312764e1c97b87570b720f1c9e289bd0a7e416c091855f1202489420989bb14094f161e18ace9547))))) (q (q (q (ReplayFast.packedGroup 6 0xef451c833306b6564498e810f028e1a0422f8fef259d56469988a41077a28e4199958b14fa17cc9f28a832b122a1433389d9072628b43b0900304020d6c0929590aa03026416d465d8f924f94541865d2b1629f436986f525062a049f9c3090c293ad63ab8eb493b3276434f8a84881b10342cf84a693b319744ec8a810dea180c35a8a41077a28e414d89f093b32764971ca39077a29024ecd2e30ec2276451652e3a7e64b8c50d53f387862902971d58b14fa17cc9f28a830cce540441249d987be4b8a32ec65d0d9e562c53e86c127e6276451c53f38cba1b3c1e08a008cbb197452e878d2b2e2a1446993f2ab2f562c53e865d14ba4f94541866727e6565c540916d8c0645b2acbd58b14fa294432e8a5d0b9e505c53b516d88be1bd48b6559194ba4fcea0f93f315095626a00933194820f0c50d465d94a21e3499885310e9614fc2a095911436197454086c32b11197653b8a6b2b1629f4243865d0da6565ca1a465dab1629f42f98a7714d61dc43d481c70bb2394c27b889f0cba14f41248a2cab2f231c4518e52ab234cc49f2958b12220494ac85595852e0ee2ac8c5410a7e1d3c3a587950f1a159c1ad835900b656447fa86f5042a1b42ac8c7710f52071c12991930bb14cc63ca879127ca2a0cac58a7d1222563cac88a85084e10dc9988a1b289648940898560a66310dc21384130f224cc43338a2d0ec20f1c9948a010d862a02998c91126624e22ac9c6f50ca556463c68834ab1f1e542af558d8d0209fa9f2c9110cf652f436493e4ab1717ec33a958727c956261e38a00ab0f087cac2c6cd0c4552fe2db843b0abd52b6a5680308ce31eb437586710d8a52fc39554b589f652d21ccc76f0731560e13d827d01060e82ac0c7710dea1952998c02f00564dec998557f8a8e51b2abec75529e6133436687ee9b9306bc0d48dc8aa6b1c34a9a43a587da0b8c1d25139a27244c2abdc53f0ef605042be536d81c606ac9b652d78b724b5aa52c049294955e6029919ca82f14d42f9841b0c26121ca0b47198e3248ca8b4c82321c2207441d9168aaef1b2c3145575897e55ce028919caae30e4c1d3556f85fe52e2ab6c793033d55ae35f9358aad30fb49f7556785da08ea930c74724c1559631995289e6b02240438f34aac71ddc9b19365006124e6273893891f315bc47c556189f61c0aaafc685247d5576124827aaab716dc2b3480d89ce2032aacc4e703ce20361f9880caaaf07ac273880caaab31a438a555383a2206441e555181ce04c2a40c5fd0d7e5202aa7c0e702ed5206a40918caa9b07ec151554b89e6168c767554989e63b3aaa3c1ab00e155161df8206aa8707ec8255139a2720c3aaa0c2ed119154fe1fc84e3089d4dae274936aaa7b07140a6553b907e23f2a9cc089010e3942a9bc61d2a2520a60f482af10513e9e7188e2b1f4e38ba280ce351c4a389c71685011c5d441e0d59107025d54d616f8312aa67219c3f14f4581a63d123d9c7b30bd951fe079947eaa63012c094552f81a6078aa96c4f1080e1182a95c6311dce20ac45e8668aa533f2c22795278026549600c9030aa4710049d85323a6461b6aa6ec6bf29b949ae2fd926aaa431e3416a4fbf892e3efaa8fc0eb029554760a0816caa371d7473f55199e4a01caa8bc05b233608baa8ac4dd0a15544e02d822e8edb1db43c3551181064f0aa87c527090154360929062881f1d2c2d3840f2761542e279849eaa1328042c289fcaa0f316450548d78e1e235c309550589561c3aa81c30905014b5e7fa855e8dcf4b5c37386b2a1c7149487155018402400a2a5c54b0af95256327847c8c2b17cc45788c5292a185293ed27d0d3553fe02d9476a37b12fc8de54fd8f661e027eec6370c623f72a7dc2e10f7153e6455888f0c320d2c2ad54f7853e0a4c34354f5836a036c85b54f383321e5aa78c3110a162234420549b806e03940bb949b00e553be26f856f1d7953b606b8067038e462aa75c4071892390c3018460a9d30bec06454e789c60fe422654e581ca06a40bb54e3895e280a0fec2a7054607f43594697806e1a5aa70c1af0261537e1f98559083d441635f868b2209535e37a94d6a4bb1b0c34585fd24b953762fe86b4a9b71b9439654d980da01ac38786d30daa4a2c4d050d78dca1ad277fd0d7071e24442c1891c92ef3bfc4bb54d780da01ac92c54d38c062792965c187259524c61c7891129a616143a394d71262262c82d8908a9af24442c189b9204a243a498c91129a616143bb83c312ba252c481893126d1261e1de8986a9ab0f0c4b34fe98e92061c7f454d392ce0f0ca68c38f135925de1df8976a99f1abc25049e1a12a1a1a4e2c9bb1225266634a870292ab10d48a94931882610d44dd8958922325544cc891113c2271403680690ee615f43a791e7126124461cd891098d331a43bf54cd8d023c0aa64c41309fa11e26ecc0391bb214da4f0c9e1299224424f0c911071e27842b489b9299701a4033811902d553261cd895593320f0c4aa54c79c9201ca7a7c6931e9d52a63d68ec4a92b501c100828505a9455636691550c4d279636189e49def137c77b51f985ca47e2a23c67b29514c1e3d693069eeb02947ba54298b5e511a812c5b920494a1e3409428a3831abc94350ad8d9a525283cc5ab2381321e0758c868467018c1194e0f8116383a80bc0612159) (q (ReplayFast.packedGroup 6 0x36646c494e71b1536662ac94df083e0fd46c84d59a9be3cfc0394d1199fa12a42618d11197e32f465d85dd09be404ca734d11806e01cc3e688691a22539c6c985dd09ba3b5a688cd911b32177426f8ed699fb01543aa87571a4232ac01b80730f9a21a4a7385f717a2348a63bc7930e8215e481b91f72a5a169a5e8c4c308810dae3778083198200dc03987cd10d203fc0b38bd118f615e46ca847d08fe539c264836b1b352f4607f959e91bf15e4a9647c388c611a46c64363840e03fca824207810604fc07f873d0e8207745e895892b3a081c2be813b02b235cc65a803700e61f3443494e71aea13cc3e184f3019a46f41b184788f871f0c8a84849a9ce12b479d47c38f26068c39e87430f16168c47193868bef539c1f88401089a137c6cc43638f9a21a4a7380ff01920d8c6ba836b8f261d543ab84011d9e11042d193cc86c71e4c39e87430f160d8c26181a30b46238c839436390d2539c6ba420781fe2f44a59958901061bbc27b857902d6081c2ac855706d600dc03987cd0faa1fec41f83631b1a342c231947318f2367c0578d850f4e37346d192031ad50d8e01b80730f9a42743fd90e500be110c232826104da09cc6848d471a66358c071947329c204cc63c836303ce0b840548d1106d235f4a63919123ea1e9c2fb8d591b1e237c8fe86990f850dae66084651971081e63b803718ee03fc5e8845f296604fc37787550eae1d6403987cf0fa6420440e88970b122e943bf88ef11560dac5a88b55165204145a79007078a0054103436b810603fc5e8857902d61d5c22f94b318ee01cc3e988970b122e94377877f11da21243e790810f9a1fec67e80e3026631e41b54cfd9a1609b41a58cfc98f306cca39436b86520dac071810298ef020c07f8bd10af205ac09f86ef1982329c232846904c209b413980e3197232fc6578cad196631dc3fb8a9298ef079c17087550eae1d64413883d046a0d9465b87a719861c2c6328b55040a0c425e8c7570eb2566c0ee875317a21d642c2924d078630625e8c75916b60f0c60749cf8e02195209fc7930f161e4409f80830d22475429389db08fe1cac03694b49373059c13b8168827f1bbc5e880830d2231dc660803700e61f343fd813f18f24bf43a987570192565c4dc89cea5fb069c0db94731a1531e63c5879106361cb417f8303060a35746a782811b0a0d240ac8d0a827f1bbc0418691198200dc03987d5107e31dc5e8870501fe1e2c3c881671a4e01a409f80c9063635ac39688fd060a361209fc0ff02ce04fcacf4bd18d224bf2377c6ef2b12197c5e88bd32b32569c63c55bb8eaa1d4c3ab8c6cab4f56ec06180bb2b12197c3c587912b4d56eeac4865f17a6566463c92fd0bae565eac49597019156d68858ff70bd9566632f87552b7656f4acc95b5150e56fe3328a8aab7b1614adb866314f956ee3aa875714c2198c52f55b9944a081454655b78b0a29faadac6672b17198c5474c978b0a2a0a636cc6718de19846364c798eaa1d4cac58a970cc22a325e9d5890eaa1cfc39e87570e82117c32986590afa092418181c509f6051c00f802d0192020423f847d22be11025e8c6ef0cbe1cfc39e8c7917a2117c123865897a31bbc63c87530eb22f445e98c3d17112f4eac4865f0eaa1d645e995a10b0a325cad9d35116f9325e33385c7192d2f4e3a1878b0eae1e443ac959906361cb417f8305076656cc5e983bf16a156ce2c295aba6a62dd25e8c6ef18f22f44ad555af87862e7aad5cc792b56198432f87430f161d4c3c887592b5e2ce45c7831b0e5a0bfc18283b3077a2c92ad7cc792b561984ad755b1907e0f0c18955af8cbe1e2c3a9879107863104ad6c31b0de61cb2ad5c7530eaa1d64ad4d29f170552ce1cb94b297a303fc041959d2b12197c331866517a216142e380bb0eaa1e2c3c895a897a3197c3aa87430f161d5c3c887592b422d3c18d872d05fe0c141d983bf17a156a664995a78636443c39655a58af2059a63cc65f0dde020c63d8c78ab431d543ab95a12b4719943338c62ab431d543ab8c6b98ca198c635559d827e06ec0b352fd8f161e4429592fc98f7116c276847e98f3020c377958901fe31ec2bc808318f2562639e874100d201b42be55058f26069263dd15102cd31e632f80ff0e7a1d042be847f027e13b48a88793034a541406446ef8ea61bbc60c875907862d9263bc78b0f22146439584f908fd2c3e18d824505011bbe07f87930eaa1bbc587808318ee05bc0b38397289931de3aa959d161e161463b866703ba4bb263bc1dd18f52c3e536866714e51bbeace85850cbe56843778a6b121e5662377c1dd0cbe1d5439f873d18ee244433181d503b631e4ac485190dde2c3c06455a18b0a03fc3c989db283e020cacfd56d02de059c1cb91f6ab3b1d5c3ac959b96920f0c5fe55998f261e2c3c8852723aa44ac4ed55978f161e4405e8519205156462958734ab171d4c54846ef8dde52e2ac4c78b0f22444c39586ed22a1541606880cb08fd4f963c9878b0a524f660f085eca6630114a6f52e38ef20e422cac4870b293f4e36186030d693c267cd8f0906ca3f4a478c5f50daa199447849f18daa541474849d98c061bd435a465d8cba2a0437a93d91402534c971465d948227c4ac48a852b1629f49f28a830cce27649988393145a1d843bf85f32006080447a8a410cba) (ReplayFast.packedGroup 6 0x3b728b3d1671c4957163cf900aa8f71b7471951ffa8f647fc8fc55c387da38d28ffd47b05ca47faa3dc62f05ca1c2c26f8837114e1b7a880ce3105ca24e4716910126eb094c71951019c620b943858e2b007201cc7bec7d5107e0c441e283129deb0b9449c8e2d1b6b098471946dd834e3bd471487d102b200b407080f501e64dd40a68e271c6215a40d88e35189a36d471c87a7017602f44258e4107d21c2c2e385cf07464e3c2dd849f1c76539c43588712192426c452888702f61b7424390fe9deb069c0d481ad1c4e38d4a3d91f702b615a42bc8da51c7220c486490dd1de920c68808e2f10623df4716830104a609647158e3107d207a415783a305153df68fb8579220238bc71c947b02b636942b48f7d2aaf1e9c7204f7daaae1cec0048f7ca6eb51ec71381a7035206c40a68e291c6a03649ba91ecab833b8c71c55bd84ee38caad5c15b1c6555a638387091c7a38c417b88f2aaa718dc1f984e708a94d261df828aa0d746dc1f681ad2aa53f3e04c81a49f571eb4064910f09da1cc27bcc3230e6a035c1414f618eea1eb41ef87a90dca4d22204c1c708113d6e96e8b469e870efc5de4f39877a30c2788cadd077a2b2a782c6c9063e41fa770cc270b0a300a588c40b07820f1458844098c9e10242eb952c9d7715c42bb906a9d4f48641414e9999660fb465b4e11877a2af2701cacd15a6161456e4abbaa12282a291d37b227d10263d685d70c9e0c0c27c8461005e093c0e281bb0a461022519c5391be9102e1e183c7077e2aea204c0b90bae193c27c830308c200bc12781bb03823a640e2878306be1024011802d0d223d8c2058e030e6a47448ce907f05aa094c5194e038e3e0c7c0538de78b76133a519c691034e1cd42358ee11d6a379c7534a0fa46228cc1e18a0e9bcf379c7088f431e0a56f47e74de79bce55a475d4de79bce3de47d5923d1c05379e79c923d1bcd3a9e7538f111eb63de47b0440b8172175c32784f906061184017824f0eea06ec0e08e99038a3d8c2059153004656ac12894af06620b5c11755ab8172175c32784f906061184017824f0eea06ec0e08e992b5556f601d911c9d9756f476584af1c7956f625884ab1c7556ae327830309f21184017824f0d223d8cad5871f04b61202ad5c409004600b4348873508d60a0c1b683931cc63b84ab64e998d921b1c74c4ed59daa5452ad3c3f323f5567e26f9228ab3b1384223559b9b46365431b8d4eab33016c2204bd180aa1d543ab8bd0ab2f12aca8a8699110a21dc2464bd188022f42a8ac4ab2a29466e3aa87570042466aac9c2ef0fc9365eac986310c66365aac9cd510c5e3522ac4c0431949440e881850aaa0b21b42698017089953861009216a9bf06ec0f144c18982166caa454c788c61882a59c5b503ba276a7b6c16f1eda059aa07c24905014fde1c99062a70f16d43f35311886a0ae297cc45f25f1395e62c83c51cad4c3e3d6851d0d8e1caa6fac48727ee16426d7c6cf201536b63a4874d0ca536ae6d68df51b560abc6d74df585660adc6fa524184be1962700c749248137ce71586111c6d36b66d68df3057a380297ec7710c06564a96fc6cb0c41499610d92728a7b14e4243853d11861a6a901c5fd005a0a6c1a089e501260ee427a8189093d45f6366843f24c941fe10d82d4a0271e4c3c585ec9e7f106c74e4f3b8e1a349a78aca850a0a295a406c80d16ad3b5e3a98a9699fb1cfc39e845f25bd2df63c5879122f929ee843813291372e1c5be86651701203620d8b4688b7116c2be46efa2d619522abc0e3026508e60f3823886d713ec3594207a646114a021ccfd01fe1bbc02185590aae0dac2c2880d040e171c32e8a7e840f010c67e86ef0ab2081c07f855706d629ec1df8a36901b010c67e86ef0ab2081c07f855706d616143aa889b101a29b253dc78b0e7a1d0c471931d0b0a1e4c535890f0b9656d244dc7550b8e203453e436b840e1e4c3aa873d0e861e2c3a98a8d123a29d41b58a910be2184c454889b077e28ec76b81bb11c6173c2ea8fc514f6503c0d14ed791361d4cab68f1502e2164c53d4d9380e6362e8bb94e69a230f0c52542078eb21d5450b8207143933f602187570eb22854021875717a70f0c51e480d8696546a2fbc305037652e22e2d07f0c250dae3408bd286c7171406442078eb21d4c51283630d02081a1b1c7590ea628945e982079376287a0e6c1e7027f0b848c84109998202d61368cb4808703fc041820702de0d8c1b5826d016a00dc0218cac816b020c09f820701fe059c0b7839706c60dac130826d04e602d434081cd08f21d543ab80551a22110467e81090bba364c65f8f7d0bed0426041813f040e03fc0b3816f072e0d8c1b5826104da09cc05a868102121d4c3c9878b0bda1d644068d89a6222dea406c7550eb2203463bd30f16e520363ac89bb2b5507363c9878b0bda31da084c7930f1617b407f8167082631dc23c40b581a211a423780b5008a042205accb91a3e351c6b18d8905c224e491e8d8f016a35f2084c559039a32ec69a80730f9e42041a58108839b156406883f3039a12a425f841f1b16217c039886929ce32f20e6ced700e632ac6578cad1966079c4068cc3016a13bc65b852f035a0fb42ed81cd0b0e226440d4ed78f9a1f4c43488971d7a161c26d85db0a5d3666434885e9b171f343e7886910c2))) (q (ReplayFast.packedGroup 6 0xbe4718870d07fa07ac1738e371c5637cc02382af2bce42a41055617ac2e5866ade8e3f08e2119c71e88711c71585eade8e3f1c5a3904b0b83fd2a55585eade8e3f0e1257b2a95ce2b1be654aab0ac2731c65584e27c80d300ce0bfc6e251d38c6618c471c91d31c81383617d8e2f01120bd471883031c82018416e84e10e163832ae7c1b300c20d9478e90cb21b6438400a823c9e3b003c0088f1ca07f1c2c16e830105fa38b471795cf1c5642ac81f95e698871394621560f835606b471283811c6948a63278e390c7e38fc05e80b9017648a46d280d701a6460c71e8e291c621c3416f82af06222104446959ea45307a4100864f1c7218fc71f862b017a00e40398de90f9a1f3c3ea8e3b21ca48a440e883f1c620b7c15791fd04160c4434a8df30e1a100471e84b9094148a606e8e3d2452137c2708e390c9e3902914c0d91c52037471e80390c5602249148e3902e615a4b0982e92c1d516e07a945aac27017c7f588c91c4a06a40d68e271c6a0e048fb522981b238a406e8e3d007201cc31587cd0fae427444696131c5a193c3218e411c7e1c1c914561383d20b9c8c8561181aa369401c80d91c52037471e80bb03565844716961309ba137c75d8e3b1c72093ca96835f0ad201cc8438134ac27036471480d51b4a06ac044805f22621f3486e88c92b92583e175960e9d77331426e84df1c7638e475d952cac2302240d582e71fd63ed4270960faaae38d211bc2df055e08dc145560d90d2577c41788211c7218ac229560b9c7a035c997560989c238f2b03ce3304a638aab02c3fd1c5551d64438883216a51d28c1c067230557fe0d682e31191572604482e9219556ae03c95c928b30564719517185c20b9c71891711c5d01e60ab80791c7a56ac71a846b1c72139caea83051c8101e60ad814100d2137c26e84e11c7238ec72084072a5a57fc3bc864f00f25162ae4c16f06ea572471656038162212c06c84df09ba13847188e391c7639042ba952cab9336940a0835f09b633140b7837906de0dcc71a95ab1c7a137c71c913527d21f343159604ab57050409c813d2b56035c7b655ab828204f4034835f09b63314ad58da502de0dd41bc836f1c5a580c71c93e90c56118cae45605a13a559ab01c0b309b6139c72080c905fe38bc0f59601a18e08d2affc4e11c8201fc7af55fd9c660dd47165207880a481aafdc06b198a44c40398e2b006607b401d8031080a38daafcc1c5029157de27d8e40abeb034caf9d1311b4957c601c8de8abdf138472055e9802a08d2752c2e31c69058e0b18e3290e3034c03395e9002600641fc8e3b2bde21c427a8ea50c6638b41818dc49d4b034c03384df08a615a42b78e25036e055ca3f8ea5296a3d7c71383031c6238d40d88ef11c5957a6af495ef9c8247fcaf655e981a6137c438844f089a18cc2b78e2d1c4a0c0c0db84fb1d4921c6069806710e241ec27d95e8abdb38c4af5c2711c6557a60dd80c905ba0bfc1818e2f1c5a07ac31991909deb47fc71f95bd1dea36922cec2ff09ea1abc91984a109461eb4017859d212a0a92af3c2af062157961ba8e32a60718bc6f991fb260619a2af1d3e91c71578609e838aabbf0dc47194bd981122f627fcce2f23ea389a29bc23b1ff242740018536ab9f5764ae755dd8c6e139c86490e1089e576e00c8ee2abb30bbc49c55d79c6e4dae25c936aabab137ca768e3cab9b168c62448598c6242ac41588592ba21a5434c8e3b2b9a3122ae9c70905c2018c0f280110032001c0f58e2f05fa0a9415582ad075e0c44713883b219243748fd80731c72369403682fd09ee071ca768db11c7a034c2709319035238a2ae8c7090c620b8436c46db8e1218c417090310112021c0088e2f1c4e3e1c8c883af05fa0ab441582a710b21a5436d503185c2018c81890f720de07940f588a5055a38bc36d91f320961a541d58c4eab2718c41b39592ab9b069c058823109fa57444258e2903525732ae8c4f100da1c2431882e11b6238bc0f590ab1f0e20ac84e82af10b21f3471586db0d2a4b3425c8e37225a573e6d283fd84d638ca118c7090c6202c40d382e11c7a47fc71c806d09e2101c1fe95cf1c6a08c46d88e2f215620ac446885923021b6c25486950941573e0d895cd8b46389a1fec40709e21c242f484a709521a5428583fd114a222a118ce3d23fe38e4203806d0612197c31880b1034e0b841188cc50b46389c0d481af1c5238942bc859f0b3654b4ae68149029a007c1af94630476180c415840f111a12a48c055cd81a6056414055cb90b21b7a5e7ce2901be06b47af8e3486cf000c00883668aeb18ac0dd84f700da193c71682e10e023e840648e3d01a636945e785751c752f3e04584dd0fc915d60698da50c9e38b431581bb198a1e9c71a85751c4a2f3c1b295c99c6e559c842912c8aeb117c315857506be431cab355c7836638942bc947f02ae4cbe89a8da4979f0ffc3278e25179e4ec464186950d5e1e9c2804bcf8c9e38b4036863d1c7e52d471882e1095212e471e870d0f4e38d40d9806d0c9e38b420081bb09e6331471a8bcf1c4e168c64184a72b8e1be48b380c901a636925e7ce350c9e38b420081bb198a05c4ae485792b8e15d49d886e30d5e38bc99783a9179d57268b384671b49571e322806d080210cc217845f0aea518c07b859f0aa115d60a7857501ea) (q (ReplayFast.packedGroup 6 0x18c04380f701ea3a9466287eb2a4a137c26e8e391c7615e476e952caa4b1f4c0798e270362021c75286511c5a018c3f580251de2136cb0580c8a1df1c0c355c6ab0f421d42419ce4101e6389c0d886511c5a018c0438ea51066590486590c921de15a42bc8e390c6e549422a50efac8200b47098e391c661944716863700c603cc71380871d4a06c486590dd219243bca9e815b2c563692877c6511c5a18dc0798e27010e3a940d890eeac8303d407984e709ca38e471d9637989a54b2419c7710c5639040798e2703620f243288e2d00c603dc07a8ea5005633143a886032be238bc0f583a910660a4434c8e3b17b258a601680251de2136c27084a122be38f2419c0871d4a038441990cd2146445c0be84e709ca163c71c8c491c7557c61da82aa8ca3579432854998072452a9a7c4e704c63694880825d0f7e18bc71f465181ee03d40158cc5049e4d3c71c86498c9219443a8534f998a03dc07a802b049e191c7208443293206d46d284f309da38ec71e934f2201526666280f701ea00ac12786471c82009477880c92932369413180d71c79526666280f701ea00ac12786471c82139c31580f31c4e021c75287bf004a3bc406481a91c52212c6e591009d4b00ac66282dd2c6e526472095f1049e3a9471280f501ee191a752cea51c7202bc07096292c7b15bc098562985ba00acb1b95f1049e18ac7528e3901662014439856f08a557c6b1b90bd1c620b8cb14534f9c72093c128862b269e38acaf88da49d4b3a94b1b8cc52c7a38eca2b94991c81515e016802b050e193c355833d28ad5266a4c9636ac7b58dcb1e9629067a3a94b1b802d198a0bc41748e411c5e193c3569457a8ae587ab1fc3af1c4d58f62418ea52c6e0b74016801f004a00ac7788cc5049e0a1c3018f9f0c86194472089830d761b043618e3f05e20b941518e351c624e0cab488f304a2096c3a88e3d1c5636947fa80391daa110471b4ea5ac6e3a94720949985ca588a752c4fb2c6e0b74012802b1de2032475282ab1c5e0b7c71894992452581aa4cc3230e053a9616e80251de20324b1b802d003e00ac66293832c7a191c127870306460f7c7528e308c8f191ca4c563d805a009400f938301f61e9c1da56379c5a58be176934b9c6a0bbcaab517185de390477884ef22e14cfe19d933f2695586627084e71c7a23cc71c43d79c5206ac1af8e311de201bc06f8e3306e238d4b0c83ed07ae214c86e825323a5570e0d5800500e156760d980610f9a003c46482ed05c6588c716506d807237ce1288e2a979f138417890ca907b21cc71b85dd0ffe38e403284df2b3e0fcc382870b089e390431592330f4e38bc71a8089035a0fb4aff881303a51ffe71b85dd0ffe11b45e78da51c8200ec385959c8fff101c278806d0bba13f47788e3f09021c348ca850f09c212a472092cd139a17a441e86950d5e1a9438e859f1c5638bc3ff961f0df2020406447ff809a1c340368cc50aee3a7ca62902d0ea20a1c19b822f1c5a0ab40f587fe979f17740e484fd00da0c2423684651b4a037c71b912d0fa620645e78f5f2b86074a46fc4fd1c763b2c26e8508907b01b441e846d039213f418488de907b072427e806d061220f446fcbcf2c5d20f671f820100da119c71b8df3107a38d40408f5e907b1c342ee84fd07da23f441d883d108222e440c888d0cd241b4287862b1c4a237c765562f839213f41848da501be3d7cae1907489f313e477882f923054d3e13a934ea8df0baca3744d389a61132af5c4e1035601842ee870728ea1432883c3652116559a778cef12c5e3692778cef11c5a57ac71e81c71c6a07147128365037638a40e083f70bba441c1f695ecac5701cc004844eabd758ac718962f2bd63692b15d6371c7e58bc6d28ef11c5a069c170846b08e238e471b863307e654a4b15882b10e60714228963b8ade3892b1cc365244d58deb179635ab7a3692b19d0872269564e1779592ac6307ec155562f9de238b40d381c5038e3894b16cfb51c6958ae0598ef11c5a18cc11d81c5038e38941b28e349d630aac25383a31d613bc6719825f04c23bc471f431385ca0c4ab14d5df1c69589e402887308a53bc60e281c7037638947788e28ac4b48e471b5623a17a38c2b10cdb51c7d3bc685e96211c82369471a81a7018638c4171913906be3bc289ccda51c6a0fb417193751c5600e489c82ad055e38bc0fa882f10420a9471c862b0d5e37a471d56219b4a38d485e8e310e1223f441d937521ba474e8988e2aa17b09647194ef187da42f41eb43138e120c4a42cc06d019236c418082f71c5e38b4718808903d6474c42c8ef0ac3f13e4230561185d6390416f8e3124525842b0dc0b305ba01ac1fc961b0c56208412792191c5e00ac71582df007238c403987cd10d211342b4961d1c4a58447af561d8386053ab0dcde90072581ab0cc2e305e238c472080dd09de45aab0bc0d91bfd584e035837f0ea2101407b8ff50aa14c0e26e912987ea1232854c30309f21c0a438ce3707e64c0a131c25b04c638c48ff8e3e82c7058c0dac25f1c65058eb0b806710e238f40b18e2f05fe3e820b1d61710e238f40698067036a030c0b18fe2836b38b427781b5297121c6b0c96171c5a56f471f80d300ce21c471c84f92c2638bc85480c9036b37fc0dc81b51c4a38d48948e26a153585c71695bd1c7e) (ReplayFast.packedGroup 6 0x38940708569026515d609b8e311d4a00b466284610c563b7411d8e4110561c2cae543d386020f4a280c2311c4a038409742f58462389407081b3025d04de1188e2500c23a94070802d0a020bd417b82f31c5a38d471781b3011204dc86545018462389475280e1004a3bc4064918301b2369471481ab025e405c244d033000636ca1e9c0251de203241188e2501c200b466281ab035e38a471381631f4a03e46d2864908c215a453d913482c3058471883d307b342f471643d389ee0f620b0c2311c4a06cc75280e1005a0584716836509ee0f4a0b0c4f7198a058471380f901f619242448e3b011200b40158461106615a427285011c820d7c143448982c2389c07d80f9005a00ac66284f1091238b432484610ad214041af82871c66390413082531c7e38ac38495cd0d2a3d1a280c2311c4a06cc75280e110ae31ca244c4f107b308c471281b31d4a0384016836507a704dc42983d8826f42d4870813723ca1cca0b0c2311c4a06cc1e4828501c205c4320817d0b1e208c0b08e3b18921a54280416181c208c471281b30c8205f475280890b1e13dc4118e2d06ca07ac01683d308c215a486d8ebf091205821e9c62b18861ccc72088270aea21541e98e28904702241428171104620ce1188e250366018475290cb21ba38cc12f825323a63692411c231005a00ac26d8823050e193c19e8c7508c1208e26d8e4109ca38eca758e430e9a3132320c2311c4a06cc04480611d4a202c85190dd216a1fac31d8e2d0c820c0c72084e11c7a118c2358e370dc344b46d2464189b608c4712802d004a00ac77880c90c82193c72084e12c151906127846106be15a475f463b901643840f583d586ca08d2118c02d0c76390441982312a7a38e2118c2310c76390417c8e31060638b40798e27060a38d417f8e2f075207ac3208ea50dc246443198e331c7e09dc6d2882302b244d471487cd07da213c1ea4823846218ec72083031c5a1b8417f8e2f03d63a9405d82f91c6246443198e3f060a38d47d18e3306be03cc71383a91de205341368e2b10520fb42e381e31c511b86118863b1c820c0c716806301e6389c1828e3505fe38bc1d481eb0c82031c0438ea501c200b441190e1219a426c865829102fa138c34a86e0906708c431d8e41060638b417f8e2f03d60c1471a80c701e6389c07b80f51d4a33143158edd1c72386c88c91908c7708c431d8e3105e60bd47178e2d1066208c5ec862b21552f664198823046218ec71882f51c5a0bcc71781eb2b8208c407980f5018e00b46268460906703cc71382310c7638c417b8e3505e638bc1d482f51c5a07ac32080c71d4a038401690cd21360a440be86950d321b862c784a71c7518ee31d8e2d0dc2369402f80f31c4e08c41808e3505f638bc07082472c823882370c0f31c4e08c431d8e2d060238d417d8e2f075238d40b18e2907da20a412a8e2a8d5b18dc7b296048ca3452cac9803b1c7e119471b463b9d4a007c0158ef10c76138427396411c7a38e4315857908c611ac2348e371b4a38fc384912d2a561f343ea909d107e22ec11d83110cd20d7c156860f029a38cc1cd822e8c77018c320823101e6389c04380f701ea3a9401690f7107e41ec31d8e350ca236940b18e2911fa1c243858e3f08ea38f2328c64100c603cc71380871d4a432c11880c7005a1944aee8e388ca315e4230862b0fc918ee06380bb05fa38bc0f58ee30c7638e2320c231018e02ec0798e2701ee03d4752802d004a02c40d481b11c5238d47af8163060239046d28e2d0c7624e471c463b9de2331442c85791c7e1904230423181ee03d401680251de233143288e2d10660324aed8e410c7638eca948e390dc238a406d96171c621ab42bc84610462190471f46ad804a3bc441980c90dc238a442595db1c82585c718870b09c21ab471a86511c5a03cc71380872ad240c2370d5291c7218ec71d95db1c82194437084e12c8258a471e860308d25602370c0f31c4e06a4ab4863b1c76576c72088330ca238b403180871d4a0384016802b0fd643dc85188a517b21b8471786951d6155a6a948e390c7638ec07980f50c5658daa94d5db1c82194471680f31c4e3a9431b84e72a5118eeaed8e410ca238b40798e271d4a139431d8e390c6e54a67078e29035254a2707c1631272369231dd5db1c82139477888330d5a38d43288e2d00c603cc71380f701ea3a940168cc52be2118431587710ea2180c31d8e3f2ad2383c36f81a9119a38a487096172322574c71855f181e603d462655db8d5a54963d38e34a1df0dcc719483389b61ab471a8ea5106638cc1b986dc9067136c3288e2d00c603cc71380871d4a43dc865907b219213ec720883309e238e431b95db09b6113a419c0f31c4e021c75284db0ca238b403184fb1c82432c8648e3b09ee38e431b83f9089d1e8627b8e388d5b20cc27d9525214620cc0798e270792194471680f701ea00ac66286ad0c563b7471c8e1b0f4238ba70dc1b11d4a038401681eb07522f64855817d09c6208c2c78e3b219a129c34a82908f431bd4af846ad805a20cc0798e270ca238b403180f501ee009477880c921de0f24070802b0d5a57c47108e2e8d5b018c66286950f421d443568e1b1c5d43be662953d1c72137c71e90ef09c638ea877d0ef0a4a1b949d8553d8af2587aa92c83301e6389c0d886511c5a)))) (q (q (ReplayFast.packedGroup 6 0x13ac13e805d0606193c018915f2c3e07e40fb957f258503ee6d280fb2a4a02c403581379f6a38b207dcef101f604ce17c918c81f738a46d28e3101f6136c77880c9026638b43d383d71b4a03ec89c4133a292549207dc303060a38b48a48e3480c3331401681331c72058471380f901f6018426d84e709c6390471d85a30d56129a030c489026e39040c484550462389475280e100c238a40d5886c80c304cc71c81371c82058c6d282311c4a3a9403084550912062413187e8826f04cc71c81371c5a18dc22a82311c4a3a940be81ab1c1e38a2244c455026e38b40998e3904623894752848909f2390431b95cf1c6a0bdc17e8e311c5e40fc8558e3d105621cc6eb95531c76403c71b44f988aa04dc71682311c4a3a94070830505fe38d471781b306ca45e2244c455026e38b40b08e270462389475280e10b4638ec04584891c820c1471a81b322c912260b08e270b4638ec2c78455026e38b40998e390462389475286372b9e378471a869905fa38ba1d4d6351c7d04de1188e25026638e42b78137046238941808e3503660bec71780891d4a0ea209bc1611c4e03ec07c82311c4a3a94070802b198a115409b8e410c8e0624127835f21b6098e0d99524826f04dc1318da5026638e485e910088ab04cc71c82312c75098e09982631c7104de0998e39046238940128ef11c7a3e842768e29019206ac06b8da50ade04da0c4c1611c4e00b40158089011638bc0c48e3a87a718dc0be418989ea1abc1558189094d0ea6070886c82fb3f2ca93845482c305f41e98e4102c238b41188e25035e021c0998e391d4a03840128ef105f20ea406480dd1c7a137c27c901687530f4cafb417d846238940b08e2d02fa0d9471a83d32aad05f6718817d02c238b40998e39046238940128ef1075238d432084db09be5754064884b1b4a23a471443a982fa05847168641026638e41188e25004a3bc426d84df019238f406b884b1b4a4524714417d87a639040b08e2d046238940d781331c723a94070802d018e0c1417f8e351c5e0d941d4863b0c8205f4271858f1c761bf425343d3826638e427381611c5a08c471281af010e018475290f720f60f4c71886ad1dc6369400390a487a708c471281611c5a38cc0998e3909ce06bc752808700c243dc83d863704ca3b9c715416182c20f4c1188e25035e021c0998e391d4a12247208e3304c2097c71f8da50c5e1efa244c087046238940d78ea502c20f4c0998e3901c200ac181824f06be12221e9c1331c7208c4712802500563bc426d84e709be390471e83032972463412780c901ae0f5c6d2416182e208c409983d31b6a05821e9c64b1c7a0f4c18082311c4a06bc0998e3901c2009477884ef0192582c3e687fb2c79192e1e982311c4a06bc04381331c723a949a7955687a70f4cb104641826638e41188e25010e06bc0708ea5091315bc86d43d382e204cc71c82311c4a0094778865f02c20c0c1e984db09be032471e884b2c16037406b8e290f9a38c43fd8a7906be44e21e9c62b046238940d78087026638e47528e3304be1efc6d24161a94e36b4329874b01f904ce1188e2500c23a9466284890c5605840998e2d0c9e190c7208e3f07a6389c04381af21ee229485e8e310e121b7a1e9c0f901f61922099c3d31b4a1224315813306be08c471283650c8238d40d78e2723ea191671790c7215519061e98da502c212243158ea506ce1f921e9c1330462389432081b5091205841188e2502c638a40d5862b198a38cc138826b04ee38c47158e3f1eca1b6c0438e411c4e192c322905482c305846d28133046238941e986419c6a0d940dac1b51c590f4e0b08da509b60094778808101920c14720846b2c11058689a84db026608c471281611c7a13742708e3b1c820f4c71684f986ca54920b0c4db01c202c41188e250f9a1fec098856900de12240998ef108d238fc27c8e3102c214a4b0185d902ce463c4eb865d0afe160c53341618faa20fc3e6909d09b6122409980251de203243208e2d0c9e0c04a748e411c6a38bc18983cb02c11906244862b026608c471280251de20d948558e351b6238ba27cc2311c4a00947788640891308c471280e1005a13dc230856909f238f42358da5091202c409890870a0119067b380dd1c6a45ac1b28e2c891313dc27c8e3d08d636942348e3f046238940128ef1091206ac0d98e291c6a212c7af88591c8113e627b813306be08c47128ea5004a13f427c8da50c8202c40d581b3035e38a471a8e271b9a38c48fa8e2f0e66119471b912d0fae2234419850b0952320c76548338e16555a411c03b1daa142c71d84a919051cce6d28e3f226a1c343ea883f23ba54d2320c02d09ee118411884f91b4a15a471280e10aeb58cc09844f9805a13dc23085690462389475280e102c611b42338e291c7e38dc0d585dd2bd604c4720880509f2223471887ff11bd122601684f708c215a409bc2311c4a3a940708131091221b2099c4f7026640cc3e98137265d1406231840da25a38da1e9c231005633142708e41050e515c19e95cd081a03f209bc133100a22340b1846b08ce38a471e8e370bba237c41e8e31026e13e4af742f580e6001c11a4133846238940168ef1198a0bd471a8501016206ac0d78e291c4e03e407d83d31c5a04cc23085751dba38f44258e4108d2216471f41338462) (q (ReplayFast.packedGroup 6 0x36940b1824d1c5a0b8449c402982c6093471682e100f2369402f80291c8218dc273893500e900a671282631c7a058c1268e2d05c201e46d283091de20d0c32f863329f63fc471d80fb0c8a55bc91986af00521c6c8e893b084c7110c0b1824d1c5a0b8403c8da51de257641d484df1c821ee431586331c7e118471782ff019201a471282630bd6022c71d8691246517ae02f913688c3093471680791b4a57647209525049a38b40f5808909be01e46d2816305c2017c89b84df00f236940b1824d1c5a0b84b0083f7836638940b1824d1c5a0b841af947a849b0fdc1818e4102c6118471e83011c6a01e46d280611de23bd471c81f90c56117c126814f1c4a06cc706446187ee0bec71783031c82058c03c8da51b6a38fc38493751c563d1c18986950d3220ec71d90dd26d610321fbc3f71c7a01ac778918a87ef01ac0b18ef11b6a38fc06484f71c7247fcafb431385be579a0b1ce3102c60c4a11cc4fd1d963b541fa80730daa1f3443a848c82c70f640b18ef10c6218cc7208e39036b0be48c3416380f236940b1806900d601b47128e2d1c7206d411c897306ca38d471982651c5600e403987cd07ee555a11cc16300f236940358e2d06be08e471582651c6508e611c8039218106d60b181b500da01ac32f87a70cad06d603c8da500d638b40348e3505da12220b1c3d902c6390477881b5227638bc855909d07fb1f34144c079265d06d617780791b4a136c3dc87a082c73bc4813415b8af2389203cd5ed07fa056c720806700f238f406b8ef108c213ac0648e2b036a56f471f870905ba058c714863103ce46447c390e1055e20ec71788fd05fa38d20add5bd00ce01e471e80d71de2118427580c90612058c714806106060bfc1828e2d1c5e38d41f683fd1c5609ec7d3882905120d7c1b28e2502b6051a230c0791c7a035c0b18e2900ce3bc471c84610bd6390427780c906060bfc1828e2d1c5e38d485590e1107648d4b0245eb9c7201e471e95bd1c7e1c241fe847110e1118606b95bd1c7e019c77886330c5e38b4720830321d501e60da95bd1c7e1c340308ef10bd63894230863b1c721904420888d232a15e40a78079029119060b18e2900c223f471a8e3302b6439a31dc2e109be18cc8ca88872192438439245eb85c256f471f81631c5206ac2f58e3909be55922f5c4610c76058c71481ab2b7a38fc38680670102119c2f584e109ba390471d8f5f0ffe38d4a9d888a8bd70b8403185ea8c77058c71481ab05c2018cade8e3f011602b40088e3b080e13c48ca888728ea43842b491e3232111860b185dd1c51115626f8e5a875338e471684fb1c8257648ff83a883f342f427b806b00be3bc4718845508c215e4712913521ba18ec0fc80c88c770c0417d83031c6a38bc72081b301122f3a22ac3ff1c6e00ec2038e3b09ee01cc76a870d0e1638fc720830308a915c6b07835f1c620184aef8e3507da38cc1ba837706da3894afd95c31bc507e62b88e311c6604d61298e2b0faa20fc3e690e500c218ec71a81351c4a0dd446881f9035a38a209ac7cd21ca18ec71a82531c561f5441f87fb017a33140d981f906be0ddc1b681350ad215bcaf141f9817607e412788211d7638bc42592351c5118ee05d82531c563bc41b8824f1042079411b8e2e8ae344c4b0344f980c23bc42b4856f1c4a0e040a743f7a13a21a4771801923f5003671b803b09fa01bc4198ed51c7612043eb888d0f9a1fec1708cc52a5a11942b48e37107a38a42bc85711c4a122471a883309f204d40988e33001a0fdc9618c832b9a1a9cae244f9816206bc4118e26891338940d9916688ab1f5c44687cd10ea13742328e371b5200ec76a83f52302123438289991c810f5e2fe8626868738fc1898e311c660d0c714827704da369471580391ee654920c4c1ad03110d0e06d871709de0f5c2448e2f0f9a439422a8e2d06060d0a244c1631b4a01cc01d846f1c6d11560308ef1213a42ac7d1862b06be1f4471283651c6a0c1438186951d050f5e0b18da501b61c5c2778ef105fe55bc6ff806d1c4a38e42b7913522ee539c71d92330d5e18ac9b5962486873bc4035863f29d2095c3818e2f1c561a548fe4313ac2a38fa118c579029107e602f8821243238bc715808905d2429a0fbc6c305b5058623484631c6e369403680611de238b48b881611c8204cc140912d0f9a42743d38e3503ee38a4ab78e2f1f460d7c1b287d11c4907de0308ef1035a459c2bc8f6e82c3058471d808b00da38b48b88da508c638dc01d846909d613f477884e503ee0324479884b050201cc3288e2921ba06b40d581a91c6a38947138373106107de71f8e2d0c6213940458da500763bc405d88591c6a08c471782f3050244b432887cd03664274712823b06be1b720b0c06d1c5a45c46d284631c6e00ec2348e3f02c2390431881f703f238c41798e2f0463430485541f99c7e369489687090faa20fc8ee831283ef118c71b803b08d238fc0368ef111e6457c71892cd00e61a543e688a72ba10586203806d22e2118c71b8da509d601847788cc502c250ac89687cd21ca42740fb915f093e4b344e686950d5e38bc0f590ab1f460a44315835f0746587c2a38773258640b41a141f79b4a118c71b912d0f9a427418282ff1c6a38bc8558fa30c560d94a9e8e2483130fb40e94161880e01b4099846308d2) (ReplayFast.packedGroup 6 0x38ac0f3800d017600a412687cd213a08d41af90e502c638c411b8e2f23220064712823923ea08cc0d78e26849b04dc71580792be504de0b18e31005201e46d28239026e0a243e687d7213a22341268e392bb2555a126c00d003238940d58e29109606bc7138029017a02dc03c8da500c233147d2824d1c6e20cc411424d80b60ffc01881e5205a46442bb862b1ec508e600c8e2500f236940448087015238bc71392092111058e01480191c4a003403c8da501b238a40d5908906be056c04480871ff1056e00c8e25001a036471481ab026f01e42f58da48053006471280791b4a38d40d981372c4601e46d2805f0032389471a81b302b6432c87088c90f9a00a4716836505e900a601480191c4a38d40d980791b4a017c0ad88c90f9a058c71b8239006600e4715823b83da003405d80b700f23694030824f0c5600c4a3b83ff1c763fc471c42398032389471a81b300f2369402f815b11921f3411c415b803238d403c8da502b61224716415b801a38d40ad8e29109601e46d280031c66098471f870d00e61f5441f916082b701e46d280031ee500a671a802902b638b211cc07900e63692118c12f210e44c20adc15b001e000c1af80191c4a06cc03c8da51bc601ca0b1c0790dc1056e00c8e25036601e46d2805f11921f3420680191c4a06cc03c8da5001a02dc0308cc51c660db41bb8135293238aa09ac1ed240d00a600c8e251c6a06cc03c8fb51b49006609a815b1c5a058c00c82ed07be38d200cc15b1c5a0ff484e813506be3e8c717800d0032058c014877b0462036471480791b4a017c70e82351c56004413288c90ed606a4b1f4231801a006406e8e3d0052137c1fb416382b638b41fe909d026a0d7c7d18e2f003201e46d28dc31c563874913934a82b7579409ac01907b200a41fb83fd10d2003400c80d901ba38f4014856900f2369403084df0e76539c2298e411c7618ac3198e3f0e3238bc17392430dba3da200cc02907ee38c409a8e2d05c200a42b482890f9a21a484e815b0752464400c845082b700a42b482890f9a21a471881351c5a0b8403c800d213a018471e80df09be113400c823506be1f44719413580520fdc03c8da5235e00a47188569001a01e46d2806110d238cc468825301be539c7158e3b226204d431584532472139c71b8e4126d648a43578e2e80530184778814f2bfa056c0148e3900c23bc40a4800d00f2058c1d481db01bd058e0ad8e3105c201e46d280291c720184778814f029256ac3dc415b80c23bc40a7815b21de38d20adc0291c720184778814f029256ac1af80791b4a056c71682ed1c3a38ac118863302c508c600680791b4a0bb406c8e29035a14da0b1c2691c7d056e0308ef12bca053a014c0611de2053c0a495ab06be003405e80791b4a33140148e3d10960374714816f1c620dd41b9837906de38b471a93e905c2056a014c0611de2053c0a495ab06be003405e80791b4a33140148e3101b238a40b7825906e60de41b78e2d1c6a4fa4176815b835a18ac29b40758b0616145fe402980f213f40308ef102920034184945901bd00360148e3909ee00a471c8163049a38b41b3800d1c4a06cc71a80751de201b47af8e4110b238fc1188e3d0e1636c471782e105121f5441f95e71c6609b4715400d801a08c471e8075005238e40368163049a38b417080791b4a0184778814f06be0a243e6909d1f4608d411d8e2f000e18aca968f63019238ec71b82ff04723902006c0291c72117c0ad8e35046238f403a80291c7201b403c8da502c609347168ef11ebe390442c91351c7e119400643f78af238e20adc367005238e40d9815a86cf01d40148e3900da058c1268e2d05c201e46d280611de2110c71783f71c6e00ec896914b06ce1f3404580110c56427471d952d046a13c41af8db11c6a0d947198e25028e1f44ad243f7888638bc03a80291c7201b40b1824d1c5a0b8403c8da500be3bc41fb90cb011638ec27880c905fe3904230862b06cd11860148e39049a38b423289350c6238fa221c07502c6093471682e100f2369402f808921960fde03c91731b4908c603a80291c7201b40b1824d1c5a0b8403c8da500be3bc4275823101920bfc717808907ee432c86e850087ef08c40148e3900da13ac77880c9060a38d417f8e2f00ea093471681b1035a0fdc7138e291f464214ae34263835638a2118ce41005238e403a8163049a38b417080791b4a11a48b98e3f119a1c2431886de80eb00a471c806d02c6093471682e100f2369477884db00ea122471a8db11c5e098c71e82311c82118c71b803b00e611a43e68e3f213a0f4e31890aa84c7058c1268e2d05c201e46d28075091238d40148e3900da13847af8e408463058c1268e2d05c201e46d28075091238d40148e3900da3d7a03ac0291c7201847788231005238e40308ef12b5615e40a7402980c23bc413180b1005201d42b481492b56053a131c24d1c5a098c71e83a902c60b8403c87b91b490ea631b83a880eb00a403483d309c601d471d43d384c638f40b1824d1c5a0b840be83d3075318cc1a18e4080eb098c71e8ef1216e098c71e8163049a38b417080791b4a24e4720834305fe18cc71790ab1056427443987cd229a1142014c24d1c5a01e46d28e25005218ac03a8e410ade54941b29567104e427481987cd18e60014039407580f2))) (q (ReplayFast.packedGroup 6 0x4ac5bb8a210b0a2d4a510cacb16c2416c5104acb871e2e34095858316ed2af618484fd0e2927862d789e0955b1b2475a4aa19b5e1a1a53dc68f263527ce36286832b2125862408f6308fd11564398454927313dc82c42f5886e158a095c2f5171a04ac17a8769171917ae34585ea85eb17045b685c716c214e43af8939155a0bd43bf88ef113a164c0b88a7b16a61d5c2d887e70b9617344b08b35077a2c8455089f303412a8604c82cb01920f841db4a7b8b8e16045b049c39b4e1dfa17acb8b05ea199c4e14a7788622976345925e940f1d5479b49f383ba28824e1c07916fd19263ab86489273149c49c497387ca3b1249cc5b50f6a17b43da896112721a4445349398d922ab2479c85910420eca475c1e7057a00fc8b448df8eea51aa46bc5af030e4eb2468c6030c0e0aaa466c6852b0d22c62189152914f44ac39a48a58b6e157a449c57d01d6513a445c2a103fd21c61ef840a90db1b1431148598602093a42bc5f109f1214e360900a909f1a4c427858510a62b3242ac11713e5214e42785850bb62aec97383bd15424f5c55e484f909e2ac42ed8e0315760ef49eb8aca909f176c1e18e0290970efc56543d78d7e0f5a41ec75d18d21c3a419c041083e54cc048415b82b61d2c7df46db80ca1b6a07dc0fb0ca920c62dc81a4904f137c47548238356073a3ffc74d067a0cec7468f408fd310c4abb47e589e6451a3e8c3011f8d1f16090810f244519fe1aa834e873319fc1cc47bf81a63a6a3dccfb921062a4a3d0c0e50d2d1dbe06280b90e4e14ba3b5c1a100a2067a39dc24120cd1cce20d88928e4b03c494c422993a608a411d47198dca1b863b987ad0f511b7e35c82d909ea3b4236ec6c11f0519de33b94bc8db7569c27387c48db30e6c93946ad838e3962355c9d30c491946361829b05b11936282870e8c971b1c3da8ffe8c931ed48ec43fd82420ff2323c6c9043a4a4a322c1212289190637287a88c771eb4ad645eba9764ce44e98e8d275515de3b787868ae31ba47404537a8960d6a280ce090c4913e620d861289e310f490843f78bf619cc9e343a98752171c3af8761174e1d6c3d787a907ee303226ac31d04f912ce22f848984924962230c31f0d924752221c45f1df1103610d957087b31b3c16d43a987520f6460d876117660f0c5b3839514ed0ff6113914487b3171c38086ff07b10fde1ef83bd17ad0f663d785cd0b6a1d7c4e195b487531d7c3ae8c8b0b8e31c21c1c4e920f90deeadb8a6086f313cc6e24019803239c472f82af1cd50dbe1b78a85283a299a1bbc1c127f10dce19c948c86df0dbca0f8a5c86df161492a4367949a29442c28a56868719842f888d68627121c2598e5285eb2e143328b8a851314fca5f4263866e043c8ad424d885e556a11dc6cd0c4d08e63fa8102846f039c8cf4235882622c2119c125119d07e6a26816482c7007c08793ac82c31b0c14d86b882b7125c29d4137816e4e8406d94ff09a904d636086cf0d0d04be367928e81f71d343a2838880f31b3410f926a80c30c146ef403380ce4e22014c4c326b5006600c8faf056e3dea00cc2bd05663dda007c78f0349003617c8f06800b00140198e2d001a38d41719622801b00cc71690bd00320d7c0198e2d00f2369401480050166003471880df05ca0b7c0078e411c5e38e41a188212c36197c315864d1c763c9c77995d6803300cc71680191c4a01e46d28029000a00340308ef1025e38c416f82e31c5e38d40fa913501f61f348d48e26825f00cc716800500323894006812f1c5e58446f9412f825e38d40198e2d0032389403c8da5005200340308ef103ea03ec713906d223904be0198e2d0032389403c8da5000a02cc057906d00e61f34ace8fa881f70ebc8f9818b0b5e3f3a019d62f000900a6002800d01b238c41718e3505be38bc1728e4105c238b4059800f1c7200a43e684f92c1900a600680d91c6200141708e2d2bea581a007c00505c638d416f8e2f05ca39041708e2d2bbe20ba002c019001a01e46d28005001e212c27080291c8238b42449524801f001403c812f001a037c714800f1c720584b0380791b4a04bc71880fb001a02ec77891310f9a1f54872883f026a38bc91a80331c6904d63ea883f0f9a229c0978e3101f600140078e39104220bc31586431c8238fc3848311055a412434a86d8825f001405880191c4a003405d80791b4a3bc406e96191c7a39040148e2d0f4e58b207dc00506be03ec71680b10032389403c90891b4903ee00680791b4a00a471e884b01ba15c47144029801e38e403c8da509c2390432781f8801f0064712800d00f2137c2738e3d109603ec7204005803238940028263000a0a243ea883f0f9a21a400c8e25035e389c01481371c5a003c0ad8e31001a212c097837b0706058c71c81351c5608cc71781f5075e47cc0fb90fa846720cc1894135801a212c00c8e25016e0184662813529de38da0b1c00d1096006471281af1c4e01e46d28cc503f23e94324412f801a001414487cd21ca006471281af1c4e00a409b8e2d001e056c71880bb1de247d47179607006707a411b4005805204dc716800f0032389403c8da500be42940198005007600e480b8e371c560d7c11d400f8032389400680bb00f236947788089010e02a4001800f1c5e389c03983af0f9a1fec503812e826f01e46d28ef1026e) (q (ReplayFast.packedGroup 6 0x26ea4a7c0bf1212243c2c2858112220f0c2e3894e92df01ac03390ae87b302941ec496b886233124b3c68108f9250e332806d00ce26eca649554927b197c3338efb138d242605f89090cb60e6ca6a49318f5e4f72487c39b0cb524261cf865a9207240c033806903ba059c05f83c3022e24f2481c911120625c47a9896f071e16144ba49039222160c1c789748cb702fc4848931121a196c1e186a71205196e3c28931123a242448689430cb6243c3af8413086a244c4dd8917299a535c48d89190cce4ca232dc5b11c1e196c9888413138a245a4a1c909126224347a989311212243405f8eff024a250a498d4cb017e24247a281170e29242605f8785126224244b3891d022e51f44c349318b0a24c448885c70b02243a498c585126224424a1d47d120b0ef4482493180d2019c0ee816c92130f0c05f47158786252a353c1250ac61d3c1ac40bf921202fc3c289ac817f02fc345899d0d4e26a44a189a10cca17c438a8067121201ac10082791262184c20983090eba01b423c84fd2aa924c63ae86a7135219946db47158d4e26a4332951a817f1a9c4d489431342199448480bf016e01b4035806712620a041008309064a087c4ce9007115623546f6871492871a9c4d48909017e02dc036806b00d2019c34086571c021b4c1408309064a01e44ce88f7135a250c97d896a9287199c3b089c28d4f1a9c4d0867900d601b432b890900ce0a0438f847e92632424035806704fd249636489b48d4f1a44498890900d6019c13f8281063e2494036806b0d4d249649294d10cc62674111898e916b17c445a4931926225ac4c589771285262e484806900d60e1c3d18efc92635344484806b00ce24c432f866304fe0a044ce831f0446264a498c7a712121a4403580691e112426498839b121124c64d28911131626a4a6689a100da019c498868d135a1a4423e84131376267421a8f9e934b262c7bd89a8932724944c7c3c71285262e7c389ad13161dcc2e38f211221262e4c78f87135a3e0c3af877f11ea1f2447780670b061604488898b121217041cb839b132625ac4a18539065223842f78fa7134a53642f985f509fa26744d086731c493e9ea6b89a10be226747d2c43519893e1e3b487ab01d23e1a7c1c66513421dc47c14f219e423e7e2c2898a9f0f1a4c1cf839d29fa3bfa7c1c06d00d6197c3338ef913393dee29380670d2238927bbc74f0a9e3dbe15083b89ecb01649e64f558d860a6c4d183b70e861d343cb879d13c93d1e3a883b12a993d16033806902d53d0635986b905fe553279bc2fd1c053c9636a8e5f9cbe1c3a786c75723d615745bf4aeb8ee64c1c3d686e10e561cb41f1918c95cf0f7c3204ae595ca2bac2c08ae6804b00b401293f71cba55c2269d0fb05a90dfe1bf81411dc6584a009d5050026134a72ac085011639522cfc59f09e651b2783c3b303153bd6b1381309de73fd42b24ef1a7a652b2773c53917fd3b7676e85d8884715640228422973b1ebc5ce4ee38ea2153e2a7854d00612fbe5dd8c4107962fba76ec7af0f513b560d58fb89d971384385850c9d7f06ec2f64ebb8bea1b546fa48298eba1b54478951b1052270a478c75d11e107860b084f513c9037e18494e080fb01f40f080de9bbb14b43984c8998c23264644857f18dd0b9e1b291b705c62db441d428d83d60b9c1464dc79b9237740d58dc69d630a6c8d94ea78b022992752c4f5299d3a0e0d9836521160f52740c087212d39c6792912c9cbf12ac34d4e5b8eae3f02515c10b03391efe02784408d770e0442c46a79fce3f747cd449b945228c42c08a2a82b705c43df86bb02b61cfc35385af1e19056e0b8806701a61efc2d7849b00c206e40ad86b50d861f1c9d6815d0b8254ba57fc3c527dd2bee2b78f9495ef2bec57f866115ed1aee2d785a70e961e9c35d449b8936169c7af874b0d751efe2d780d300ce1efc24d85bf0b4e3d7c3a586dd0d661b0c3e393ad02ba46d2725d4b50f51390e04482df219539063ca878d287938fe3d694da9c7b1d3c2a18545285643d271dc0a50d9e4af271cc4f51d9d38de14c860b293938d61f28b9c9c6719ec7254e3182820e5c89f4e2f8cf62e32716c6f51f3d38ae27a849e9c5342b496a4e2788d2531a712c06d08fd38862f4946d0af9386e107821d0061383e29f91ce9c1b06cc88342e985da0ba47c44e09862e45ea701c7490e861d3cb184dff81ea58726f9c74d0e921d3c0fd90fb229e195208ec3c302550436086811d0061378e0d481ce9543214c5504de18352526a1eac2ed07a933f63408cfc9bbf06ec7f146e78d7a1b9a0efc60f03bd2e365c68e589baf138c7aa4dc589564c0a53bc6cf14ed1efe03387be9b6b137c75e43a98bb60ea2320c7ad0c8136ce32790a896230ab45884da981ba00324efc5b713bd369e1cd92649b4b180cac04cc58bfa55aa645c1f32a6d31d6ad095ba98e7055c7a24c718eee4d92634c4e92379310e3489424981b1af486b471d8d7e1c725ecc0852a712f5e0de9072979f019ca624bb3867a51725d3c4e126312e3678193e2971716cc89945a58b4a4b1a5c2cea705010dde2d1837696ff015c82f4b77835e55425b6d0b521c257a47b541bf837e36c25b0c5a320552d4e17f86af21252cd6091811124452c862d986cb0a3610c42674acb8fa23962510c5b9023244f2095c38f171a) (ReplayFast.packedGroup 6 0x20426a43d189124a1c124877900f602047e08389071a0f941e850e3877e2cc2244c45d0dfe122286dcbb328d5435e12493b4a18f1c9499b45498a9241b285ec337217914863da85210b6617b285ec1dd1f0a487432594a528bd42de0928e3d245942be08b839b02d142a605285bb0341429e71e85608df316d40ee819f17ae05a237bc6f70df2032284bc339262d07f637286bd03fa190248fc6e50d7a1c6432087490e8a247c1da508b8e323bf2453cf67114d1c5655687570b721c527f0c6e50e5507f60fe891a9faf55843d448bf915222fca034fd5a7b2032273bc56500d215142a18227042a00c273ac5d5019139ce73b8e75095a12ac7394e759faa12c473a4e779cee3f842578fd6922324440d150898bae062a843c1190b721ebc0ee81a50bda43c49c65085824a51f255ecabd1efd2e761f28b9c83ab090c777416b82de05ac0ea814e83f309bc0fc5083824a4fda062c0c50e0541f62dc902502320774760819e9f9716d46dc437f8b9a3f2a00ec01d06fd3dde00e8f769e1b00747864ef3803a3bca46ec01d11b93b8e00e8ee28a9f00742a74aeb803a2baa778c01d1de12dfe00e8b7e9c7b007471e4e4b803a392a70dc01d1c35382600e8e08821b00740864e29803a38a259ac01d166917de00e85f6837f00740df48a7803a229a83dc01d23091aae00e86aa8fff00743ff4537803a14da114c01d04510de600e83788e4b00743925073803a488a836c01d26e51f1600e87c48cef007433b4571803a15c282fc01d216d415600e9206a07f0074a7f4133803a04ca030c01d00c1148e00e85229f5700747d54363803a0d8a818c01d28c5274e00e89d2a053007493d4671803a19c2813c01d2901406600e92d6a02f0074ab1500b803a55ba7ffc01d27453fe600e94f49fef00748874ff5803a52d22f5c01d0bd53fce00e938a9fe30074a444fef803a45427f3c01d22353f9600e94529fc70074a3b4e9f803a3a7a7eec01d27113f2e00e92f29f8f0074a254513803a144a7e2c01d28353f0600e937a975f00745d74fb5803a457a7d7c01d28553ea600e93829f4f00749124fa1803a4afa746c01d1d193a6e00e8e9a9f3f007489d4dcb803a372a6d8c01d1b61373600e8dcc864300741904f87803a3f127c1c01d22153dee00e8fe49ecf00747d04e5d803a39727afc01d1ebd3d4e00e8f669e8b00748d04f21803a4632787c01d2051086600e8218819300740644f09803a3fda018c01d00613c0e00e8ff49dff0a6c48d4efd8dca279414d874d1c2e0ddc1dc4efb8d922e32775c7ad0eea0f7c77594230f513b963ac864a9cdb09a43984e498d9e427a71fc18726c138c630493da9c4b0ce41ef8e309bdb250c4f24db9803a1ebca1c4db7a032214c0ef4a2b8402382a4f7c28506123a3a4f4c73909f1278e00e87ad1b5e0c7c747873f0e7a1b1c37286410dce0a5487187309393080436c49c78d9e029416c49c58f924fcc38849ad849236920fec2fd03fa167caa1491b9c2e246c60649a9890e3a524d2c01d0d7a1b943d6872b12321acc7b387450c81268618f8918933b00747b38ec493274fc4a0b498f80564fd24c5c29b267a05824c3d2cb285125de3a7942892eb25d41d78fbe92eb1b0424b87a70d6d25c610080ff228925be20d834292bb0f7c99a495992861d424a7c1e51c91252e2d5840f12870074772493d8dea534a495c01d2829247e1bb86b2923b0f8437e87a892371824a8549198d7a38fa48bc6c30f2d244e0c18a2a9223524c0d2442b88562292487c01d02425142486c7b525d524260758148920b516c0a4490387e6107a034c06906b5240609290f50e9e158a41ed0f50e9e158238ad1bf0d0d0e7e36186b481831d5c2d887e6817f16ac8ae406d8daa4f22035c4df0899009e332802680d31d3c2b24067843643d200ec01d0d0202fa00ec06d00ce11fc1cf806d00d201ac05f80c10ee219647f794d71df6195c369806709fa1c5400e89c9138e24f423e870f082623544558e9c803b007403680670ebe2464489847d0cce4cea05fc0bf003a245a060c0bf003a1a447818916817f20f405f8693018120f605f839f93ae030600e891c817f030400e80bf0d16244a05fc75d017e03041cf87150cca1dfc47a87c900da019c23f84fd1fe6199400e806b00ce244c480925d043e246413e8309004d0e7e1cf80c1003a1a44489883d086a24442c2890c907b01b403394328e2b007448d439f80da019c348847c8183198c2f892d311de22ac060839e8cb704949c6439f803a01b4033891b0d2243e423e40c1817e4b4c47788ab0be2198c00e806d00ce401c309820108260304184830d08f213f441e86d51202246490b890481831d744a1401d8cb60e5c00e40278eba009a05bc6d50255009e36a89c2803b253c32d80bf07361c5400e806d016e196c136806708fa240c100839b073e253c4878413004e03048124027817e535405f8761004e24246dc83c312b1009e4f78db913c5007600e865b073602dc013894f121e08bc36487ad1d6a3c3a487c65b073609b4787806d00ce39b2484c9bb13d103063a5874700da01ac8ba40b7816e247c18f896e816f24244a780bf018202dc036806900ce243c787811927f616e489e816703ba14bc23f86811295247e05f894f078a24ac812874f21ea0f0c48f494b878625744ac894b285a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376c21484391f821dd48c09187072244fc3c6824104be09646219179a2f24e4a438c5730721148e012852307be461429183df07ce0f9432f85d5019202041b8831d0815148e01285c710e210e42148fc10eea4604a578522a3031d540a289d30ae64b0a291c0252232462c8a385c710e210e421485231f821dd41c8825f04b209048c3878d2302310e62182d4a30341248c04871804a29748c5911910e246828d4c37b0cca325a6edd1a107ce0f9432f95770baa032404083711bb612021b8c28306e209f28d0d1470eea197c8d081450bd61e343658fd70af2410423b51a1a28e1dd432f918d044a52bc3a68fc125be115ca45919f8b9e4e7a8c6c6250c521d343c69186a31700943d685d70baa460c06489f3864627ca88cd1190049461e3ba8391048a3f5a296d07b0a5a46928c2c21f0815460e1f286f3295146069ae840aa2f319945554eed886a16c4776450184461402776c65f1dda45e42af517ba39e3bb48bcc5430a8a438a823c435010620042ff8543208d45ae32f86250c521d2c2ff86010f2a04342b24a5d8d9a29728b3c65f0e9a0cf47468624992f325c53251478ef61d5432f85fd0d7e48fc38e8bdf2b0e4ce47a0d0e3207e415420183391e81446632f92f8a1c708941098030964310c428d8b210e3a312423b508381e2523a776c6250c521d2cac745018cbe189428085ff0c023bb2714c6cd1c5141663a6874513a603ac1c850418176031c2974df5a28e18922fbc01f087e17dc32f94a30eaa18843a587452081315e08885629887197c13e828306e23fcc87d4c0f81060e5c1414bdf8eaa17f49f34b0f844655c2152c2a505e6496a311c65f1d1a274c310407580ea303c2c08c008bef197c3148623087e274a292c43b238e52fa28ac5250a2a032207dc5f702cd009632f80fb188600942e58b0f0a4e173483d872f1fee02044b04bc78eea4d7482483ba963b17d46fa4b0f8b8e0092562d11914d92b0e530858114dd2aa6293905912be13dc7b140259552009461383c316e60f142068af0804b310c55480fb0cc62b14775802517bd2aa607d87ad18862aa4841871515862b5687790e29587198c3d68aad22ea2ccc1df8bc6955303ec62b8ad515523bac87780258eea197c3ac839306620e5401295711256237c10890551cc64eea554cc5701f617543ba85d720f62b541e183c5077a2aa4206916715852aa63d68aa922d62c7256acc5701f62c3c7758ad4961f03ec2ea8b0f1485315e6218663158a315a775c3df212e3baa8bac3c315552b1633180fb188645d42ea85d70eea0f141de83c322f210348b38ac4a2f31eb458f8aab260e317c8ae517581f6175462186630eea175c83d9175166610348b38ad795ae0f045e351758f5a0f1c1df8ad7178e45ae364915d260e45aa587c65f072e020c5878fef2a3945c636994a8a2d714ac7d54c578b06161462b516989da1caa5e2c3c11789459e19c875907262094a3e840d0442084472e86870c123bc28b2ca7d0b0a297a56acbc5077e2cc42068ad4a2c3109c7ee515f877a0f145624b5f87862d7a5efcb75077e2f7a8aec65f0d920c8439a515b9e061d428a9c3e707ca317a8a8c7570a821d428a6c7571e0640c28a4c4370902012c2b3514784aa11ea62fc5190a56032249dc93b18bd12961f280c887b70f6c1ee80c88147129421980a325792b061e28ac0a23b1e443c58734a0db3d4c3954eed824e3bb21c6c5b9071941065bf85649887310c07d4c63942a160450b49db8b6a3e0c4ed4c438492197c3758e5907ce0f9432b84f71886032257cc1c7019103ee07d8c630cce198c61d86670cc60f0c5c3840d078a2be2244c427006103ee07d865f21ae1d2c124845f1c0212cc67e94b109121c042eb906d019201ec964847d01ba447207dc0fb18c6199c3319041151d44ee19c877522731ebc98e88e3226f3c247e5510f87862e1a820c0fb2082318a5cec5cb173a3f52524c3c3149103ee8878c630cc6199c07d8a8f18c603ec820512b89f60be406450418cc6199c1ca8b87078630ea59ac43720810e363a58b350ac103ee07d838c95072a0c2c18a7287a3092432f83d104fd0e366318667071a44aa899d2a716a944ae124877921ce20c689583c3077a2c8a07dc77904920e5c63e92870cbe020c13f8e1b281e03ec91590152266046441851338efa318c3338c88a2572f2c1df8b3698e30f0c5b14c6398c6171c638511d80b609f288dc083072e197c63e827f20aa00c4731847c9ddb044c01843bb86720f7c1c885cd28fe05241dd802b1dd93f563d785cd1e123f522d4c5a90bda170c78451198b02297a07dc77905ee0be407d4c7d867a52aa631cc6318fe31c488d8a8a98c744643328c7d18e2318c543511b83ba0e5c041816f023216046324c6383ba0e5c041816f02321604631511998e2443e5ce9106a2174a5c5a751079f9644062e68f08a1f328741e18a42a1ef048c7ee50e786724d841ef947f072131c687390f7072a2a2a125c24b292d0e363bc83950662197c9fb8025072655c41248e5d07120e346389436a1ef439c5c090e728091bfe38086ff0191439e873839527ee55c472e92870cca2a1a873d0e721c6439c877c3c3077a2c72875c1111de5438e8718bc495ab0f0456a50e78cca56cc19c865f049226b4244935d26c24c74943868729ee060c70d80c909ab) (q (ReplayFast.packedGroup 6 0x110c12190c6939f1dc44e742638cbe1aac21487551f4e17042a84229a15a098c74682289c33047c70c4e7d810616d40ee925702de38168fb93fc98ff088c63e839b06ad31f63a68335066e3a349ea42cd859a47c2280c4350a0130d661a8663187531960a5951f0a8a48b2545d58b1515315e22c847c97970a5c0ff41d583aa3c0a1fbc22507ed28b67538a72945328b42c28a288a4b1b2c2924bc5961216145814bb38b0a16045ad4bab970e2e025d1cba30b022eaa5d6cc650b0231fa5cdcb79172316145aa4b11886a29720eac29703a929265248a228bef31c460b422796ba0f0c60840fd8bee089c07e86478b72049473b8437084e086c7e240fd8bee0c7c07e82270d9200743be865f0c8e2c444aa4b3385c25462590c6570caa118ca2145198a323f72588c20f1e064bdc0888e1b0a33109c80c42278bee197c11386c9063e2c42113c5190a56149c11385f70d92197c18f821b1e0a0b6c59087ad0c7626d4701946696431bb41f18db08ddb48ec81c818129ee0322113c5f7003a1df432f8b210dda089a590c31f0d9201e410f8954844f17dc32f831f0d92089c588c7ad0e69089e32f85f708c203f411389050cc62c365b98b0b8b0a2d3a113c65f0bee118428c822715b70f0c03a4ad7a5662cca565c3bf23bd089e2eb822692ab560c41082d481fb03f42fb4647813e191a376c0b9017a14ac3d6915c89a7134c13e42278f5a1b2432f83211fee1cb208dc227023645122fbc6ed12aa17dc56585b90cbe149c6dc86f306361cba54ec5d7019129b63318a6c92ab2b5c36285eb003e25543aa8a9c827704ec92b46e18bae3fdc3704ad78dda2b5ca5985c7158a198c5614ad78dda2b2e34380bf0cc62b268af8ad692774bb449d4ab38ec22c321e8c75d07a1255632f8ab28bef1b142dc8955086a17dc3a58c5713a52ace1118fe4953b530c2054a9b824a38f497b49db8a6a3812482d29116a11bb632f89050a4e1bb2449c5b920b6224a482c9050b72186c09290a68d4f0f045e14359824a1a9c1ac89bd886e109c7e348938eee117c29f889313790d761ae822104221892482c9050a4e197c376d44713b61bb422e932c920b007432f86870dd62b2c32b845f00ea21b61e28ae48fff0e6c42a47258db218a41ad81210e4a224a314c74f066e513a1aec35706ba04847e34625921e3f1c1ac46238c460f141de8ab28c472e441e08ab48c371a1c205c40b16222a6c54e452d959a0f045de44438eee110a1e8c75f0ec22eb21a7c2230db1097e343825f077a0f14564425f95b60f045e5414387361d648f08117217903f632f8efa817f41841e28bc481272c2c5cd4025a0e6195200ec65f004a1d543ba801d012617f435f871d294610fc7e0875126723c0a049c01d004a10d452e802504be007407e84350a02024c1098225069e186c012801d0126084c112834f1e063bb412f80fd086a1dd41e8874d13a652bc07581430aca02fc3c7936f1fad0f46012801d0126084c112834f1e0610d4280825f01fa1dd43aa875106720f421a7c5fb250e4532049c025003a10d4280825f012603f432f93b90c4a18a43a587950aca186c9dc918d059f03acafc424181864dba07ec4350eea197c36286710f5a460c4ce87ff2766528cb0f93eb22a6317c0e294ae8127007412f8775004a1d5432f8435208e45ac1249377044a084c88d401d8eea00943aa865f003a17f435f923f0e3a561c99c822501fa00b419e87511dc603dca5783df2096537404986fb0862127a07ec6bf0bfa1d547a0401d804a2c3c16780250a5a03f4120821f0c361dd412f801d0a5a1ebc2e685c1004a03f41678fd7048a188c1208225069e02ec10f865f1642029c8e44623a8fe0dce1b98390848314b431180250a5a03f43d782cf0eea1ea47eb82ff05f244ec12086cd05a90906296802501fa0902311c3e50b9a197c7e594ed1e420dc21a7c755069e41648f5452d84be1df400e836e84830b3c1e840fd8f5e173432f91830b9614b4064401d84820cf43ba839702720e2c1ef8025059e0074112821301fa087c1e84241804a0b3c1cb801d044a084c07e821f0106197c2f5878d0482186e1ef83d1881645e2120c7751fae1ea412282f9050103f63ba865f0d8a1eb43ff8623027231f41c5825122a6469200ec0250cbe1dd412f83d1003a1d2c1678083181e0e5c13f8245048217fc48291670272527c3aa83df2c6221b430d8bb3021605a407e818f05b12ece80a810b02d121b652e886c920b197c2f58e8d0d9a21b619280bd01ba39f200ec65f01060e5c13f824122ce091460787552b0e18943a88439003a10142a79023202a05a21e8c6c5133a1bc48c187ad072e1dd432f886d1ef21d3406483e72bc10b3e0128b0f004a4d9c32f8775049217ec12f875507a21734167890526ee1e9c97143d184be1df41b782cf859e00943ba82490bf61d541cb8bb3250e438a167c02526ce1c0432f877504923be403c86710bf61d5480093b90f2a1b2c1ff846707a20fdc818827d072e0b3c19280d92106069288cc05300ae06927eacfef0349376e2e58fd4933b1eb432f872b133a1cb2621c6f10e55148e0e2839084bf00948c591190a46097c111821f22f1097e0128b0f004a451c32f825f07ca0f9c1ef8c430d9a4a2416a831d1ce9310e291918b223245e212fc523231600948a391190b8e) (ReplayFast.packedGroup 6 0x1b424d806d144e2a6c506449b8efa126c2e38a2880db27ec0368a4d1486171c34383bd28e129363be89fb1c8d290e0368e5713f727ec0368a9b13f30f141e189f893f701b44fd83c715362842392c4352491185620d89a886cf28f42c28a4080db290c530806d0ec2290c2e385b501021dfc47a87c911de230454d8ac50be64ca480184130402122449283670b02106c52743678efa2a6c5168081149a3c941168a3480db3a4c3b080810efe23d43e488ef118222ac3be8a43153629848b285f32652400c209820109120d9c20d87250c2a01b2749ca430efa2a6c7234a4394863a4c7738e750786290a773c3c31d4728542c28a1a9d271d8404087570b723a4c1e18ea3143a3a9e36693869d4702043bf88ef118222742f993292006104c1008e0f20f2122450b8a191ca6284a749c7610efe23bc45583c3272a14fc2af843508263a7450e4e758b8e318a72ac3c31699290e3be8a431c8f28f49f785850b8e2902521ca1106521d840408e551622391c5214e558b7229042c18a3f2622492499d8a429c8f1dfc47785f3265223842098531239d2c06091811113a52af67bf8fe3025d2a6655e83d88c471a1c3114a05953228145804e4197e2121c5ff49258f5a249230ac31f0d921a443d693550c2925563d690948c531d2431484571f8d20a63be8c05105225546044e118bae39d23f4c68b04461fa26ffc3c316092a661e18a989bbb0804209848894c3088c3458a5f8d9a37724fec099019101b65308a650bea01b4478802713fa0a14184821b23ae41fc52686cd1e4a3a7452f4df598be1cd26f9c3c513f1377e50883c713f5377680884391fc92556364831f0d2225526dbca5d0c35325e343891292031a1c4804c7f959e0f1c5954c7d8f5a2ab24f7c8f113de009a0a1c39502850f761ee909698bb1a0486b4c2d8b7636da5f1c7b51bb92f2e3a18df2948b02ac52244618d2211825e4c5af22852eae06d8dde964700b462e4b0b810e395256cc3ab1e6d2b1e1be8dfe93bf150c4ef48eb85c223aa36fc6df0d692b0e26e9596826f026c09b4033809e00ca55ac04129c5218e01b8862955700ec6c94a4980723dca522c0a91e3928d65618a9094570334abe4a0989be3c2a502c3c71569235e751820a8913271ca1f8f74845b12241cd839523c2045c19b8083045a05aa244c77d09121c9446b86871d6e2aec29683c507824ae246bc5c7091114b629683c51c211dde33a93b88e4b12243bb821b081a1a0422f87248913122454d8e568913235c3be821b09120dba489c90115b20f045e44901878a0ef456348d791ae1df485b93ef077a28d42c08a3691af0ccc3b8913890ab091c18b8278813b1b3c04e924e882310443a386588fff1014355c059088117de7c1819e8a031dc42804517886e109c7498759137a3f142ae8fa68a0341cc8ad4443920226f487a43f78c0a4f6a131ca2b0db1097e2f6836e845b47843a6868108be54443ff92cf0e023d9a114c3e303ab0f84064413b9dce2ff207ec3c1078e2c8a040c1d501fa007432f877d04520204a018831043e42b4ac3807914ba1b343a5874d1d1a2554479818307720b0c52480830216244ca32827e810308a40ea801d0cbe19940408a21045a07fc8568a5d1d1a042c12f81dd027639f212fc905078630a42c28c04845b17ec03c840b0c36171c73e810b0bd63904294851720a2032412389ce8103199411481d50eaa03f400e865f0efa0e841168eed0b6a02040ff86cd0fcd07fe8ba934315550206734807907ee102c040834128d204a4214845911ae3a9c7f3408180f239a42fd80812772410c12f8181030e116475384110e8e19641238f091be9020603c85fb0852097c0408c4f03063a32040c24304f609fc0ff82f301020c9212fd37d21c508b611481d501fa186c03c8a5d086a46a2114c1d501fa197c63f8c7d04be08b41148e471411097e0ea865f18fa31fc332822d0452097c52283c51409097e32f81d518fa088c1ad810f045a1aac74689d304521404221824303fe097c131868684bf4024a4192530cad0756585825f01fa075461a83c310aa2eaa0eac25f01fa2c2c5e5940310622f8c0ea91330b8e16042fb4be381fa2c2c5248bcb84be215642a825f216e03f458585c714592c2e58586650cce03f479c8bcb1616199c3d88be3044e30b40ea8581221530b63338b0b21f12f8e2e3825e9797199c56a8b0b8cca199c5858ef917c60ccc8f08a869617097c00e865f1616369c10d90b71796199c5624bcb88be1ddc392d3630e492c2e12f8667017e0ccc8f085c70cce097c85b8ac49517090c5e5425f81fa2a2c6168b0b192e369c12f4c2d95162c2c07e825f1b4e20c40ea8c2d0b0a44ca616d413185907569b49025086e109c2a28e1b03a92c2e7a08667151631dc58590230786160c60850238cce160c5ae5001a7f6521c5a18e5316d12c2e63b905b1dc20f0c5854f419516199c6d38efa992f226c1e18c34951703f47a08c9715153ce69a8889a9df319943338f38992f03f47a08c9701fa00744498ef89e833d0433390f89e8303f47a08a9b192d3de61088fdc9e83199c77d821b09124592790cc110b02300a244c06712023a4c19a843709113bee34380be9df32a0c3338c549d4f17ec9e884a31bea13d432b4c5598aa29f242ac39b03ba2152221cc7d04460d6c1fb85fb0eaa))) (q (ReplayFast.packedGroup 6 0x10c6459877e865f41cc818411d871a4d0208dcbf508363002036c06d023628bc08e4143877e04aa036c1430236281403686cd0eaa4e1c08e4143948601b208fc3030f51024e299873280db04742e3814302362e8c049806d0102047c2f989c92005024e040811b023a050c1978093140a110c2e38430865f171c19788ef0efe10c69c083c327350cbe04988ab065e0f0c581858116090cbe5c98f3f1729050e036811d20b62a0208fc22d07a1047608d862300da369c08e811b023e0f0c5e2411f823a046c036905b07862c142c18b08823b046c0368b990b0a2e5482d8583172d046e08e8a43023a0cbc08d806d077a047c9eb8be4823f0cbc3b080810efe23bc08e806d08620ef4455811f023610ec11686d902862fa4100900717d510ee0ef85c70c1910c6197811f02362402197c11b1866047c19781df0236047c489432f82360cbc08f8c970862301c2c085c7182910c608f806d1c321832197c11b023e4fb2131c8ab111e184c39c855a846b16bc0c3840e842b1b24717411f80da369c08ec11f0236047208fc11f0b8e085210cc9e929f1047e08d806d023e085608d8c150b0630ac0368a810b02301a08fd05b180e1614615411b823e171c03682150236293210ac11f00da085408b93d7043216f4218421980da047c08d821527ae10ea10ac32f046a046e1978a77065e047c10c808100da046c6d380810ec2110c877411b814a16ec1318759022e5214199811b228a08543b9803120aa3ae47ba42638ec20f0c221905b0b8e2c3210cc26300da0d3c10c42638432047c036811704c616f49eb843187361be2131c43100da08643b080810efe23bc45582631df510c60368da704310a2619a8a9a8433047c2e38218846b102c0ef87b08433186c1978219241e1484040811f065e08d410c849b051201e421845218b9e047a24dc289181227bc244c0791809086608f85c700da047c19780810ec21dfc47788c11156086424485f32652377470544898b0a309a218c7610efe23b424489ef0b0a30a210cd05b0432300a11ac235065e01b4290861a846b08d40368431065d08d6040806d023e0cbc3b0905b0a421dfc4778ee1115608d474e448998122cdc61185b318750cbe08f85c7065e047c03686870877416c20bc52d0b0a1a9c1de8ac0865f01b46d3876100da047c82d808109121dfc47788c1113a0ab41e183bd082e0cbc36685cf00f224142fa843b0b0a2c6c5b38535090e3fec47093090d4110ee2fa8b151696121c748869b08762e6a20bcb3b0b0a2d02197c7610efe23bc455832f0b0a3cfc63b432f877a0f0c3b0877f11de23044a4910b0be64ca48018047082e173c1978b4a891301b408f905b0ec202042ff877f0b9e01e447684890b0a2cbc24d8c28891323bc460905b165226e47208c05077e3a445de8489181117fe3b08ee10efe17cc47788ab0432161427c8bf4843317cc80182012652104c7268218865f121c1978ad88b6717d429a92fe893717d497f85351835122636685d50bae1dcc98384890456085c3aa83211fde03247f880990bfe4f6c0ce83b105ad12261909501019110ee369868315d5086659483bf1051047e036849b0876086408f85b303ba045c0cf91f7215d047e040834f023e21b43b0811f1276110e2f9900304024ca4209877f11de2304244421994e201b421d860d14e2126c436844308760864036444394e210ec24d806d088618360ee85b5022e3e14306819e888721b43b0808112be110c1008dbc92bf1d844af893a95b340f4a1a8fdb05d64ef254dc749229e2b643d4460da94a183208fc11f049929c60368da70875257e08f808126d240942218413084e016c2a29329006227ec77d443b94e22a6c036895f0876257c3aa876101021dfc477889d169a1604753939892bf2884554452183ba1482218c683086214744af4a9b893601b40408a9b07862ea45ae8581169d2ea63b0877f11de230445585f32652400c20982011752160427c8b3d09124e625d4c7610efe23bc44e8b4d96922aa40ee87af1716170459d8e5316952aa65d98b490b062d3254dc49b00da1d84040877f11de227408c85b90ace104c99483c32002089a540c1191cf929c61e1849a94c754b423c413ba81204ea4fdc2150a6d189e3488aa88b2717cc3098ba910b5086608f8435227a158c76987950e96151410c86268937126c036859313f616d40ee8a630eaa045c2c08b2b078e3a9c56749fb887616d40ee8a631373045c0858a27274910ee2da81dd204a04640d2819f271a47dc21f843b02ce3c0ca5289b92159164e24d85b500da077404087610efe23bc455889d0b2627ec53187610efe23bc46088ab022e3c842c085f31d3a382c20d8bf31bba31fa4fdc08100da126c3b0877f11de22ac44e859318061d843bf88ef1156382c74e84130b6a07744fd8a63833e47dc92b49fb8402045408b810b16524e941df808313f5164e2da81dd204a04648c78531033e4e340b884131d3a164c60e46a78d4e2b4a526c34f0c35290e1a7806c944f1b342f5449b893601d24fdc8290d02315c0188829177a41cc7d48a8a89371d84036808125024da420994871156227474e93fb14422fdc6088e53183901b603689fb0936298c2c285c71501126e036849a941b16c412691c3109a10bc28d8543289127ee0368a710937291c54d811c80db) (q (ReplayFast.packedGroup 6 0xcd21adc1f7024a0e6c1ce888e866f07dc092839b073a0dbc05f839d06d60e6c0fb812506aa019c52f93ef14860e741cd81f7024a02fc07f835500ce0dac52f8759243a4e1c3618a35152e198404941f787360e740fb821b06b60cdc20b8b5d06dd126618f86c91e0a246431d8e02882f07dc10d914500ce297c1cd839d017e1d6490e93870b821b0c85b853704ef2a5c51a8661093107de05f839d0736506208fc24f10b2047a034d00d0e55019e1cd839d017e09b413981f700d20d4413b80670cb6105c2e38a61152e295c5488f1514ce2a5454686d512dd196e49286c9296d105e20b8069073a0e6c13b835100ce03fc0fb865f017e024a323d31d05263c246dc441794c209da049ca5714ea299c54a809315190cd63d7910104bd0a262e683e884ef1a4405f81f7073a09dc343854c84ef07dc3ac93870d161b42034c1f704da451403487ad04ee3c14144835a80d309b48a281f704e6197c1c9839b073a02fc13b835b066a0cdc03485370c8e173c2eb84170316067c3ca878f153641fa323c0bf073a0e6c32f81f704da451413b806906de14de3d785b50b8e17045038a9727de126452b8a2f077a2f74a0b8bd48933319c6258c8f193a326c9928eba80d309b41ad8335228a09cc41e907f137a2a6c3c78068882f1d24a4985d7209a078c3c780bb06a70fa47eb427784da45141b541f784ee09cc1368759082e1b0c4e481f705324e1c04c809f09320d440cd810f121e24944da894306a614bc3cc8e63122512661ce827304da105c1ad89c9052a07dc04c86c30e9a027c29b835301920cdc3ac938707362d742eb836e882f0984136875906d60ccc8a28645021e250c445890f1c62105c1ce833304da43d41cd913906dd105e1ce826d06d6451419990f504c2191408789431116243c3ac8e3107360dbc98e84170f4a0eca20bc29f226d0dae1ce8357817e1532116c6b50d6e182424f40bf86d602fc206821b045a0d5c742812124e618a21b5c0bf081a1d6403686c3270e1df410d822d281a49cc1b7422d817e1034036821b0eb208b41b583510242043c7188943121e4b0c14c8eef04b227221b5c22d017e0dac1cac5d50bae38221b5c0bf04360d6c3a6840d00da1b0c16d89c90132027c14a853706a62a72116c0bf081a1d6403686c3270e1df41cd822d06dd0d4e24c836a845b191c05fc0bf161e02fc11181fda20a01b2093c405240902fe09380bf045a07e635e8e2e822f145426740bf817e045c0938f61022e07f43bd812703f20cc405f875927ee043c49586c70a3a109475c8de683fb045c05f950d024e07e408b877d1dca0e541b741f9822e02fca868353022e1dd40fc8221042207f419880bf0eb2196c1ca93f7021e105c3ff895f2775196e0fc81fd022e0cc405f875904ae0e5420bc77511be413c86d41fd824e1af408b80bf0eb23d843ba91830dca1eb432083e703f222cc6e085151c2e07f42cd91be83f355c408bc1270efa01b437286bd022e2c345454127824e02fca86812703f208b4104c681135907e60fc8127017e50c41048e5706a7171c20b41f9824e0cc405f875903f238c41ae41f98efa049c10481f904020074562951b146908261ca812683f355c4093c0bf0efa1d64036811706662094100908506ba47847188ac1158a28d44f783d11cfd045e093806d017e1d6432d8aff022e0d645824117a3d249cc1a9811724e607740fc890104111f4653184ce8cb71dc437a86030cb6203a093c77d1516049c20b465b8c061bd43b884b70d6a1f449b84517986a199c3328c30824f02fc1ac41138a7e1d641a88113024e2d3205fcb09072601b432d80bf14e2145a05fcb090cb62d3c3be8a8b082602fc4dd8ac896bb196c0928427137a3ebc1ad4b4fa16e2c225a6c94325852cde348930e961b1a444864b0987362c143be841707362a2c582c5c71cad2c0e090810f12860d5419987590ee21bd44e28e63251609843294aff8d82427a560c6090ee21bd4731928b04ae194a545cac1228a281419991e115b22a2a575c183271d2a2e1998a8a940b08841088a0495830ccc09291e115822b661e28aba95830ccc0928a8ba3c20d9a540cfe9030e3ddc3a84a7184da094c6d24a4d8cf61b8c30193b68e5f41ec3974a43877a2f9a51dc65b21ea109c21b8f78945f30fc1de8bec945b181c5454a05a2c2196a41ec795107927164878603138927be5628667145927a65168a9693931b0c83f49c58486222a2a6c54d1e2126e6a20927492bf398c81793e886a7088410d85b5066e0d4c2de93ad12be2442104cf85059a029ca52820892bf029c05c818a8a9b0f041e28bcc83f316d408b927303ba07e2106c1870b5e153424e85a6841302ec5c240078412001c10646058cc22712208c6050821252617c83249227101423c46938d260a0a482cc6b18dd24061108dd0916739b4395488f95fe541a436c51b0d82406a414c661152d1e2652583bd14751ce606180b906491cce22c86811b591bde37b86568df311dc13784788a77125429d46d9a11a15f2353c0e70ae9152693c854900611a6e34382a120711a4e31f82788c47188c31886331fbd188e7ca862f1f3918364a186b48bff3dc473082b71f110b0616093788b6700dc01a80048a67079c475813e898f131c72d452181b614ba24dc6930f11110e345843522f510ee4e98fc11d41) (ReplayFast.packedGroup 6 0x3dd428890b1084a10cc0bf4495814a124c24a8fef1c1222fc0bfc17f0061145e307910f0a2d258624a803084cb019c05f8667280502fe05f806d04ca257e21585bb085e213412689130246271c14c8f0284cb09941b3cee706cd25265658ad69227083c10e90eb1c35244614d8eb10a7637347ff488fa21a214205fc88f04ca3d7405f48df91be1e74407488f911e0996254806d1226029413293fb125509961568eb10ca209941348267122124ae495883d8b0a4ab4957883c925749c4936883c924b01d41e18aa892274fec459c8cf0b0a4e92093c6c10b76049c97488b2922338544728e78824f061c093490f8a3e4192486c12328212406076948e91e74adca4792bc91bf487c70f82a1006122fe08a94109167125ca14488f8efa2aec1e38ea291171b0c0f08911058e1ae435a84f528d9203e4078ff2907b2c6c2c28b14904b1b9459b480f85423ffa3ffc6e5261d1fa624b816113161d2c4ba47c58d7a1b9448647898f5a1d923bbc7cf00e515463a58550894b1ebc2e683571d8a172c25247658d7a37922adc41b0ab51bb63ba8ae6851324f414446e38d7a38ca05fc0bf0dbf0f1c9ca46dd91de23d446087c91cbd1b4612486b78106563232dcc59078e318a176c36505d914ee304853a8857150c21545f78b8e2f1a1ddc5c70775151e2da85f68a031d5c28040a38046028a26bc3f5158504de2dd813689ab1dd487342ed85da2db2019c4270065134e2e68bae84ff069c2ec41e182c2078424f42199156106c10c407d8a5201f20fec16900f205a426a827f03fa05a43bc92db0bf61df43bb867324d61e343ca824918ba273c32c846308ce09f480a825e84ff07f40b4839725b619d42a3824926ce09fc06a894882d31adc0b4843509ad05a635b8a5d0da21adc366865b03fa1df42148439220a3f0434585eb2b0a42b43a5910902d20dbca5885d508ce175c26946d18d6e1b340fe9361030617aa35bc65b00ce441430d4169872e042c09c9199031e05a234fc37f11b91a6e033861a8cb716d43d78a07220a13440fe80670f5e191e314840a8c8b16d47bd8db88c7f0dd414144d39c12134a31dd3ef0786318a314c7750672158e1ef8ec525de3f5a2a8c59f0d6510fe3a58b010ac50dce5eb837288771e342f5442d887e10b421d454d8b72007c09189108a8f19d4aae4537887210a47f9451380ce102a278c68b2b09135e2dc823b1602455226ac4350eed13463628755224912662e98ff6882f172c71685c11d9d104637294dc881b070406443fd8d7a1b8c33c890c87ef0a6436f439d8c7e52521cdcfb508fd0e4e05f8a0a86ff02e49c2436b917e382a1aecbfb187e121c61241638b5e06140b143578dfa1bec0644337824a39dc21b842713f600c2166c05305990cce36a826b890e49f2090c1211471088e5748aed0afe2bd210dcf090bd908466408c66824f3efc3a5879b0db904862c18a36821f043c5d88763176d043e3b28767190902fe500858313fd019e05f833300ce1d6408783f70242086c516890f228904863ac8067017e0ccc08783f7024245144e2826a824302fc1ae833300ce3ebc538937c821f019c3b880bf06661d6419b87c50242043c5408ee3042228b4982410f8eb202fc033877106660cdc3e28751021e049409385511cc6088c8f38681248211f2111c357017e088c3434357817e0ccc033875916062b0441242238eb202fc19980670ee23acc017931d06fe1ebc9c388e306d6088c560835686d702fc19980670ee21ebc4718759270e0dfc98e88250eee2c0c1abcc4f0da2064428984d0866f019c3b880bf06661d64a3e91450422086c538826d04a6410c0c18faf20aa398c7598410866b16ec71d40bf80ce02fc1ce869e817f02fc1ab8da70f110a2637a8fd312620a541444067a802019a04ed07b24a1019e0338337013a019c19b833504d60ccc8f085bb0eb21b0457f8e3110a60dac7d78e5d15d50dae8a28645021e243c34d82a10f3a18321a8c54725850cde19a833300ce16ec98e833704360ff405283d9138e521470482970a222af219bc335066e02fc1a8806703be509a1adc0a50ca10d4619a875900ce2bfc19991e106de0ccc51d43378fd2019a19ac33500ce0d5c04ec21b013a0f6418b8e10866b0cd4033875906ae369c367909f06dd0cd605f8067024a38f427889df1f8a086c2a642779d66135a049c32317c5019ea00806701260ccc8f3835d0eb209dc718826a84ef024c19991e100ce479c842888e82272e844b04093a802019c19b8e850242479c10d940d06a2369c2068335017e298404986290225024e07f85c70b8209dc049433580ce0cdc20691e71d0a369c090862906690d468f3869109310cd61a88335017e5004089d21b077a044a1a8c759270e1b0c19bc0bf2802153219ac06706b108864278af483ef0c04370411397b62f842bf8bd480cf0e4c03381f70226086c1108333228a171c19a88f309aa175470883e10dd90cd614b83b9076606441f082d3063a3842110c0bf073a0e6c3c4411386d607dc13580bf073a0e6c0fb82210226171c56c8a4a84430dac0fb822104d7171c3434221866a0dac8a2826b0442088c19981f700ce1d647188faf0882060c626847c866b0dac502914483ef0cd40fb839d024a0e6c1b74335866e07dc092835107360e741ad85b50c8e0ee41d9818d07c2)))) (q (q (ReplayFast.packedGroup 6 0xc2c0e84ad981ae3e6426f80d31eae032c73080b91412221c44290c90fb6415c7578ad7001211342b4856f1dd2054c4844ad781960244730450781a63d5c0658e6101ae3e6425880411412141c44249cd9f1a3dc44e6910d224d2b2e78f8ac9aa963e5a561c0cd1eae033c7c680cb1bfa035c7cc8f9509be019405e80bb00763c9c039862b0f9a1f5c86e8875111a2b0c382870b1f3a1e9c3818f910d2a06b4ae48dc51f121abc7cb4ac381ae3e644348db50ad203347ab80cf1f1a137c03295150a1a3e5c2ed83771e3e021c0d495ff1d862b067c887a71f392a6e2398f9a939b37f436bd1311ee10d462338dfc83e7035c7cc8509095217a406b8f991a863b2c8ca8f9d1f3618f44e683512a59035e06880d71cc237f40f988508d63118c7ca41f38f9e1f6c0f98f9d01ae37f40688e61006a03747c686b1011e469c75482ad0dad263e4729127055a0acc36bcf7116a63e22358c0d701ba3e5c35886d71f291ac63e681f31f3a035c6fe805f01a2398404280db1eae03747c684e32bfe1aa63d38f9083e7037406b80d11cc2036c7ab81f31f2637f401a8073131e1f3c3ed90dd00be3e3405d8a9b1e3e06a455a8ea9011e1e849238f971f120ab475784e72126015c7ca86b10d52389c5144a9b8f9e1f6c3e681f31f2603747c682e501ae37f402f80d11cc200d404280db1eae2a6caff88c91f2206ac7748091095e3e5c2d18bd71d520ebc7c44a9b89ce13947ca8f970a3e320a4c7c7cf0fb6263c7c641f381ba3e3417280d71bfa017c0688e61006a021406d8f571a86118c7ca84e700e61f343e788692bfe23243ed8f91035206ac78f8ee903e6263e8d38f7083e703cc06b80db03e605bc7b4947f0ef60df44ff905483e703cc0f985690af615cc22683f116fd07ce07980d701b602e491b8ac7070a415420281f3205a3c342d0898e93f727ec6d84a9599ee1e5a548c7530f562a82545c3791ece04ba540c1871ea9153e2a7943b006129c610f81fc94c714c42d38c5a94c336c446e8edc94bf3f0485c4a4b80da30fc5dc83cb17d9290e61e8a4283bf0a5c15081de8bc71b3c7da85e31579290e0338b8894770f0c033812a9473168ca854a3789da2be2425c84b170522d63ae88b525a528d6209847c94631df400e83a0945f02247ac49d3a22244d24c1c9d325bd22c698f8b828e573af42298fd90c6e3e4a118c0e304611ba64c185e925091b16036935f11e11a0e2d887570f5e471483445b38b6601ca33dc1491d3e051a07cc751205a03e481f42a58d8a1eb415286e509e61a1438e872b0e5a3b3c2e99026854b4b649d841f980ca022c27190ca830b0b8486c417f880a2dfa0b1c65f0d7a2e32029c1f900da1de4029406983862422029c1f900da19ec124838d0dd61952026c1ef009a1b1c28e817f145222c434185fd0549013634881631452013402d950f145e058c514805700a606145e480230f5a01a44d2443f80ce4ea20c2cdc312320aa20b1c7550d8a449434181ef145e1c74518816329ee14dc0e38c5e82c728c4abc81ef0d0628bc38e8e8d0d8a10fc37494550f1e403c0b1818517565242518ca2f0d061b1424b4a2f8d0e0aa2034c6bd0d5e01a2374c1ef0546370c15486e90d7a1cb2516c9f91bbd28a60f78067045d247e35e89a51232125c06e84e9123e28a460687451ea61902514c5d31f3d247e4d286bd092e13a448c80dd0dca4034116802f05e63e7c15183e3123d28163a183b88c0b1b543024a01945228c24ffc5730af640b2168d57905a2177a4fdc0bb01720fa24f7c4dd09561422465c57923ed0eb61d688ca897712ec8e543998f560e624e7d5b9141524363a3890c8c4313ec8c9443f886a10fc31049c99f0e0b6a4e2c74b22fa3c0a086d57b08ae04324bac97524ee2c924dec7530f5636ba4dac5b10435262e662910517be10a4871433b8e9e0cec59a851892eb0ef41df8b3892df18240c189431c36027c328495f8d2237d2488c2f50a3120c619d883085eb048c17a490d8e961d3c86d443d8a7205e2215c42b1fba10f4091856690972e3c3308b888783212c55883c11649212e1e3884a8ac70ce442a8562920331041e18b8e917f2dec9268b56827b04f40ec816c9117169c2ec485586720f7c87e4831841e38da3b2c057045d1cee19d873a8d6f183435c84f500c1196e6cc89028c07017428c43f78d8616e408c9369290e409421b84270e961514781888b07ed153604f854c8a2b1d0c892407b8f5a1d9432081c70a29017604f821d00f610dc091805c8a2f16d4a1e4185803e061408593ac892f1eb47f040bf817e2094036417f8b76028493440bf817e01b43608603092e180c05f806d02fe146c0338f7f025e124c32d81d70a2d196e05285bb23de24040d0460380da1b0430180c1017d180e0bf8067017e171c32d45e38b76028493344978eae10ac30185e31efe04bc9a284971fba083c30583f68c0710ac8f7890d02223f7470d8299138d145e7c18e09052a3a3a24ac22f03de37da132c183077105fe05f81dd0f5e2e2a05fc26500da257c0368067017e05fc13280a50cce16ec24a821d292246d44888830892b01b403380bf0cce09940528651106105fe0368067017e0994333865f0a2e180c24a83d902fe09646d24495814a083c4188eb102c20c5c24a417f810602944e383d910aa1adc14c8495025e) (q (ReplayFast.packedGroup 6 0x29a215ccf9307ea154c2b482b90336398402084af083e217c43388690fae539c42884bd9f2a11ac6fe441d9f2e01f420e84691f2a138c27685d9059e14bc0d3876f1dd21b947c6856f1f3a0b94009441d80fa107224fc0f109d207c483c849f005e008c7d041f181e201f42318f9508e211bc2138f9b03e24dac274852f1ea212f410381a71bfa28e478f81c50d4e3ba2103c7050d2a3e5403e80c90ae20b747ce862309ce081a25ec07d0ad215bc77481c51cde15c44ce41f188de03c403e81f1083b13b44d2852e870f065473041f181e201f4231846f08e207c4276852e83e33c647cd8fc30cae188c0408a4281e303c41c38f95098e3e4c452846b1bfa00ec3a3853f0e9e1d2c254855300e607c43e784bd10c23e5c1fa841e870f12a42a9842f1f26229483c83f30a7e14442ec81a7038e07040e283871e3e3ba4073856f02621ff440288611132107405f8588875b2ddc78f437f8ade0df66c588508297375477440f182321e342178d431f2622943a3874b0e9e14fc078890d02963ba40f88dfd009611d423589831f361e1c7ca86590ade0a8e5378a6d14e907c628885b70952154c6a1803b00e61f3c4308903083e3e541fa846927d23e5c59092c50d5e27620e9c5e51ead062627a8f96820f0194239826f1f263dc41f980450ab236d4435886121021eec2118203020d03e60cc8797145613343df40ef80b2297c17b8fcb23d9013e88180908067013c64380eb025227fc01940d789c23fd47ce40cb896220ca05cc0670251026e2c7918880fb03bc7c9818900fa02e47ab80f901ae3e64065809b1e3e03bc7c9818900fa02e47ab80f901ae3e646fe912d007637c43e687d300e239848d58819019e073c7c685db07da0dfc7c8858f158e05dc0738ee8813703bc7c9818900fa02e47ab80f90e9a1d243a780d71f3202ec6a181d31bfa017c8968df121ba39840678ac30132026c7c68f4719063e247cb84dd1c85074e0778f93031201f405c8f5701f2035c7cc80cb81aa032c7c68e610962356c3ef87e31032223487f8f9d0f4e03d68bf8f9081df03d46fe80cb1cc2062403e80b91eae03e406b8f991f72206c44681d301de0ffc2008f951f2e12b450441d381ae3e6405c8f57031201f407c8fb9102a1f6c2ee80f51bfa032c73080d51f1a202404881f1095a10047cb40f9835a06ac7c88ac71dd103be0658e6103121d243a78d43007e00f47b88eaf01de2f3a07ac0b91eae035c7cc806f01f23ba40d580f483a315bc41340f9831201f45638f910172074c7ab40b981f23e4c05e80bb1b963e3405c8f871cc2034c6fe80d71f3207442568f9708020fec0f8c18901760ab415e82b31ee23e240f8805b1f520a8a0e8c8510f9e1f6c01a809081f302f405d80b91f0e3984069881080fb035c7cc856900fa3e4c07c8dfd225a1f343e988690ff620646da8f950af23ba40e88b771f223c7c63c81b31d5e3ee415fc18d1ead03e603e8f9301ae3e6406580d301f239847ab8f950af23ba42ee857b0fbe07ce40c882281f301f47c980cb1cc2010406b8f99096215a46da886b0fb62b5a03ec56901ae3e6403e80b30162137c7ca84650af23ba42338f9b03121d343a4874f01ae3e6405e80b90176350c6fe80f91eae3e1c6e58e611f1a00d438685752a32039c15682b31e3e3d1c7c440f981ae3e6407ac5dd1e9601fe89a8dfc80fb01f407c81890e921d3c03f84670af901fe0c487490e9e0df407a857900fe513a07cc07d0ad2062406b8f99017237f407c8f5703e63ba41be80f50af23e5477b88191f7206a478f8ec9075907ceb1981d18ad206245bb92211e3d03e62b48189017a02e405d8f871cc221443e687fb01f23ba45bb86351e3d03e60c4837d01ea076c874407d8ad206243a687490e9e035c7cc80bd0176350c7c881d11cc201f47ab80d31b9637f47c682e303e606c40d98f1f1dd215e47ca88510f9a21a403594e707e23e5c51c80f9095227320f9cdfd006a02148a5407d9f22074c6fe80d51f1a0fb417181ad03a2398406b8f990bba0214847899700fa241a0e9c1ad03a2398406b8f99006a177489741d181ae3e6406580cf019a37f47c68f5707da06b483a418983a237f415f8e61019a3d5c06b8f990bba033c7c6805f03a63e5426f81891f3a0b943858ecb088e220c001803711923abc0d481911e3d06260e88dfd226a035c7cc82bf1cc203347ab85dd019e3e343e988190f4e06247c841d383a63e4c0e88dfd057e39840668f5701ae3e642ee80cf1f1a11947cd870d226a1f543eb883f111a23f47658ac083a707446fe82bf1cc203347ab80d71f3217740678f8d158644b43e987d71032223476589ef1f3a3e5c0f980b103a60fb4354495989ba3e5a15fc0bd017625647ab8dcb1f1a07446fe82bf07f525660e88dfd006a035c7cc85dd00e61f3c3e987db1032378c78f89591f260244564c4a9095a2b224acc1d1102337f401a80730f9e1f6c2bdc0d71ab63e620e8c0cb1cc2035c7cc857b1f2612c40e88f9501a63d5c2ee80d51f1a356c3f1888d0a1e1c342368f9a8af70744283c4671f2907460658e61010a034c7ab80d51f1a035c7cc8d430a0e3e4c0278ad9095212b47cb84010b3e548caa48a390b1e3c7c0d481d129ca05dc75780e101ce2564774857b02a657e20e8c4df00ca177440890a3235622343f588132b3e) (ReplayFast.packedGroup 6 0x15bc95b81bb040e12820e8c4e900fa14bc6a18fb083370af41598f71009a3e22094c09b00a6009408984e900fa14bc0a8819b08fa3f0c02581292afe40ea094c0530251066e0e485e90b5e320c0d0417f955222fa0a8c705004a044c274809b1f26350c028819b2aea06540c884cb055a3d5c39087970e523c7c0d48f9b0e363e340438f9d05ca39c436d84bc8253020c1b7411381363e4c0298113009637f401d8503022607143e6812900fa009402981130096026c23e84eb01920b740a88e6100a2132c0cd8dfd00be3e5c6a1819503223d5c3cb8f1f03523f243cd8f9c82a3014c089804b013637f47c98ab51f2d04a60298113009637f404d8f931f2e0fd401284691f2a138c0948e6110a212bc1be87cd0ad221d424584ed038a4832094cf97004a11a47ca84e301363e4c03e80530226012c6fe803b00be022c0ca81911eae3c7c03981a90f9a232427681c505ba0322089cf97004a3ba4094846908ea3e546fe856f022504a67748025025215a42b78f9508d637f47cb809b1f26014c55a8e61032a05b447b836e82533ba47cb809b1f260094094846b1f2a539c435886f0fb640cc5bb8f1f03223984020915682533ba47cb8dfd0227026c7c9803b156a39840c887cb1e3d026e012805300b211c42318dfd1f2a026c774856f02263e5c1be94e71cc221bc81981910759044e6fe8f951dd215bc0e8807d0225026e012805900a601f404d84b902271004274852f054a110204dc07d004a118c7ca84711bfa3e5c04d81bd03223984428837d09da1f342b480c90bb221d48fb91830b1e375c254852e813701f4029802501363d5c78f81a908c63e547cb84e308e237f408984ed038a032416e92430ad226e42ec83e50b5e49842d34113804a11c4029846f08c6044c1b785772a3d044e7ca8dfd0ad2539c078c87301731f5c89a409b81d6016405c402580a63e6404d8f9300b203c42ee8f57004a03ac05cc151017100967748f9901363e4c0128f950ade04a423981131bf904a677480251f3203c42ee8f57037601f4151847e81af13ec06440259f32026c7c980f10bba3d5c06b81bb00b2014c03e846509ee15742b48f630f0a1dc437f802506dd035e27084df09ba13fc06b8f9d1f2a3e5c7c684671bfa44d43e787db131e0e1a078c09b1f263e640298d43059e04a477480f109be3e54232846701ae0a02094c05901d605448468c8702521dec19883a70ae605fa078c2cf0376026c7c9805900fa03c42b4856f1f2a0ffc2328e130ee2197437f802582160092078c2cf0aba3e5420e81af01e115760dd807d09ee032416e8dd501e110767cc903502621f3420e850380e637f220ec2cf037601f415142cf80a63d5c20e804b059e3ba2098c8690ff6113400b8130883b37f47cc8f5701363e4c263841d1cc1131e01a88510f9e1f4c3ed88190122200c6f184a9159510766fe81f39f32064478f81a91f99026e03e809b1eae06ec0f982a382ba078a0f9c09b1eae3e641518dfc8137104c7cc80530bba07cc774804b1bfa11e489685790f9a1f4c43a88190136378c78f404b81d6012c0a980b883e707cc6fe82cf810606ac7cc805300ce54c40708fb9102e42d43c281310ad20dba0f9cf990bba44b40f987d285733d7c7ce409b89ee0ddc0e08f9701361762151c1951be239820e8c4c9097239841be8f9682273bdc0e890331eae2ddc078c18d1e3d014e0788f990aa6014c08982b91f2641e42638f9508f20b3c151841d1cc10b3e2b782cf02a63ba2263c46d1bfa44b43eb888d093e27bc7cb952d0bd218f42548f9d09c2142220ec2b920f23e4c089805301e23e642a9841d1f2a11b46fe912d0fa6225c2c3849f8bba3d5c27b901c883b0ae47c980f11f32154c6da84c710dd0ae6089805301e23e642a9842f0aba109c23984651bfa3e5415c8e61032a3d5c81285dd059e29aa15cc8510fa61f5c40c888d057215bc7748c871eae17746f18a091e3e12b451c8f96857321443e988970f9a1fec1be85871f2e17747ab8c8714720eb4774411380a603c47cc85531a8615a429f8f5d02263e5481281230222492423984271bfa3bdc81988970b0e17747ab8195037606347308f1f06fa2ddc7cb8ee92a16252c33d42a39b6a0104258865a82271194924405382323e6c0788f9900fa0ae420e8435093e0a8c23387850226014c2ee94df1ead014e53e8a850cce014c54142a39f3603c47cc8f95059e293c535850514e63f0c53a82a324160202167c56f059e3ba224fc76d01e20ae420e84351f363e64281847f2786127c2928f97095a39840ca8f570bba29f453f8663150914962e785e88a0704443b6856901e20ae420e8427086a01647cd8f990aa6119c80b8f95093e140c7cb85cf2a15140ea7384ad10de3984263c897032a161c2ee8f56893f294c52b866314a910767cc8f9320f211dc2f48f97095629442ee8f57037613dc92485d885733e6c0788f991a8616dc4268f5d085e14948a487471e063e4c240878700ce3dfc1c982b91ee2099c0f78f8d1f121c341598e61032a3d5c7c785028573184462a89ce83e307c4adf8a8c83e3198c41440f1823207c424f8f97057241e47c980f1083a1e1426385711cc212bc528858314ad15c6078849f1f2e07c483c82b9083a131c03e8d4300a2066c8ce855f18fa243429793df09d62bec77444c7a6fe))) (q (ReplayFast.packedGroup 6 0x13e0098eaf007a013c6fe815310a1013e06584670196066c0098eaf007a013c25481b502061fc48d5840100263abc51c954927623c7c2c794e51d8e3d5c0d8815b1f2106d67cc819b019610047ca84df009e12a42a98473036a3e6c3df81bf0e0e1c347ce8f8d09ea1284133923e837f3e647ca84df00263abc01e850d110e22143fa87db089106d6254807d0bb617742bf8f5706f206ec51c82dd03c63c7c0ab814a809f3e647ca84df0196066c0098eaf007a01f4048804f0fba1f8c86487f5111a040c2848a090afe3d5c229837908e63e6c386862305f23e320cdcf9900263abc01e8f97095a02443ee87f50206032c0098eaf007a3e647cb84ad140637f404887e3111a1374284857f1092141a0a9c15307f5032e7cc8f9300263abc6ad87dd0fea15645498017019506367cc80131d5e00f40c68f930ab2356c06587dd002e08e20c6c7051f32004c757803d031a3e5c25684dd009d06360c68f9903363d5c2ee84c706a1066e0c683ff06a2065e0098eaf007a214450184a90bd228e42c780591e3d06363828f9900263abc01e808d1f2a137c02784a9095a3e5c200818d1eae130451c859f2a923c7c2b0858f032e37f402c85b2832f100415287be831b137c0098eaf007a013c2568f9709521774acf88891032378c51c8f1e8313137c258804e82bb37f47b894451f1901660098eaf01ca1f343e791ab0fb605dc03e81b11f2213cc74d8dcd00b1054e3e7908101df0f1c080409b80263abc07280ef1526026c6fe411380263abc07281a9101605dc2c7807d20be03d47ce81cf0bb6403c7c980131d5e039427480e715261fc443485d9206e15a47ca84e71d7903d617c830501ea3e32077c0131d5e06a47dc8f990f423e4c807858f1bc1039e0d480131d5e03940738dfd10c61e844058f9302ee03b62c7900e81cf004c7748eaf01ca11c47c98a930fe21fec47c802480ff4f3c549405180fa14348ca87071f1a06d47ce404b838a06ec77488231ead00ce896914113dd00962358f94802700cc0098e61032a5304012403380663e4c0098e61032a3d5c0c88f1f035200942ed804b1bfa00ec897404b804a146c0198f93002639840ca8f5703223c7c0d48051004a01f405382ad0bb6350c0e78817103e0b442ef8f710596011c23a8f891f3607a47c04033802639840ca8f5703223c7c0d480250066012c029c4711bf9012e2ed81cf102e437436b84c91a860b42019c0131cc206547ab81911e3e06a401285db039e205c86e807f1f3200cc7ca84df002639840ca8f5703223c7c0d480250bb6073c40b889502523ba40258153038a154c48485690b0d00ce1a880131cc206540f98f56803712a426189590a11004e01285db00a63e4c0098dfd00363d5c01984c71f3100ce0198f1f00363d5c0098dfd004a176c03e88510f9e1f4c3ed8819039e06b47c884ed037e3d4c02ccf891d523e32019c01b011a00942da92a08037004c6fe803500a63e4c012818d03ae3c7c00d8ee9190e16f42f28f99140612a425695491f2d006e2f28dfd00be02142ed8f9900663e6c02c801b09be11947ca40599bfa1f34428401b835e1fec8d588c914f2006c16e83cf06be0e8c1f48f90806706bc01a8a0310a212a425687cd0fae3e5c8d5888d2a9e163c7678e3909b63e74383850c8027014c7c980251a86044c7cc80591eae07740c684731e3e119c7cd8f9509be00cc774856f035e039c00990351dea0b74424862303123e0a019c06708e6012c8468c870066109c077827a80b3044c7cc802500a63e4c02c808d0b6a176c0e485ed0f661ed40d080ed0382119c7ca84df02523ba4025815312121fcc21684731f36405c0a8c01d03e2290a094c1ab104615bc09888128227014c04dc4711f2501a62388f9880a7104c01285b51a86014c7748069013637f402581531c1e3194486855e81373c7c01285db1be221447cc87d31032378c0e9406980a63ba40758413004a176c03e8d43037a06347ab80691f2a0fcc04d84a9096212bc7cc8f9720be044c6fe88510f9a1f4c2ef85a310d220640c593d1039e0a7c35280b126661cac2b48e6e8227012c0a98e0f28fd026e0208a03106637f42a9804a80d306347ab80531dd203ac02080250bb601f46a1809b095202443ef8819039e06b47c8857909ee232c0348ac7070a0f6c08a93e91cc63b04197409b831a3d5c02080250bb601f408980910fb21f7c43a8819039e02c40d68f9109ee320c0df8f5f1f2e3a248944053808200942ed80530ade3e5404d818d1eae208c40a87db012212a4089c4af19063e5a04dcf1f004a01042ed809b01221f643ef91ab1032006c4118f5703ba019c918409b808212c47cc846b0bca37f47ab83fb078a551a029c0250082026c43787df00a602447ca84a9095e3e5c2f4858f19063c7c0d78236813700942ed903310322ddc41182bf1e3d014e1f980410bb6350ca778451089a539c7cc862b0162139c7cb85e51f3a3d5c4118809102e205415690b50fb636a45bb80911f1a3c7c25482b30b3a3e22012cd43004a026c7c9811300a612a425f8e610082280c6fe847508d63e6c7ca83f301221f7486491fb1f3a1e6c25d4053804a044c274807d0a5e0544730805308ea1c9c6fe8f8d07f60ab40cd4053804a044c274807d0a5e014c7cd81291eae065c0e8846b009605747ca8ee900ce) (q (ReplayFast.packedGroup 6 0x6b400b8f970116004c757801b1bfa017c01b90a48037006c7c9800d1f220bc42338f9500ca01a40d680171f2e022c544401b801a3e4417881ad002e3e5c04580131d5e156400d8dfd0066002c0328f9500fe12ac04dc46b1f3101fe00b8f9707ea004c7578045083e21943fb8102806700340198f908093005c7cb83f500263abc2ac80450846107c30884a9059a3dc2019c0171f2e022c0d682f1003637f41fa80131d5e156402290cb222e3f243fa9123219a204c20f84a9095e398402494a5055a45fc5498f8d002a373ca378f888037017c46c912c801b072400b8f97002601f40e3801b09da36c47c4800d1f260fd40198dfd02de017c89687cd21ba21d47af8f9d145e23ec0d481ab0b1e3c7c7748bd701e60f6c874403380fa00cc15c403d81ca3c7a019c00d038e01f400d84ed1b623d4c23a8f8d1f120bac00b8f970d323e4c7cd8709004a569c3179322801b006c02980131d5e00dc0e3807d003613b46d88f8900e61f3c3ed80331cc2023c75485ff1f1a003406540338f9e42043e690e500263abc01b81c700fa13b46d88f89002e3e5c8788f5f146e0ab47ce8e8905ba51bc147801521a1006e00b8f9700263abc03e8f99009e17747308f5f1f3a00f46fe8037006601cc2238f930f9a1f5c385805521ca22347c6801b014e373c16682ad1f123dc40f4946e807b3e6400b8f9700263abc01e8f9501363e4c255807f01cd026e7cc807d1ebe3e7401e8f95002e3e5c1fc809b1535039e255933081371c1c8fd90c9110e567a01ec07d1ebe3e740e380171f2e13dc0648db105ee3e247c6870b09ae00f2046c8fd2bfe20da03bc07d0e1a1c1c7c6912b1f3901662c784a6807b119c7c94017802e398401e80a500263abc00b8e61007a130c7c985592ab601dc296403d80263abc01e8f1f002e39840468f9300b252943d08dfc80b302347c9859f09e6004c757803d1e3e039400b8e611a862a4c3f891ab00b23d5c0cc809b09462c8c207858f02ee06bc0d886971dd23e446fe866f218901660098eaf007a3c7c0728a930fea06a43dc8f9900b20714073409b8d2a3c7c009807d1a86067c48b8379052a3e247d6879f1f2102362cf803d002e3984009807d0fde015420084c12a4615840cf844106f206ec1ab8e9680ef00f400b8e6100263abc03e80770b3603b40468559013503b603b859b007a005c73080131d5e01f4022809b9f26130c3f78f552a4502360098eaf007a3c7c072915900ee163c1d180131d5e00f478f80e502f501de1d184f3007a3c7c00b8e6100263abc03e8ed11f2601142ac808d1eae0de40dd8077205631241c184a3005a3e547cc84a92662217c43388690fae53bc6da912d1dd215a46fe8157029102360729159100d01de34a80131d5e005c73084f31da23e4c2ac804528fa0e8c01e8f1f01ca01f416e829f1f12040c3f890e51f5a02341478f9103ca07a41568f5f1ee253744e0403d807a3e6400b8e6109e6168c7688f9300263abc2ac804500ee3ba40c78f570bba4db2046c69505ba0e8c14f82911f1101de0e085a309e6005c730801300fa03cc5eb818f00ee3da47dd833907b6437a03bc0171cc2063c7ab85a317ae03cc2798ed11f26070403e80c9007a3e640248077095213140468b61053e203c7af860c811b004c7578559008a0fc4203841f1f2a01fe8918887141101de00b8e610092168c5eb80f309e6070403e94a5094601be1ab8dec807b01f400b8e61097e168c0e08a39070600b401186090316029c1ab89e4802f004c757807d011a00f400b8f57009e13a40378f1f0b460704807905f1f26156403f8ee901c64db403b85db09520ddc3b98e2080ff168c274921317ae128c14f8f8512364102037c0171eae004c757804f01ca06a407381c500b21fd4549809b1f262054807909b1d55016640b8112802f004c75780171bfa21440378f1f0f42016402780ed1f2501be00b8dfd00de3e5442887d3112e1f3c43087cd10d2004c75785a3009e403c80f8f930ad215641f98ebd2472162421184e70cc622d2037c0171bfa101c0cb4017802e11ac0274017809e11c423a8f931f36005c77481571755005e7ca83f300263abc2ac8065007a021403e80e30ade06ec03f8ebd247202c431194731f6e23743fe88051f12218444c81e9084643cc2c4400d801a37f4238804e801b197c02780131d5e00f403e806f140621441fd84a90f9a1f3c156886923564204a818f8d002e3c7c072916f0202154c1a28c8b2a2e003430f80131d5e039403e81531b860b0417983a30d66417c0d38174802f3e3415680131d5e03bc0a38f9d02a6118c7ca91fb07e2005c8d6959882a73e74a6e936b1f2e1ac41fc91fa828f01f400640ef9f1a0ab402d80131d5e28a416081ef0c3e187407780131d5e03840718fe31dd21acc0de8132819709a47cd404f828e37f406580131d5e013c0728f1f1f3200f45648a02828f054c0098eaf009e038c77480e51e3e03840c68f9904de3e6c1338f8d0e1a06f4041947f028e1db400e8a9682a70634046807d1ee2054c15685ff057a3e34179832482a7054c0098eaf009e039478f80e31dd2005c0658f99007a023c3ee90c908ce020c7ca947f0ad201aa0a9c15307f637f20a9c15d1bfa004c757804f01c63ba40728f1f037a3e6401e808d00fa17fc7cf80730f9e1f6c40184f31f2d) (ReplayFast.packedGroup 6 0x17f40b082170456480c24e803080d301a45aa807d0b022d8a03ec07d0b8e2de203ecb9100d301a45b1905b144501a6034858316f101a603485b100fa2e0439b8a2326ae421c20983f7014f04ac04dc081265101f65108a2280d301f45c0875700d236bc5578c2d01f901fe369836a80fb1b2c0348eb480ef1afc20b871c80d301a43d78b791eba2a8a034c7af1735014e511804f809e1eb4928405187be283a027ca11063e27e2025c9f9142101268c194a90d8e0f9c08b40458eba10c431c403d805e008c11740259136212a00fc09f05ad006e60080671ca9005e62f83212349004e2d78a80801b02ec17c86ee801701f40098eaf002e3e5c0058f57001a006c6fe8037003e3e4c23183ff08ca3e6403987cf2102009425484ad1cc21fbc0cc8055031e3c7c07281030aa61104856854f00163d5c01284a9003e3e4c00684631f32005c7cb84ad1cc20ffc02a801b1bfa004c757803700e61f3c840818f1e3e03940818553088228ac3eb888d08ca3e6c26e807d037613dc2f380c900a240dc16e857f0295009600d8dfd00263abc01b800d003e3e4c2318f9900e61f5c44680171f2e13742328f9b00163d5c28581bb00ed007e0098eaf003637f401b877700263abc2ac801b1bfa005c7cb83f5006e002c7ab88612102107c2578e61031e00f4549401b801a119c00d8f99001a005c7cb80131d5e3e4c02283f50956156420f887910be21942c78875112e371434a846d1f3602042c685890bb615a424f401b88d600360058f57002e3e5c0098eaf1f2a138c006801b003e00940ab84711f264e342ac8ebd08ea29644358f9b0eda42045338a93003a038486240259bfa004c75780370036005c7cb8d931f29007e00d8f95002e3e5c0098eaf29ce21cc3eb801f0fda37f200fc0171f2e006c7ca94e72192221c437889710d6218443b800b1eae007c2ed80131d5e013c730818f1e3e03940cc8f99001a06dc1fc84e3011601f43e380e70b0e162c0838f930aa63e6c8ca8081003a3e3434a86f7218a099c2468169005a3d2200fc0171f2e006c7ca94e710e61f5c0058f57001a004c75787ed18e637f200dc0251bfa15a40058f57001a004c024801f2bf205ac0ee801b24c2012a00dc00b1eae3e5402980691cc23e6402a801b1f2501262b480250092002c7ab800d036e01fc0a7802b005a03843128dfd00263abc01b878500e61f3c84081030afe16046c4407f80163d5c00681b700fa15a40128f950092078c6fe80131d5e00dc00b8f9707f201940458139009649840298e61031e3c7c072806908f2100c039894f006101a61f28f6680a7002c7ab80171f2e3e541fc84e300fa013c42884ed203e1f3474d858f0f4e21d47448490809700946fe80131d5e00dc0058f5700fa012c730804f140613b4254852f23063d9a025c01325ee418c0058f57001a06dc03e81e302723e542b5856d004a37f475780370ad2005c7cb83f909c60194045818f03323c7c2d380e5203e1e147cc847908fe05fc32f80730f9a1f3c3eb88690f6e4204446953f03ca17e419581031d1a216c2bf85811152142427c8c948093002c7ab800d036e004c6a181dd0b6a17942f3814d0292013c23c890d005a39842b08a2b29e6133422040258ad2002c7ab800d036e004c6a18157029a05244869063005a31cc24d922d0bce2eac012804f01f23982012c00d00163d5c0db814901c2005c7cb8f9507f2019404580131d5e3e4c0228a930ab21fdc23b86f914ce28543e0868b1ee2080c562400d9f2a3ba42b7800d1dd2005c7cb8f95004a539a019c3af217d00960098eaf002e3e5c1fc84e300fa21ac4378877206612342ab8b7718f20d7c78f8f911ebe47d4744401b80163d5c0dd80171f2e138c89687cd0fae3c9c43a888d1b8a4624a8a86d50b1e4f847ce400d9dd2005c7cb8f95001a3e4c2578e6100263abc07180171f2e138c0058f57031e3c7c0d7856f152604c43f8400d9dd200347cc8f9500363984029801706fe3e5a00dcee9001a3e6400b8f971f2a138c0058f5700263abc0c78f1f035e11c46fe80370ade01cc09887cc801b12a400b8f9700163d5c03e84ad095639847c987ef031e3c7c0d78f9500163d5c00b8f97001a42d40fc82dd03763e1c27d8f9d05ca0bac7c682c31f1100360d780131d5e3e542b794728017005c7cb800b09c613747ca8f99001a118c7c9400d802e3e5c00584e51f3a004c757800d1bfa00dc03987d310321f3c43080b109b601f42ac83f5083e12146f08f1f038203d4064400d802e3e5c00584e31f2a137404d400b80363e740068f91035a005c7cb808b00263abc03e800b1bfa00dc039914b0f9e1f4c17182e90fb620647c688dd0066012c0e08e610bba3c7c1618f990f4243c47c9400b80363e740068f91002e3e5c0098eaf00fa002c02482e305d23e3446e826703823dc478f80e5004a09d42388f9b1f2618441fa8a930846219c3fc402580263abc00d8f9d00fa00347c8800b00920ba446e81c11e3e03940e28ee9035a3e642ee87b90252141c7c9400b802e3e5c0098eaf001601947ca80251f32119c7c98559095601fa012c0650049012600d8f9d001a3e440d680171f2e022c88b87db1192204c0198e612196448c8bf8fb91f1a3e6413a84711f3601247c94033835a004c757804f237645fc1568da91f19006e0068f9105e2))))) (q (q (q (ReplayFast.packedGroup 6 0x283a0c6cdcb0341051635a8e2b0d7104a68cb8ea10c16182487b407b825201ec1eb80671b6d01ee03d812900ce17f46db407b825201ec22b948b13164d64365919e80f71d5403d4129831a065c094843908523f043ba8e8d028a0e441228e10825304a43ba8755087210a47e086010ea2065c4c594a121f621c2094c129032e066c4c5935d00561dd414e843b1fad06360948689032e066c4c580670eea1d5405d8fd70f1a1a2c2f5933927ce18740fe818c825310e42148fc10eaa117c33985fb025215220cdc7ad13e61b820cbc43908523f043aa83df032e4f9c77894a1144e262c83b419787be019c344861d03fa25d20c6c53712e90486675879681af06ec06b411988264b82076c0632a81026e04d812101da01b489d907c81db01b4033809b01da160489d926e81db019c04d87af013616d409081dd0bda063408c822700da02042e080ed032e2d245ac941717162cf20cbc06d013604841df83c3177e2e74314418d82560f0c60a411981361ebc09085b5140e13441a7806d173a191a04dc09b00ce249204dc06d02420464033861b013629c40c6409b80ce186c090809b03362cac1de8197162d066e09083bf07862efc0cbd38d204a10dc781829726b9026e2c1875f00920f0c615938d0826026a0c6cc770b06089a090c121031a065c0cd806700da1ec40d48ad4833703043d785b100ce07f4503861f239e1d1c3a7806d0816238c2fb419780ce1df462a939503fa0f1c10f839282430484033812b0786291a090c06702420f0c025412181020634090819703361d7c033806d16560efc0d48bbe8337019c2d885f30efe400c47788ed1156164c1a3804a832f04840cb87050c1e0634834942e82431df40cd8067272a01b40c68121035313549ae81f50c05065e0c68197150631f40cb877d03370e4c03386de83331dd49b083df26ba070434f87a8832f17cc3be818d010216c40cb87370efe400c47788ed1156164c1a380670225065e03685cd230619120c6c0670efa18ea090c3bf0241062e033804883132414ad18c6c82f707c45478a870cce290a0bbd0730c4105d68fa81a082df08a41d9416987860122072c18701c9058616f81e9091d05760c1853b10a6250c3608fff0f3a1ad20adc0670741055e2ea85d7230603220a9c01d0efd0536455826312e218620a5c5b5140d05262dc842a828f199c3874139872e1b42098c5b9066d04a6303824a823b1af424b4117872e1cea087c3d1021d044e0348b8e808301040c440f98be2106c2e240cb807243040c2407ba7ce438a027c5f51c0d012602787ab009220d45ba404f80922dd4065812b01f22de403d8b2f119e2dec040806d009e044a065c8cf00922dd449e92b080f74ac408b807b16e6233c9ae936106724c740c180ca822f01ec5b98117017e2dea08bc9bd119d044e03c8b7281f3233c024821516e901ee0248b7500f2233a024c0490cbe233c03d8b7b0cca02044d08b7880f74fc4024c0490ed203e43468b788093233c5bd875d00f6006c3bf88ef115601245a0885714e22dca024cb7b0eba1dfc47788ab01f22de446786c914ee16ec0528b73063e0b6c2f880bf0402012203dc0f916f231f44674049a3061dd430b8e0b082604ac372864100f601241f38493064103e61c78b7b01f22dcc53888ce81f3233c958838f16f626ec96990f3082623bc47a8201115603e45a08857003649249b4939481f31b3c1ad86050255029e3d587690ac5013e5a080f90daa2dd41cc86d516ea1a545a08b7b02262d6c3af8581014e006c20993690eea013c95841138daa2dd436981130036173ca0b8b668227117c3ab933f0a7e244207cc0f90b723d3c3ab8b7b02261d6c3af875d16b62dd429f838d06761d42089c5f30d2a1dfc36e80a681f3006c1e2841b154e03e495841078d92197c621915c8203019c58d83c3178503f603693a881e72dc40798b64816f02dc5c740f580ce4a52079c0f3168d014e0338d11009501461e180670095013e12490e68097013c0258a1c809f013c3448a24809f013c07a8e74809f03d4751404b80960e3c512404b8efa012c03680fd00a6283a025c04b009e288c0808050809f013c2e085cf1dfa283a027c1071446013c77f8a0e820f041c028c77d017e284c51284a900a2287c08989bb0826106c50a9249272901465128051142a16142c08a1b0b8e285a028ca251422014450c85ab141e27e40c39361150201b2028c117143614145128667142204740288a0f29a627e208ec6d30dea04ac2f9826a822f1d5c50887af01fa16c448b89f8822728444fc87af14260e3c51280fd0d8626ec20d8eb51429041e5088df3020321545074053825617cc1ef80530ea61eac4ab86d307be0ce409586871c7e0ed46d78a1902e216545094053944a014c50f80510da60f7c72c8a2314360204095861b26ba03e4142841306d6501c10088c111aa2a643268a1281fb28940368053143e01443808779141e09241dd405180da03f4028893081fb01b450d8ea3272204745074053944a4b4c47a87c911de230409585f301021d748018201014e012c029802711e227c4184828523ae284a029ca2300a6284c20d8c7d142903e642a935d257604aa07ac72508864e52079ce53025503be5e98a1481db17348c18f7a81cf1e5c3a183b281cb25dc1dc40cb83be02c614985e280fb) (q (ReplayFast.packedGroup 6 0x380c01594790721000e87d8227006601b40a9875d126a026c1af80a9054e23440018c4923824b02001c2ad0022000c055808701163c5c79188d7047902a6019806d02a61d7449a809b0ebe0d7c05680a90156021c04580c70e0208ac7918a451db205f48674227806601b40a9875d126a026c3ba822703de43ec1549099229e42fc16380c3018e0dcc585822b98924a349604227806602040438089042e3cac1368f34842f00cc036809b02a61d7449a877517ae422422f854a842b00cc103c5c70135080e045808522c507ee44e80870116064c10183bf03f5080e44e897d077e064a0fdcfd112fd064e043808b032507ce44e887d011602140fd89d50b8216b40f941fb810e022c7e885970a7226fc07489ca83e727747f689b6832725347e889528263064c4f6820311de230444e81fb03e626ac01980870116019c098833910aa4d7471f89a70d8a0a5c4ca903d126a3f444cf898d138a4802101c03303f600743bf875f1322171c086899b0b0a26320fdc19313da0d14019806d03f6267c794900483f700cc4b6876100da07cc4d580870116199c3bf88ef113a04c400989951fa2165c4c6853901d226420f9c03303e6019c4a281fb00da0f1c493831f0a4e1e220fdc067128a07cc3da85b503f61af41e38927122e145439f831f02621b9c75890fd01320f6a0fdc067128a07cc268899f0f6a176c043808b134e0f1c81e8927118e2ab4451898d1fa2258a0f9c99b03e600cc48585850136416c4c641f3806607cc4cf807500ce25141df86ed12f107ce0c983bf12f23ca44f641e980ce24820dfc067129905a64bd8f29136500ce01981bf02d107864f18efe837f00cc1e189ae806706fc01941898786254a019c067006606240ebc3c513da24820c4c033124e019c1e38944826325e41df8944806707545488189010a022c0eb80891cce0a5c14d8b0b0066060414981310ed24bc43d593ff11a63f5a0ebc131031213cc2518eb105362f640c08e088287050c4c241318ea6019c3d58130831306240eac067248a25141de894083a326041df895a83131eac0c48099013e029415687530022000c0558087011602240e981d5273e3cc416582c705860744a798f171e7a183c789820b103e20ec1f7830e83a31d4c0c487ab03aa019c0e881c9133d075604c85d31e020b2c2e881d5076d074604f809903a61eac0528753010e022c044939f1e620b2c75a94f303a1074e4d1829b06820edc1f1806e83a3021c0458089273e3cc478982c31e7a0fbc4c48995131a264c4d341c98786256a0c9c067128906263d581930ea606243cb41bf80ce12d490a418980ce12d20b4c06712d104c625a8f0082031d2c2a285410a86065c0f0854d006101d606f810100ea04c4080806d017e06d42c18ad307ee2902098c0df020201d408080df00da02fc0da8acf07ee28fa080c0df017e01b40da877d031204040988ab707ee056c1ac8dfe8263040405f806d03121df409883f702b60d642c18168826306d42c18ab8820306fc0808067119d04060e48101030606fc0c4813102d107260df806d031204040e881c90b7202fc11993ac83930a6c0e441bf8312040403681d3037e062408080df017e06d40c1858315be04c41e18b3c837f160c0df41d383920a8428c81d18b72048c17a84370e9e4da49c741c9877207243a782f483930ee419f8518837f037c0da81bf00ce502a0dfc761031204042dc875701be02fc036877d0d860fdc14d801302b6065c1ac81bf12aa31c20dfc6670a0a5554184801f0a3104060c480df00da02fc0da877d02020ef455f83f702b60d641e18b1682030ef42c181008313037c03383c3017e012445981890b062cf20c4c3c300da02fc2c2926f002624f477f81d6829b106c2c28049029a040208dc06724dd037e05f806d00ce45b40df80e901be01240c483c3023506264dd935281bf01b405f81c9037e0744074916d00ce074c0eb83bf00da02fc0e881e90b0a01b4307877d174a30240c48bbd180a141487980df2aa907a6033806d017e07441e181d780da1df45598113170e14142c2955516a22ca418490f304020ef490b8b1483a701b405f81c9037e0744074877d0c1e45b40338c4703a62c9c59d8ab302262d143bf85f121e623bc47a82010f920ef458985cf0536485c59f83090a6a1c4447086d3064e0e7c4b783b883a706fc07480bf078616145f841d18dca17542e787190bae08b477f89fa837f01b48b681d100ce06fa0e8c0bf036a2b8457989bb0826106c924801a839301b403386c3119e019c036916d0d8606fe0ff89bb0b0a104c92493a4836b0f1c0da41bd8b761b046f384d9014225820dac067036a012c2c282ad037a416c9d241bd80ce06d42c19396836b019c9a341b199ea33a43858cf8835f12dc20440e9821a224c0744145a2420b6a074c5c718fa03a40339249086e109c21a84131eba043429f92f7022200c40d783c3077a01240a28b8300da173c0cb4145822606c45218b470a0a173c1a18145016d06c603689bb032e004c58f41af821a492421a806701d210dc21384131eba3f742e7814500da30fc521890117f630dc61286d50cc226a2074c7ab01d1066e03395a8832f00bc0a2c6c30c160a640a2411780623ea4aca410d832e465c08b810c832f1dec29f8757232e3adc08882f52492109c01881fb26ba) (ReplayFast.packedGroup 6 0x626230817d80ce4b920b4c06702d22ca41e38461159905a60338b2902d239641ef8f4282d319c46018075181619dc36493a4828f054c3d680c91fee1cb417b87a8828306b417190bb1032051a044c1410111054e3d686f122d10506208804d2abd04363a783271d0e1592076c0ed0136054c3af810d078e0efc1e18acf10aa2efa086c15301da026c3af806716564e641de8855162d03b608680670b8e0d9c0a080ed0b8e019c0a9875d06f638944a440ed9ffa388a001c00301d90236001808c82cb000c8a54163800637620abc003174d051e00187ea8287000c88b41398006432a098c0030f79049e001906e81eb000c7f540c3800641c2060c16500a502b636185b50b824e1c88a80ab0e7e0e7c04ec5cb14c1012e03393a4804f009c025807b804e01ec97880f481171eb40ab85d70646257a044c4d10d35021e3d686f306321cb203dc07b00ce4aac954407b810e01ec53b808700f6022464680a9017d0226412808b00d9021e03d806715de1eb4412806d07be52a437883dd013901ee03d80868097019c025408780ce4c5203dc06700f6021c044804b01174d74149833907be1eb436494a90de24c74190895e811301d40368eff1919021e033808710aa081a03dc7550d9a02249c3807a8113019c043c06d1dfe012a03dc06700f606643d6804ba5462dba013c04b010e29c40258087004e02241d492a50cce1dfc47788ab2556022c10090f31c160f0c610893d183d022e3d783a90b6a02b43ab80e9122e01b404581a8815b0ea404585c714b502ae05d80bd175d022e333877f11ea1f243d78517220e13f4aaa814706121b4c4b9806d052a1062044c027254a009c03a8089011602ac42a80ac815702ac056c3c3178102ae03a935d06724d8414b8183078630842c286c517fe307c02e850081534d74149829700fb4d8419c807c81174c340134089877e009a043c38f01e901f698e81830bc5012e02583c7004d012e568802780ce0e3c5b8807d165a009c184830d154a29c45b4804b00ea01b43d785c70d860222025c07d010e019c5388b69165a012c5b592d3137623bc47a88c10f92022c054812a811723c44f8828523ae2cfa025c08700ce04e4025408780ce29c45b4820121e62dac3408085250e26b470d809b18ba117ca58408580ea0a24036407d80ce0204333866500fa2da45b58e690ee21ba2013c38f00ce2dc401387610ebe1d745838b5916d63174124874d277e012a013c067165a0e3c5b889c30da60214036812b0eea009c5b58681049212cc32a93670bde2da4801820102720ef48738b18810b019c1c78b712aaa2cb40428b69010e2a94361808b167e02fc054c8552569022e033850500921ebc2e380899d6a2d642c08b4a810f019c9904085a4ba4c4a03ec0670102199437a8b6a80ef01dc15b82bd1aa501de69582b31a5901a60218cea806719fc1aa8ecc805313b420640118d5639ca001c033002223bc01481530eba24d410480028053004447780030066075403480290ec21dfc32f8665126a050c03e893d25fa117c7d28e6900ee2b9203ec14300d200cc014801111de1d843bf8665126a199c0ea8003127a24ca034c069005304c4033802880d300cc00888ef0ec21dfc32f800300d21ffc48c87c5063e247a034c033002223bc03e893525a6000c03389eb00d2497447f407d83aa000c03e8067127a500a03ec00300660044477876102c61dfa014c3c3127d0046033802901520044019806700fa0124074858312a101f600186c301810046055801100fa22740018033010e022c04280891fa202b4061812713a2019c0fd829b017e00740528e8f1cd609cc732412780061fa40ea40c38116021c44e8fd1000626c40338947077e004c4bd40ad80fa29dc033860f0006251c1df816880fb02b409883c5125207a40458087113a3f444978003077e049c4914011818601f4098814300ce004203ec08b010e22740558fd100fa000c01981fd13a2004c03381d080fb12a4098806707862274001813112b6064c1de807d1281050e1e28130818721f410180aa815b24b41e381be815704c41e181be8007085400180ab13b9000e0018033010240f446188ad1d3a026c2098215249200cc09883c3037e16140c540ab806601b404d8585021a26fa001c0ab126a000c47788c100ce022c04480ad02fa050a056c0ad0eaa02ac49a800311de230443e80330262022406183c511e224dc4b281f30fce27748488a77136d030e061808b011227d40bec5f50d41030e019806d09a201ec77540ad815624d400188ef1182019c019806d011602244f381d111e217d41ef89eb22e21a8a055c00311de04c403381c9006601b40559361006604c40368339240214c444e8067010e022c2d08599031102ae019808100da022c04480ab24024d9c0fe8675044a084c8a78fbd0b4a3cd2055c0ab0cea2f2a055c03300da0cf4040808b011202ac1b681fd0cea438c70084071f7902ae0198081011219cc7d940a9878604c2014c1d7026100461e18920800700cc03681530eba026c49a82150b9e000c4ae807b1229000e019806d02a61d7449a8003049200cc03681530eba085c019806d06be00440558087011602140448e511e623c6c0148c49070608f47968f2f1e6611544154003806601b43ba90fb000602a406183e506e502a65eb90fb0556))) (q (ReplayFast.packedGroup 6 0x1d4c5f383cb186d031e98e8974801b046c0bc800d018e293403640c781ee003608d8681072a1ce408d862b0ad21cfc06e800d064a0354067845f275e09641288d77196a33446978d73007e05ca006c73f0e7a031c00640dd8e721cfc39e80dd02665184192417999fa046e3a1875302f209cc12e814b0236419c029411b8ea6052c39e878b0eb2046c2eb81890325046e3d3819d02361e4c39f87910bae0cb42ea8e111b96382406781a10d0e47d435a419d8e7a1e2c17b82f90f51046e08d85c9037e06720dac757036a54220e4c3c715ed06fe18e831706c506763c9878b202a086a0c9ce09275105e63a9814b1486046c3aa875902f2009494f87530eb2198448041799af209c43a9814b0e861d644ba93a9263a31ec704414d8f4e35ba0a5c7570095046e18f811b06361d0c3ac8c5f263a102a08dc691064617543c8878b22262a7207bc31f01571d643a993a8813f32bc65d8637198501f615e830e809702ac03e806d01ee012c03a809f00ce25ac3d840f9867e3dba07bc07d00da03e435f80f7005a17aa07bc0b7009601f403680ab013e053408d904501f21d542fe822502f2052c35f877d1fe6438c7d4902907c647ac3a880f70b3e154471686fb06ae064ca5280cf019a06740b3815a833b1a2c5c24193833a3fbc1b74179841a3ea4771414d80fa012c03a80ab013e019c0fe87b08297031c48e86fd29ee1e34116411b80fa01b4055818301f21afc2f540f980fa012c03a80ab01f2027e036806f85361b0c04f82d91d620c7410e806e813f026404f806f83a6060c0c0806e8027004c0f0407d80fa02ac42a804b00ce22ca055c11b0096019c41e40898312382203ec07d14e202aa03ec04b00ce24ac1d1935d26c238fc142817100fa022463b85852215022607688ef1182012c033814b008a0f0c09585f30111052e0a580ed11de227400e8067029a36ec59f414b81da23bc00e83c3043216145fa407d80ce012c055892b26ba0a5ca7b807c815b0c7c36490211f5502ae34d804b809602b40558206815b012c03685c7015a1bf488340ad8f5e16d448b873f13ca173405640ab90aa17342e080ab0949012e2e3804b00ce160407ed399078e4f1207cc0670f6102de39e801b0f5e02dc0e880fd01f2019c0e487730b024e6207ec0f900ce1da459c80b7077a2c940c993a881f302dc00d873d15fe03f40e4801b0b82019c3ba87710ee61d6c0a58581004e029c29a81790f62198c1e18b9717e60ca407c4179816e006c3d7873d03a1052e05b814b003503f600d80b701fa052e35f873d270d03f605b80fd0d7a1b94586801a81fb1da43ba95af0392006c2e087690ee6316c3b88a43016e1ebc3ad873d15fe0ca496e929f01f219840e88dbe816f1dd4036814b003617043b4877318b61dc452181c90f5e019c3ad873d01fa1c140bc8b8316e204ac59c80b7004a0f145588daf101a26a45a3417980da4a7c0368a4303521704033866102f20ca42e2841b275239240df8c5082f301b4ad740fd80361cf40bc8e4901f905e63b4877500da1dc43b9801b00ce05e40ea811282f3006c3ba806d0ed217043b88a43029606a43b98c5b0eb603f40eb8ca1177632446298329090e05e20ebc46100350756313805281fb1da4033877501f9052e00d84d100ce1da4480814b241e006a0a5c1d500361da43d781d702962bf20ebc769003617040ea877318b61dc452187750eb617040eb95af037f17d4194885d118a06fc74841d78f5e019c0a58ab083ab1da403392f48393019c3b481c9274d07462da89168393006c3d7877500da16d439e89170095064e3a28749032506fe1e1835c835317c42fa8c9c83331a1c1e04193a1fa1e8c4f2401b8332064c3b4877300ce05fc1e1801b1b1106660cc821f03321d1427841998ed210fc0c9c7730ed2019c56d817e8037006c2bf8c18831727043b28004831313ec3d441538d024eba043c40504ed005e34286cd119a1d340a986cd0d0a021c3d6931d002d05f601481c11e1d05a63d6872d20da1ea209dc77507ce148a053cc1300ce2d7a044cb3b025637ec5a54045808a30140be807900370224604813b17e202140538c0b01da23d43e488ef118200740be8045180a300c0b4801b0c9a1b4c0338b29077e2ef4a698c0726ba38fc1428e411fb505a60538c0b0b8e026c042817d008a30143d78e3510aa17042e584d28277019c0be813b18060114244413b965202140538c0b01da23bc455801d02fa0efc5de80a50276104c30c8e9d04021944603413b8112302404280a7181603b447a87c911de22ac00e817d008a30147bf8a9909fa08043878e0b02d1029e0c48045814e302c03393a5008a29c46014045810a0d7c0448c090be219840338b29014e302c07690f3078e23d43e4813b008a4a0c0c282e1214104ee0338b290112302404283c7159a1b5460388551e85029e03380890c56021408d80a727490216042838f18150216042806714e24e92042c38f1816300c0448c090cce2e543b0877f11da01d403385c10b8e2ca409d8329078e216c56685f1010a30120c4cc050cfa4c6c51e41698da6534c60340898316302c0448c03031201d48c1816900ce2ca41028acd0d92006c045858317f90226342808913ae302a044ca71011105a60c4816900ea302c0c5ca7b147905a60b48783181505a60b490f31809) (q (ReplayFast.packedGroup 6 0x50469340319b2e566a002c7570096014432f847d09d602140348397007a00c41e4800501fe1e4c3a1878b0ea61e4402b8a4300c2039c1da81810e7a1e2c3d4900b1196059a030c7550ea62fbc33080cf1769015e39f873d0caa1e4c3808fd51fde0344014819e807b094c034403180d2094c002808500a2197c0348031007a31d41cb805700c2035e2b4804280c32004016961c80af15646be403d8f261cfc9d783971c0900c6002808500a200c407f865f1a8e3514030873f0e7a00f2018c005010a014432f8031196e35f489a87cd213a015c030c55918e9015e07f873f0e7a18ac32a90ab1aae059c17f80db01ad00c600280ff010a014432f873f0e7a00c401ec0fb0ca900c6002808500a231d407f865f0e7e1d4c3c8847d02ce13ac06d80611d361ad40408a430c6215646c74005810a014432f806904a6001406d815f02b211f46528ce519be13ac89a91b90f9a33b484e80611d3633e41e98ce6800b01a43a980510eaa00141298c750eb20094042865f04020034077847d007a15e42b484570062358465b8d1d1a8a35f4683913511d215540d583690aea1f34194929b002a4274421813f0c5a216a018c25302ce015c0858175006232bc65381e51d0500f632f87530eaa094c3ac8025001a2004016803d055a04140aa813d02ea32cc6578cab05ce329a0bac00d02ea340c8dc8d4082eb44d43e98819217633ec8dc8d16827b32dc68e8d7d1a0e00ec0c94105a4ae07147b640ef80d2014400280850f4e071c07787530eaa0e5c3ac80250cbe1e4c39f879108fa2004a96802d007a1acc7b68081020a0b1c0ba41058ea600343c882d70322281493b40ef810a014432f942108ae15e40b385c70f4e042c02b87550e7e1e443ac8e1b14521ad430d4005810a014432f8069001a1cfc39e80ef08b2094c32a800502aa04146598d031a8246e43d38d60820b0214034805101de1164129800502be055439f873d0cbe195431581050f4e32ac6578ca7001a1cf43a187530eae0e4465b8e9906ca38340228581173d0416042806900a203bc22c8253000a057c0aa80570e7e1cf432f865508be18ac89a87cd0fa61f54872909d103220fc082813d02f207bc085803082f300343c882d71a7e340406891b91ebe355a09ec2ad05be42ac18783ef1a2d04160af815500ae1d543a987570eb208bc51481e5027e33fc68b8d3f10460b7c2ed817f05624d22002c73f0e7a197c32a862b001a1d543ac8ca519d233bc672912d05c21f343e7909d0fb642ac8c88ce703ca00140c58b53156a33ca002c2ad058e00144728f8b09523a9467940ef8cbe0672042c05102f201a2028c069001a1e4c3aa878b0eae1e4409e84690f8633046b5803b010a2a541298d4f05c201cc3e687cf0faa1f6c41f80ef00660ab4028830e81df1fec077800d1ad6055468582531a9e057c69388e906be46e46c281ab05c2017c0828b771a2606448fa8cdb1d523572082c5692a5a366c3d38fc91b4503be0aa8d0b04a6353c8dc8d850e7e1cf43d38654810b04f42348cc1001a35ac3e1803b00d21d543ab87590ab2010c03985690f9a1f3c84e908101de074401e839704a620046a780850c560b848c88015078604120e8c13d08d233043e1803b00e61f4c44b87cf10c21f6c02185690ab213ac39f8791055a0744400952d07e2366c20f8f8b0952336c06882c70a5e1ae42ed809b0b19074623487c31982116434b80e11c3503be09e87c30ab21d5c3ac80ee827b04f423e419d8e7e1cf49e5413d84da01a2078c7550eae100425c844080d301a400687550f221d6465a8d71033a095c0f68d792a26118c6b980f10c5618bc6bd84ef06061c0c09e8bd124660b5a09ec2ad196a1cfc3c886b9058e0fec66840f19ae2118c6b987550eae04f4acc84011aea03c4a9f413d9ae212e409e8deb1ae906760348d71001a11bc14041218e7a1e2c08f406980d200343c987550f161d5c3c887591abe32d46bd82e5007606741408d7903da1c2489695190f9a0ab443489c10eca569c66881211ae60acc2758d5505f615647ea8a64833b32d40348257001611a46bd95d91ae501a600681d10502067439e87431abe32d40058d7300760b841f980730d021f3c3d383891ade074c9198d5523b6468c1b280e11a0a07140a7856900d242347b98d1a83a732d401d87930e8235d42718aab02ca15a40d3856f1a0a48dc8fb85a7203d07460ce82571469067600687930eaa1e2c3c8875908d20a043278db303da06746688cb51af244b463a87cf0fb615640908765055a46cc7c592331ae906760f687550eb227040688db30e7e1e44163820f050e1ae42528c68827b35c42648cd0826700ec01c8d32818f24ec108400d833a031c134825d037e020c13981d1001a04f40b681c50eae00343a9875924ea0d7c68d800b196a34bc70e817f015e0bbc6bd81331aee0f0c83a413d8f261e2c4dc813d043507460df80c704e6020c65a82691a5e00e403987cf103a0974005869101b200343c9873d0f161d4c3ab804b1c96067473d8ddb055a374c1e1921a837f1d4c0b941938786551a0bcc75300a600748e640c78ea6031c0b9c7570096014a08dc7550ea605ea07bccc111ca336a063c0c709da24e2063c7570096031a06ec0750f61031e0638e09015503568dc8cec818f1d5c02587430ea61d6406340cf8eaa) (ReplayFast.packedGroup 6 0x1234661862b0d2a0c0c3814057995a184465c4051801a01dc6678cc9055e333201ec23f048a0482018c3030006197c002800d0eaa1cfc3a187530eae1e443818283181e012c4108a4305aa0ecc35c8af700a231a403b8cd28057000c32f800500ad000e27680910006001401580bb007a11bc02380e700e61f34434909d019600340188d651a82358c1f9807c806307340188d4707e6113c27387a71aa1039e0028003012200ac05d803d08de09846b98d711e4e139c3d38d7a819734d469983f3089e139c3d38d3c807b00346b58d3b007200f205dc02b0122000c002800d08d2118c6b58d3b008e00f603987cd0f9e42743ed81cd1a9e0c0469d800d1ad628dc06891a719b500ae002802b08c6011c048846900e61f3c40e87cd21ca18ac0018d3b001a35ac1b8827d104221646ae81e5055e00f2015c02b000a18ac001847d1a7600346b5879106e209f4410885905aa35748cd90f1055e12a407b402b8c56000c002800d0eaa1d4c3ab87910eb202ec065836f018e05fc0158279072e01d41e3822105b60b5406882fd146d00ae1808261005605b406d81b9019100ae0e186bb070200ac737816a819702ec002800308de18ac3d3873f0e7a1e443a08569038e15f4021814b01ce1aec1c080cb03ea1ad2065c003000a00343c880cb208214bc06882db0d0e0fa2073c00d04f220b46788ce319de3394aac8cf881971d4c00187590a3e08a44ba40bb80061e9c29481c71b6228dc2e387910e7e1ad43a9875901360f844ba409180061e9c66084690122019404f409199821d4c3ab86810096290a042ccc100cb098465a4031801a35940e68d488007000c00280310d0234ea018c00300621a04660403180ca000c01886811b2900c601c800300ca18ac39f873d010a11bc6c28659261600c4181807301b61f3443483792a7e366a042c00300ca259a03ec1e71db50196001800508d200346608d6b1a76361401c827d1ee6091c7b38d2680c3223c8934057801a09f201ed54502c1000e2768005001a00f402380031b1a33046b58d3b00ae036c2f2852f095201cc3e787db10c2449c66d8c691b360fd420f87930f161e442ac81951529015e00680031982001469d803d008e349c03987d5107e09f40068d6b1b0a0fb41718743246a46dc03e8d5d055a336c17d84b701a200a41da4003800a00f4023846900c2000c042851b00ae01cc3e687cf21ba21d43ed80cb095213b4893806505c63dcc68f8d21198e12fc6918aab1bae07e42b4858f04fd0196254873d0f1635f46bf8cd307e612fc6c084e31556375c24685690b1e1a541208fd680af00342548469000a011c65c8cab196e32ec6568e9905c606b402b806507e6328c25f8cbd09c607e404681430186432489188772a7e108415a848c810b00140238469000600340488085017632e46558cb7197632b474c806507e632d41308caf03ce039c41d90e10262489cb1c80e106be329c0aa90e881cf0b8c8db807d055a55cc65140bb8176032e6988f731a2902ee03987cd213a02ec68e8d1b04c2345c065963906be33ec0aa91cc817701cc3e687fb08d21d0c7b98d7d1afe0fcc6b782611a8a032caec82e102c60d7c6c380e1239a055468380f5025a2ddc2718d0f1b02168c0e092331e0d024600680470eae02ec0488cb91956156474c804481771d5c6998d311a2a15641f680448123010c2b480bb1a3e34842b783f31a3633ec13081c50122345a05dc75701ce156405d804507da35fa073cf731af902ee021856f0ad21d5c1f98559008a0fb46838d6f038a09846a280918196058c1af80e1029d02160238ced19c23dcc6524003801a11a40028d631aca32cc68c8d611a5a0fcc89681ad0f9a21a484e8d5f04c235040f392272c723b6c001835f1a06112c8e6804302aa33a2030c469000a00f4023800d1ece179482084a900c2358c6b28cb31ab233a40ca8a03199d01862348005007a011c0308d35012234c2030c005007a011c05d80730f9e1f6c7b385e5208212a4234912700c2021466b40619ece179482084a9000a00f402380bb00e61f3c3ed912700c102ee2348005007a011c65b80911975011e0998cb9008e32b2048cf670bca4104254803d000a02ec6568d3300e61f3c3ed88612662338c04880cf832a332205dcf670bca410425482dd007a015c030c061010b02942f2875700961d4c3aa875911621d5c3a98759010901862548753000a00343ab87910eb20b6c66a8ca307e601cc3e7886108420184042d3c104420c34034c205167101860da8075072e334202bd1270fc220fc1f5807c807b118c2378005001a33046b58d3b1b0a365401c80311ece17948208073095213243e78cdb0fb6449a018ccc1007200346b582e31a4e06b401884e31b362f441d28cda806305946604005800a1cfc02d814b0eb21d5401880f10f22125435c829b0eb21d4c4ba4031800a118c034826d04a61d4c39e873f0cb2052c521803109de1d543a1878b0e060c14471803d00c218cc02b8d7e80c3001403482530e7a09b439f84630cb21d543a9803d0296290c01887430f1613bc38188e3060a351402bc17b00a30e5c030403d80d20014129873d04da1cfc23186590ea6052c521803109de1c0c18282ff017600343c887591b0a00f429784c905ae066201ec00d1ad6016c2318d9501e2366c27180650bca)))) (q (q (ReplayFast.packedGroup 6 0x260068009000a1e4c3a1878b0f22011c00c8261007a0ab402a8821096e0d7c1b8839706ea0ed408d8d6b1a76361468582bd0366336c0c8823115290156130800d0eaa1d4c3ac805f004a052c02a8d2d0e1a4a7202ac14b078a015202fc00d1ad634ec1578d5c807b00641308047001a002400287550ea600f44108371072e0dd40bd800d00be35ac69d8d851a1600e417181b302ae368c9198d9b09ba059201ec01904c200340028791008e0b540348d6b1aba0b7c0048d3b007244c486987cd0d2a5464872870b007a368c122956080d31d543a9814b15ed00f6006873d0f1635ac69d8d5d23fa00f40b086951b460e8c18180c506a50066023800d0012001400c88211abe34bc6aa803d21a635ec34a83032ac100660a5801880cb0f0c18a40558eaa1d4c3ac806480331d4c697800d1abe09143aa875900320154186806580d230da02ac00d1abe1c2c6bd87531a5e44c43ea883f0eb2015418793a91a5e00e40068d5f0e7a1e2c3c882db05aa48cc6ba84dd02ca069c3d38d6f03120fb47c38d1a80ab00346af87530eb20b8c6b783df12e9011e00682531abe094c12b8d7902961c3400cc7590ea62402004c00904a632d2004c00500ca33040a587530eaa00346598003197e1c3464f89f70eb200943c88283195a015c9e0820505b60b545e88821197a0dc41ba84dd196e329c17181b3024d001600280850d02003400180190012001431587911b3e01dc6d1864f1b2a11ec6bc8253008d006600480050006015400c86430c9e367c6d18077807a34ec1298d78807b00e438582e50576546200cc00d000601541218009000a18ac3aa87590d02367c6ca930b08f6137c36984132a263d3469d803900e61f343e78869103a54fc6cd8bd1007a357400c90d300c33a541054055800a0212023c2db1a762f4401c80731b3645dc8614009800a00343408d6a800b0024006800504a6357a004c009001a001465980030cbe18ac69691310faa092414188bb008d002600680051966000c6b4865f0c561e443838d6d0c9e359423d800904a634b489880390f9e37a43ed8d6717a2333c16d803d00a2023a01ec6af209100260068d5f000b000c00287090e1a368432780030cbe11fa002c0050c56000c124803d05ca015412980470c5622dc45e88690fae01cc8988009006234f4473864f1a69015601e82e50c5600140018d7700aa35ec45b88bd0c9e21a43eb8d7300e60024473403d8c560014001824304921d64006865f0eaa00f41418055117222f441d87d7062201cc42882ad006e062a02ac62b0eae012c336403d807a011e33686690f161d6403a8517146100f645e80b8806334e41298d76800b000c65f870d000900ae5e8953f1979001632f80030f261e2c3a9875708fe4f0c22e89e919123afc9f282470191000e00687550ea61d5c00280030cbe00ac23e803d1966015c13e8031073a117c6618709175a327a018c005001a000c32f802b08fa00f4659805704fa13ac3aa87530296327c3848cc306061e9c880803102f500f6001865f00560014023800d0eaa1d4c3ac803d1a5a358c30880730faa22ec13e8055004a052c94f40558cbe11f43aa873f0ea61d5c3c8862b073a116422f82470cd6031c78480810a361acc2e1950a807b000c32f8005001a09f4002802b008e000c03987d51176197c23e87550e7e1e2c3a987570f2200f4315839d08be01543848d3d1b1e184433580c701022b1428d86b50d6617a417d81dd0b51015622f862b0e7e1d5c3c8866d0cd231841238249010202fc78486b30b8617a201ec003000a00343a987550eb200943ab8791007a012c16a81c8807b1d4c3aa865f001a2084607817a8057118c03b805500c2466c04880050196000c23180d100c2466c02a8077005600f40738039017603bc27680290a8e14ba077c0d1032a34845248a371afd039e068805f08c600f469a84e3017600dc67181951a2a050451b8d30819701848cd805500ee00140018463005600f404880cb1a6a332401a80ba8197466c01e803900e61f3c3ed80bb234e335a05dc65f001a1d543a98de90c56093c60781f081230014001802b007a197c0068d651a5a00e46c98de90ade18ac681863f049d018602a8077000a000c231802b007a197c00687550ea61d5c254851b0a2213241cd81a700c2359469680391b2637a42b48c890cc2031a030c0611a6a3324271803502ca0b94171807d9a7a1e9c6984061807201cc3e687cf10ea1f6c8938cd71bd2138c1fc862b0c5e12344cc8cdc80ab01dc002800d00aa12a425c84c91a6e359c0308cd880ab01dc002800308c600ac01e87550eae01f40688bd100aa364469b8441007201cc1f887cd0fa621a440c91fb1b3a13bc29780c90bb63e0c0d381cf1a4501f603b80050006118c015803d001a01f469b8d67288a336203ec7930eaa1d5c200807c80ef000c231802b007a1e4c3aa875700ee32f42008bd1097201f607886ab1eca3fe40d2403d8cbe1cfc39e83030ca600f203bc077001a32cc276807d01a243c429780c9055a176c7c18cab20d6071c65b407d80ee466c2318cbb000a32b40068cb30056000c32f87530eae1e4416d8ca3057a469c3ee90c92a7e539c3158569049e303ca83407788c632ec1fc84e309da0014656800d196600ac00184a90992328c89387dd0fb2432443a91fb2a7e) (q (ReplayFast.packedGroup 6 0x1d5c019826d009600dc05582ad07de00d201bcf3b1a4900d689a87d5107e0c3c05782e113a6345a019c1bf0002003489a87d5107e1f3c40e800b072e002401880050ea61d6413e8681006a052c0198d17275200ae1708d15055a00ac187403382961c2c07f91350fa6225cab6923d006647d46a28d311b0e0b849198d8109ba03d468391f70ad217742c54033801a1d4c3c88759006500d6006800101fe000c0df800b072e00c43a987910eb234940a5956d247a360c8fa803385aa4ea2015c3c31ba5002e004800d00060004018800504f20a0434081bf226a1f5441f820100561d543a9875900160b8418782ad00660f1c59c90f3166100ce3ac81fe80571f3484e90e5061a0c2c0158d7700161c2c6bd803327ca07643d388dd1ade35540f58fa307960a2a019c30d0eae012c3a98759275236241e183fb0a0a33440528b4680570c343ea883f1aee346c38591b7029a35ea004c7530eb2044c001800100620014004802b05c244d4ad887d48057353468b802b007600d46a38ccb17a244d46a587d70bba137420a402b80e61f543eb883f111a23f46a287a71aa20b942708ecb23f2072c0b240098ea61d64089800100620024015803300e61f5441f8064806700dc01a8039019e338a004c009000a09b40198d4f00820ab401e8003000a3534004826d00021d543a987570eb2057c89a8ce509021f5c0219517111a15a42548c890bb6143a020c00904da00140198d4f0006353400080310eaa1d5c01e815f226a3394240847f0fae00dc02d83ff111a546422080b3223d00f68e6801d1dad00ce000803105c200ac1889173107500ae3a98759078e044a004c0010062001400582e11efa44d2000c001005632940048003197e1d543c587530eae145c65a815f072e32ac2ee8c891926037c64c4001805632940008cb90062001465782e100c6000c65f87570eb24adc01e8cc309c200cc25484ab096232f4651950b14724c9c0ca858f195203840758dc91d0100f600280090eae32d439e87430ea601044f485790f4e00f2020c003197e001465780630062000465c80090056329465d84df00821e9c6518cb7032a02346554033996a00ac65280090062001465782e1000632fc3aa875729e2142c156888700664384656818506be4732015c009000232e43a987570ab2012c6374009800632fc0008cb9001232f425584dd0f221e4c26780310e1a3304340870b1986001465782e100c600343aa87530eb232d41368cad00aa32940158cab0f4e32dc74c81ad17f22fdc5fd8b272602030a02ac7550ea61d5c3ac834b168600fe025880c805732b40018cbf000232e465e84ab0f221e4c2678031000a32bc0068759032a0b6c65182bd153e1112004c003197e00ac3c880310e1a3304340870b198648cc6588009195a0abc00682d50ea61d5c0258a0a807b0e448e6402b801a00140048279072e00ac0188003197e1c3466086810e16330c9198cb1195a0abc3c882d500021e4c3aa878b0ea61d5c3e8884f0ad2010c652815f0bda088406f8af0805700c40018cbf0e1a3304340800108f21494a9640098062000c65f870d021100060018cbf00620004386803d19810006018800900b600ac651803f000a32bc1708003197e1d543ab831110721f6c02a820f000212a42568e8b207e32f2000c00d0f2200ac0018cbf00620024651805b007e001465782e1062220e43ed8841111a015416b94f1012e43fc26e8001198632f4315923280ab1d643aa87572a2e12a404a403f8eaa0ab41598a29196100ae00481090056000c65f8bd1197a13740048031000a32bc17087550eae1c34a788311095220ecacc90c907fe32ec319953e807b02d4004402b8012016c0188755055a28a41588cb08013000c0188005195e0b840318cbf001a1d4c3ab827d08ca32ec26f802b013e002401e80550ad200fc4f4830d27dd01565e88cbd0eae1d6402194e7194a4324a478191032a04e40758dc6807f00343c9878b0ea61d5c3c885690ade097ca838ca7019a06dc46e82d4807b00340028cad195e00c400187930e7a1e2c3a987570f221d0416d8ca3057a23ac55d9507030a17b42b4835f0db25622004c005001a09f4232802b013e32bc65d8637000632fc26f82790d02197c656841300620b8403187930eaa1d5c3c8800909062f4491984f5080236ac16d8ca3196223ac01f8185007a20e44428143061e213c1e68509196e12a418286ab1fa900f60f390cd103a01841464009872e000c65f84df0062001465782e100c632f41fc803d008601ac65290c902be05540048138807b1e4c3c587410ad215bc653815923ee071427d85ed111500ae006800504fa119465d8caf195a079c018813f0a6620ac6518873005500c6001800d1ad232cc89a87d310321d4c0188d5f02e600340aa815f1a063b5468c4031801a33a40df8031000600346b48cb30f16145c3a987591b1200346af8037226a1f3c840803d1a06038c08180478afe010a01ec00d02b2177468c40318062000c3aa878b0ea61d5c28b8075008615a40634031801a0e5c6af40198b02010a004cca7035632aa002c005000600343aa87530eb200246b480191b3e00940a58031007a081464f830d186d00f60068003000a1d543a980090032367c01e82530f2201a416a8821072e054201ec003001235da00cc2611aed) (ReplayFast.packedGroup 6 0x102c0258fa508861a1a00ec04b003a14fc02b80550202026a00ec01d00aa015c032804b00da01d417a86c30a32065c14c85bf0b86382416a401d80aa012c00e88311221007602582f500963b7c00e80ed11de22ac20986130bde019c74e812b1376012c21383c30055019602a820f043a14640254063846a4542015c02b1871018608a8abc80bf16ec0c1818711e5016e0c08183014a1b3c74781450161015e001804a80ab012c02a908700ce28b202ac067081601d430d83390252019c07e80670b06233a028c1b91b9a2722026c53920ba1d8c82940479cb21ea452186d3163900d63648034808717042e6809c807b0e3c01e4041964608d4714403d983228fc0208c110086000c01e88ef01da01b403a83f7210d00f660c8a3f00864da420980030082304401e8067165622ac1e38e9d159e0fdc60a404380963062020c067165630641e38a71159d00f600e80810cce198c03a8c1707fa029a000c001010d00ee0008eb2807300049c340378002278201ac0011e0100ce000909e80630004771402f8002192a015c001206100860008dae80330004a794015800249fa006c0012699002e0009094800f0004202400580021e5a001c38f0d0616dc217856700060524017842f0b6e001414c8913138d001600281250815000e00191c3029200bc2178125066a01b40cc4005a38600140038001085e04d448785b7154215944ef874b0a8a002c779800d014a237c343400da4264af440782a10d6d002e2db842f026a243c9b480a12822068c0c081e2800f00148e180070291002609a94f7138e48bc16b40078002048c21781350b6e00bc00392bd0542057407c4007814a064407c8686800b10bc834824d0a3621b408881bd032203e2001c0032386009a001c00320d210bc033858f0c360cd402e802f0a31000e2db842f000620c402e8f751de604444b04003800a144428f80030a25001603385b7085e00147bf84cf0926243c001840a800b019c36786c10f1a283430d400386720f6c1d983b5053e060406440018ea6052c0298083001600043488001001a1e2c3c887350a561b840048001000e1cfc39e800521da1e4c3a1878b0ea61d5c3ac8741000614ac28e800b076a012c32087a9002a290c53186d31fee169c09d807b0032292c58e8f5a80330004001800b0e7a1e2c3d487170ea6001c39f800521da1d5c0258a431afe35143198d84802b002c00080030a3a14ac39e878b0c821ea424c939e80170004006878b0f221e9c86a4009800200345be81c1000200242958ff6800b1d5c00080030a4e1474006873d0f161d4c3c880050096002c717811f104200840f682d5233a0144111400b8002000c29585d703ee317a002c003048a00043c8808b09da0004295800d0f221e2c348872d00621cf43a18147038a0e2c1cb8004800f0004348800d002a32cc27b80010e0a1cf43a1878b0ea61d5c3c887350e5a475429580070062329c65b8019195e0e441b28a0105020bb441d88fd195606ec805815f001632c200cc015198213dc000800d0f161e4439a852b0e5a00c400380190eaa1cf43a187530606317c4538409195620bc74c94af003a015c61b40198002003423184652239005627b80010e0a00343c587910032000c295846308d21cb401880151afa358c68491b9226a351c3ea8303107e229c47e8d1e802b00640018469001a00ac68184f7000214ac3c8878b0e5a00c46b0803b00e61f343fd909d006635047b5801507a900ce0018469001a006468180010f221e2c396852b0606317c0be84091a1a20bc1af8a78805700ec27b8001000614ac00687910f1611a43968031005601ca018c30515f100ae3ea883f0f9a1fec00c800308d200ac01980010e0a00c41884033800200343c8878b000611a439683030a56006417182df1a0e355c417817d06be29e46874031800200343c8878b08d21cb4181852b09ee0ab406480010e864c740d7402b907e000400687910f161cb429587050056351447e80311a2d00ae01d80010e0a2ccc41f80010e0a00343c8878b0e5a14ac01588fd237233ec018c1bb1fed00ae15680010a3a003413e957919a60acc0268d56803300040068b7d000f0714000873d0f2214ac003400b86923292004c00d00021e2c3c890d4800f11a40a340058ea61d5c293836e800700040068b7c8003002c0df800702b2057c00480030002001401580d7003200c43ab87530eb20f0c0bf4031837e000c3c585168057003467281b119be1e9c06a4019801606fc003815f00061e2c3a98757008a00ac67a80470032145c617402b8006002c0df8007000244d43ea883f001200c4002870d02b2057c1cb87550f161d4c3ac8517005600cc170830f055a03749d440339a9e09b4694402b8e7a1d4c3ab87590e820aec18782dd05c23fbc672845b069605fa003c001000606fc89a87d5107e002c1cb8009006200148098033000e00d401c82bb061e02bc17080711a2d001e3a98005006e000c0df901300160e5c0188009000244d43e7881d007a001c03a87d5107e1d649d483ef0056345a003c30d0786001a01ecd151a720fb4385807c806f00cc00581bf0006404c1cb800900620014100826d006e0fbc01ac7550e7e1d4c3ab8759008a052c61b8b39185e2e7c94d8847115e401c2bf8a4302a63062019c00b000600240008031000a))) (q (q (ReplayFast.packedGroup 6 0x16c85440298d9e0a5c149801b076a42a41a081371515001600f8293050a00fc0338009001a00740028029007a006c00a83b50e9e0c9c3a480270f52009401784830f1a03247ed809911860b6c0d1884504023a1a01ec01d006b17cc018c3c300ae01b401e8329090e1d9c21e40298016019c07485c700fe004e1e1806d008a106c0204005803e0a14006801d007e17cc03380090da61a7446388a3000a05c400d83c300ae01b429e8028800b1e6c006801d007e007c36982930d2a019c00483b50e92004c0188015005e001437f82cb059237bc0ed80d302b61a4a018c5f3050a1a7446388a30786015c036853d13b6010a014cffb0085007e006801d007e17cc033800900a20edc1d981710302006c193874900523a3c00b878d2a42007c16b8099031e0644005879b006a0c1c0648e1102ee0244026803100e100d6129825500e9005e3d486d3002d00a61d98749076e0604014878d011100a61db805100520964128825b05b2063c0c88074805300e418483b30e9a1d2419383b700360604006801d007e17cc18b8e09063a05c40058067005213cc3108e11025e024401a804d00e100fe0378064802f1654050400d9e52019c00b8065001200fc53b80a10d9a00e41e18079012201dc03e85050daa0032021c04501d200f2020c487011a022c1b088a1010e21fc46d403f80ce0024794806514ee006c00a8a07004a00bc3cf879b0f320edc1da828505261d3c193874d0192009c04c8483259a548c0d19285047603fc0488201069a17d47564035806a013c46088d5011a1c4c04340358daa0232018ce1100621b5401a40318bea28cc0184035878601da018c3c30079009e2d38026805f174c01340258ba2009a00dc187004d00562d780268027002c7eb4009802600cc00480030b9e05fa004c01300660124037801b00d202dc012924b14ee007401780090fca3dfa004c5bb0d9e028c0528a770066144428f8015067e0024708402f9eea04bc21284330a22147c7f88fa903be05ba012c01b002600cc0bf401b8006004e03780650016044c0398013003a006c0248505004a009c01780e901020c4ca168052805f01cc0328027090e044c2828069007e14d497091b110f500962e7808100360124012857f00d10096012802f0da601bc2a087712852018c39993b0805f002c0898073003601240378065002600742f9802f286a231c44088db082600fc0748081146641e4013402f804a1dc4039806f00ca120c2438027046a261ca1485af01ca1e7c3a7800505960a5c0188bc9022a014a012c00b022601cc00d80490a0a01bc0328013003a17cc04880250daa0d0c199927d007e009c2418df88037004c00e807300de019400581130b82009c00d8091004a1b540278615118e01a445180e90129006e00d8701220d006e0378013003a00e43ca85cb00e6170401387af0b8e24c404083e107c614e40648095113e22447c18fcf01fe26d42ad80688027027436680730016044c03780650daa00e40248505001a009c0098e91273a120c14280e4802701bc03280730016044c36a86cd00720124282800d004e230446a864d0cbe0102006c04f118e220408c8a5c8017006c347801b0126002c00d865f005e1eb4033800d0e2a00dc34280350026007401380650116505c04f403780ce020a005c06725e201ac00583c70095002e97887ad005e023c38a807b016e003403680350016004c01380650a6a011a00dc08f006e1eb400d86c925a100de00d811d0085006e02a802f0f5a006c2eb83e3012e422c00b931d006e1c540c083270e920ce41db87a9050a1b4c3c080650122007404d810f010a498a04bc01b012e1c8c38f81690e924c7204bc02f12321a1a00dc02f0f5a317c98387150035024e3478018811f4bc400c407f8b9e009a02ac7ad0dd6015403f86c9216501fe02a802f0f5a019c371861a80eb3da404b40558cf21bac72c8f530d5a41ec27b932a8087019c30d802f805e0e3c033804300e611841e380748087010c2e08027071e0194243807f0b8e02140478591113e22b42e584d1003a019c04994171c16015403440938a4e173432f872e811f0e3c2e0802700ca01fc05b87ad0b8e02143d3804680ab0814230805480ff0e3c03386490d92020a021c6e50b8e1af425485c100fe02dc48d8093008501fe35e864880671b3c019400b80160f8c1f080ac80a30d04132400b863e0ebc17e800b0d92014416381a10f1e0f8c4af40518d920b6c04c83e30155002e18f800b0033019c047400b87c2006400581b90d9202bc0f191b5019a014416b8eb104020a1403287ad020e005c398807f003902be0dc81db01571b241f08faa803306e406d86c90f5a006416b82fd1f55002e3da85e10015029e03980a1878601b204fc3c300e5027603c809080cb28ec032401d803a066a023c01d008d026e00e81a8812f00740604053803a014a04ac01d01e5024600e8a42811f00744ba408d803a2402045c01d274d021e00e8d88810b007462d4083803a4ea2040c01d16c901f600e8c2e80f700746054077803a310203ac01d15c501ce00e8b4680e30074622406d803a2fea035c01d167101a600e8b5680cb007461f4057803a2e7a02ac01d15d1012e00e8adc80571504013401d8056012c5888067003a2b54015806f009600ac074809a8057007403387b100ce) (ReplayFast.packedGroup 4 0x4d7414b8ff300024d8400180390036003400e80670016002401f805d0025000e0548001800600043cf8020800700041f183e10f3e000c2dc8eb5000a003c0d0876b033e0b2c4fe8111077213cc27b8117084e3f9a007c00301d2003400e803f0be6019c00480310035001600180e9000a00041f1803f00ce0024006801d0022483400d800e802300d4012400f87c23d9c2dc80e90f4a0f8c01f869500ce0024006801d241a27f40648dcb0056034c0139523259a4ec423d803b0cbe0eac16982011c1639140864003800200141f183e1001a00fc34a80670012002c001801b002a00944fe81a1034614847f7815b256e029c9d88010800b00041f183e1000a16d43cf821a800b172c7c1400380260072000c00d003a00fc03380090016007c149829700020b1416180390006003c00280130035001600f8001058a0a4c16182970006003400e803f00ce002400283950069001600a8004801f00fc0338009001a007407485b9006a006c002c0250319000e01f869500ce000c01080052152003c0c18f4500c2017a002c0d91515000600f8297052600fc34a80050d9e02941ec8029005e1dcc00085d5005a3842000c5bb014a1b3c14b90a922320ec40008ff2805b3d9c09b8e4f005a0162017c3d9005200cc149802f151606ec05e920c805f)) (q (ReplayFast.packedGroup 1 0xce49b0801b26ba000c007803900260a5c0028023000e4062007c00300024d8400d81710eea0f7c006801d007e17cc03380090f1a005a002c00107be) (ReplayFast.packedGroup 0 0x1c780370032003400e80670016002401f80010eea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42459 : (runProg 6 (evenMask 217) (s42459,get4 s42459 0) p42459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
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
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h44 h64 h69 h78 h84 h96 h100 h108 h111 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z4777 u12 12),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5610 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3677,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1021 84),(R Z4885 u12 12),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5805,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7025,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z3982 u12 12),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u71 Z1172 71),(R Z5314 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2033,Z6186,Z2033,Z2033⟩,⟨(R u127 Z2869 127),Z7246,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u78 Z628 78),Z4399,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1384,Z5405,Z1384,Z1384⟩,⟨(R u44 Z2245 44),Z6578,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3118 u108 108),Z7546,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z4795 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1735 u36 36),(R Z5628 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2607,Z6873,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z291 78),Z3738,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1067,Z5198,Z1067,Z1067⟩,⟨(R Z1920 u69 69),Z5869,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7062,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z483 78),Z4191,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1224,Z5336,Z1224,Z1224⟩,⟨Z2070,Z6322,Z2070,Z2070⟩,⟨Z2916,Z7324,Z2916,Z2916⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4450 u96 96),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1443 u96 96),Z5464,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 Z2334 111),Z6686,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7606,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R (R Z4831 u12 12) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1763,(R Z5650 u96 96),Z1763,Z1763⟩,⟨Z2647,Z6900,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z3803,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z1955,Z6022,Z1955,Z1955⟩,⟨(R u126 Z2806 126),Z7127,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z529,Z4259,Z529,Z529⟩,⟨(R u121 Z1280 121),Z5366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4579,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5513 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6742,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3323,(R Z7691 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1005 84),(R Z4863 u12 12),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1817,Z5771,Z1817,Z1817⟩,⟨Z2667,(R Z6961 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6110,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),Z7203,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z586,Z4298,Z586,Z586⟩,⟨Z1352,Z5386,Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z802,Z4666,Z802,Z802⟩,⟨(R u127 Z1594 127),Z5570,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2484 111),Z6766,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3378,(R Z7754 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z886 u20 20),(R Z4781 u12 12),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5614 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6828,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3692,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z4890 u12 12),Z1038,Z1038⟩,⟨Z1885,Z5814,Z1885,Z1885⟩,⟨(R u84 Z2707 84),Z7040,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z3998 u12 12) u96 96),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨Z1182,Z5320,Z1182,Z1182⟩,⟨(R (R Z2052 u8 8) u36 36),Z6202,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2885,(R Z7255 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z644,(R Z4427 u96 96),Z644,Z644⟩,⟨Z1389,Z5410,Z1389,Z1389⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6602,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R Z3123 u108 108),(R Z7568 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z4803 u12 12),Z908,Z908⟩,⟨(R u100 Z1741 100),(R Z5633 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2612,Z6886,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z308 7),Z3775,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1074 u69 69),Z5202,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z2755,Z7076,Z2755,Z2755⟩⟩,⟨⟨Z490,Z4211,Z490,Z490⟩,⟨(R u57 Z1239 57),(R Z5342 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2074 100),Z6350,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2924,Z7332,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z707 7),(R Z4458 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5474,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7622,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z4835 u12 12) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,Z5740,Z1779,Z1779⟩,⟨Z2655,Z6911,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3818,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1109,Z5232,Z1109,Z1109⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u126 Z2813 126),Z7152,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z541,Z4273,Z541,Z541⟩,⟨Z1296,Z5373,Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z7376,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z758,Z4606,Z758,Z758⟩,⟨Z1553,(R Z5517 u96 96),Z1553,Z1553⟩,⟨(R u111 Z2434 111),Z6749,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3335,Z7718,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4868 u12 12),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1850 100),Z5779,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6977,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z405 1),Z3841,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6126,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2855,(R Z7217 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R Z595 u108 108),Z4307,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1361,Z5391,Z1361,Z1361⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7468,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u96 96),Z5577,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2495,Z6771,Z2495,Z2495⟩,⟨Z3385,Z7776,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3449,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R (R Z4786 u12 12) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,(R Z5619 u96 96),Z1706,Z1706⟩,⟨Z2576,(R Z6839 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3710,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1049,(R Z4896 u12 12),Z1049,Z1049⟩,⟨Z1897,Z5835,Z1897,Z1897⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7047,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4022 u12 12),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5327 u96 96),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u100 Z2057 100),Z6262,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7297 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4435 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,(R Z5418 u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6630,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3204 126),(R Z7588 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,(R Z4811 u12 12),Z917,Z917⟩,⟨(R u100 Z1750 100),(R Z5638 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2620,Z6890,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1078 30),Z5206,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1937,Z5982,Z1937,Z1937⟩,⟨Z2764,Z7101,Z2764,Z2764⟩⟩,⟨⟨(R Z515 u12 12),Z4226,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5346 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨Z2928,Z7337,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z719 7),Z4523,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,Z5479,Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3301 126),(R Z7646 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z4852 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1789 u36 36),Z5748,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2659,Z6920,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3824,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1121,(R Z5239 u96 96),Z1121,Z1121⟩,⟨Z1972,(R Z6062 u28 28),Z1972,Z1972⟩,⟨Z2821,Z7166,Z2821,Z2821⟩⟩,⟨⟨Z573,Z4279,Z573,Z573⟩,⟨Z1317,Z5377,Z1317,Z1317⟩,⟨Z2131,Z6446,Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u125 125),Z7387,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z4627,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨Z1565,Z5545,Z1565,Z1565⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6753,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3353,(R Z7735 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3649,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R Z4872 u12 12),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1857 100),Z5791,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2693,Z6990,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2859 127),Z7227,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨Z1372,Z5395,Z1372,Z1372⟩,⟨(R u111 Z2226 111),(R Z6538 u28 28),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7491 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5598 u96 96),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R Z4791 u12 12),Z899,Z899⟩,⟨Z1720,(R Z5623 u96 96),Z1720,Z1720⟩,⟨(R (R Z2586 u54 54) u58 58),Z6857,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3732,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1056,Z5193,Z1056,Z1056⟩,⟨Z1909,Z5850,Z1909,Z1909⟩,⟨Z2735,Z7055,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z479 78),(R Z4034 u12 12),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1212,Z5332,Z1212,Z1212⟩,⟨(R u100 Z2062 100),Z6306,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2911,Z7319,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z693 78),(R Z4442 u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u84 Z1429 84),(R Z5436 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6654,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u127 (R u111 Z3243 111) 127),(R Z7592 u28 28),(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4819 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1754 100),(R Z5643 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2635,Z6894,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3795,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1084 30),Z5215,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1951,Z5998,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z7117,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z522,Z4243,Z522,Z522⟩,⟨(R u121 Z1274 121),(R Z5350 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6382,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z7343 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4554,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5504,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6732,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3318,Z7667,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z4859 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1794 100),Z5758,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2663,Z6931,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3829,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1127 u94 94),(R Z5243 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,Z6078,Z1976,Z1976⟩,⟨(R Z2847 u63 63),Z7182,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z578,Z4290,Z578,Z578⟩,⟨(R Z1337 u94 94),Z5382,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2151 44),Z6462,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7417,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z791,Z4654,Z791,Z791⟩,⟨(R Z1579 u63 63),Z5556,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u111 Z2449 111),Z6762,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3372,(R Z7747 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3665,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1017 84),(R Z4879 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5797,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u100 Z2698 100),(R Z6999 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5304,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6166,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,Z7237,Z2864,Z2864⟩⟩,⟨⟨(R Z623 u14 14),(R Z4371 u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1377,Z5400,Z1377,Z1377⟩,⟨(R u111 Z2233 111),(R Z6562 u28 28),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3059 121),Z7516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4768 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R Z5603 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6805,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R Z4778 u12 12),Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z5611 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R Z6819 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3689,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1022 84),(R Z4886 u12 12),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨(R u100 Z2704 100),Z7026,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z3986 u12 12),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u71 Z1174 71),Z5317,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,Z6190,Z2038,Z2038⟩,⟨Z2874,Z7247,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z631 78),Z4403,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1385,Z5406,Z1385,Z1385⟩,⟨(R u44 Z2248 44),Z6582,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3119,Z7552,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z4796 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1736 u36 36),(R Z5629 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2608,Z6877,Z2608,Z2608⟩⟩,⟨⟨Z292,Z3739,Z292,Z292⟩,⟨(R Z1070 u69 69),Z5199,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1921 u69 69),Z5954,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2745 u61 61),Z7063,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u78 Z484 78),Z4199,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1227 84),Z5337,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2071,Z6326,Z2071,Z2071⟩,⟨Z2920,Z7326,Z2920,Z2920⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4451 u96 96),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1447,Z5467,Z1447,Z1447⟩,⟨(R u111 Z2336 111),Z6710,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u127 Z3255 127),Z7612,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R (R Z4832 u12 12) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨Z2649,Z6904,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z3805,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z1957,Z6026,Z1957,Z1957⟩,⟨(R u126 Z2807 126),(R Z7131 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z531,(R Z4262 u96 96),Z531,Z531⟩,⟨Z1282,Z5367,Z1282,Z1282⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),(R Z7353 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4590,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5514 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u111 Z2431 111),Z6743,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3325,Z7699,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4864 u12 12),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1845 100),Z5774,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6114,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,Z7204,Z2852,Z2852⟩⟩,⟨⟨Z589,Z4299,Z589,Z589⟩,⟨Z1355,Z5387,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z6502,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3032 57),(R Z7447 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z809 u96 96),Z4674,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u127 Z1595 127),Z5572,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2488 111),Z6767,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3380,(R Z7757 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z4782 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5615 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6833,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3694,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z4891 u12 12),Z1044,Z1044⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7041,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z3999 u12 12) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1191,Z5321,Z1191,Z1191⟩,⟨(R (R Z2053 u8 8) u36 36),Z6226,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2888,Z7259,Z2888,Z2888⟩⟩,⟨⟨(R Z651 u69 69),(R Z4430 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1390,Z5412,Z1390,Z1390⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6606,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u126 Z3200 126),Z7572,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z4804 u12 12),Z909,Z909⟩,⟨Z1743,(R Z5634 u96 96),Z1743,Z1743⟩,⟨Z2613,Z6887,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3776,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1075 u69 69),Z5203,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨Z2757,Z7089,Z2757,Z2757⟩⟩,⟨⟨Z505,Z4214,Z505,Z505⟩,⟨(R u57 Z1244 57),(R Z5343 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2075 100),Z6354,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2925,(R Z7333 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u7 Z710 7),(R Z4459 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,Z5475,Z1484,Z1484⟩,⟨(R u126 Z2380 126),Z6717,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7633 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z4836 u12 12) u96 96),Z958,Z958⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨Z2656,Z6912,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3820,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1112,Z5233,Z1112,Z1112⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z543,Z4274,Z543,Z543⟩,⟨(R u30 Z1305 30),Z5374,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2125 121),Z6426,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z7377,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z768,Z4607,Z768,Z768⟩,⟨Z1554,(R Z5518 u96 96),Z1554,Z1554⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6750,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3339,Z7721,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4869 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1851 100),Z5780,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6980,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5278,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z6130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2856 127),Z7219,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4318 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1364 u28 28),Z5392,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2191 44),Z6526,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u121 Z3046 121),Z7474,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4683,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u30 Z1608 30),Z5581,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2500,Z6773,Z2500,Z2500⟩,⟨Z3386,Z7782,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z4788 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,(R Z5620 u96 96),Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6842 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u8 8),Z3713,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1051,(R Z4898 u12 12),Z1051,Z1051⟩,⟨Z1900,Z5840,Z1900,Z1900⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7051,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z476,(R Z4026 u12 12),Z476,Z476⟩,⟨(R (R Z1207 u8 8) u20 20),Z5329,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2058,Z6286,Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),Z7301,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4438 u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1422 84),(R Z5432 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6634,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3205 126),(R Z7589 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z935,(R (R Z4813 u12 12) u96 96),Z935,Z935⟩,⟨(R u100 Z1751 100),(R Z5639 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5208,Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),Z5986,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7107,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z4231,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5347 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2929,Z7338,Z2929,Z2929⟩⟩,⟨⟨(R u7 Z722 7),Z4531,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5481,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3302 126),(R Z7650 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R Z4853 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1790 u36 36),Z5750,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2660,Z6921,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3825,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R Z5240 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨Z2825,Z7175,Z2825,Z2825⟩⟩,⟨⟨Z574,Z4283,Z574,Z574⟩,⟨Z1322,Z5378,Z1322,Z1322⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7391,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4631,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1574,Z5546,Z1574,Z1574⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6756,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3355,(R Z7739 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3651,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u84 Z1014 84),(R Z4873 u12 12),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1860 100),Z5793,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2695 100),(R Z6993 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6146,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u127 Z2860 127),Z7230,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z615,Z4350,Z615,Z615⟩,⟨Z1373,Z5397,Z1373,Z1373⟩,⟨(R u111 Z2228 111),(R Z6542 u28 28),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7495,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z5599 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6794,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4792 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,(R Z5625 u96 96),Z1729,Z1729⟩,⟨Z2592,Z6863,Z2592,Z2592⟩⟩,⟨⟨(R u78 Z288 78),Z3733,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1058,Z5194,Z1058,Z1058⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z7056,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z480,(R Z4038 u12 12),Z480,Z480⟩,⟨(R u84 Z1215 84),Z5333,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2067 100),(R Z6310 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2912,Z7320,Z2912,Z2912⟩⟩,⟨⟨(R u78 Z696 78),(R Z4443 u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1434 84),(R Z5437 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u111 Z2323 111),Z6666,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u127 (R u111 Z3245 111) 127),(R Z7595 u28 28),(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4824 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,(R Z5644 u96 96),Z1755,Z1755⟩,⟨Z2642,Z6895,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),Z3799,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1087 30),(R Z5222 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1952,Z6002,Z1952,Z1952⟩,⟨(R Z2771 u125 125),(R Z7118 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z523,Z4246,Z523,Z523⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6394,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7345,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4562,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1499 u125 125),Z5506,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6736,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3627,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z4860 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1796 100),Z5759,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2664,Z6940,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3830,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1128 u94 94),(R Z5244 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨Z2848,Z7187,Z2848,Z2848⟩⟩,⟨⟨Z580,Z4291,Z580,Z580⟩,⟨(R Z1339 u94 94),Z5383,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6470,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z7424 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z795 78),Z4655,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1590,Z5557,Z1590,Z1590⟩,⟨Z2454,Z6763,Z2454,Z2454⟩,⟨Z3373,(R Z7748 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3671,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1018 84),(R Z4881 u12 12),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1867 100),Z5799,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2699 84),Z7003,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6174,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u127 Z2865 127),Z7240,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z624 u14 14),Z4379,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1378,Z5401,Z1378,Z1378⟩,⟨(R u111 Z2234 111),(R Z6566 u28 28),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3060 121),Z7520,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4771 u12 12) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1677 1),(R Z5606 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z4779 u12 12),Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5612 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4887 u12 12),Z1023,Z1023⟩,⟨Z1873,Z5809,Z1873,Z1873⟩,⟨(R u84 Z2705 84),Z7037,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z464 u12 12),(R Z3994 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1175 71),Z5318,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,(R Z6194 u28 28),Z2044,Z2044⟩,⟨Z2878,(R Z7248 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),Z4407,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1386,Z5408,Z1386,Z1386⟩,⟨(R u44 Z2254 44),Z6594,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3120 u108 108),Z7555,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4797 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1739 100),(R Z5630 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2610,Z6884,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z293 78),Z3756,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1072 u69 69),Z5200,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1922 u69 69),Z5958,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2748,Z7067,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z485 78),(R Z4202 u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1232 u96 96),Z5338,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2072,Z6330,Z2072,Z2072⟩,⟨Z2921,Z7327,Z2921,Z2921⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4454 u96 96),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u30 Z1450 30),Z5468,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7618,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R (R Z4833 u12 12) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1776,Z5723,Z1776,Z1776⟩,⟨Z2651,Z6905,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3806,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1106,Z5230,Z1106,Z1106⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨(R u126 Z2809 126),Z7139,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z535,(R Z4263 u96 96),Z535,Z535⟩,⟨Z1288,Z5368,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z7356 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4594,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5515 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u111 Z2432 111),Z6747,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3326,Z7706,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3637,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4865 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1847 100),Z5776,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2671,(R Z6972 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2853 127),Z7209,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z593,Z4303,Z593,Z593⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7455,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨(R u127 Z1597 127),Z5573,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2489 111),Z6768,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3382,(R Z7758 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z890 u20 20),(R Z4784 u12 12),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5617 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z6834,Z2556,Z2556⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨Z1046,(R Z4892 u12 12),Z1046,Z1046⟩,⟨Z1894,Z5825,Z1894,Z1894⟩,⟨(R u100 Z2709 100),Z7042,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z470,(R Z4010 u12 12),Z470,Z470⟩,⟨Z1197,Z5322,Z1197,Z1197⟩,⟨(R (R Z2055 u8 8) u36 36),Z6250,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2897,Z7278,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z679 78),(R Z4431 u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1391,Z5413,Z1391,Z1391⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6622,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u126 Z3201 126),(R Z7578 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R Z4806 u12 12),Z910,Z910⟩,⟨Z1746,(R Z5635 u96 96),Z1746,Z1746⟩,⟨Z2617,Z6888,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z310 7),Z3778,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨Z1928,Z5974,Z1928,Z1928⟩,⟨Z2758,Z7094,Z2758,Z2758⟩⟩,⟨⟨Z509,Z4215,Z509,Z509⟩,⟨(R u57 Z1248 57),(R Z5344 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z6358,Z2076,Z2076⟩,⟨Z2926,Z7335,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z713 7),(R Z4462 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z5476,Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z6719,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7637,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R Z4849 u12 12),Z961,Z961⟩,⟨(R Z1787 u36 36),Z5744,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,Z6916,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3821,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5237 u96 96),Z1114,Z1114⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨(R u126 Z2816 126),Z7161,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z544,Z4275,Z544,Z544⟩,⟨(R (R Z1312 u28 28) u58 58),Z5375,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z7383,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),Z4610,(R (R (R Z779 u8 8) u12 12) u14 14),(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨Z1559,(R Z5519 u96 96),Z1559,Z1559⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6751,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3351,Z7722,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1011 84),(R Z4870 u12 12),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1854 100),Z5781,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6981,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6134,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2857,Z7221,Z2857,Z2857⟩⟩,⟨⟨(R Z597 u108 108),(R Z4319 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1369,Z5393,Z1369,Z1369⟩,⟨(R u44 Z2197 44),Z6530,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u121 Z3047 121),Z7477,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5582,Z1614,Z1614⟩,⟨(R Z2506 u108 108),Z6774,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3388,Z7785,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z4789 u12 12),Z895,Z895⟩,⟨Z1717,(R Z5621 u96 96),Z1717,Z1717⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6846 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3727,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1053,(R Z4899 u12 12),Z1053,Z1053⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨Z2719,Z7052,Z2719,Z2719⟩⟩,⟨⟨(R u78 Z477 78),(R Z4027 u12 12),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5330,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2059,Z6294,Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),Z7309,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4439 u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1423,(R Z5433 u96 96),Z1423,Z1423⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6646,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3207 126),(R Z7590 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4816 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1752 100),(R Z5640 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2626,Z6892,Z2626,Z2626⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3789,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u30 Z1081 30),(R Z5209 u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5990 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z7112,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4235,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5348 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2930,Z7341,Z2930,Z2930⟩⟩,⟨⟨(R u71 Z733 71),Z4535,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5497,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6730,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u126 Z3304 126),Z7654,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z4854 u12 12),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z5755,Z1791,Z1791⟩,⟨Z2661,Z6926,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3827,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),(R Z5241 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨Z2826,Z7176,Z2826,Z2826⟩⟩,⟨⟨Z575,Z4286,Z575,Z575⟩,⟨Z1328,Z5379,Z1328,Z1328⟩,⟨(R u44 Z2138 44),(R Z6454 u28 28),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7405,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z785 78),Z4635,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1577 u63 63),Z5549,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6758,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3357,(R Z7742 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3661,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1015 84),(R Z4874 u12 12),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1863 100),Z5794,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u84 Z2696 84),(R Z6995 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6150,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z7232,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z620 u14 14),Z4362,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1375,Z5398,Z1375,Z1375⟩,⟨Z2230,(R Z6546 u28 28),Z2230,Z2230⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7506,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z849 65),Z4711,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5601 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4793 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1733 u36 36),(R Z5626 u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2596,Z6869,Z2596,Z2596⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨Z1060,(R Z5195 u96 96),Z1060,Z1060⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z7057,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z481,(R Z4042 u12 12),Z481,Z481⟩,⟨(R u84 Z1220 84),Z5334,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2068 100),Z6314,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2913,Z7321,Z2913,Z2913⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4446 u96 96),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u84 Z1435 84),(R Z5439 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2330,Z6670,Z2330,Z2330⟩,⟨(R u127 Z3246 127),(R Z7596 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z4828 u12 12) u96 96),Z943,Z943⟩,⟨Z1756,(R Z5645 u96 96),Z1756,Z1756⟩,⟨Z2645,Z6896,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),Z3800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5225,Z1088,Z1088⟩,⟨Z1953,Z6006,Z1953,Z1953⟩,⟨(R u126 Z2800 126),Z7122,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z525,Z4254,Z525,Z525⟩,⟨(R u121 Z1277 121),Z5364,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6398,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z7347,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5511 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u111 Z2428 111),Z6737,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3321,Z7676,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3629,Z87,Z87⟩,⟨(R u84 Z1003 84),(R Z4861 u12 12),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1797 100),Z5766,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,Z6953,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3831,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z5245 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6098,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u63 63),Z7196,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z583,Z4294,Z583,Z583⟩,⟨(R Z1340 u94 94),Z5384,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,Z6486,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4659,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1591,Z5564,Z1591,Z1591⟩,⟨(R u44 Z2472 44),Z6764,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3375,(R Z7752 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3672,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),(R Z4883 u12 12),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5802,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2700 100),Z7010,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u71 Z1169 71),Z5308,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u127 Z2866 127),Z7242,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z625,Z4383,Z625,Z625⟩,⟨Z1379,Z5403,Z1379,Z1379⟩,⟨(R Z2239 u108 108),Z6570,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3071,(R Z7525 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z856 65),(R Z4774 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1680,(R Z5608 u96 96),Z1680,Z1680⟩,⟨(R u121 Z2538 121),(R Z6808 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z4780 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5613 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6824,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z4889 u12 12),Z1032,Z1032⟩,⟨Z1879,Z5811,Z1879,Z1879⟩,⟨(R u100 Z2706 100),Z7039,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z3997 u12 12) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1177,Z5319,Z1177,Z1177⟩,⟨(R Z2051 u36 36),Z6198,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2884,(R Z7251 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z635 78),Z4414,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6598,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R Z3121 u108 108),Z7556,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R (R Z4800 u12 12) u96 96),Z907,Z907⟩,⟨(R u100 Z1740 100),(R Z5632 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2611,Z6885,Z2611,Z2611⟩⟩,⟨⟨(R Z296 u69 69),Z3763,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1073 u69 69),Z5201,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1923 u69 69),Z5962,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2751,(R Z7072 u28 28),Z2751,Z2751⟩⟩,⟨⟨Z486,(R Z4203 u96 96),Z486,Z486⟩,⟨Z1235,(R Z5341 u96 96),Z1235,Z1235⟩,⟨(R u100 Z2073 100),Z6342,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2923,Z7331,Z2923,Z2923⟩⟩,⟨⟨Z705,(R Z4455 u96 96),Z705,Z705⟩,⟨(R u30 Z1455 30),Z5473,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2346 u125 125),Z6714,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7621,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z4834 u12 12) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1777,Z5738,Z1777,Z1777⟩,⟨Z2652,Z6906,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3808,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5231,Z1108,Z1108⟩,⟨Z1962,Z6042,Z1962,Z1962⟩,⟨(R u126 Z2812 126),Z7146,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z540,Z4271,Z540,Z540⟩,⟨(R u30 Z1293 30),Z5371,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z7364,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4598,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5516 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6748,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3328,Z7712,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4866 u12 12),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1848 100),Z5777,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2677,Z6976,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6122,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z7216,Z2854,Z2854⟩⟩,⟨⟨(R Z594 u108 108),Z4306,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1359,Z5390,Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6510,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3034 57),Z7462,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4679,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1598 127),Z5575,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u111 Z2490 111),(R Z6769 u28 28),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3384,(R Z7768 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z4785 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R Z5618 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6838,Z2560,Z2560⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3708,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1047,(R Z4895 u12 12),Z1047,Z1047⟩,⟨Z1895,Z5826,Z1895,Z1895⟩,⟨(R u84 Z2710 84),Z7045,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4014 u12 12),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5323,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6258,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7281,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4434 u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1392,Z5415,Z1392,Z1392⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z7582,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z4809 u12 12),Z915,Z915⟩,⟨(R u100 Z1749 100),(R Z5636 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2619,Z6889,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3780,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5205,Z1077,Z1077⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨Z2761,(R Z7097 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z514 u12 12),Z4223,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1251 57),(R Z5345 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2080,(R Z6362 u28 28),Z2080,Z2080⟩,⟨Z2927,Z7336,Z2927,Z2927⟩⟩,⟨⟨(R u7 Z716 7),(R Z4463 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z5478,Z1487,Z1487⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6720,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7641,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4850 u12 12),Z969,Z969⟩,⟨(R Z1788 u36 36),Z5745,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z6919,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3823,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R Z5238 u96 96),Z1118,Z1118⟩,⟨Z1971,Z6058,Z1971,Z1971⟩,⟨(R u126 Z2818 126),Z7162,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z545,Z4278,Z545,Z545⟩,⟨Z1316,Z5376,Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7386,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u14 14),Z4614,(R (R (R Z780 u8 8) u12 12) u14 14),(R (R (R Z780 u8 8) u12 12) u14 14)⟩,⟨Z1564,Z5539,Z1564,Z1564⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6752,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3352,(R Z7733 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨(R u84 Z1012 84),(R Z4871 u12 12),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1856 100),Z5786,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6986,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z5289,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2858,Z7226,Z2858,Z2858⟩⟩,⟨⟨(R Z598 u108 108),Z4330,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1370,Z5394,Z1370,Z1370⟩,⟨(R u44 Z2198 44),(R Z6534 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3048 121),Z7478,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4698,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u30 Z1620 30),Z5584,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,Z6778,Z2507,Z2507⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4790 u12 12),Z897,Z897⟩,⟨Z1718,(R Z5622 u96 96),Z1718,Z1718⟩,⟨(R Z2584 u58 58),Z6850,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z272 u14 14),Z3729,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1054,(R Z4901 u12 12),Z1054,Z1054⟩,⟨Z1905,Z5844,Z1905,Z1905⟩,⟨Z2732,Z7054,Z2732,Z2732⟩⟩,⟨⟨(R u78 Z478 78),(R Z4030 u12 12),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1209 84),Z5331,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u100 Z2061 100),Z6298,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2910,Z7314,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z691 78),(R Z4441 u96 96),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1428 84),(R Z5434 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6650,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7591 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4817 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1753 100),(R Z5641 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3793,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5213,Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z5994,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7113,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z519,Z4239,Z519,Z519⟩,⟨(R u121 Z1271 121),(R Z5349 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6378,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z7342,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4539,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5501,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6731,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3317,Z7661,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),(R Z4857 u12 12),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1793 100),Z5756,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2662,Z6927,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z3828,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1126 u94 94),(R Z5242 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨Z2831,Z7177,Z2831,Z2831⟩⟩,⟨⟨Z577,Z4287,Z577,Z577⟩,⟨(R Z1336 u94 94),Z5380,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2140 44),Z6458,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z788 78),Z4639,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1578 u63 63),Z5551,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6759,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3359,(R Z7743 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3663,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z4876 u12 12),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5796,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2697,(R Z6996 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6162,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2863,Z7233,Z2863,Z2863⟩⟩,⟨⟨(R Z621 u14 14),(R Z4370 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1376,Z5399,Z1376,Z1376⟩,⟨(R u111 Z2232 111),(R Z6550 u28 28),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3058 121),Z7510,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4721,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1668 1),(R Z5602 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z6800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z4794 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1734 u36 36),(R Z5627 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2605,Z6872,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z290 78),Z3737,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1064,Z5197,Z1064,Z1064⟩,⟨(R Z1919 u69 69),Z5860,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7060,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z482,Z4190,Z482,Z482⟩,⟨(R u84 Z1221 84),Z5335,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 Z2069 100),Z6318,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2914,(R Z7322 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4447 u96 96),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u84 Z1440 84),(R Z5441 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u111 Z2332 111),Z6682,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7599,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z944 84),(R (R Z4829 u12 12) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1758,(R Z5648 u96 96),Z1758,Z1758⟩,⟨Z2646,Z6899,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3801,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1090 30),Z5226,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨(R u126 Z2803 126),Z7123,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z526,Z4255,Z526,Z526⟩,⟨(R u121 Z1279 121),Z5365,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6402,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z7348,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4575,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5512 u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2429 111),Z6740,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3322,Z7677,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4862 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1799 100),Z5768,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2666,Z6957,Z2666,Z2666⟩⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,⟨(R u7 Z1132 7),Z5259,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z6102,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u63 63),Z7202,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z584,Z4295,Z584,Z584⟩,⟨Z1341,Z5385,Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z6494 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3021 57),Z7438,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4662,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u127 Z1592 127),Z5567,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2482 111),Z6765,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3376,(R Z7753 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3675,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1020 84),(R Z4884 u12 12),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5804,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u84 Z2701 84),Z7022,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z440,Z3911,Z440,Z440⟩,⟨(R u71 Z1171 71),Z5310,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨(R u127 Z2868 127),Z7243,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u78 Z626 78),Z4391,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1381,Z5404,Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z6574,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7533,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z859,(R Z4775 u12 12),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5609 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42459 ok42459)
