import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 10805829785) (lf 8043735262827291246616) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 9150503897146556252218) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 720650714149552136) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 1080963973643681820) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 909804096448970764) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 8264952087519248678956) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 1103492968776024076) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 936831191771381782) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 1026940568519524363) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576050203) (lf 8855274923874838855732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1103489672254357546) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 91265774059558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 9371927857734559154200) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 8855464078357723643962) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 3408255) (lf 139275) (lf 139275)) (node (lf 12550774955) (lf 1008918473160097820) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 9150612001129799385178) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372026984762097385646) (lf 738671705970737172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235091) (lf 981883683873701940) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 8486421102795223040044) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531272257522515988) (lf 134700107284500) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 101165405241370) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85231410240267290920763402) (lf 1144040757645852683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 134703731900490) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227927) (lf 114361557975088) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3227993) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 810742494416699420) (lf 12148056227) (lf 12148056227)) (node (lf 14430036163) (lf 9150666036628746534988) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 693631311650439180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695903) (lf 1143997877296545816) (lf 1695903) (lf 1695903)) (node (lf 129753983303844) (lf 1026938369496236060) (lf 129753983303844) (lf 129753983303844)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 891794096388620308) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 9371927868729675431980) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 134700510019610) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 936836689329520672) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1946378261) (lf 1116976278524887064) (lf 1946378261) (lf 1946378261)) (node (lf 17114325167) (lf 9371927873127721943092) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 134703462809670) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 108863999950918) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 954862082686615580) (lf 1368103) (lf 1368103)) (node (lf 13960265864) (lf 8486529211176512684116) (lf 13960265864) (lf 13960265864)) (node (lf 130857051963562) (lf 765688908372852748) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 123151744991243) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1035953265466703900) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 134702523547656) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007269) (lf 765694405930991638) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551422750854) (lf 1008922871206674439) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 7527091336166825705524) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 1103496268921569316) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 936838888352776228) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 8486313005409049673752) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 8855274924974350483510) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 6051162634893771505672) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 130854232637544) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 8855392002071987912728) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042021381) (lf 8855392020763685584954) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 891813890416492552) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11141415048) (lf 954865381221548060) (lf 11141415048) (lf 11141415048)) (node (lf 1495239061920104516) (lf 9371972927815693402198) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194319) (lf 76972122898444) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1080958476085461003) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 9150395803058917769260) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 1103469879568367636) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 82470352175126) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 1144034161180262490) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 7896125296833490157620) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1103512761998884906) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 909828291207708714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9150593950447406153752) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 7896161338824648720460) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 126452897726475) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 1117004865827602460) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9372026973210245202010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 765693303735009300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136316053) (lf 1026919677798285323) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 7896161321232462676012) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 1103472078725873686) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 882790195266093082) (lf 2105565) (lf 2105565))) (node (node (lf 120407194820755) (lf 774702701744455704) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 8043744285419708792884) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 16443179112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 130854232637488) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 954857684640038940) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 8486466160781729382484) (lf 15503909063) (lf 15503909063)) (node (lf 1621361844068098150) (lf 693631314334793740) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1140957193) (lf 98965106622492) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1144031961552699420) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 9372063007504822370404) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 81370169409556) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1116992772206690358) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 9371954890327439704108) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1103486373048336416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067257) (lf 765702099828031524) (lf 17249067257) (lf 17249067257))) (node (node (lf 1946329101) (lf 7822194189957278826520) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866551) (lf 9150593965840568942644) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401054597152) (lf 134704133767248) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 111063023157322) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1026919677798285340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 8855473099850629562452) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941677) (lf 76971719917580) (lf 1941677) (lf 1941677))) (node (node (lf 936836693155217544) (lf 131948911755275) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62125695688749) (lf 1080990361923141660) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 1103492968507588616) (lf 15101206733) (lf 15101206733)) (node (lf 8523817079) (lf 82470351798294) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346069) (lf 1035944471588290644) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 8412535051706494795828) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1103512761596231716) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 101166210220070) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 8412535036313332006936) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 9371900852629469298742) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 909835982286176326) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8265105198911463276568) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 8486466146488078221370) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 855758701897170952) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3473785) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 1026922976333217820) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 9372026971011221946454) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 828744804740546580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 819754091852234763) (lf 46731190542357) (lf 46731190542357)) (node (lf 6863008549520194945170) (lf 8264979109117012951084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 134700106907668) (lf 14430134467) (lf 14430134467)) (node (lf 9372063017957162926262) (lf 828753601236353050) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 720660063086346376) (lf 1117015861950873696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155389082) (lf 8486421107193269551156) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 134703730999344) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 101166479114282) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9150548943038434689100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 7674512144379207122956) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 837753102634795032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1008922871206674460) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792259289136) (lf 81369766428692) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 954862087250813074) (lf 1080962874132037643) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578646) (lf 8855392013067104190508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 1103486372377247766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753864851676) (lf 84669375381530) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 119857371898002) (lf 918817891967795224) (lf 119857371898002) (lf 119857371898002)) (node (lf 11732696719070564040734) (lf 8855401024664405458996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451415) (lf 134702925856830) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 6980042800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 1026915279751708700) (lf 12148056197) (lf 12148056197)) (node (lf 14027382981) (lf 8265123246295321624660) (lf 14027382981) (lf 14027382981)) (node (lf 16040878283) (lf 720652912099065868) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731785) (lf 102263641554972) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1080983764853276700) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1103458883646619656) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 720658409657204758) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 981886982408585274) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 9371972904725949218860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254360342726) (lf 134700912541728) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249018097) (lf 90165859450916) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214846487) (lf 9371720692151699734552) (lf 2214846487) (lf 2214846487)) (node (lf 12819308705) (lf 9150611980239078457396) (lf 12819308705) (lf 12819308705)) (node (lf 123709823778976) (lf 16442441816) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162411) (lf 114361558089808) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188963496369373188) (lf 3342697) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282290339) (lf 1144013269854748700) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 9372062998708729348180) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 936849886958714892) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 139647037456412) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1144046255204073500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579089) (lf 134699302060040) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 101165136855062) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619751945) (lf 1144030862645379156) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438565912) (lf 1103489671985922086) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 7896044216647034552344) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 111056983359562) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 9150548914451132366872) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 9371927876426256826426) (lf 15369543875) (lf 15369543875)) (node (lf 61029808365607) (lf 5534689831825006821388) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112159850864772) (lf 3219847) (lf 112159850864772) (lf 112159850864772)) (node (lf 102816082665643) (lf 1144016568389681180) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8855446081551400173658) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 693635712381304852) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 954862086109429812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 9150422824656682041388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1103490770289606676) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 101165404913690) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302635262088) (lf 1080989262411497483) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 483357) (lf 7896161325630509187124) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 16442523696) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 909820589123387434) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 9371981900930087698456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504384708614) (lf 8855464088253328293964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108016365720617126) (lf 8781316788803793485836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 1026904284635267083) (lf 1695889) (lf 1695889)) (node (lf 11068262641749675245580) (lf 1117009263874179100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525072) (lf 101165002588180) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1237015) (lf 1144013269854748683) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8412679162496524402732) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 134700509560858) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 87966836195360) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236565) (lf 1008889885857382424) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325179) (lf 8412697181293080428596) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 134703328510020) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 104465953521726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 1144008871808172060) (lf 125906229502117) (lf 125906229502117)) (node (lf 13960265924) (lf 8486511196778003169364) (lf 13960265924) (lf 13960265924)) (node (lf 130857723248842) (lf 828753600296828940) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436088337) (lf 116557292929052) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1035951066443415580) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 1103472077786349576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 1144016568389681163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254360244374) (lf 134701180649508) (lf 135254360244374) (lf 135254360244374)) (node (lf 2105585) (lf 101166076461092) (lf 2105585) (lf 2105585))) (node (node (lf 4228112411) (lf 7896017195049270280216) (lf 4228112411) (lf 4228112411)) (node (lf 17181425848) (lf 9371981916323250487348) (lf 17181425848) (lf 17181425848)) (node (lf 1153045214430625952) (lf 134706147213416) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3309867) (lf 12348883032) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1253513) (lf 3342703) (lf 1253513) (lf 1253513)) (node (lf 15503646887) (lf 963870381587218460) (lf 15503646887) (lf 15503646887)) (node (lf 14698537163) (lf 8855419057754612645974) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574823) (lf 855760900920426508) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 918828891043889196) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 1103475376589717516) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 7674737329858134196246) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421454868) (lf 1035945571099918422) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1515673) (lf 8043618184630142189620) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 134701315244070) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 101166210678822) (lf 3227913) (lf 3227913))) (node (node (lf 10625473221738958618640) (lf 8265060162915189489688) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235342531) (lf 9371981917422762115126) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 6980091992) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 8265096191712208519192) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021443) (lf 7896161328929044070458) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727093284) (lf 6272631650169745866760) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 1116992771199516700) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 909804096851623948) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8412526040109193527340) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 134699570364428) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 82469681037334) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929289) (lf 1035947770123173978) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 9150422829054728552500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 1103496269324222506) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 882798990016774186) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8412724187497681911832) (lf 15235063971) (lf 15235063971)) (node (lf 13758931077) (lf 9150611983537613340730) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 12550791339) (lf 1026932871938015260) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 9371972930014716657754) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 828752501322055700) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8855355984270085161004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544182333624451366932) (lf 134700107366420) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140754200461496) (lf 101165405290522) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85232590831888008332066826) (lf 1117024657037197319) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 8855392017465150701620) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 134704134553680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 12348751920) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 819749693805658140) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 8043744303011894837332) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 828747003226963980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 94560953008135) (lf 1695919) (lf 1695919)) (node (lf 129753983303820) (lf 1035945568885194780) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027448523) (lf 9371981942711529554020) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279848181766) (lf 1035927978913873974) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 1103472079396962336) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754603131070) (lf 87967910264864) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1946378253) (lf 1143997876691763224) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 8412724202890844700724) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 1103512763877933126) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 108864000032838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 963869282075574300) (lf 56628540137507) (lf 56628540137507)) (node (lf 13960249480) (lf 8855464092651374805076) (lf 13960249480) (lf 13960249480)) (node (lf 1974509) (lf 765688909446594572) (lf 1974509) (lf 1974509))) (node (node (lf 10805715081) (lf 125351036682251) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1080989262411497500) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 1103486371437723656) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 765694407004733462) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 1008922873824018516) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 7822239241346715402292) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769431) (lf 134701180977188) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 90166933520420) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 8855247886883911794712) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8043735279319965663286) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 6272523563778688778248) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 936853182003937342) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 9150539907251877609496) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565911115702338) (lf 9150539925943575281722) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1099004218327990436) (lf 101164197281800) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 963872580610506780) (lf 101166211170440) (lf 101166211170440)) (node (lf 12248998395249496195084) (lf 9150621006130030886998) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194287) (lf 76972793987084) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509587) (lf 1116987274648551468) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 9371756731943835041836) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 1071939182069088278) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715631349909) (lf 1026943867054456843) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 8043699249423435006004) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960977617098) (lf 16443179056) (lf 120960977617098) (lf 120960977617098)) (node (lf 3326221) (lf 936849888971980842) (lf 3326221) (lf 3326221)))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 9371954879332323426328) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 136348502523915) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 1144026463994478620) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 9372063002007264231514) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 828755799856988180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 1035926879402246196) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1103473178237517846) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 909811793030365210) (lf 2007277) (lf 2007277))) (node (node (lf 120409073901723) (lf 810731499300290584) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672799) (lf 8265105214304626065460) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001951) (lf 134706147819630) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522841) (lf 108857557303344) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 963864884028997660) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 8855401042256591503444) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621361844068098148) (lf 693631315408535564) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 2214731789) (lf 98959536390155) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1008926169741606940) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 9372026979807314968678) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 81370840498196) (lf 2007267) (lf 2007267))) (node (node (lf 100615985504407) (lf 1144014369366392843) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 8486529189186280128556) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 1103489671583268896) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249067249) (lf 765702102512386084) (lf 17249067249) (lf 17249067249))) (node (node (lf 10477894764999764770828) (lf 7895981166252251250712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551866543) (lf 9371954894725486215220) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 134704133816400) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 111063023206474) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 1035926877187244060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 9150621005030519259220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 76972793659404) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 136348502523932) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 1117019159478976540) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 1103496267042521096) (lf 16174948557) (lf 16174948557)) (node (lf 8121147495) (lf 909828289865531414) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 1035944469373550603) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 8486322028001467220020) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 134701314867238) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 8486322012608304431128) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 8855401025763917086774) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 666607517547266056) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 936857580050448454) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 8412679151501408124952) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565911115702276) (lf 9150548933142830039098) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029942616135) (lf 891787499318853640) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1035930175722176540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9372062999808240975958) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735759) (lf 675621313871790100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 837768495797583924) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 8412553061706957799468) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 134702523645972) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 747682206444732442) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 1117015860944044043) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 102816283967642) (lf 8855355988668131672116) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410617757850) (lf 134704133701680) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 1071957877793341482) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 9371972893730832941080) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 666609716570521612) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 954846692946640920) (lf 1187975) (lf 1187975)) (node (lf 3288703013) (lf 1026937269984591900) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 9371972933313251541088) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837136) (lf 81370840170516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7822230218758660702340) (lf 1116991672695062580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 1103489670912180246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 828753601639006240) (lf 2089087) (lf 2089087))) (node (node (lf 119859250970779) (lf 954846689523630104) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325111) (lf 9150548929844295155764) (lf 12819325111) (lf 12819325111)) (node (lf 105784551419033653416149022) (lf 134702925938750) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 130849266401328) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 1035922479140667420) (lf 15369412773) (lf 15369412773)) (node (lf 13356277897) (lf 8486484175180238897236) (lf 13356277897) (lf 13356277897)) (node (lf 16040878251) (lf 7010501415318493364236) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473609) (lf 102258473926667) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1117012562409111580) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1103463281693196296) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 720658410730946582) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 1026922976333217803) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211594469526) (lf 134700912590880) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249018081) (lf 90166933192740) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 6862999526919656341528) (lf 4228128799) (lf 4228128799)) (node (lf 17248542905) (lf 9371972909123995729972) (lf 17248542905) (lf 17248542905)) (node (lf 140752589652128) (lf 16442523736) (lf 140752589652128) (lf 140752589652128)) (node (lf 3195179) (lf 114361558171728) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188963496839159814) (lf 3162479) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503515811) (lf 837769590141796380) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 8265123247394833252438) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 101164465717260) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 139646432673803) (lf 5570224147) (lf 5570224147)) (node (lf 1369155862660497424) (lf 1144050653250650140) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16175079633) (lf 1103512759717183496) (lf 16175079633) (lf 16175079633)) (node (lf 8523800663) (lf 101165136936982) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233365) (lf 981902375571374166) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622837) (lf 7527109350565335220276) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495457816) (lf 1103490771497566246) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777241) (lf 8264979098121896673304) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 8855464076158700388406) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 675614716802023432) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 1071967769371279434) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 9371909843336049639448) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 8412724206189379584058) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 5682263784414951669772) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745468587) (lf 954875276826345500) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 828750302298767380) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 954862082686615563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 7822338316140471222316) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1103492969312894996) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 84668301312026) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 1144039658134208523) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 8043735278220454035508) (lf 434221) (lf 434221)) (node (lf 15101305045) (lf 134706147213360) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 936842186887659562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 9150666008041444212760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511622) (lf 9150611993433217990732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870067985174806694) (lf 828744804203675660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 1035911484024225803) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1144030862041055260) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 9372026976508780085344) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 101165002637332) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 837769595309211702) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 8486466138791496826924) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 134702523695130) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 101165807943712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236557) (lf 1026904284635299864) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 8486484157588052852788) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 134703328591940) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 819754091852234780) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362498449544) (lf 8855446078252865290324) (lf 114362498449544) (lf 114362498449544)) (node (lf 130857723248810) (lf 7453232280287582666764) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5436219409) (lf 117656804573212) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1080987063388209180) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220432) (lf 1103473177297993736) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 747680007421476886) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 1035940071326973963) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1103489671851704356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105569) (lf 1071957877390688292) (lf 2105569) (lf 2105569))) (node (node (lf 6375596059) (lf 8043591147639215128600) (lf 6375596059) (lf 6375596059)) (node (lf 140750240546976) (lf 9150666023434607001652) (lf 140750240546976) (lf 140750240546976)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 130854232637528) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1008906378532012060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 9150566962934502342742) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574799) (lf 882782498684698636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 7822230229749414133804) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966672) (lf 134699570036748) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986667575) (lf 891795195497594902) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421438472) (lf 1035945568885194763) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 2039993) (lf 8264979113515059462196) (lf 2039993) (lf 2039993)) (node (lf 52232909840411) (lf 134701315325990) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 1071957877524906022) (lf 3260681) (lf 3260681))) (node (node (lf 87046200935750735069642768) (lf 8412634115505134338072) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 9150666024534118629430) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 693629115311538184) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 130849266532440) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 8412670144302153367576) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 8265096210403906191418) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 738665108900970504) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166211170440) (lf 1144014369366392860) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 8855464093750886432854) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 909804097522712588) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8486313016404165951532) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 134699570495500) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 82470352125974) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349911) (lf 1035947767908483083) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 9371783757939645825076) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 134701583630378) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244301) (lf 93464394334250) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8486511163792654336024) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 9371972912422530613306) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526567) (lf 666609713886167052) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (node (lf 12550758563) (lf 1035940071326973980) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 9371981937213971415130) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 738671708655091732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 1008905281637974068) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 9150503889449974857772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531270608053633044) (lf 1103512760522489876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 101165405372442) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 1144046255204073483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 9150539922645040398388) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 16443179096) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 12348801072) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 837764092583575580) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 8265105231896812109908) (lf 14430101703) (lf 14430101703)) (node (lf 1621357445551800420) (lf 7231817308207136849932) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 927837191354318982) (lf 94560953008139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1062944631225090188) (lf 1080981565829988380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 9150666049822886068324) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 909808494495481876) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 8855446056262632734764) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1103473178908606496) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754603065534) (lf 1071944679627096096) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 18143888187405) (lf 6641602569237720039448) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8486511179185817124916) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457315872) (lf 134703731114058) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 981883680853491740) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 101164465389580) (lf 1941733) (lf 1941733))) (node (node (lf 14026940553) (lf 126452897726492) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1117018059967332380) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 1103489669972656136) (lf 16174948559) (lf 16174948559)) (node (lf 2007221) (lf 101165136478230) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768341) (lf 1008922871206674443) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515703) (lf 7896026217641687826484) (lf 1515703) (lf 1515703)) (node (lf 53332287348761) (lf 134701181026340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 1071946878650351652) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 9150395792063801491480) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 630578717843881992) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 104460584681534) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 9371900836136794882072) (lf 15100813457) (lf 15100813457)) (node (lf 11953868503918561476612) (lf 9371900854828492554298) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 101164197330952) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12349390984) (lf 981886979388424220) (lf 12349390984) (lf 12349390984)) (node (lf 1495239061920104460) (lf 9371981935014948159574) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203907735783) (lf 1071933684510818316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801122323) (lf 1144008871808172043) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 7527091331768779194412) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7231844337501482516506) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 1035951066443415563) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454634) (lf 8265060178308352278580) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960977617050) (lf 134703328297008) (lf 120960977617050) (lf 120960977617050)) (node (lf 3162383) (lf 101166478983210) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 8486529178191163850776) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 83571943637016) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 963886874261880860) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138960) (lf 765693306419363860) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 810731505810817156) (lf 1035926877187244043) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364932) (lf 134700241125398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 936833390794637338) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 819738698689249304) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 8412679166894570913844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701903) (lf 1103489673596534846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 111056580591664) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 981879282806915100) (lf 11611185285) (lf 11611185285)) (node (lf 127008023109831) (lf 9150548947436481200212) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960171) (lf 8781343810401557757964) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473613) (lf 100064618266652) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1026940568519524380) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9372063008604333998182) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 1071938082557329428) (lf 2007251) (lf 2007251))) (node (node (lf 118208171548823) (lf 954865384644313146) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 8855464070661142249516) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1103492970118201376) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067233) (lf 765702103586127908) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 8486529193584326639668) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345375905) (lf 134704133898320) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 111063023288394) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 1080962874132037660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 9371981933915436531796) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 882806691430170636) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 136347495137291) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 1144040757645852700) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 134699301928968) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 936849887629803542) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 1080980466318344203) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622839) (lf 8855256909476329340980) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 9150404799263056248856) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9371909859828724056118) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 666607518621007880) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 108857960104006) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8486466127796380549144) (lf 2885984291) (lf 2885984291)) (node (lf 13758931139) (lf 8412697184591615311930) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616103) (lf 74773099642888) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 3539321) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 1080966172666970140) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 8412724223781565628506) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735727) (lf 675621314274443284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 837768490630152203) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 8486340038001930223660) (lf 3557187621) (lf 3557187621)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 828755800259641370) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 828746454143238280) (lf 1144037459715145824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483381) (lf 9150503893848021368884) (lf 483381) (lf 483381)) (node (lf 15101305051) (lf 16442392624) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 882798991359115306) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8855473066865280729112) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027664488512300269574) (lf 9150593979034708475980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071983720075411622) (lf 666609716973174796) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302673) (lf 954846689523597323) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1035944469373550620) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8855473106447699329120) (lf 7449747535) (lf 7449747535)) (node (lf 140753663541484) (lf 909828289731313684) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087049461892) (lf 1116991671687872523) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 134700241453078) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826438225983) (lf 828755800662294560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119859250946194) (lf 963853888912588824) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819325103) (lf 9371909858729212428340) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424395685918) (lf 1103496271069052996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391773) (lf 891817192172601406) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1080958476085461020) (lf 15369281669) (lf 15369281669)) (node (lf 14027382921) (lf 9371927890719907987540) (lf 14027382921) (lf 14027382921)) (node (lf 16040681643) (lf 738667310608580620) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957257) (lf 112159246352412) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1144034160575987740) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 1103464381204840456) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023603) (lf 738672808166719510) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1035930175722176523) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 9150620983040286703660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254360342678) (lf 134700912672800) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105593) (lf 101166076330020) (lf 2105593) (lf 2105593))) (node (node (lf 6375612447) (lf 7527082313574408159256) (lf 6375612447) (lf 6375612447)) (node (lf 17248542881) (lf 8855473082258443518004) (lf 17248542881) (lf 17248542881)) (node (lf 1153045214430625952) (lf 134706147213400) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244331) (lf 1071971072872398928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 918834384642424860) (lf 12282355879) (lf 12282355879)) (node (lf 14698520779) (lf 8412697199984778100822) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 101164465766412) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862660481040) (lf 6715425585324827770924) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15101206673) (lf 1103463281961631756) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 1071957876451164182) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945329673) (lf 1008923973335646294) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 7822257255745224917044) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987498008) (lf 1103496269055787046) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3178761) (lf 101166210547750) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 9150422813661565763608) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 9371972910223507357750) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 675614717204676616) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 114356189331536) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 8265123213309972791320) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9150593969139103825978) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112161729937549) (lf 3359103) (lf 112161729937549) (lf 112161729937549)) (node (lf 102815948431523) (lf 963882476215304220) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 8486529214475047567450) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 720657310145576980) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371454885892) (lf 963869285364187188) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 7896125292435443646508) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1103496267847827476) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477940) (lf 909828290133966874) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 50031738724379) (lf 1080990361923141643) (lf 50031738724379) (lf 50031738724379)) (node (lf 434205) (lf 8265096207105371308084) (lf 434205) (lf 434205)) (node (lf 15101305037) (lf 134703329247300) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 93465468403754) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 9372026936926361485336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 8855473095452583051340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 675616915825278988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 1080947480969019403) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 981902372551442460) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 9372063005305799114848) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 101165002719252) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 837769590141796363) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1103489671180615706) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388927) (lf 101165808025632) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830107) (lf 1035911484024258584) (lf 2214830107) (lf 2214830107)) (node (lf 12819292319) (lf 8855419039062914973748) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 1103512763743715396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 936856486981271620) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 837768490630152220) (lf 125906229436549) (lf 125906229436549)) (node (lf 114362498449544) (lf 9150593983432754987092) (lf 114362498449544) (lf 114362498449544)) (node (lf 130857723052202) (lf 747674509863337996) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9731940489) (lf 123151744991239) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1117015860944044060) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 1103475376321282056) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1108019663920054450) (lf 828755799991205910) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026202252887867526) (lf 1117004866834595916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 9372062976718496792620) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1103490771363348516) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 891802892078989348) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 8264952076524132401176) (lf 4228112407) (lf 4228112407)) (node (lf 17181425824) (lf 9372026952319524274228) (lf 17181425824) (lf 17181425824)) (node (lf 6913040483) (lf 5682227753418909384712) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 12348883038) (lf 3178801) (lf 3178801)))) (node (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 1026920777309929500) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300482) (lf 8412724221582542372950) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826572574767) (lf 7453376395475658784780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 954857684640038923) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 7896017206044386557996) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 134702523580428) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 891795195900248086) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929301) (lf 1117010364392734806) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 8412553066105004310580) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 891803991993270310) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 9150503878454858579992) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235375299) (lf 9372026953419035902006) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 828750301493461000) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 8486457120597125791768) (lf 10805780625) (lf 10805780625)) (node (lf 55530505150469) (lf 8412670162993851039802) (lf 55530505150469) (lf 55530505150469)) (node (lf 1099008066820260036) (lf 828753600028393480) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349391012) (lf 918836583665713180) (lf 12349391012) (lf 12349391012)) (node (lf 44535388872717) (lf 9150611998930776129622) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 936825694213242892) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1035922479140667403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8855247897879028072492) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 1103464382010146836) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 1071939182068957206) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715094462601) (lf 1117012563415990362) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276699) (lf 7822338320538517733428) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 134701583761450) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 93465468076074) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 8855446045267516456984) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 9150666026733141884986) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 9059926027) (lf 253963) (lf 253963)) (node (lf 837765199746654370) (lf 1080976068271767580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854109071898132620) (lf 9150666044325327929434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 828753600833699860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 1008905279020367883) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 1103469879702585366) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2105581) (lf 1071957876719599642) (lf 2105581) (lf 2105581))) (node (node (lf 102815008776339) (lf 1144050653854679160) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705567) (lf 9371900851529957670964) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 16443179102) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 12348882992) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 918828887084204060) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 8412679184486756958292) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598311524) (lf 7453178237092054122508) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1187857) (lf 98959536390151) (lf 1187857) (lf 1187857)) (node (lf 129753983254668) (lf 1117010363385823260) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040730831) (lf 9372026978707803340900) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 936830092259754004) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615582834835) (lf 1080963973643681803) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 134700912214048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243271870) (lf 828753601907441700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214830101) (lf 7527046284777389129752) (lf 2214830101) (lf 2214830101)) (node (lf 105015911309471) (lf 8855446060660679245876) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457250336) (lf 134703731245130) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 1008905279020367900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 9371972926716181774420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 855760899175481356) (lf 1941709) (lf 1941709))) (node (node (lf 14027071633) (lf 126450682527755) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1144039658134208540) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 1103490769484300296) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 82469278056470) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1026937269984591883) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 8264961099116549947444) (lf 12416639129) (lf 12416639129)) (node (lf 66526426882073) (lf 134701181108260) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 9371756720948718764056) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 8486457137089800208438) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 630578720528236552) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 909834882774548548) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 8043744270026546003992) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940561512599404548) (lf 8265105217603160948794) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820014244) (lf 101164197412872) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 12349374600) (lf 1008908577555300380) (lf 12349374600) (lf 12349374600)) (node (lf 1495237412451287052) (lf 9150666042126304673878) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 5903633724897170210836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 819754097288069172) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 9371765739143089799212) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1103475377126588436) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 720660608680460314) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349897) (lf 1080987063388209163) (lf 101715631349897) (lf 101715631349897)) (node (lf 104466155454618) (lf 8412634130898297126964) (lf 104466155454618) (lf 104466155454618)) (node (lf 120960977551514) (lf 134703462531120) (lf 120960977551514) (lf 120960977551514)) (node (lf 3211535) (lf 101166479032362) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8855464059666025971736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 8265105227498765598796) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 810731504870522904) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 981901273039798300) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8855464099248444571744) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792662138928) (lf 101165002260500) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954846693886673028) (lf 1080962875676033076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364884) (lf 134702523662358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941725) (lf 84668704292890) (lf 1941725) (lf 1941725))) (node (node (lf 102265185853586) (lf 837753097467166744) (lf 102265185853586) (lf 102265185853586)) (node (lf 11732696719070832476190) (lf 8486466143189543338036) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701855) (lf 134702925807678) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 114355115524144) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 1008900880973791260) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 9371909876321398472788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906463915) (lf 7231844329804901122060) (lf 15906463915) (lf 15906463915))) (node (node (lf 5435957261) (lf 102258473926663) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1035947767908483100) (lf 4228259887) (lf 4228259887)) (node (lf 1071971074416656582) (lf 9372063014101892137072) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 118209782161559) (lf 963872583899070522) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9150611975841031946284) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1103496268653133856) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105599) (lf 855774093315014692) (lf 2105599) (lf 2105599))) (node (node (lf 2214846491) (lf 9150359763266782461976) (lf 2214846491) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 8855464075059188760628) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140752589652176) (lf 1103512764549021776) (lf 140752589652176) (lf 140752589652176)) (node (lf 3326247) (lf 114361558040656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3309929) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419427) (lf 1116991671687872540) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 9150666041026793046100) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 909828289194442764) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 139646432673799) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1117024657037197340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 134699301978120) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 101165136805910) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 1117009264881107028) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515701) (lf 9150404814656219037748) (lf 1515701) (lf 1515701)) (node (lf 66526963769369) (lf 1103486373450989606) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187414) (lf 7822257240352062128152) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624713411) (lf 8412724203990356328502) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 936859779073704010) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8855401009271242670104) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 9150566947541339553850) (lf 14295802051) (lf 14295802051)) (node (lf 57731273252903) (lf 74773770731528) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 94567664820356) (lf 3187075) (lf 94567664820356) (lf 94567664820356)) (node (lf 10994520702000933650442) (lf 1116994970222805020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 8486511200076538052698) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 828747003763834900) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801122309) (lf 918833289090400308) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557072917) (lf 8855274919476792344620) (lf 3557072917) (lf 3557072917)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 765696604954247194) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828750302635278472) (lf 1035953265466703883) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 483373) (lf 9371864822732938641460) (lf 483373) (lf 483373)) (node (lf 14832853205) (lf 16442441776) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 891806190613872682) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 9150620972045170425880) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8486529206778466173004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 666609717644263436) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 963853892201398296) (lf 1433745) (lf 1433745)) (node (lf 3020201997) (lf 1080980466318344220) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 9371981940512506298464) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837136) (lf 936849887495585812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 954862087250813060) (lf 1144013270459334708) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 8265105209906579554348) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 134700241584150) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 765699903489130528) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 981886983952621714) (lf 981868287690506264) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 8265123228703135580212) (lf 12819325087) (lf 12819325087)) (node (lf 105785658223678075989245982) (lf 134703328460868) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473693) (lf 104465953390654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 1116987273641295900) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027366537) (lf 8412724220483030745172) (lf 14027366537) (lf 14027366537)) (node (lf 15235375275) (lf 738667311682322444) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288604689) (lf 112155286536203) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1026943867054456860) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 1103469878763061256) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 738672809240461334) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 1116994971229945914) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 9371981911925203976236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1103475378200330276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248952545) (lf 101166076379172) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595991) (lf 7822230218754297856024) (lf 2080595991) (lf 2080595991)) (node (lf 12752191648) (lf 9150620987438333214772) (lf 12752191648) (lf 12752191648)) (node (lf 140752589553824) (lf 16442523742) (lf 140752589553824) (lf 140752589553824)) (node (lf 3260715) (lf 12348801112) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (node (lf 15503581351) (lf 954863182198259740) (lf 15503581351) (lf 15503581351)) (node (lf 13893198019) (lf 8486484176279750525014) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 837764092583575563) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1103472078054785036) (lf 16174948497) (lf 16174948497)) (node (lf 7986798679) (lf 855766399552307222) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 1026938369496236043) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 7896044232040197341236) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987481624) (lf 134701315194918) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211529) (lf 101166210596902) (lf 3211529) (lf 3211529))) (node (node (lf 53328528744465) (lf 7896125281440327368728) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 8855473083357955145782) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 675614717875765256) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 1071971067906162768) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 9150566928849641881624) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 8486529196882861523002) (lf 14295867589) (lf 14295867589)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112161729912964) (lf 3383707) (lf 112161729912964) (lf 112161729912964)) (node (lf 11611234467) (lf 981896874993221660) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 8855464095949909688410) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 6272631656766815633428) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516071190675) (lf 963869282075574283) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 8412634126500250615852) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522516036) (lf 134700107235348) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153058410315284664) (lf 936849887898239002) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 8412670159695316156468) (lf 368669) (lf 368669)) (node (lf 14832804045) (lf 134703463465030) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 1071950177185234986) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 9372062965723380514840) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 9150621000632472748108) (lf 13893165251) (lf 13893165251)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 1116976279532273688) (lf 1433759) (lf 1433759)) (node (lf 95119165653132) (lf 1008923970718318620) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 8855473108646722584676) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1071957876316946452) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 963870384875814966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 9371909854331165917228) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 134700509888538) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754603131118) (lf 909815091565248544) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 15944730714125) (lf 1080947480969052184) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 9150566944242804670516) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 134703462678598) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 107764488405060) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 918833285130780700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13289160840) (lf 9371954912317672259668) (lf 13289160840) (lf 13289160840)) (node (lf 129757540335786) (lf 828755799320117260) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10805715085) (lf 123154362794012) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1144037459110920220) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 134699301601288) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 7010528442413815775254) (lf 2040053) (lf 2040053))) (node (node (lf 7896026205551489900678) (lf 963886877550231636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 6863008549512073887796) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882133) (lf 1103492970386636836) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 909817290588504100) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 8412526029114077249560) (lf 6375596055) (lf 6375596055)) (node (lf 17181376672) (lf 9372062981116543303732) (lf 17181376672) (lf 17181376672)) (node (lf 6778806339) (lf 5903588682303826657288) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 130854232637534) (lf 3211569) (lf 3211569)))) (node (node (node (lf 352267) (lf 3457393) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 1035927976698888220) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 8486511197877514797142) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 891789697939456012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 963864884028997643) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8043591158634331406380) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 909809594007109654) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1144031962157006934) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8486340042399976734772) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 134701583302698) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 936839987864404006) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164750401552) (lf 7896161310237346398232) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 7822338323837052616762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 720650713075810312) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p33259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x334851426980ba09a2058c793016145b626280c4a1cb4394045516b8d52136a8b4c80d0ee9414602c9050a2cf038404e516581c2025a8b1c6a905e545861f3846aa197432c058515f85a6429a40dc8991035457603e82d70f1b0164058878d112e1dd403780052151456e0268098a19b1cd42db4811816243340a0479181621e343c88897110e1dd4408806d000e10d289ac0b10f1a1e4444b88870eea204489a8434a2b30d241e7515783b201f48ab47cd865a1f328abc0f1065a43ba8aac4ed0189454e017808aa2a343cc3ea514f81a612dc3b2505185e6414485350db895e016486d514d80b210da8a5c0d3097a185c3b2514981621e3444b882909b5451e25e87648f2f1e5c058513780b244da8a2c04d012d450e02c816b028144be05a912ea28316fc816513fa1e620b23b2c0590ec91dae3b5843aa27b07c41ee513b8f1a02c23bcc779110e44e63f082f2a26f02c43c688970eea01ba854d0a904d144d6003806e910b226c44286c6a2530164894513387020eb2898d0f30fc144be24d8098a25b05ac068912b80b201ca894c03300d5449e0b580d1059a1f32892c059006a01b285ac5bf09b91f3602c90d910a21f34133800f000a42d286cc0590efa1e9486c50cba19609aa3fec8750ff942de00a80b1216e1d823ecc8510fb120264438808902f200440b50e5a1ca02c23c7c78f016140b605884dd205a1e32891d0f503f1448602c80c9010e01b488fd0f30f094476078813e85270e04149511b8a0a168c2bf51198b4632ca88bc07f05251fd644d87f4a22b1e843de47d790ea1f5a3c4c7d910a21e22889c4490ab5425e280856d212d1dbe3b7883aa223418c2e2510f8dd21c5a447c8a11093226c424488d911e22323cac795016120de44d8836a21b0d941ec510b8de616a439d51098c7e4082883c3df220b037c84f51038936026a44ec89f113a4232867d0cf079d440607390ff898e0312863c0dd218d43f605a909ea1f7018c0f6833b02b143e605890b70fa51f4644b87d0a1ef221c3e450f58f7a43ce4438778a1e305ac0fc50ef80b602c48668144a17b03041e7475f852a1f443af90bca1db1f4c86982eea1d71a9c179478391321e0a42fd00d10bd437603f805d042e437414a87c721d322643e950cba1961f22873c05d21b943963c688970f01431e02080968f8b294c535823715c11dae40b80b10ed61e5a3b4c7c50f9a1d7c3b48775102a431a871c79101611d96058878d0f221d7c3b287751022431e863806ea1c3221c40850df8f9a214440a50dd842e09a286dc3e7086d43660358003027d0bc617880b0a1af021c17690d58f06434e44c87dea1a3130c06250cf83ce0f7a864d0c901611e8644387a0a19b1e84865c8870f2143263c99049027d0bc63ca82f10fc71da43f150c7800e10da3cec8970f39431603590a1816242843ba50c390ea1ec2860c2a905d942c685887c4a17f075c09f50bd8fba0bb285dc8970f891ebe44c87ae901b225c40650b981621ebc85bc8990f1d1eee06b81f9016242843dd47cb81ea05623d1c7a310ea1f2a85ac13f00d642ce3ce90b1912e1dd23ccc8990f3142be22a8550a15b035c85150ab8ed21f32854c7cd01621da43ca50a7842e099a852c0fd036d428e17680b10fba428644b878ca13f012404b487f816e0f3a3b6c76d10fd42763748739201f403c38a50138dd2404a3f9c6e3083e167c29647718ee21fca84dc22704521b7284cc39914a1425e290909590761c643b7c76f11251dce3b9889ca12701e4146509183e61712847c14f06ad4236374873a8fd3226c3f450898dca4222845c4f701891dce3b988890e31422617f832086d31c0c36f875506d21c7a843c6e90e314216111802aa107171427f8857210320e4290507f8dea1cea3f8c89f0fe141f603c8460a0f70e7458150798e0241de3aa90709073223c41c5075820a040c36e507381ce0f7a3d4c76f0f51211e44f8846a0e31b7c38e506f906a20f644f883ca0db1bec2b2813b0a9141ae16f82a6a0d3199c2cc8475094121ee39b86ad113a227c43d50678e2a41962e19063911a223c42b506189fe147a82fc221043e0e4a82ec3b9071d4166394859b20b1416e394859d20b3083c0f383d8a0af0c6c07c812c8ab30fd42ac50558dca0dbc18f4c3f82fa30f607a812c987330e461dcc3b0c7a190c61f4c3b988218fc61e4c39987630e43208c368e471d4c391505385de41463e288970fb91fde44b87f6a09f1d3c398504d81720304107504b9026412643a87a2a08f0c0418f5045817a00aa111c22104461b72760c6d10dae155274acec91d2a14f476050438eaa1c8a820c6ff0e4140fe2d285c6a07b038c0f28183041d40ee0c5831d026d40e607a812ea06f167425550358cea1cc2819c6df0e4540c636f86fd0e3d40be26c880d205b225c4144559899211f22a9c5590da6154a815c5cd0b961cc2814c4510aa5409e1f7849304bb130c23e424984ba092401550258dde15bc38c5023844a0a9a810c7170bfa407e44588619136218280ec6752037167439850198db61b4c0f481eb06a9405e3169000a02b138c27a80c4a0271c5c808c739201f2224806c89f1139402e37685670e31402608281b0a00f401c62d855f1901401e2b18569189540163778718a007142c286802aa003089416e827a9fff168c7fec5050af9) (ReplayFast.packedGroup 6 0x48d61cc88e6a467223438c52318eb61cc21c1c2fb07460e0a917c5010b0548b602e881521c242ac871800b04d148ae06f80c4a45316642c8522787ce489621b9223a2d201ba1d6c2cf0759488601a921f81a601ba90ec5ed0cb1486e16787950ffe0eb290cd16900d9485e0208098a30303f48c045d783d203f40d745d18bae1ca42e8521583a601aa909c36b02c148460ee832d027d483e28785950b15483607b91d583c606ba3e1c66523a91d8e0d781b3020a162a11ec2ab042a43b208ec79b0f861d8c11e811ca41714ec0a251838bea460a904c02701f203ec22792078c4618a436e5205a1ce0e04900d2010f8d480e1fc83f70db943e603f82d5070243e2900d0e9052d47fe8588268a3fb0cb488e87a304cd437e86f8268a3f70bfc18f51f98966216a8fbc06303da03128fac70723e71d343a151f18efe20cc26e51ef809e03d418e8181025947b6333865ea3d71a7439f51e98bce181a8b9c06322e5479e064802f00d947962cf8730a3c70edc06251e1825e04dc07c831ea3bf141c3f951dd87c610d28edc6890189476607a8160a30f07b40319186a3af0b3430a86a70cfd47562f3865e847b100c11e51d38cc6197a8e8d12b227e13627f9cff309823fc28e7c02f0376073c03551cd890e022273ece7d0c2e3a128e5c1190736021a8e4c7a304d900568248014893b038424e8098a38f1aac8e2c77900dd470e3bc912aa22b16f429d81fb222a0502829c2cd0c2a1a9c8298268a38315140a251bf85ce1a828dec72707bd46ee012825ea373147408d51b78d560bca8dac65f0bce17d412f51b387da113a869c2cb00fe434a8d8c611089d0f4e1e98730a35f01bc858915ea35b00cc03751aba1561df4895515185960aac8a851a9898a113a8d3c6690581469607a8158a347177481051a189e61ae28cfc4eb0d7143b616590ed052946763338730a337009407f832104bd46663ce90bea32f43cc03651958eea44aa881c0e12205464e879912aa2a30854019829522a201b28c8c1cf037205c4018806a8ebf0abc165807f21ae00143af518f80fe0aac10a875ea31b039c107518b84720e7404343f387e60fc436e518983b6216a818c06d216642fa3a4c749206145d63a6916b8e0e1cfa8b0c0d3059600cc1558215052a449c3ea51578ea240ca8a9c3d50e610d660df8358a29f21642e1514d819a00e415a90d68f631ec40ad514ba24e1f828a1c16b217d1ec6387835286b303bc3d8435186a21b541ac513b84d6437e86f8436a24f43cc037407380b201ca3afc2cb0ebd435e03d90d68f2701ec3c950e580f64392854c05d2151432e02e90caa243036c8b550dd8102453a866c2cd2295414616690508ed3017c3b447b185aa1ec2149c07f052542d606a84d8a07712cc85a489f859e0bca44dc08122c1226626090cc912f0b5c8ab488780f64482441c1d1228522060e8912690f312c48a6487780f6454a43ac2d321b921ce027903a80df0164037407180b201c2036c05900d9068603e81a084cf0174133408b80f6022a14ac07f0529068e03e81a2834b01f40d2443980be10e221bc05f086d021e03d808688d30204234443580be10d221ec05f087910ee02f843a84db0174136426b80ba09aa0a2c05b0289050602d81408287016c0a1413f80b604fa233c08108cd022603d8088811b01ec046448989a6122214bc07f052d11ae040846a8e3b1b7c38e4871830a45d2411c89b10451f6e44d87da8f6b226c3da4763910e1d8a436c88710d9210644388408f87221c3e1479b910e1e6a42dc89722751d7644b875c9033225c4394803912e20623f7c8030fdd1ee640187b88f57200c3d5485990b6216241dc85b1075209e42d882690d32204434482591022092431c88110c51b1e44f86c690cf227c4334801900221e2437c80110e12116400884490672004419480b9002202a428c85110ed213e428886e908721d4427480790ea210a3dfc8750f7d1d8644c87608f832264403476791321f02363c8830d8d00563b380148ec71d8c00a47618ec200523aec75d002901ae068805900d5457e02e915ea17f03c402d90bea25f013489750718ea241c2391c6df0e45410636f9040a0af013c82b50438dbe410a304c6e10c110c8e3728322a02f019480b427b80ca09ea297c6e30a5d0566031815882bf018c0af416180c605820aec06302b9056e031815a8c0f1b84303460f8dc2183a305c6e10c151836370860c8a6b1b8c29a45318dc614c2296c6e30a5914ce371853286431b9419043258dca0c9218fc6e5063d1c8636f87208e3f1b7c38f50478dca411a800c0652001461e17390fea30b05dc0fd512380c607940c2815880d7448c03547cb83ca018c0be87caa30717cc015518180c607940c181588e3b1c0438e517f859e035c17650d3855e1d7a3d8c07f03b20e043d881a08fa7434c3e947f980fa07641c082d7042e0cb43fc8296a26719d4250511d83b20174196911c80e7034c03947f98fa622643fc9132889f019c22747b18f620a5a8bec66905851f5e343874b0e891ec63eb87b0a14f43643ffc8510ffd1f2616b805d03b244cc3e490a6a2f71ca41ec47c98f92221c3fd481f9002207a3d6c8970f5945e603d80cd056a00e40435177804e10c28bac06503ca0cf40ac517383ca03128b8c029086143e687c8296a2df1aac26e4793856a)) (q (ReplayFast.packedGroup 6 0x120471552a18d5e4a7e3b68890a53b222c41b8520a5370f9c25b9219a43210d294cce3302de3862447c88f0afd4a5e330866708f94a560338552a527039c06f8e30a22f0aac88b52918c3a10ea947c57b08cd1e261578788a51b013c0994789810e1e2488b528b8c5a09ea8dcc03d23714a2616f80c4a50f199c32d528581a601b2941c77b00d94a0628e8570a4db03b40788e1aa4bb47c403652558ec21dda925c03100d9204602d8810a48f014c01552418e9a1cfa91ac5ef0e1a1b7286ac67501260b0a3e9c2cb05da1f4c88b5083859608541558294a08712fc30984369fe343541774e5d83d203f40b049a1871241aa4cfc3b3060e0e324cec20b132f166c2e9498d8aba420a4c2c5dd0bf925ee27f855d0a4120e627f855d2216148441c88a292d71d541ef495b86f6410a4aac371125b092c18f490782520dc419048e78b3648c245dc59b0a5922a63a8871e8b03143c2c6413781ee06ba098c137003204c20e5c58111ce072c4cf88a9073e0e741cc8907125a25541b9924106020a84190831f076e0e4c027824501ee00ac0d885f308f6197a426c5090fe52096284852c8f6f198c39847b581c213ea247c66b0d710966070809a8397123c0e5825912d61edc2448985246a268403e80810b3e166c4ad898d0ac649ac4bd884d0a0e20943da448f839609644b5808100f614d42978401083e49744ad884d104a123a410c5a50b8912262cb85090a5d0966244888b246a2684374871904b2256c2b4856d131a22ec3dcc59d09d2082c3ad85d884b309644cb807d010201ec202848f1042211c91789850f6e15a44c69255120e19a472e47b7a46a2684244888b210d1ed6040807b0a62100424744898912198c42487b5131a492c3ab87b88f6b122433187b70f6a498a3dbc849104648d44d0807d01021ca43db44899092208c91a89a100fa0204244872f0e52492c4c687b7a48e49b2244c99d1092208c0e580811fe226343db896b24ba14cc2008489083e256a3dbc259132e190c4248823246a2684374807d010215a4917923f0e2a26144ad889308ea216493f840120d2134447385c9038e1edc2c5527f906e21842fd86c10a3d3fc612c89971046072c040807b1fe2256c93f896b080a123a93fc84924fd3fc642481cb1fe225ac93fd25d0a5d3fc6424807d010248bc4c2847524fe10047f8527f8102212403e922f130a483c4bd855f24fb13fc41b851ea4f7142429942598396495448388e7073a0e64496895504b20c0419152798e1e156a93bc70f06a949d63ac86b4a4cb109492cc5070a61495e1bc8198a4a3094c192524f8eb6173a91bc0790331420627985d0a013141c2974ff189d241a27f3c70f029e0d520e5cfe7130a072c4c681090b02495448388e7073a0e6449689550dca1d6c398859d0b36492c4ad896b1096140484088390ada149445d840506e2265c12c90469fcf16040e58e5d13193ca63ad86e50e6139762ca875b0f71251615083928f731cc43dac6e50f6916063349256839704242c081cb12d615a43db9081130a020403d87b91116208c246895b10bb166492847b9a46a26840e5896b0ad2421a3dbd081130a48d44d084fd0a1e14844bd88370b52122a0e5c581246a26840e585090a0e49744c2897b109216942b1848b90aa170a0e5c1cb11ce07cc7f341cb8b02042403e807b039648d44d0808100f61edc3dc882510ba40fc4c285970fe614b44ad840109151606932896b0b0215bc45d81290f6b49644734581a4ca25ac91a89a10dd2160438a888b112621643da900911cd1ed63da810900fa01ec2df81ca8b0349944b586e3246a2684454807b00fe3fc42c08985246e16a42df897b1e52165c284858d0b1601441f780f70056493c7308e51045608b4112920d0dba39741c4870f1cf225143e5832d1c79493e07b80510932026405a80df035e0a9479b4f29915201f4040807b00fe49dc794523789a248d44d086e924ea1c62804d0911fcf0e749274581a46a2684374807d0102169491b85809e533e547f38e7b1e5214b402480f70b12400c80481b5053a43f293bc07d00f6165c2cf8e7b1e52012404c80f7016a06c27f8d26512d61344040807b0802118c22c80431fe214b43f985970ab23a0406e80989fe348d44d080810a120fdc2838985089e16942648ff0a4eb222480687370cee1a944ce92738cc649c63ac86b2a4db2614935c5a50b01497603e808109fa142492e526589a204242b49081130a499442a88370a4e10049355265821215a493285bf11ce424445d926d0a4e1004268926f80f2118a936d23513421ba484a508180fa020491785012102212a935d26b20d2256a935c40109a610144ce89970cd647a2934c75907bd499691a89a10ad21ba4932926791161c62932c10900fa01ec3da81cb8396239a931c7590e61215e42a8857106e223429086bd0e3149862f585e90055497e284858aa4bb160c4c2525b8d0e1cfa34ac695018949661ce892ca4af241c92ac39f11cd494e129831ea4a311d42c5524f917604a4496524d88a214b2925c07d010216542cd8985245e25aa924c2a10cb5491e040807b0b32256c91f848d133a134435c52458bce1822921c2a1071948d691a89550772239c920c39f073a241c49682a106020e3291fc08100f648ea91ec3b90e8548ee269848ca473446c91bd2331095) (ReplayFast.packedGroup 6 0x15a42ae8bb2a79f35442df8dd0a6d315a42b589e4a24f03548934293859e0a4a88ac1d5222943e60ec90f8a33703d48cd50d7819a435a4bac63f12e9399e37893689ca7399c729478780f61e1a8b1c0db22c54ae602e92b8a30b03448c245b5896616d28fec2d723f9482626692088ebf03343af5121896a4482828c0d320a14e3e334938ea6e703bc9b9536d80724db2992c1db26494c0e2cc9302a61f1b8c987520b83be482a948c4bf2521473606791cca0df13fc83753cd8e9a174a8d0c7572341467e336919ea077036481d489f81ae227a44cc1e111314e5e2579396a6eb00dc9ba531983ca4c62926c707249945660f69158a79718f44c2528b85ca4a2a928c36f24a121de06488768f131d3c3c453c98ea64b12346c74b0d191276024849ca0470b7481153c78096097a9e2c61d0ed14f0e17080c4a783134c2e153bda77a48629dfc6d507194ef61ce839b0cd223129ddc39d073623129dcc76f20154ede334866512094ed63208716a0bb1b5482e4909873624229d9c30706a54ec697f87caa75f13a42e752198cd223d483bc39f11951bfe37f90768f130efc3c447918f2200040069218a75b1b6431b53ab8bce19943045297a52e196a9d4c6db06ad48560b8803124294e9e180838e88730f8c21c51d982be47640cc517f855645fa3b4d2250ed14e962878550a707013c09a4c1f8c86190460f52c3873a0e7c5844f0fa7064b0c78753a38b3614ba37bc6f70dda1bcc6664887805e221a9d0c5c109b9485e06e9216a73f010c07a817f025d4e765238a51080a29229cdc5090b194e662f8802aa01f1ba48078736a72f0f942408466a72b0e4c1e7539381fa43ea942c03125094c7600e931d05fe04b29c8c21d04f54e3e15082c0a05b0b3c06d86ab2059047601e811ca71b15842b2856718b94c4e918820e92eb1bac2ee93130e2d258e4ba89630ac6257a4bac5690abe25d29b0c5dd0c7e4d8438b532d8c3a4cb29c5c59f0a654e2636686c90ab54e1e280851ea6ff4dfc44947738ee61cda9c2c6850c694e0e0e281b91c914e0644981f126ff21642e4537d8da61b6c1ad537b83be4de62a28140a6ef07749ad5197a32e1ef29bac1c5019602229b9c037037e046a9b8c617059a035c916843d001a004c998536f8eea01b29b6c2b501154dae1098266a6d319e430f53678dda1c629b2c91d11b70e7446d50e785a6439a9b1c89d221d380e3b387de924b0abc15a8e0291bf0e541dc894e8437237c1ce89248433086c10c86c6a6c31b1c444535f8bca18229aec6d70da2155a9adc2d70f9918e61ce88ea8c6b18e43688634a6b300bc8625357801a10f29aac6e90e6d4d4e23a8658a57b084c9984df983ae4af26efc5970e6137766ee8ddf037e37e26eec1c503723772912c013000a48929a8c66b0c0d4d3e207934d8f821dda9a5c4d12693019c0308460a68f44c41774e1380ce018c28385569beb019c03180611c2a37d429e8e129d9f05946f74e9b9d3605ac0b88e909d373a6c0b38ece8f4709b43d18144a68b05ac79d534386f64d06032806105194cfe0338fc0a67b1cec8a7d14f11491bf637e9076a6770ee41ee48b1915e0e54458533980ce019499bc5e50c6d4cd6089897aa667195432b8630875b074c1d65331859a42a23b4c76904d14cbe109932d85b209a2893c4d9224e20b2995c80910394ca634c85ed0c6145661719158a64f0fbc23e47b381de06fc0d147898e121d023c3c2d1019a438a149c381055e0a4c0d08003001e1e22149c7b321861f643c38293000a021a992c57b03491e261658788a647016c0ef8794a6430f441c6531f81be025a98ec51126370ff436e531982fa056a5f5c1010a9a05825f0c8010cfd2a063778beb23ea2a0498483b917c12a065f591f50dde0e641df8a80a06b1b9481a53178b9e4a5480a44ef841a13bc2ea524d8e9a173c283924d0aa12fae37686ef26122faa98ad315262e26ec0898ab2a62f043c08a8a04a62b277c5348111173d27ae03180c493d327ac31f89e8a627222c43085fa8d1b1a34382873ea6231bac38a530f8a0e4c3638786dca353117c8d48462a6171b0c18c53098e120efc969530783ce4a22982c6e90e294c0e23a84a8a603179430352ff8e1e154297ec5a50af94bee20c8429005545de00c9176a5f3013404f52f78fd20c6297ac5db20414bce1258324a3ff47fc03752f180f20a3a977cf911cee0abc7d352ed907a1522975c11125a9064e1058192a5d3222480552e784160f7a972c83b0a3d4b8e3358730a5c319dc39c52df8d0a1ad296ec70b22254b6e2cd90089e9f0e8c8094e6785620aac7334e539ca60abc7a752d98ad64b5e2808520a5ab13fc2b08520a0df1bec09d8561022215248378520a5a71d3c3a152d1805e489e25b9226a59f0cc43b8c7710e2d4b3639481810f960f6a965c6ef06621c643b8c77111294b2641d8893200915fe2d2857ea58f00bc036911f10ed4b16380871ea58706fc72852c1a16604fa115c22b045a1b7295fc4bb07ce187421e52bd81e2204295dc0810972216a95cc2d703c2438a092c371024a0c921fbc54d07ee113a2dac5bb0b694ade0f58389035d4ad63788738a567079c06252b1843e0a9a957ce77006e3af244ec89d11114ab6280857ea557190c954c603203e1c5a953c44100554a560319294a54b400414452a38906))) (q (q (ReplayFast.packedGroup 6 0x4046185802a98f71ba480847738dd21dca28fc6bd0a3d31462d48c7a932b504c6284989932a26242d1897eaa8f1c3c289830b0db9423e387908eaa8b4bfc38794fb8db60d4a628cc450b62314250ed4fb143a16c45084a219442168c50d479180be1e42aa1c0f901f61b72aa0c0ff0aad43e610b90f8a7f71bac64652f7a5ee1ce28f1d3fb26a9310e1da91e2941f310c2af856d141d54fe00b802300c2019c218845eaa7b159c5044c439402159c621553b98de28ec2b08c8e939754ec2af856d139554ee5948567139154e62208460967b2ccc59e8561139d2ff637486ef17f954de31f864317a954d6369852caa671b2491e553197f21c52a97c36f24d154b6a8d831eaa570ee48fa55298e9a173aa93cb59046e2f6a447c6f30b621414447873698fb288c2b38c7caa47158ca9155258ade2812a91c56f142554862b18c46aa3f1c2c36e93998bde4e62a01c6e92805526e1b2943c8cdb19b4275949aa87b1d641ec48a3a21650f4451551d8ac615a459452eda5da222291cc5632471546e12082510055546638682790bde110c31b5517a042545611890548afb11942be551386f249a2a88c44908b1543e226863a908f211c956550d87362e72933c6ef24cd542e27b9272aa1315b42af8a10aa0f15bc9f155058162210c2d951bb809e46eaa81c5dd110954061cd8b52a9ff1c0483854fd86fa1c8263cc5a50b5231e2a7dc5a50b52283aa7cc43f07fd53de2228552a2ab137c8aa54f58b461712a79d203089d53c60248132a023404438c52398dda48e2a77c10102b91d063828740a9db144422083fea9d70ddc929523384a6182a846c5110db9212e2d286e90ad248cc42588a30afe42340cd83a1274d41b628285a320d94bde97b88a0a9d30e8495a5427a9764a7ca1354e7912221a431054e58e0a48f296cc11325b1533e38594cea9c7112423054e18c6e09fc22f54df8bca182a7f3c3671fcd53762249450a9b71c34a67c4490c6d160ea678582a0cb419438c457f8a0215faa6cc2550c1d535e37a8738a9ab317c2b78a0ca9a71f2c81454d1a98e0e325fcc6e90dde1bac5fc54cf833641725b2c6ef0dda2d925d4cba91782168c5da4ba98b5216945d454cda99a27742b38baaa99b15bc2b189d8a99713ec22e54c9871e531e186830f0055417682e923ca98b095430554c38e0e48f2a60c6d3247b1d3c91e54bf8db61b4c1e483548917168c2458ffea5434a8488754bd8a0e14b2a5dc6790c821ab2a11c671284552e613f8634a96f431c22e54858b5242429f4d3e90e9e5212a5ac2d121453e2e44a90049e6b3e2c79a85bf1f1d31d62d28c748be31c342f886dca96716c42d28c82911b2234a2b547da8fa2c12a58c39f14e1498e371866d0b3e498aa57c307261d52b62d88c7ca9571b641c654a9a2221c62a53c39b148d52962f582430c11528e38586dca943165c284949f80a65276027853287fb19ac1fe549b8eb21ae2a4cc3b707194b96972886494a30e74528481590a22052a4bc1130a4152561cd8a4ca4cf0be44429266a927101493f53b384f24eca5a0c39b16812c3e5878b3f02762742a48c11113cd523e0428e74a91b1b243658630a917151471a548989e649caa43cafb073e2982a42c3b9277d520e4278814a8c7518c4325481873a291aa3fc5a90e6d51f61cf8a6aa8f70e7c534486790ce2222884c5dd0dd64422a3ac50f28e951e63868356a8ef162436e54758e1651ce2248550a8af1baca2b547189a219dc35b546f8096027a98dc3fb263551b62af856918f91ace27986b2a8d70e6c5244a5187362942a34c30707660e3a9d9c70d2765519e0258098a8cb0b0416186b9049a13dc04c54639076149aa30c28f242e0b1a1fec3fd07de181aa2fc4c309961adaa2ed2fb0c0d516e28b81ad0b1951661ce8ab2a8af18fc38b5455996215746435453880a4182a28c70b0c61513e12782c0a77f4efc3a1544d8abe2afaa25c38d03d606c2a24c09505855116a229447873a0e54469544591960e6448a53b1a762154aa21c7070db951061ca8a96a87f01e40964c758b5231d2a1ec6e9246550ee1b28350a87303dc096448b9092122aa1bc027003a04caa1ac025036d50ce17c8318a8631444015542f8226425aa16c14f0aa550ae3a7873ea8530e6453254198c8250649fdd3fb1145509e3209310a84b1b5c3688550a8471084980509d8cf2190484e542186aa507e0f480fd03611b1636285208d5f190c35753e98e9e4fa2a0ec88b0e354fa61dc93e8a8370e7457154198de219e439b5417873a2b9aa0acebf0d523adaa09c5a50b52310aa08c1150226270aa07c50125f95036015830f2817144c36e4c7f8b6231faa04d27f11154d8e2d29362a80f1b541c7514981b64522a02c111212d425684a8526a3b347640cb5063a0c61c6aa01c89d0e3150062d485c4a7ff13b421184aaa7fb10bc12d860ca7f7223488753f995de045463752b58cf24ad29fbc1e30189403e30b900ea7eb0d9c1a853f3849e183a9f8c24f0c114fbe4458714a7db093c16353eb80f206429f4c6550e894f9e5c0839914d94f9607b8134a7c7158c4ff53e1872a26ba9efc24d058d23661ce88d8a7bb4f649edc39d072a2a3a9eccb7b0732299a9ebd3d5279f0e541ce8a889aa74f3c2dd85c11aa54f56530839916e94f4e1d083dc96e31ba43778b70a7a3) (ReplayFast.packedGroup 6 0x3e0478185432b32243c195812c86b74d0c05e821b0c721bcc033806500c6158c7f68f811e06150cacc839d00ca14242cb858d0176018c00f81af119a0c1c1f4835a8a83086c2d493648a7f41844c485c882f33bc49a28e0c81e7119432c40bd817a086c747929501e6158c46d40f382f202f4079832887d701940318f81065a3c0a079ce8f07d603cc3b9867700ca3a3c3898179252a1c44033863487d703cc747806500c650ec1f4c3a128050cae05d801f06560ecc0d7432b80ca018c9fa4179817a05e41ca839d11a105e605d801f20ba06c482e80f3017a086c74792950dce14fc2cb85990b0e258c38c888b112620dc42c85c311b2236c00b80b3013225ec830811511aa121c2408e8281e702f410d8e8f252a05e419588db01e61c1447240f38dce1c242b18719111615042a283eb01e6152c1f485a7072a25322d3c6d30176007c2cb81af0b190fa61ca83e88a9702ec00f905d036214fc2cb88d88a7f1b4c08bd3e90b1503ce41b856312f603cc08a88cd114e045a131c3951275045e08b86e705f2058c033806100ae0de4ac48e0904c601c444287750bc61d72079c0f301da14821f5c70911b6564409d839d11590fa64a785a312a10cae94a832b043616a405e8329873a23c20bcc0bd04363a3c94a832907d216a41f5817906f24d020bcc56326ce224c3d48179021e23c20bcc17903e623c21f5c3e91d1e086c2b180631ddd0fa694a832b91b602f2194c0bd04363a3c94a8329065615bc77b88b686571c2449f82f90e0a25e439986e70e324b2c44487f1066609941f4861b06550fa60f0832b097a0fa421a88130ffa0e541d7432b80ce018c77d43298e121c1405e821b1d1e1b9c2b185a30b4e0cac4a1898305f24d9c96588890fe20ccc1f584ff065225a21f5c2d7107a152c10c86c707d6437a195c21b1d1e158c05e86e706561c6444487f1107a152c29f82f90666186e30d92668a7f1c24ac8432b84363a3c2b1806700c614fc77d43298da602ec00f85970b1616349f481ae817b086c94a86c90da602f4059806700c624747be874f1dfa168c490832909fe150429f89190b2e162c3988663125e11d448b84fb09a63be2194d295123a086c77e8f7d1d1e158c373806500c61c64445888906563b6c41e86e70ac6152c384890f0e0a24ac031861d0c36185c19446198566428a195c6e70ac61c144958709121e1c6444480670a8a04ec457933f06560de47da873d0d8e18647e2533f827622bc1bc95889f8313fc2a34efda52a2474747821b0ac63df477e80651f013bf6384890f0e0a24ac48e85630dce018c77e861d0c36185c38a888b11120ca42a1832b0d8d3bf63848efd121d3ed6033813b065a22bc1bc8fb49dfb019c0318efd267e04ec1bc88ae9efb3a3c10d9295123a158c0338063126e16a4acd8efd1efa22bc09d933f06ca243a7bec06500ce3df40318efd28063f041968367121d566e10d9295123a24dc2d48e8f0ac601947c0806700ca403c49586350cee1dca807c61d201d5666a01832d25da4d9a747ce8f268624ca4c4c40109a2116a4b9c21b131216a42d28972a68323042d488b69d1f256c94a897d26820d941bc8949117e04ec45f821b017602cc031801f002e23ac096820f03e6043c747559789a21182acac42526a152a62b494a8ab270de40cb5591873a2332ac7c7590f6d23961ce88e4ab1b1c1c03380630a1e156aac5c36505194a7e94f8716ab13019c0328f6f2b0f15147bb4f0b8db21b441ab4f0985fe415210dc06500c20a341b7821a9def0de49a043299e161cf477b8f09065214fc4425255a4aa01ba94ed29d0e2956163379274a4fb49f44455583a4920a84a5552498cd249224c8c53712c625bc2ae8990a2c70b448b1540b8cc6502a9fec67527f94db6066936ca607199c98153198b2a1602412c5971049493607a9318a437166c92650c980b643224cec75b133912960e9921a8947129439784a29bf301f46fc55818e9a16542ea557f8e9a0f7aabec607294a4beaabdc30506411a5610695788d271a4c34a446d88da162aabcc3c307820312a62c079029e065299cc30b06121c3499c85e52a324beca629010aaef3ae470581671ddd227644e9304a0ff169483f5575a0225522ab9c14706ad55c63489272aadf1b4c36a81068bd3037404d441d8bd210743034293819a0a4aab6c6d90da20d52117c271045d55ae3d78776aad318ac36e55678e1a18daa59c0510265326e18581b698a352cc6288c9aa86b14441ff53fb860e423a846c70f21191bde37b93fa9d9f0bfc91a4e9b9eb239dc1588f909bfb3a6c6fe8ecf1bd1502e342865a9f1b1c2ca054f85a86a0a9a7a8cf8d1f460abc7394f4b9e963e1473482b11ea13d2e7a582ab056a39827a5ce55055e3d2aab2d011261b143c986556383d2056aab0c0530c0d557e33592dea39b00ec8e6555d86020c8297bc2f925ed556e0f480fd02b13a4e1f7802a96230e6c1ca8b10982f0e5460b4dff9bfe3a746f5816b1d2555660a0800910b5555e07681409da315a44f74dff9bfe37cc0b88ed09bff05940b38dfeaaab0fec23e555386ae0d4c0f6815aaaa30bfc98647b18f620d42aa7c70d20221b72aa6cc1d0b52304aaa5c35702021b727aacfa31eaa0aac7c655498e1e502aa09c303060a00aa808c3092021440e02691029ff33fec7f287351ff1)) (q (ReplayFast.packedGroup 6 0x1c9c10d866f149e1f6c1ec926903ce0e9493995710d1e031407184610c5a0a322c2c7270b0a198c56d47db86de23222c2c5dd0de2217c31e83a120422b741bd83d8874f19cc46643a583ce139407380c5041e0b8c849435b8b3e12aa197c5ed0c650baea2f86890cb10ba610082b9877a0f5a130c95b04c2236456b426191aa2b74374835b11124034448876d1116218447088dd11be2b6c1308a4f0736299c1b782b90d5a4d5439c86af096607841d082e905d60f5c8bd878f0f060cbc5478f4f14f63c244578231220a17f44c292ab0bc22b6485491cd04f23962197c21b2aba411c9d3804f048203dc0f1802b0362145417bc47b0b150ae656e86e911aa237c56d8a4f0736299c17b836f06b622243f8900d11221db444588490fb6218447086770cf619f433c8ad90bda487432d8291074a2a3caae9047054a013c11885fd0d8217841d3873b0b0a0ecc53d832f0662077c85482eb0d62033c15c458586de3ee21d3c46504360e8439a93a7033603dc2c2802b08f62b2a1d2c397149d0bde36182f72a2d098646f8adb11aa2b74374835b11121fc480688910eda222c430821b0552244c16382c1271e0a7c54783a520264ad41ca867715b2299c2f6921d06de24b48fd832505ee1b541828a7b00920cbc015826107ea18ea1d2c8e111ba0e8c1d283a714f60d9448b867915b2246613c8286922f222480688910eda1ab49aa88ab0d5d244e15486e911c22374118824b0bfa299c2ed8395151e0a84924899f0cee29ec35693550e721abc487c1e1075222aa46fc75911aa2b74374835b1112403435c86b50cee1ce41d088df149e0e6c533836f07b1237e3ac88a707b2039c1bc8365041e29ec0f18f4f151e0a841c848d595ba236456b863f11a92366922824f119b094c458c8c9149d0d6e1ad8a4f119a22c456d88d915ba443c472864315b24d7c56b48d98dfe0dec3908ad90daa1b4482a860914ce2b5c11b863d1eb122c6466924515ae1d641ad86b51162256c56e863f0d0a2b62458ca4f221e2b741bd88b1051e431c74d48cd86b6293c46f8ad9119a2b74a2b88d8919b08c452788cd11b123c642f88eb87420f62472c641221d237e10d86ff15ba443c84388d115b6190c56b9301084a10641218255156200ac2b6855f13722afc0a484490e16236e289855691b32b5c12988c98736299a1adc35b15ae232411888cd15ba443ca2b88d58c862b6456d88d18eb24b7a466c21b0dfe0dec3aa8ad907b20f7c1d081e710be2b6c35c86b505ce440242fd2b510be4f2a464c2c1119222c456e48c985820b1c1ad8ad70436443ca2b864315b22b6c93a87590d721a3c8cf82e109ee031490b912f05122306316845e91631bfc1bd836920020a1a457c35d211122ae06d84b32145229e3ac83dc90a7014c74947b5892a1ed23fec55f24fa421a3d4c57b1e211d7630e86151f851bee43088370c060c5c292463983c6039c868461b81b60bbc26d88330fc9068e01880ef037203440d1956b00d9178e0ef853b2aad16ae25e91dc8b4f0b74062454b896e0f9c21a422d854e08b432c454383ca0614107454183ae050229fc1df23810fae1f183e98a3a10321bec66906b7179c9f8432b8bce196a194c6870d69098e343865a8433165c9cd41a1802a1d3c05e81a10e86237c48e41a1802a1bf410d83290342005405e82190276098a194c5630aca22fa10cc0150342018c3a780651db601846f980671df6086417c80bd04363c143a18f03074216ac77392cb1156433210cc1a10df6005405e88af02761bf410c4263a47a22c210cc933201622243f8874f0e8648f41d0891305f60cc20d0c015017a48f49848263121d015e2f69248802b02f410d806300c2068400a819500ae08641949343117d0ca62b2957684331c844be405780c601840ca8057116e15bcabb405780c601840ca85632aee4d047eb40158342086c033806500c60ca400a86e900ae421c444900d26ca16a48858df51fda3e047818e9507d60b5c2a1900f01da07740b3813f0432472202bc0150436158c9b2401584360ca40d0806300c2005402b85a90aca15749a18df5117e25bc4998191091207c44c3832b07424d2c2e388551092446c0cd835b0a6223ac36d819d071e255a1adc5c710aa208c200841f12ba12441cd839d110d0cae03380612216229442c9597207d005619481a1002a015e9a1897c802b086c033806500c6018402b85a90de64d0c6fa8fed1f023c0c74a88ab0062150c0b380ed117e06440f8832b12de12244c385c510aa214c424900d04323ffc88d910b07ce005488e432b8a861bcc2d485c510aa214c41b900d0432418488583e3002a4842194c1a100c6018449b8329032207c4195837d134d0cae4bf821b00ce01842b193671116224c41b88590b8a25cc244853f12e10ca64bf821b00c6018446085651bfe07c41bd89a726ce222c449883710b24cd44b8848912e617120d0c1a1065224da0d0c01f002e04d49b2832b12e60d6c0d093430c7106861ad839d0de6086c2b180651f02018c78180671fda150cacc835b0176007c00b812d0362058c79781d701e242fc3cf87af072a06821adc6f32686086c03289331242158c2828f812b32243c46489210176007c0d88f2f033a51a4489432b8436019c0328063003e005c28485970b1a15049a193650de60d6c49985631fda) (q (ReplayFast.packedGroup 6 0x4d2c0898a3b0c7a28c22c2c56d1469082648e86cb0d9208242c2844904ee18da2c2c2090dbe16144bf940315d525fe37086e512fe53ec6038bcd022a2b82603d4fb0dca190ca9b811515d125fe03c87250e56422a2c2c91d041216144bf8c0700f21c94395940b21171ad417283790519301e104897f0c7a1b3c39286df0e561b945378aef0d6a0b84173838d288125fe37086df0dc61b94a28469386d653122c2c6c90d9a18fc32086930b0a1542349c6e10d9e1c94371872b0dca53ec5cf86b505c20b9c1c68395180d161605b94eb28be1b8436787250e5614742b4897f211632bc35c84510d6a367417082e70d260dac6d6838d0b0a32ca845c6e127362b8a4bfc6e10dca51cc08a939b179d082648e908b27ea1124a75935f28be1b840628209290253ec2b4897f195e18fca3b497f8dc21b7c37186410c8625faa7dc6e10dc653ec320864318c153ee37086e318d3318c31f8c68a9d71b24366814d0aa95206392872b269d51de224935f28be1cb436487250e561b342aa814d018a4c5c9a78cb4a8e71b843728569022a2f0a845c6e10dbe1b8c372908b28a331949e2cbd1022a2b92845c91d0d921b34845855527ea1114224945f029a5144062950b2815422e48e945f278a422aa2fc6c90d9a018c0338556a1171b24392872b0d9a4fd42668555029a5144a05908b0d71514636486cd0aaa053436f94510c7a0314a2f84f715dd517e39286df0e561ae457754518dbe2baaa05c6df0dc61b94a01863d18de04545ed54038dbe1b8c3728c6b022a2f5a9fac6c90d9a15429f8caeb0c7a2bba9e2c91d268b1b243669472923b1b7c37186e5123a2ecc510cc4d022a2b1a48ec91d0dc24d143728a210c862eb408a8ac094432ec408a8ac4923b4d142b4872d0e4a247451053458dc21c94371872b188e190c31f8c4b18924e6c62295070d721b8c4af86e517320e5460195130d9e1c9439586b5268a079c0f1838ea7371cb4392891ca6cb15b4509535f8d921b342228550a69f13dc35c534b8dbe1b9451b811317ad4d163489100a683038406e846084131cb439284f50412176299fc6e30dca27644da811513fd0fae01e83ea94431b8c3728abf175604546224a1d943a288451553358bda196a997c36f287941760f1905ca6571a5c382942aa5bf0ee41ec52cba4fe4fba95ac5ed08921a5ca2852ab8d2e18c293ec6970f11494e12786730c114846071820ea3f755d401551c98e0e1d0a8e0c7050d2e18ca8d1c50f2aa937c602c805b00be37c25f7cbef2251465e3218ae0a277141c387814f0aad377e3718ddea26316949aa50678dda168c833512f8b2a06c288ec3e508d24cac20745e9808217a2885c04b04b1437e96d859b214701442965033a8ee0e4a807c5ed28153fb6338860e9f6b03dc07d858c90f718f433c86f110f53e06342921c9efb0b848804f2f90be28fa645cc8b146e15846354f0d85ae09aa781c47107fd3bf636994fa9df7185c4b84ef98c2e0b5c89d4ee9897e4f12771c03507ca12149a78edb819201ba48cc36512313b5e3a795790e853a762cf85349c9f173c07385d29c8b39140df81b91c9d391672281c51e193a667198e9903763a72767c6a716b13a6e94f86b09d2b0c741ef4e8f8c0a1cc2741c0250259382607881409beb550c096476383d60e243b141ffa32e07fa6f9c579036108e61ca8238998308ac8354befa2620bb259ecee91dc6420c76b4b218c2e1da258fc53d0ae12c761f384b7086d2c6e3f1889e8fa7085415587d2961b389470f918f1c452b6e52b839b14dd1fe67148e191c3638843fc8e22939b0aac85149c785960bca3c5c80b0f15269e07e95629313010c61e4983808604ca4bfccad18c215a4660497989920fd422749738c2a4cbc3e7886f0c8925c6916843712d3003400990a8902b205433f45c3898212d42e149638cd649d2195c66506551a0e26086828667016c02e833292bb1c9c16049578cde0b024a8c4752451253e2ca858c8cf719ec2d68736929b03d40ae4943841655fa49fc14f032d24ee37591a2926f0e7457c492f81a64d1c037492b85ca4e42490c05322e2097a48ec4f30b9d0d8e1b1948115f1245e03b84609227141c2a848f980a6097a1bbc7010e410d8e1b18b250eaa0d8c592837720652386331927486c70d8c590863f163e094c9d5436386c62c7c32188e11645228e2b188a291d7504c015811f0641238647c952f06de50f40f386852a1649cc27280c505c622a631a84550519148e088852686c70d8c58686e511f2094c2f2860b080210a420c842528262c6c18f832306ea04244e3856d200a222c41b852309fa13fc36e870b16390d8e4708b2506c61c0c8fd9089009e22a459182ff11f253ac58f863d1642546413c951b23360d5a470c2ff06be23ac4708b2091d70d7c17f88f90e1a09e41ab92532a320c7c128919b2a3522a61b188a891c318fc9298b1e91bf04a429848d9876650f2466c8cd139a15a44e448d596662d1c2b589ce919b15bc2b68b2a9193272c59e47db8dca3b3a2c2cc1b07462fba1d3c8eb20250e9603c820e84c309841d283a706de299c1cd8584874f0e9c2c2c669149d0e9e1cd8a67208e0e5c54743a58e5e086c11883a715ae161456c86ff15ba1ba41d28adb255610043348667149e2a841cd840514ce2ac41288241200614b21d2c58515b2) (ReplayFast.packedGroup 6 0xd661ac81e729fe420459e49b9936626e42b489c09cab0c7c8448e53809e04ba59ec359077a2cf2612cae707323092722c5070aa92cf62668359167a019405a95789bcf15b42b78c569bc7302c2b58c1c9bbb0b0404d4b3d8c5a0b949458229044e009400d939106b207ac0f380b50d46198c8e993ab167a115422884eb0ab2209404c83930582544ca97812d1d4a235472a93151bc614746f38ddd073227ba6f3d4eb136615bc55c4de39c8a53ac4de8975157215ac4e04b3d8eb227b633186b886b31d641ac49e9a7220a3a1acc62d281625e4331835923be377c2ac435985ca18b4a0583f512f2198c32889e906b227b400d827b06be055c17f927693db0b94316940b07ea25e4331865113d20d64032941313da4e4459e831e9bc340145fa4b3596ba2d242b48b34967b18b41728065281625e4331865107ea27a41ac89ed2722504c945802506ea04bc19149ed87ea504c0ab835d24ed27a6032860926a210a49c8827d1bcd249606890f086b3502c266862d05ca25e4add866329fe02d4351835923421ae48cf845508a215648d195bf25164e4400d8025042204d404c892503d2153c2c6872d2135249614795bf0a6e07341bc82bf124a395446ac8cd11a9249615f89c9262a27a47a489ed124a378a4f6c17501a64a143ba877d0f3a1f8caab82f3059e3b7a4f4c2bf13923784729803102ea0b5403887750fa21e7414b9557167a3e0c1d189e913d93e0ea088a0c9e933d247c385f91f05395672a8ea91c460ad474f4e559d42378471280d3161938461fb8dfb8a9e1b726f5d4811a250d66a058359233e15626f3c157202249da1acd40b0c5a0b944bc80b50a1e21741ac95bf25164e4400d8099057d0d66316940b12f2143c172885d0cc602d4351809d0d72115422895bf25164e4400d802504223d2c09a8ea502c605340c881e31bd60d647308de71cd256ac72a435986b23e5478b81bf27390d668768dfb06b23842876c0c9110e43b40df8f1aab7f055cadec70f0aa93a967a589c91bd73ab46f58ea51d6238cc064823c93932724ade8a4902262902adec10f02222bea4e4c9c9135204544e255bb8e964722a05c62d099a502c22783f987f2474a761d5bb1d86121471855bb890e1204717540b8cc6502aadcc381052d502e31682e50cbe1b64114827b02ae502aadacd631a523574ada8d0aa74312c49d055b79bb2370430e8d7aab6b14f410455b380a610c2963c0c9258d56c60248134a4bb013437086e324b94d7e0288134a4bb0fbc9af51718dc21b8c00d91709b870b643c64d7d81aa49726b9cd730c2a185c6e14d739afa184c6b9432f8d0a0cbaa48c011086926f64de8ab5022629aaa08d411292229c2ad7c6d90ca64e52ad6c231271d56ae069823cab53040c0d74ddd82ea37729b4c66326d1569e12193aaab4b114430352138332484c0c855a384f20a32ad0c4d30b913c3e27f855f0a413a667878e98ab3f1094a5e53ed8ce64fb2750c2b1055e3a82702c6d50db218c26f2c02f0c963b6c437877e9bc338146f082ab1bc9381615782b11c0956761408636a75b1b549d6559b9c3e17e471545918b2a1642accc1bb03f53be61968ef8a5571c142f692aaab2f143c2c955918ce2181aac4c12102920652abfc5150b1555d6ab5829d29a155ae01581ad2991558e2f3802705420c3c92487c30726132c0d6847caa5313348b95525a03e4f2aa8bc7250e561ae2a85c63f14695316a9b8bcd0c822f3aa01c0d501a6364a9e6c8610c054d86406883ea68b19dc9244815902a10ea99fd1690a952d8e06d82ec92770c5c49d49ada8a24fd4a83491d8e5a47d48ba9529279a0b9c9fa91008a370a844cf42098412146c1b28da88a37531448e86e50dc61b8498a86df16c6146c99f9403022a27044d686ef05f24d149b089bca8074cfc28e86e30dca1b84a019314aa0f1cb43929316a8071b9436f89e5268a25d44f0533f8dbe1b942b68113022229ba5b1d4c5123a1b8c37282090d9e500c99f839d13ae2d8c0b4856f02e62e746d48d371aaa0f44aad91f5071e36cc5d383a316e94cfea0186e3136605a42b78173156236a43718a770d9e34dc6aa955b07a247d41c78db315760e8c544491d8dc61b9499f891d0ada2ab40878b98a9d7098456f54c586f252061048da8a8e7084c6e5c2cd04d1353e6a98dcb1a9d4f164068804a05f12c4817854a9b9716f42e08dcaa6bf1264218534188be11849a0934b8936456a6ddc4511b752ece37086df0dca4f12510c0d52249247636f86e5123925fe24191268407080c2e9491d97661b7c3718a208413247437086df0dca08249a2858526be4e6c4bf934aa7371b8436f86e3180d4d7e9af87250e564da634586b4a6bf4d142c2939b26d252049af93f50d921b3406087250aaa47dc1ee53f58d921b340f28554a6bf517c9af80c4a7374e6c9fa54518e5a1c942e945858dc251442b694732736161451694778c8228baa39c56d0ad2289431f8a22a8a31b8437194fb2736510431f952518ad510662c856f140d25fe4bf8bd10c7a2f6aa05c36524ed500e36f86e30dca2e94505810f157128962b4856d14494da637086df0dc6301c36f86e512fe4da45e453f58dc21b7c37186e5262a1614a0589c121172ae40898a6e8b0b53ec321863f0b0931ae2b4856d144d301e6328c6f0c7a31aa4bfc6e10dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x9f46ed8e371c3e0164996877d1c6a1f8ca058e29059e4aec71783b11c32079470e917f21d6388c32a8e388763389c140940b1c520b3c6ed932d0efa1f8c71b8e35206209f470f95e90f3a2fbc1d88e391c3a078c93682ed26f60aac71690171c45502eaf4879d206207340f681eb26f238649368e2d17de050471c940b25154de60e681ed03d6386493693791c6957a63ba932d214d43ae16890eaa65b01cc7125031a102387c8188e24a17f07940f18e19217e386a818c26d1bb600cc19380d300da1dd43ce87911c4e0cf471b8e1920620ec49968e1a8f23079c0f681eb1c3a1e4470c55e7a15238a230cce332bc6376c0e684391c3a05b470c8e2703d20a041418e1b1c42389470f807d00ba0b5c06b8618abcb210c40955e39c664a640bb81e51c3957868ff8e372bc2388494c82d9039a079470e80d11b85578602c81cd17de54a470c81e903ca386c70e807d01a2566e42d87dd2b3537e62a2843a97df37e40f38e1d17de05ac853c26d1bb537e61368ddb214e01f470d81e31c3a05ac6fc50a79bb638a416d81cd1c4e09f47128e1f1c6a034c01984c1226d37e61d88e3697df09b471a84c103d6386c6ed80d12a5237e23c8d1431c350ec68538e391bb6034471481cd018202fc71282cf17de0c9c1d890d90e661f8c17986a30d4218b471687911c692fbe6ed8e29059e03448408e1f00662fbc1558e23202e400471686110caa489c71750a79bb603447148e250d4e227c3f0908121e644a470f43b181a2429c1d8479181a207342a284bd0f22576e1678e24ab3743ac712552985a238926fccdf92a2714ec719480180ce031494482e31c4638844008e24a817544c316940aaa2714dc014902d2817522c716520b8c5a40b6266844e9c0702bc05182c907ce380c308827b2722009470f803300de1dd440684350a6e576c77cc1ed02c1380e05192270066574a3fcc4af07ca11a23e7ce2b07c6502a3d1ce250d0238da21cc26d04750a46172952884db0a04713423b9c661e8c7108e3701c601849058e2b047638c426382911c5a0f8c1368e23260e0b8471491731c6a386425e8ef884db388471b82911c5a185c3d1823b1c62482c71580e300c209b405f82e71c52544c3fc90e71c321f3c40b84390a6e057c4d383270f92386a3fcc32d22be1f3c40b853d08710a4611d84551c6109b614884c70ff2440211dd20b0f46388471b902d1c5a09b411d8e228ff345cc0f381e30ff108ee7108e371c4a036c3559163042e0b4c7158e1f2b3600fc15594831c0608ea3d1c7a3241738cc71b845708a638c48168e2c8f4738dc7108e3907f2458c3d143f987f238da3d1ce1f2b3625ca136c4cd01c6018498382e11c5203148b982d703c6386471a832d24da09b43d290ab26d65742136d20b1c65003e0ee805b065a1e8c87190ef21ee003c13647a38012002c3d1533180fe085c99851498d524522aefd18103f957760e881d3069338641a48e28a38b01fc3168e2d00be38dc06395dd1bb603940718e311c3a389425886ab05960aac8e282f0abbb031c019806f0eea1f448418e24abb7522c70c518182c605ac0ac8e189dd3077c0ed81d51c32386c70e91811dd2376aaecc80d2152405c8008e2d0c2210ea8a0c4b32281575e0638e312526039470e8ddb1c6605dc89555d5896a38c2ae9ce2704fa387aae8d1631c3d556641688290f425562909ce352b8a484aae7c37f035d484e71a880d167a058c0638435001a001c713806d067a0cec8798e21257238a2786c1d3059e216a59ecf0d167a46ae0c28e26a16342c41355125859a3892786d5cd1c621154add8e2c967b066419e8e211bb6053c0b18327014a12b467a819906820cdc19d8e29167a38c42588e2d225653cc3ba86111e192cf60a7814702962cf40729212967b053c0a5806302c60c9c05284ad19ea2cf46ed8199067a0d0419b8e21235638b4a79861108a238ac89287751e1b42ec78651ab814a02bc25684bf1c7203141708e23042e46ac13355cd896638d2923c3f3248d572e0328cf5225201b470f802d043a00d401583f31c555726713833d1c31571e30b8e369dd3389406d803300de1dd44068ee91c72132c71a8e2f0a96571629c8e32ab87038c9498ddb2b8300ccad555bb897a38d2ad5c0d500dd544e0c78e26a05b038c03084b100be56ec00683e71c5e5704a8984cb2b56185c71082e5018a07340f38e351c5216ec8168e24ab5712c4ad5843aab8338e43408e24ab7712c4a8984352b5714e471a5513a1c220b42588e350b7638948b7c0db22dd520e15582eea9030cf4713540b8c26566c82194830c894dbea798e2ca65b078c70e50a98672389a009c05d0f2e42a440f801308d5432e13590cb217600049b751d780264cb2400c61521ce1f3c40091d723ff130471a4be18d4e185416691d3001609a45f087cea3a70b3402e879510a219fa6e1c615200a370a8e2c1d51c69458e1418e26a1e3386c876c1db1c694016000800b23fd20668958dda8f9b386494c87cc8d03458c30982d10d52036c25887e10fba1f948708819106610ec34084dd0b5238d2774ce2505a2036c7748e21200a420613e8e26a00b389416886a901b6387c01991c49dbf3b7c70e912301fa386c0ec8f4987a238a276fc1cf1c363a961bc955a967b061c71343f98d4e38921acc62d099a0d64227897907f1) (ReplayFast.packedGroup 6 0x3c21b80c5018e004c71487651c42017407e8e1b00fa040407f8df9004e33d4399873d0dba38d40ed86511c5e12e42bd80b10f2e210c40f85b70a6e225e2f6846b205a0f9c71646838e7a0d349ca4437886e1d9407e810105a6226471884c30b261a0c6ed80d31c491a0e70d82d31c62130c7178e350af6131471c86350872387471082d31c621314716861d159e07d42718c96886f004c71484371c4e0cec76f4437895a1d94710805d01fa386c03e8df90f2a438c3cb90ab21c2207c3418e39112e1324716861d23ae12b421b489781fa386c3b28e210026225c714489ba64a38d244bce2f095a01f46fc805d0f2e207c87190f3112e15ec71a4897895a11ac1f383e51c5a38ac2298ddb112e44aa341c4ad099a132c7168e351c5e15ec44d40138d06226407e8e1b03b21d94710807d020203fc6fc8cf51d8618449038e2d2186388c32a8e351c5e12f42bd8012a18737e410b92049d871a0c44c80fd1c3601f46fc81d90eca388402e802701fe04048a38797103e3b0c86180eb19ea38d487c8e2f0af64c941c08e230ca61b7423583e71c5a153c81650f99c36017432a90f91c45451e67a8e35097a12e47168e2f222b40b43288dfa9d871a0c44c80fd1c3607643b28e2100ba01f46fc801f001e1dec05884ad018a38d425995d69133007c00780c705a603142638e308d0703f470d87651c42007c0078e390d06031c16980c51c6213142618e2d1c6a38bc2bd95c5257e579444c46839c7203f470d807d1bf207643b28e2100ba47fc3ca88511c6a1a0c39ac6151c6d1a0e39a8df90d051d96a4087648f4700cc89b4765820203fc0128cf504f61d9471686278c4e18bc36e476599ea040407f802504f6370c71c861101fa386c6fc87a31d8643b43b24ec3897e0b4c71884c31c5e38d41f3857b086e203c40d846a8ecb33d46e1826d1bb638e425f861100fa1d923d1ccf5020203fc012827b1b8638e400f800f018a3b0c6ed87a301ca38c2761c01f001e03140638cf5020203fc012827b1b8638e425f861101fa386c03e8df921da1d926fcc02519ea0b24adc95291c72445413d8df91c3203fc0808dc29bf30b2400f800f2a5238e401295b9222a09ec34c80c50c223b0c71680af01d637e48a380771bb6457409d816b0876389c70e881704fa1dfcae18e1ea2bb4dec71a51478a7e38d26fcc2c9004a56e488a827b0c223b0c71680af0f4e205c6fc8e34a22b56e471282cf2bcd3b0eadc8ec32bce0c2cadc802719ea0b6c16a8e391c4618b43299549205942fe00f80e522d93b0eadc8025251654a471c4145828a412c2a54dc38c4a55a25f7c73f0da2196244bce3302ee389c3c8c3d11c3918660f08edf067638a22dac1d5228116ce07581af24d90ec62e08e3509660b5e8b78e3684cb034411dc17700d9003e85f8e312b9a42fc71882d3047638740078e2903da07ac70c8e1b24da38d42a08e33037a4452007d0bf1c620b4c132800f047638741d88e2100ba073416b80b10f7e38d42df861903f915060b68e32801f42fc71882d30762388403e80a91c3607a40f58e191c5238d4a89800e847742fc71882d304ca0ec471081cd0476078c0f38ddb1c36457471442d381aa03645f742658c2216d471690bf1c620ec471082651bb610e470e84531c6e38ac71986150b8238e43b585b51c5a42fc71883b11c4201740e6854112f214dc16980b110b6210c41484d908fe15642bc85b31c690b4e1d882d31c41150685f8e311c5e3b0c1f284d91056206c23442658a820ec471082d704ca38a4af095e90f21150671995e30a8200046e1476b80fe02049968e228b6b42fc71884b10ed638640f48e1b00fa07341d88e2100ba079470e80d903da38a416b80b11086438c8708e35018202fc8a086a31c6614e42da843b25221ccc30886a11c711daea4590bf1c62225c70e80d909620ec4710805d039a451c71481eb1c3601f48fe876b076256e68928e20a3fb0ec4ae38e20a28f42fc71888971c3a12c406c83b11c420b5cae3800e912f42fc71884b10762388411d81e303ce376c70d8e351c5203542a28896a17f389471b90bf1bb610e470e83b11c42073416680d708aa38b430b95bb12e142fe71b83b11c42451c0688e1d03ca078c0f38e191c3638a419695e3217e47f4824800526f31dec0385147a28e0ec471081cd2b7238b430b897105ae38a4af093792bd342cc89555e183ce07b470e816b1c3115061d88e210a8238d2adcd5b91c5e02041d88e211c6a451c71995e30a8344ac3ba90f30f3a4ae471481ed03d6386470d853b24da1502adcc3b11c42451c0e684511c5600d416c8e391b860b4e169940b8caa388a6e1d5e30762388402e81cd218a01f470d81e903d6502a16cc2d91b85451e8ff8e39014a38d425e8e2d228e1dd4af1912aa8171f347145147a1760ec471091470c22439c7118e3509724cb632a8e2ea28f1e743e8932d1c52451c71a532d83ce07b40f58e1d1c3249b471a8883097214dc4bc8e2ea28f029405783b11c42073425c8e2f0f9a07a470d86551c46085cadc43b18762451c70e843903ca452e94c8ddaa28f429c1d8816b1c32389c19e827d1c3e00cc0f48e1b00fa38940f68e29059e38d4af08e3901a207348a5917f1c46400480b8611228e38b21d8ce25076240c606b80d317df387421c8dda876357a40e68e270502)) (q (ReplayFast.packedGroup 6 0x3416a8e290286386419e88710282074c70e41438eea0b54714827d1c3e1df43f1879d017233d40ee8141064e0cfc19a81430a6e14f49b74141818e02dc0a090012b9a388c949917f1c390b5613e8e1f018e0ce48008297a2a2388a135c0c700dd089e113834704f508a61669031001a003c87990f72256099c0b19299064e056210bce1903ba1f320a0c05920024e447118e1f00fe0b5401990c4802711447158ddb00b2019c006800f1c4244940098e2f028238e4712828d24421dd485d82291c52085c70e8f7d1c46457c193832d2246386210bd03100b2085a114c00f00ce389481882e72202387410bce3503aa4aea0a0c0131c5e019c71091251bb6114471584c509a2003c25d8141018a031c949828d05b238740e981d1039e38a470c8e1b06763a920a0ce371c42185425d8ddb001e02dc4008e291c4a0a34818922105b21dd40ee90bb1c3209ac1938ede802738842288e2b002638e47128e371bb640c4910877d0fc643aa009c3f500ce44942288e2b1bb61314006800f19ea004c712951b24421dd43e890bb028203148aa84f708fa194432a8e23042e439c8af82970c220c9c1bf902d0d42143c383944304460c420a0cddb08a238ac712922121e640c417382e11c52388c03f8e352572376c05284511c5600d4037877b0f7e1dd485d80ad015e38cc006800f19ea130425c8e391c5e004c8408e21051a050417382e11c52388c3e6915f064e448c0ac8e1d02c601520a0c00f00ce130471c80a508a238ac01a806f0ef61efc0568e33220238740bb80558b7a07f2009c3f500ce1144262828900aa0b94316802b018a45548168229044e13dc8d194430d4100360a08e2d2b7638d41fc81411c5a03ac0098e190a7e1e9c40b81df0a8a37e471284352062003487743f987f238840098e1903be050471685451bf20c9c7128e2720620a0413e8ddb1c3e00cc037877f0eca44dc40b861126ad0fe671280131c32077c0a08e2d0a8a0fe46ed84391c3a4dc471b43f9a062004c70c81df028238b42a28df907f2187471c876b002638646fc81df1c4e0504716854501d62044877816b065a3d2470e43f9a45a25a421e43b18fc646dc71b41418026386402d8df919ea0fe40a083b11c4218b471c8e370b6e386c03e81d72b360fe41d88e2104ee007c00780c705a603142628e308b6f040c082862687630ec40098e19065a16dc7148e2703a21e422dbce250b6e376c0a083f90c2237e481890050f1916de1d880131c321a0c136800f07f205040098e19087238740e885b7217e38c4169861119ea389c1418e251c3e38dc95e8be100fa38e470d86290c4641d22dbc61104ee0b7c7128e211c4640c499841418282376c1d880131c3216dc341ce29065a09b61368e208b6f05046ed84ad003e003c03b80c505ce38e422a95d48283004c94c8141014a44aa0a0c0eb015a004c70c87750f3a16dc0a043f9804e1a0c1fc8e3108aa376c2288e2b006a004c94c844f0a6e38640758e3503be0504824937887f30fe471a4541abd205021fcc2d309a2009c341844f0a2614dc0098e1900b637e407581df09660fe46ed84390a82387471b8e330aaa17444089559207616f438081cb0c82264a1fcc0270d06113c29b80131c3237e4075879702820fe4408479780264a623b2cdf92002388c03f91368d070ec419380131c3237e40758025018612b426484c5099a09ec71a8e2f1c6238e471081df01020b4c34188111c32150416c8dda8d07004c70c85b7aa2638d21d8c0130b6e41243bd83b11bb6389494c903122550ec62db87a7106610e422a8e1d1c6238cc1d88e2484cf487c00282668b6f004c70c85b703be38d22dbc0131c3203ac09f914b0a8310e42a08e1c87f341240009282833f0cb413340139bf203ac0138cf501fa03fc0808e1b00fa004c0cf83f91c720b9c17082e51c4a38a47118e2120620e0402e85b70d0638b471a91151c5e4c9425c90b88d07004c1fc8e3905ca388434182e11c46085c6fc95c704d11a0e00983f91c720b9471080fd1c360b9c71482e11c460e0410b8df9240116de00983f91c720b9471082e11c460b9c71480fd1c36184486143f99c4a0fe46ed805901fa386c818819f00fa37e48ff87950fc640c421bd0eb1c6d0fe607e8e1b00260fe471082e31c520b74711838120621f4c13f8e1e87f340c40cf80fd1c3601f471a84c107f2376c39a9031257a57421fcc19f05b30b6471b419f81fa43c2009c0fd1c3643b400f800f086e03140cf8e1d2526004c71c8e250d5212d406387651c4203f470d807d07f2474a0cfc0131c7247fc0cf43f9802638e43b287351c41067e07e8e1b039e1d9471080131c721cd43b28e2100ba03f470d807d1bf2007c0078437018a031c3ca8851002638e41fc867e8027007c0078437018a031c0098e290eca388402e80fd1c3601f408080ff1bf2009c67a85b70d0638bc3cb87af228e1b7432995af1c460c9c0aa821722be1f1c87b90e91036438c14b819f112d1ebe2db84370f2e1a843518cf5001e03f407f8101002638a43418e2f003e03140638e1b1bf203ac1a683cf06fe389417987df0f5e226a3cbccf5001e03f407f8101002638a43418e2f0c22481c3cb8e2c8d07194432a86830db91e5e00f800f086e031406387651c4203f470d8df9096e25c40e78e1d08721da46ed45b7803e) (ReplayFast.packedGroup 6 0x376c02a8e19001e389c0b58790801f002c02a8e190006031c02e8ddb1c4a003c3bd877d005a1efc3f18e1d05da07441cf8924805b0f44713400f8006031c02e88188017389400180c700ba376c02c80551c3238a40ee800b21c643dc42d8775001e38841968266801f02ac02a8e191c52077402e8ddb00b2000c063800b10b61dd40078e2b028200b40198e1f043a000c05b80b300ba376c006827b0c2200ac74983ed1c5e4374716414180aa386471481dd00ba376c02c8003018e002c42d87750451003e02e8ddb006a003a005c0ab1c52015470c80030166003403f80810002002c7118e2f0282387c10f88531c56003c3ba90bb033e4204710400f8006031c02e8ddb001a003c136806d2526084a0a0c0031c5202ac0a08e1d252601746ed8001018e471c71b414180ba376c03e8e1b0012015470c81dd0006031c006800f02d644a43ba877b035e1fdc3ce87bf06fe38d444195df0b520eba055ce29015638840a081451c56003403f8e23044a020471780030166214c70f8009064e015470c81dd018e01746ed9299042d08a602e8ddb04d6000a10bc13f216644a20a2ce25028201f470d8009064e015470c81dd000601746ed800d001e05149498e1d02d604fc3d287ff05a9051600180c7028a0ec43be414580ba09b46ed4141864e015470c81dd0006031c02e8ddb00b2216c87187750f4205140a0826d1c55051602a8e190006031c02e8ddb00b2003400792931c3a38948a184a52b9e386a0a0c0551c32077402e8ddb0006031c059800d19ea389c19a833f02821e8c70f4141843a491a055c0551c3238a40ee8003018e01746ed935b00aa01748a540559c6a38cc02e8ddb1c4a02ac71082290f7a20b402a8e31096616ec16b40559c6a38cc02e8ddb0006031c0738e1d02ee075402a40ab801a003c055948102b102ae71281450006031c05b80b300ba376c0068cf5029e0504716854d0a9e38cc84d8e3504f64a2c2258e39005638dc260802d0d4e02ac94992568283058c00180c700ba376c8ca814502c6389429b8003018e01746ed880d1c4e09f42a58e331c3e38bc89481410c2210ec25f8e39238a502a0a2c1451c5a0034007816102b6058c00180c700ba376c89592130ee90516006800f02c2056c59e8163064e000c06380b900ba376c67a8145252638740cc8e25067a0cec1a083371c4238a4a7982cd03a61844865414580ba1344006800f02b6000c8d580e88007000c0a28e3480070b647118217047a38b40338e2500063884166805d1bb640c402c800f05a6438c0408e2f099203141708e39068e184480243478006388439a81ca85b3085c71280031c420b3402e8ddb2062016403f90e305a701746ed8e25000608a4710426d806a56aa10bce351c4a000c71082cd206201746ed826d042e38a411e8e2d00ce003c25984c1097238c471c8e2f05ce4342136c23d1c5a019c02e8ddb1c4a000c710800d001e09b40ac83271c6a12cc26084b91c6238e471790d105c2388c8af90bb0eea48842288e2a84db02b402e8ddb1c4a000c710903102c638cc71a82290f7a389c0c280551c3908f613680ad047909b60018e212b8e3894166805d1bb640c43b4423d9c4a000c71082cd00ba376c818823d0c2256ec3b4423d9c4a000c710805d1bb638dc30b81cb219a38d2001c00305ba388c1728e391c4a40c471b86a7210208f470f400380ca003c0018e3121a238bc169826d1c590b4e0018e3100ca003c8b6426d9c6a000c71880651c6e389402e8ddb001e03142638e390c260b4486e8145869e389a001c0651c4a01746ed800f1c6e031413683491c5a1a0471c82d3099609ec71a8e2f064e0d1cae48545028a152c00188170efe56aa136c05d1bb638dc7129031001a003c1fc8e2d0c5a13242268e391c6a38bc13c827302c209b416c43f99c4a1a0434c8e38875b0b2ca41434f8c3209b60ef8e1884d319d49184213a3023872055c5bb23e256aa02ece2522c60d3c71c806100ba38c4072800f015613140628e1f04da38dc35382c9206210e470e8615042609a482990f705561f84711889f05be38a21a7c06100ba38c4072800f01561314062903105c2458c58642d585aa06ba055c05d1c62039421c8e1d00c2003c71680ab069e38e426380c505ca0b841738e211c4638a487390f70fc245fcae8434f9c5a01747188e370d4e458c22b87ce8157039471b8061001e185c3098e211c720b9487f405d84da38dc35584391c3a017470c80ab0fca20cc81d8e34815710e470e800d113e38a4713818721f5017616690311c6e10e470e81d100ba38b42588efa80bb0d3c05584391c3a0744166805d1c6e1aac81891411c6902ae21c8e1d03a20b3402e90311c6e0204055800b1c5e0fd42648e3302da45bc416955921ee14dc8d88268869f10e470e85bf1c690b4e71c84cb1c5e38d4040805f05a612b410e82251c3e388c16589cd068e3ba21a4ce250d5640c41a4821d044a387c11e8e22869313247178e35099a38e4818800d04f60d1c16c90a6868f077c0f0834885b3016404082d1095a452489b92a3005a0fb482242d586fe0eb20a1c1432bba0c9c7129031001a003c8548e2905aa389c19e833f066a3864ae585b325810b560a195dd064e40c4006837f060e0eb43fd87ff21e64364ae5834f1c31050e0b595c8828309f470f877d0fc6))) (q (q (ReplayFast.packedGroup 6 0xdb496249afa1de2a2408989aea1df045408789eea1db302454a81151701384e1429001057d02f605e8e12a1cf400413d82e50655437e9f38395073a2a5286ec39d07322dda86cc0ff1df1151e28285b10a8d43365bb839914c52fb637786e917d9432e6288caaa08b0484093802a839f073c8224e258bda389271ac0e71c69068e0e781a2923b03649d046f38de651fa238d45f12390bae238957e8527198c17541d983b20a4a3fcc4810ff1395e33a8e56903f1d6440f42698b3a09a24c9c0611325262625891dc88db1654236417f82fe2622862c5ed2381430ea7d939a9db700bc76d47b589861ed22f1c1690bc516ae29c85aa84c7198c13145a780ca169a174c36705d11bde38986f6a17f19bc16344ef8b3a13ba85cc59724bd42ce33291e89f03198c7c050ab8a0e437a852c1e9214942a6070934aa14f1c3c98e509b8616552a847c0d3244d421600c919aa1031b94aa846f78dd21bda2f8c3090be113be3ad84ee812302449ff50758cb2197c26693c293d327a4146506981be456a831c0df0131414e0279084a08b032cacc5031825a04c402888249c13075c704501784020f5a1c2c04f02590a5e031821f01ea013c015906b03da0e148d2829702b53fc60f59288810f03347f88086a00b1b4c9d44fed8b3a19c4274842109413e1e202856925953e162b7906321213d4ea04871a9e9b1db43c84f49874642721c5c67507165124a634efb8eb219ac9a74e21ab0a38843b24ee98dc24b8a76fd11126cd3b0e88d81bd29e93a9623191b308c13a4609384270a6139ae20b852c9cc74bb438a4e5788424fca71cc111253938de2cd85ce9c6b131c0554df99bf222ea719c11127723c3a339c673289d38c62e29001071938be03d805901924d62716c307020647523d8c7b102b138ae0ea81d3113938a676b8e278d3a50aa712c697243a198433490229c4703fc1884e21898e50f493480e70155387e21093509437313c2b68a1a9c3b197c32c8e1b85c21a8270cc59f0a59380e1b5835f026137e62e794d30ba537be7998ed902d6381a42ac2850b8b0b8c13d41c7909221540e385c48a7f0efc29f4de98e0e50aa6edc20707bd33d6332860e99532c6452b4c9b8e9e4b7a64cc2fb1109325e287885c911b4a7c356487da976223443e478b807610343c580889923176c35d92e10cb531de2b79086988b158c9b34c1b97b60e5461341a382e2068a5f0c6d906160c2497d9350812f179c0cf86710c1e4c0c02582bb012d2e6e2108fec967b56f497f8155254d2c661cf839916312c962c581b4961b006c012812e944b0c7494649bd937a2894088811513c12896503810f1741280e06f809c8f131a1c3c449cd86e20c7a4c9c0e3260d25c625e85bd0a7210d49b0857092d3203c3bb8435014a01b2492c55904ba116a44dc5f900e24d34208489989724a3a44bd2230a95220e02c82cd2189220607d9430908717442628552903f19bc6ef434981ee0d2240cc0df1003012404c47ff873a2ed23fdc39d17951f3e28b851504911f3637294130db91f1e6288cbc8f5f199c9a942698d9209a23d1c5f5033d1e5e3219012858b19a415082c48f23134c356478d90c21fa498585fc8ed755f4a52926125f653623b4c68500ad1d963ac866f0d711cd634591da8e0310142fd4683885a4e2a340c729095518ae784804f115d189e224861d84f218d21b0c2ff06c2423a30ccfb91f220e04792460d8cde46822dbc449266d16ce1258f088a7f0d741ec44bb804e007409644a58222044c533444d889a04440898a6c889b2adc0878ba2889710f4557810f173510f6088811314c910e65ac8b4709a62c921a7d38d069e15b42b78c44886f2894a20405580aa39ac72b82ab1cc50fe639383d8869f4e341a78c82876313a481b434fa71a15ac626434983c606c21a3c5a319210d0663b85a9192d0cfe64c8c7919510cd63ad83d88647078c90842d585aa28a4505855d14310b661838c9a85af55dc16b8e9102ea37ba16bc16f02d237a216ac2d52a12280a16ac56927c50b4e36986db06a90a5e2f9908c84d701ec16582af05e1099e20f8e9c84af19cc306423d8cd2196208dc79b023508a660d83971685085e2af945284270e5c5bd41d18cd20a8432f419f88ea47b20a2c25702560c8a04bc09701c241a20a1c7290e4e12848b284a88283078c7c2805d2ab903a625981e110b502ae17392b280bb03dc0d8405580aa3e1c1588f5280ab0ad41578f4c805b03648fc40138d42132c32f400f892a0272006c46f0017199c90e40038016000caed8e288007000c193802d1c4201746ed800b1c4a0b44165800f1c72388c71690011c0618ac9998e2e8007015470c805d1bb6004c70e816b0016000c063800d1c4a0b2c1678e231c5244ac95b87752332386a016d1250015004e0058e25059e38a41658e2305a238e41668e21015e015470c800f1c5a004c3ba948b2bb1004e0018e2500160b3471095c32ba5003e00582cf1c520b2c71182d11c720b3471090a9202d002e001800b001e5734949400f8016017400180e91c3a56ec71680132ba6015470c805d1bb605ac7128003018e44a414b877d0fc63894007800b2b7638b400180c7202e10dc71c400f80160c9c0078e212b9a015470c800300ba376c9498e1d11023892007c00300ba376cae6929302863872005c00b00ba) (ReplayFast.packedGroup 6 0xd3e00a834e8a6300542984b55802a2d52829c01520a5276e00a89daa08b00548225075802a41d2878c01521e138d600a8e349fe300547f84e29802a38a21c5c0150715388600a8e2097c300545f047cf802a1f3a440c01511014a9e00a9398a5470054a8f4b3d802a2cf23e6c0150f991cd600a8734a1a300548685247802a491a429c01510a502ae00a80aaa53f0054aba5299802a553a94ac0152ad5498600a9260a51f0054a064ed7802a3b5a7bec0151ef94a2600a94d0a4570054abc4695802a1a5231cc0150c7123ae00a88ea8ed700543b54e93802a3a4a8e9c0152ac9310e00a8c42a3070054a095011802a40428aac01522a9432600a951aa0cf0054a635015802a5322801c01525f53e1e00a93069def00549444e25802a48aa124c0150491031600a80c49bff005480a402b802a00aa4c6c015200525561808954908f190c6ff46bd8d821c022fdc4051f0e1aec35e92e50bf520d6a4993ee838f15b46ff41bd8b46071c96b898d106a06f442341c78382071c95646878cc61a1c3a58bee9bff524ca0e4cf5a55643142ac8e2492fb0a84a5581d092df027c97c804b19e925261878149234924ce42e86d70ec7166423a819f0ec6163a17bc01523b60bdc015490b8b2a1b5c368858b0ca2490245fc6dd116700548c148ad802a474c9204757823e1812359c69700ad181600a952c865316648ce421b8cc60ca20d0d23d0da6165408b40bd86f20f5a05dc6690e6102ce00a95b10056400c04dc41b1c31019e40c8065825a04c407d87f280c70e240d940618a9e1c3422740238eae1aca010c0f502b500569a18014802f1d6c10583da802b3bdc0328061051a419c1b28017117e252400a896f017a019c03080650512117c45f801512de1094010906711f2007e371859b0cd248c200ac06700c2117c20090671266019414482310a32044ca1987ed10760054947890a802b146410d80150ad625f200bd0672692005c94a81a0802f019c030845f00ca0a2405d80b300c6008c00f801709d24324099928f0862026c37086052462172c94a88b31bfe22b48978e98a193019c030845f00ca0a2401086e3084a166c86488f89e53199c2ce8f28a2971d6424748ab8eda22ac35650c98cd2413c9188015a52a0052485c39b1215419e032806106de0a324c8c72907bd261e2b1906683eb07d4864495f8cd2196a45bc56d0222452a459c95f116e157c459497d92de26449c3897d2b1a261a4c8c99120c149ee2cb927a886b12c421a52938af211f205ec0bd03413b7e2b18edea523100422f528f80ce01940308461051213a4127953e8e831d343a0528383aa07ea4afc56d0ace257a936d3670ede3c3a92fc5dd29cd48b621290b2a447158c83252138f5e481636b885ca4030a941c94b0394a251ec5814ddb94aa0e74583490786f2376a46fc12906e2237c03080630329237e48386db06e2480446f4b1396260e7c54848df9d2223ac20b88dea4030c0c48351ff8842564259bd51d166e157c59551fd960215a457d4abf95962afc2d88ade9d631a943558fb2976f485c863859d22652ea65d48eb1176d47ee392872d0b9d47e639283dea3e31d6c2e94e47a8560f3a16cc07b0102391a0dbc2d9071a06da80cd01923ca01725f6c6ed17d942362cd85348a67400c299434fa11a47ea16ac34f05a947a628e89708a63411429844118a3a00f420848dfa006237a8f2c6dd23b7145c28a802a8fb73f6c3548fa287f70fec3ed43b18cea0ec28ebc4b50d5213728e9c74d23e6174c71a85cea38f127c8ad51c583a2132c92442578bce095a803c399072a29ba65cd0071972323c2ae8c6ea38332bc64285a9198d46de1ce8bcea36719a42fa829f0cb515060b78540a363400432d4e2f854245f20b3c1671c5d46ae2af953ca34b06b428b8106a31301f48c4519b8a7638221c3c1eb070e56a28c0c0d3268e4882758cbcb0b622eaa756d4ad19652d562f985f520891d7e37191e48c771cbc32e43a583ce038c1d2819b043246041e880e303ce01842ca931922da163c2c6899308ea1b4c36b86db018a02ac32d82e306561c9c33486630642082c90b85cf0e3e115431d8b551d5a000c75e8c39010a3aac3af8eae9d5b4c5450589bd0c7e3f843ae8f7896bb000c75682af1d612d564e488c91d712d3e5a78b5916ba217c5aa516d88f245b28ccc44d137e04544f15195873a292a8c0c0e303ce0624021820f0b2a46042c64b1996322a5c1cb8a56a0df41bc64751818a12145c0974ea19d42000a666cff70d4e3eba65ecccd199e18f46644c7198e215ac65e517f96aa2d6431e8b4e90eb0abc43a516d8b2a163a8b1c53d0a95457e01880d102e201b2871c07f0596438a8aec74f26750ca63a58328a2a30a84195514b880a518c3805145894e45142504257849e095a8a4c4cb264d08be14f85f5045d451e45d853524de4506286812c8de31bc42d2873aa253134c3585125884242ca88dc56925ad445634b921ca2232b7c2b48abaa203132c23e4f83a8223e0c55d810f174d43fe34d921c96eb2e1454c81151819280603e857b097254124edc23f049a00aa0ecc1bf03b1112e2258a01022a276a4d7cb75135e274a87cc62d09e61a825bac10f02222dd2845c5071175282e505908b0222043c5d24a0b9416270408a89e4a1e31b64185945ca1df32e42b58c6e86db)) (q (ReplayFast.packedGroup 6 0x18063608600a6a7286c8bd93530d714f0e1ce946aa7730de497849a9873626a2521c39b14854ece98e92728b6f1c2c2db53a189e20b029cdc39d072a2a4a9ccc0df05852ff633b91308d1f1a3c9394a8195022ff29c5c0e128cd2d0e283859f013641148044ad795ae0e7c5a152298262000a277d1f509de48aa6edcddb27364e6257bd1db035248a2522ca45072e0e641ca8a40948b4e2c57b839d14894e2e1cf839b14b939b67368fce86570cac3e1869d08f94dc6aa1812e894f024c2535337851e0ce4144460b9176182c285850d2719044608893ab04a6179c929938b26e2190499b947ca6e304449d582530bce494c9b8938b27322c1a99bd33702214e2e9d0864102220e6c1ce85e724a6294c99bc6650bce42cc370870d04f24cdc1f6938b06ca426a9d4c1130ada1b129d0c1110bce494c9b8939b86260e6c6ed5399873e29b2635cc6b18b615bc504538d84aa090c015538ba48a529412a802a8d8b1c6444588370fd21b1418c52a387760d42307c0fb2965182e305860f0dae4a8a9bcc0b7018613ea839d07309f513e627c84e723ed4dc69a38110a6df01e41b5828ea6cb1b842f39546985f15a42af8c2ea68f0d94983d14b268e50f2930cf371ca20abc79c509190ae4242303d00324c2181a20ec425083931266018563180917aea268ab089e3519c161441d883a181c36b85eb0a61138627884e10189311e9839365188d281e9b78c490ace281a9b7c56d0abe28521e4c489079220920d2c0ef03494d6e560839d17592a461ce8a90a6b3288c2b48a04a6af476c2c95355891208642cb8fb50bae47540cb534d8b2a1cc2756c3b3293504460888ead269a1d644f683650eb24d4e71a83dea69b526c0884ead82224d349a39272992b3ab464a5351a49a0d429a6c36502224d2e3ac83f90d6908b6116865c885b10b41ab53498bae565a9a3c3bd07764c724f5c15113d5488e2d49222a6871b8c4c69298a64b109c23180430a694c7627284f70189370e6e19272a617162c39686dca5d3548462b43c780920b1a1e2c3c5078e0312959c35306ae0f148fb4dc3aa2e370a216c2ff0676056c07a8320825704ac98e441b8b3e10b4297852d08364112216c59f0a162634822842d0a6946de54585b11519428e27380c49c67428c2974cbf8dd216948324a1b8e5e1ca435a49d993b2275c2b38b9893b3157c2b689d8941b286c2af85671419327e8fb819696a7105c0154ae19bfe4acc06241b581ee06d2088c1110c8618fc5708c9f073a2d4a64fc1110c7e190c5708ae896a754dc2d9839f16a52c361ce8ae895c3546413c81110c861c341b286272616437a2a3c30707665084a344229845232042b38a26845315bc2b18a16822308a42a38ae1264a2b8c5a581110b3652f480484171c6646da088ccbf0dd60d945718c63145e04442b694051d72327c0988b0d0a1e18ac59e4e3382464cb25a5c36b00f2082c49f454795c2151c9848cc68a8f2b846428b4b145e159c9928cbf1c66327c97485b10dda403441e93550c26151a719ca2f15c638cc6319347236d480e901845ea63b048c0154b4b95c208a43ad836704164d0c98e4ae18c824c94570839d179a16cc5a55347915e048c4128417265902f61b2820b00f2065c0a580bd1bfe174205ec3bb01794d0e1d983daa6770e745e9532586ca1c3413c95192616189c842d32521094cc61cc8b7ca60f159c2af8a04a10b29a41ca8a908793105c822435f861655ca114c229079232bc3208cad06be4bea313c3b306ca4eca1e4c3c915c6189c2d98b4d873e2d32313c3c9260d0d7e1af9084879308a4998864115c20d9413c93b307420f2457388a31582189c9fd8677137615bc63d533184521904998835f0b6642145a5c39f16954cc6114864107660d949d9839d1799421682382510b661b94183870d04f20d5c8428605254e480cab34c1f8732307a992c399073a2df2985c2ff115e4cb407a8356a383426caa94c2184f2536a114cc21261608a2840c5a90ac61dca114d309264a30841148ae31606331c784862b115e237c1208123145e26344598c770ade420444991c110b24242114cc2104514cb68648f0898434c942d98c210c824cb45e68395183d4cb6371870d0bda09e4a8c932c98432f3c1ca8c20a65f112489d532d86ca246484d89daa64b4c9498e930ba6162c0c78488af0dca1c342f695192a864322992c713263a19042d99325179a0e74570532586ca1c342f682792a322464ad1956713b601e4224909b05aa369298ecc2107322b8a985c641183e0e645705307a36e2b8a97dcad7073a2f0a97ac36f2aba0c0482a824104a21b942f6888129454a8e397852c8a23144495152ed841a0f7a973c0f7025d1f6e3ed8fcea5cb07ccad052e398864a22970c37925bd243e48786ac9c7315b471c52dba65e54bc43fc1e710fe083a6fcc5070b3637e496d40bd841602f296fc75b25cd40d62ce9034a5971a6434d80c4a4b7037c1ee474b8e96496a962c37907b14afe71282bea57b241c76b52bb8cce1d7a818c98d0a5d3f1e2448fb520613ef611892f49f7707940af4e719ce239b67dd8483090239b27ddcfbb090e39ba738ce711f8e12147de4117a982045a1b8c37119354ace10685d8a55b0834062453386de326a00ac0150a654aae00a93f6a033005480c51e5802a47928edc01523b5) (q (ReplayFast.packedGroup 6 0x3ed40978027194e1ca43938f9d28da01dc8639091041e154c1eb845508a646fc8359096a12302fc95886a121224a9c22a90caa54f431c255845321974d7494c50978956424623e865c996b0dbc09190c9082e52f2652c6430c8228b46309097193932367078f3d02d63bca51ec4470bda4a5a504c39f15c90f36129824b1626092c1e688631411289e1db93a694132244a988b1886830d0465285a3191922761a08cb690730cfc0bc8a17147a282441c8a2690972d3c425839f15d62b9442f8af290970e7c57745ff8bfe465c44e86410c86330c6308cad1096327244ed44f196a424463445ffaa6222744458861106e17fc2938c66992717cc36e43ff804e4a9c31a83ff098e11cc27d4c5186de0c7c36a94ad00ee528c9f947c798a21f1c86585a319254fce1b7831f064a3c24a5680750db6411c65391e10e524fcc29654b78e5e4a6260fd197183e2c5aa56c36f051d444e36a86db222552ae58b86431625528e76b8e278daa389aa4dcbf90e2d522e81190cf05ca1982a41c4730f8527be4f781f315114d4e3ac93529f3b41341ef83d70e9e40e2798c0b5079d07667d88f311f3a3f9476581d91d153e367c68511005552069938e1ca8ff0f7c71a83d8a8f70d249d350cfa562197c39390cf07f151b61468ccd13d217143ad93eea8d751a41d989a706a1287e10283de885b09e421645b19432287c2d88a3ea7df3fec1eb4c81a3063202254c59f095131ce2bd8c72a5db11cc47552e7988641ac32f86610e4e02ac1ef4fdf9eea05bc76c4fc58cd20b1a7c7cf8f0c2a185c7e24f8f9ede184c7bd4ef19cea3d5c1588f8e8f0f43cc7918e751de23f7c7d281d70f0d4a66009865a92d722cc32d437386e625aa91acf431c2e05ac782518da05646321edd44d07b542f6457862b25ce51a27fdc0b7017e083a7fac6e506024792216c2ff0e1a0d4c1de82ff0e1a10b2667c031005e000a666c28d0b8a0f62664c0d103f9215642a83d8994f0f7c43f83d89943321c65085b11991323e6478ca70b62333a65dc75b25d91d7e338875e868f33347fd8fb10d523fd219fc347067d3206095832098f319d49894c2795de0e64613433f990232ec2d8833e868f31e41a3833ea073030c85e4fe181ce13ea77ac31f0642013c81c4e5388921c2c9f78557063e0c842898e529ddb3f147bd86171fc13b9677a8eed0d523b92305c4250c15219e4338716985748d495392988df7143c38385548d7b1af437d47bb89a61e44ad093c10d62170c16881d50f7530a62838e18975730ac2b18c2897332eac5cc8563173947ce5f3904497d31df43f182f497cf0c3414e805d8726526402e49dd8b36567a4dac9b30abe26d24ebc9d70ad227725f2c6c125392f8e36991f28de32f945f38be90de22f8a8ccd199089a282264cc5011931518e36a93ef0882460a3e9c3950fa548ce98e86b8937726ec1ce89dea3af1b6c919475786021d5a456c707115917ee2b485faa1b3036c8eb460f8a52183a031c1eb00c50bae2cc82ea85b301f416c4345868a436289ac05f2269495602c9254a14f009c853489b8066226a135c0cd04d5220e06988829e1b0b9cad74e5585fe39520ffc0d103fd322e06b8f0c805b07540164a07940e322a59bcb37073e17ae2f585690ac62ab24a6c94d2af605724f8d4630abe15b44f8546393de159c601545f8cea024c16343ff87fe1b4c31b469185aa3f62346c05108610dd61ba868d0d214af680188ba9b87083c07180e71b860a32864c12b21920c92919c30302561a0c8c150998bb20b521e6c5db0db254542fe43cb879a0f2c06248eb86ea460c475460586de1b6c286850b0c09400e2138417025626349d14eb1849e0a3a666ceb119993c0e3da94e296472a9c1cf8b2296632adc1cf8b3096272c4c1cb9098965b2cb41cf8ab298fb07c4ad04b17962e2a541cb8a54962f0e641cf8b168bdf548c63e45158bde110c20a85151e0523ae47580250c09332e3a787072579273612990031399331e663863f1995400e36c8303060a400c919545d88661162a29c15d129a14349d1544faa1628ba3abc3750eae5572a26d1d903da564a092c251024951068fa83d10ba146aeaa086dca32f51043209196989746ac625856d142d215e0f988572b414a9690b92a4996b32bc31f8cb4a8832ba431f8ae2a4af190c6ed51fda3fa0e7c530856914cd2fde0888bf30c7e2fda5d5c5690abe2eaa787c20b24ad2d365a68ae295832acc7878ac0a8631c1491e90de961b2c34a9b542b83e617228e4c74f24564722642cc630abe3212a10c17f0aa550760cc80f5032d504e32190dea8230b34497540d8c6a18cc228953492e717e44b94e6b884e013c29a4015931a3254096802b082e005264ac52f1cd6411263acc751929502e5e18569173d4d5e22a94b88b1f11842318443086113c60d59356834f06ac2c741538cde13c44ab4107861e144c0a981a7020d502622493ff829a154a974c63f142531fea3692e886830d042d28c7e886f10dc31f9358a7f731b42b68a38a7ef25e4a5b4b15a7ee294c1cc8b14a7ef0e7c1cb8a92a72331b42b48cb6a34b0c3c8d253599bce4d629a5c28f051a4e4417282e326954fce21384172305244e385844912254fbe36d8550a7cf0f74454c1ed0aa51a463ac943d07be079c1e7869104ee22a4ab853e38ada2ac2347c68f0189) (ReplayFast.packedGroup 6 0xc0c182c4f313d90c0e1b7830325e6048c1928251115e557419086d50e424944120830528c6460c1d28b1904621d6c3788bed0462307c48b43a58db21b5465d875b088618c450f92ca8607048c1818241074a0f3418290bc879b048c79483a50606094c125824106de32ec3ad83cd1caa45dc1ec83bd077641ac0628dff08b21334264863b0b9d0f36091830304820c121d2c12306060904182825104a6092c118836f19761d6c372812f220e009c07b83d907be1c8c1d081e7074a0ed46218f291bfe45b48bb8c6d08b211142238635169e16c484883cd212e23c45044635a2ee1bc46388e6d16450e96091830304820c14129836f129a1d6c1ef8251025e009c65d83a50862115c82d924e874b048c1b7830304961c8c1d28b18879b323c43a43a5860608c4129812304820c143ad836f129a0f641d2824b19760f7c81c80ab20d61c8c128812f01f603dc013831b1dea18d422a85cb0aa6163494b86f117f20c0c129812304820c141b7824b0e4604241e64635874a0c0c0918241060a1d6c1b783d9049632ec1ef9039015641ac128812f01ee009c18d8ef508b2113c98c8ec1252d0f3658b8ca507990e96091875b06de0c0c4a683d907be32ec81c80ab0496090483583050e4609fc128812f220e4d5c31a9511074921d66378bfb20de2bba1d2c61101ee009c51e83a510ea232458c839713e121d678d8e491e2e21d4789494d860609440918241060a04bc07b836f0636094c65d894d071e0e4c5138f290546310c6ff917708ba111ca3645b1938216c4a4789fc929b0c0c128812304820c1409780f704960dbc3ad831b07b20f7c83581e7272a0b8c14646f1940e312c50688f1188d0c162cd90030c0a14b2181c1230dca415436d86d50db20c0c95e937100ea52b2091c36f024622bcaae92db06de048c19086f12aba22bc81c8c51049609448c1824120d6212c8df830512d61c9c653484ba0721b642218e05275a1a6c4c9827f079e433c05a83ef29951bc61b78123115e0c84628824b04a2460c36c955d04824fbc15386f127de2532378c6d90daa110c1a3c637265209fc811948b07ae264c1f78fe108b9048e1b7834702461d64934943d077a083c27b89ec8cc34d441eb442d8bda3082091cc5104960d1c09190bd06de0c6c77a866110960e841b482d5085a094c11886f106de3f62425c36f085a42f4628824b2ada2542091c34702460ecc3028a2a8247048c1b783470cc210b462882510496090442586d30da228ac1dd906b296e2d4c2964a2b82460dbc996841722f614b2425c36f18a20c6c42583bd02b60d5c13f82410dca4cb49239202932711cc8f6495186a2408c13a894d87f24a6248bcb170e2a222c4308b1327962c52425c3d7249a0d52330c34718a20c6c1b786611caa3bd441cc5132b791bc60888c27169e2f9465e4661868e314412882410a0e2cf2251c4170882117a1a3c36f068e50f493481e718a20c6c12882410dca128c36986d7131a4dc22ffc56d1455128e1078ffb1b8601dc4f443ff8be619821f9c5f30cb2197c17090ce86e7110c1f994e0868f314418d824104a20dbc3728b4d07fe04bc07d80f7068e0dcc38884a323ca314c1c986570b25128e5a6834718a20c6c12883ff025e03dc1b9871104a6092c118836f0dca245c61b839326e20e8432b884b0dca1c449b885db025e03dc18d83930ca630dc1da83a1144e0b5401381090462128c20084310bfe45543ed833e89472fb416a812f0212050c41c8ca50de1050e0a19155220e128a48bcb4d07fe0d1c628831b04a204bc07b837305aa0dbc4a6836f05aa3144129824b183e3f621b9cc5104820dbc3aa837307b2329c666904d13260e4a1a3cc5104a20ffc09780f70636094c1b786e5068e314c9d38a2701ee0e4c16f80fb0bda2544aa19177122d314e65387291f690d1e1ff8b4d06de410416a8347129b1f1c7eb49178c5e01dc64980c5092f111c22c434787fe2d341b7904118a2094409780f701f6009c4a6831b0212094c37285ed2a86314c61b8393144e0ed424b8347086245540059207122e4b2a1a3c2d50c5e01dc64992cb068e20e2317c28d0c5e117a649c07725964d5a638c45924120d1a41cc2d5067e3f5a24bc3a120820b54327865518da10c424b849308de454c1a38c4300ee20e2636c3b518da11bc8aa8c4300ee118a636c25d0ab21162629cb4d07fe3144129836f20820b5412594ab1fb10ffe5a68c51063609041b786e50c0a048c86483ff12b61c4464943ff82463144120836f2192110c20b825108be116403b827f07fd30dea3d83d6969b314418d824104a20dbc72992f5196a04bc77a80f707264e9c51382df28da01dca7b80c4966331c451f4b2fa1de28ea378d53111124034445883710c22fe40848231165e2cc43788b4d18a6319a378cbf90de12f9684b885f14112cbe084823117f254c4445889310c221645988b2f169a2d46573839f16a12d369e585fd17ca31b2597c109046242747da87291d2a07c4597929d0d8217f461b95a119592cbe55a839f165d2cc65988b23106a2d3284bc39f15d542461cf8af2993b10146374c53a5ae328a378d09d0de24a7496b86c10bfa3272378c6f118b241fc6294cb598a20944120888106de048c8648cb508821ca49d88e949ca7314412882410636092c1b78ca70e5232d40978ef51ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e9e19486955b170c52f4a3d933a04b24d4ca3d073a26a251ec9c5073e26aa51bc8b114570e7c1ce8b00944f170c49bd4a714bd170e1cf893686231c1c2e1923d0621287e1ce8aaa94130e7458549fd898e493a100c201040e1eda4f9c0ff288527be385928e939b11d43d78e1d0602261e26391448bff15a42ff496b8eb64d3245bcb3f073e2b2235dc8b70ada1aec41a4955957615b44e149518b4a3e124a6c565290924b62028b388047198c3428022922f1bb4731490ba2aa12aa475d15508c1237e33591a0913b11bc0624881807a44723a5c9791101098e15082630e952206816865c90eb293c52689871495212e60e8c0b0aba304a3dbc69f0d3a03123c3c56f1da11dce2ee8c988ec715b44f94757937215bc9f147538dde0bec967431f863e2ab42828aae8c6b18d461a4747a8aa3192390cbff181230144f795a0863f140427f8abc828b051418f824519011bc626989868c771414a8146358aba30c2318cadd15721574563462f878606ba302ca4f14963ffc526425d89d209722e3cc5d080a30d202ec2a100b9170e28794428b6756fc6ff40c38606030ca4045b184e209d41814593993a3102195c32b07de1f0a2c7cb33185a021455c42638da2098a2b5c401117514fea3790c7013a027c14480b7003609ea299cc650ad632c228ac2a720d61a7c3a345118cb619742f9847c89e300ac44080f50aa9133e231844509f5122e7508e9e887f1cd432d43ffa2ca12821f9cbf30c822fc21e6cc490abe15a460743758dde20d21b9c90b10ba1d8c5f143718b8616b43b9436f8bda53721adc41f06b50d1e623864318950d06625953a864b06a42c6431b97d6481a180c0b701721a82129c3411139094662f8c4f09163152125cc75184909066348c6e847b28ec51b8f2f146105061e68cbc824b18f451d40278ea61c7a009c0130e9e14fc009836f004e32ec299812504820504368824b066a0f041e1873d20d637fc32d81438e5e493a0a0d2d31dae0f041e18140824b004c1b780271976415436a94a2824741cc22c402780261d3c1b78027024a0dc448388eb02461b5449683d900520c02091c5f300523b5c091869d08ee08f2091d23d25a63b5c8358324804f3144120801306de14cc013870528da1d3c03b8f9d24560f62013c0130a6631441288253049609040a186e506de0d1c3a792d3004e41ac18d837326e20c84713812320e6163c7524373a5a60f042f689e88637092c120836f00264b4c83583c104a21b946408605082e17cc4c986dd063649ec67a89e886031cf4835830124550c9634e830188ee0ffa0a1c01306de1c1c96983c10286009c95a89e883631c1c8f541438e0e4b4c1e183c1247a332c0a0c69d1c8d048e36c89932305009e91e80771f3a3b5a009c12306de4b7c091812500f20dbc372801312aa1d5c0148027068e050c1d9899f28d20a8c0a083d90e520bda0a0c141283e065a0a1c01302461d5c2f980270052273446f812500f20dbc4ad81b102863fd423d87110a2a163c17b84f10e5e476432f8f7d2439050e09188df06ea256c0d8801306de411c3ab85f32aba2554180812500f21b942d983a1289a0edc1da81f1040e0d246218393087e11dc0a185a122a6193426784d113d20dcc3738b370f8e0c948488b34864b1cec45288590b8e53ac1cf8b468363004c091875700520dbcaae812500f24bd444081b108f616c419283890b250c960138029064a1cbc17b41b18026048c180875708824ffc1b792f5004e06c41c9838f05be01e44f4437592b6004c09187570be6009c014812500f20dbc1f983751fea11ec388844308c20bdc278872f23b219647be865e86eb0fcc4ad836f0026557408490470462048c3ab8027139a255418088df024a01e437285b3289a3be41db83b5040e44141a48c43072612b421f84771be2050c2d091530c9a0dd43e38e891c2a1e1c76d437597da0dd20a1c41502850dd61d085a122a6193426784d106ea4a4428845b386020e341c782a31cba05040cb45b18eae0dbcaae84410be611eca1a81250052220401380792a7240a496682f68a231c544458861106e180c2938b2c87e7048c00983010eae0dbc01492f51c62424a1e6ccc70c82190c661437586ea0f341f9864316a10fce5ad839f15e10f3699e94eb15ae0e7c3218b4486eb0cfc1ba864319120e9688c8ca286eb0cfc3218c7480270dbc3728013068f1d643db811f8cc64d4a009c12306de004c844811f1e120904092802b00260dbc2d9812300f20d1c091801305d254641b78079064a1c9c1fc89070776031421f847707fe131c83e43258be6264c32f929907ea0fbc9bc845a8027048c009807906de0dd49a54013874a048c1b78321064a4bcc09288eb005201e4009872707f241ac4258ccc80270e94091836f06420c94979812511d601e40098347a0460a32009c3f307ea17cc32d834700260b9414643478daa17cc4258346874b048c09288eb0be600a403c836f079a092c1d2890707b241ac81c899320e64b9c1fa83ef08b50e961e683a50636092c091812511d601e41b786e50e4e1d541f983ef263618bc38843a58636048c09288eb004e00a41b786e50a22110444083a50e4e4ec41ef43a58496048c09288eb0be600a403c836f07e64bb41f783a508b50f36091836f25e10e969bc8303854e4a62091c1230eb6) (ReplayFast.packedGroup 6 0x147c1b2875b07b20ecc1a38a9116a5147e1a382b71e124eac5814347856e4c2428f82b706ca1d6c1a383d919760f7c1dd83bd1396138c71b43478a3e0d1c15b836502223c243ad856713a61b1c2ea49d3873627622eac39b1bb60e741d3867914a5159e1b289190baa04443ad85670d8e274a2b3cb0b13ce2ed458285671ce5274e6ed83a70cf251f248cc59b0e1e422c8559009082e04b401284f08d8f189c522451f856e4c241a382b706ca3c243ad83d907420ecc28f89191532437c1ca839d0d8e427454948d986de2b5c1ce839b16261c569ce8f5286df25d4589836e8a3f04444e98974868f0adc784834709cf0d9446c8a4486df443c4458ad729262ab21a3c3650eb6255c1ec926919760ef47c3873509ce49ca15bc013060a4eac15b8347003e2c0c00f9256868f0dbc1a383db84160de43ad807907b50d1e1b7830527560adc1a3851f1496277c5d68b9f16d229a496492ea8a3f0c1415b86430e290dbe970836f060a4eac15b851f14972c0c4f1d38f1521147e4ef8b9f298a2da4534870b0dde50145dc844927490dbe970830527560adc3218a810262466428f89e30bda1c2c1b784490d3618dc5258eb916264e3c3634a4b88921d6c14094e31bfe08149f349e3873a465a28fc64323322e8c5c983758a3e0c562029094856f0dd44ce82b7062a0dd400f801307360e7448989a91486292c2b389e2856f0dd400f801313520c541ba8913153e159c2ea82b6953f2bf41cf8a62856f004c74594531ec60adc7828af502762bf24f1c13b28a63c124ecc39d14b10dd6970837493973e1c95f461f8c3e4f5441a8be286eb004c9d5837513632c0c4cbd38f21090dd600983052756265c1ca839d18d24e3c59686c7279e0dd4543499780260c149d581c798d2469c5f282a11356071c9ea497593ce2e9c0e38b96916f0e7455b89bf038e2a9a446c0130e2b22346ed46bb87721a5a29fcbcf174629b45c986bb13c50c5629f801f062a14fc9708013271e187c363d3cf0ada2fc230fc9ab0ada4f5228fcba30ada278a18ac53f003e4b8400993ab0c3e1c6c4458837062a4c5428f8a91073a54ac560451fa62a277c5cf8a6925aa0e645d6952b16f90c56009853f25c2187c38d888b106e21844448715073a0c7c4cb86eb06290c7e4d9851f13610c561ce8395132e17744c283150d8e22dc9e781a12a560c7a45bc51f285e2a7c0d08a868e2b20dc45b851f0e2a275245bd38f27a91c5641b851f14be2f8c975952b1711187e970801302624eac30f93151d95187e18280130a7e4b845fc8715111620dc09888b7132e187c7c18eca8c3f25d420085dd0e2a224443494270cf2187c268945c932f265c1ce8ab50a3e2a924cbcba116a23d4a45bc013111b4e3c86f4793858e4a94160453f8a7e1e4c45b859b0eb6265c71b8e4f040a138c9158745050e0b945704793916e267445b8bf90a7e0c147ac85d51cee166c009875b132e38dc6fc888d1c9e3f7410284d109c6514c2608ef31bb6016c0ef80c51d360b243c948b78a7e4b7c636453f8a7e276445b89cb0eb6265a4e5c205041a1eda45bc9d906f2004c45b8b0f139522de18293ab116d2c3e8fa944107820f0c6ff49d98a7e19dc18280130eb62fe4638888d9c6e13444468dda8a7f0c149d5853f13b21d6c3a283d1132d27668ba83790026272c45bc01318a914fe638853f17f20de418280130eb6265c71b8df9040a0f4426894531bfe2c3c6ed89a9148a1c5c2b38891116e1db415194bb00aa2cea4e5c9cb07362762638c37918db004c18293ab18d32c4c62acddb15ae2c0c4238f530b864e741cd8a5e989708340554b398eb62ce41ee4b1185ca312a109cb1104252bde00c8af6932717cc4c9409b8a16026a629c6db203131462cd9146927718fc49d40b3809202ca500c1db1401312e26690f88b6b03642da40678092019a624c30921e130de61b83051862004c4d4856f184131062cb8fc68287050c8d04a4d966a0e6c1ce8a4c986f004c61b8a0994120e6ca584c3791c20c145fc87151126216433b87590026404c1d08c2107ba07c42e484d113d928265048a58860b1d641824c3186f201e49a5495192a22c02613c1e3043130961bc9016984328aca754b0f9f623a2c7b18f051ff20ad45874c1f91223d345f14c1d85424efa609c6770f211d065808afd24722bfa34bc6970e812a661ce83951531303e2b193c0981707448e2847c981349a4a1e904d01be3e1a5ffc4010212423235ec8610d792fc61ce93e095230e5454840b7816e3cc41ee4beba26251c465f4be594be0e649c78b7296974f542fd93dc93a72f8c887888b106e1ba49ea8835042e15b48668b4b135726ac1cc89d297c7297c1cc8b7296b7020c232923a96a73c24534851b2661147e202851f10692d465c88405174117568b38a030ba92d3e99d8ae692a329044a88afe8d7b101435e4b4d880a180a582ca71010a2e5a4dbc39f073a2c123b7c33d051d03ce33b80f28a63141c298443d8ede10f23ffc7ff1591149e545839d16ed10f62939387087a112e22589b6833304d40cc4b478eb644322dbc2790b6d2d160098a448bab1d6c2cd85d4967f0ecc4cf82a525292ce610292ac966f0e8c83f421384262c0259acaff073e2992596c39d072a29ca521c39d14852c8e1dc87d6962b28ac533494386f2250a589c9a90ada)) (q (ReplayFast.packedGroup 6 0xf6c02791411175085e56b93d50cd20a8464883a11c5e496c9d0402380460dbc10b86430c7e08d410d91970e0a0e5491e8a94846b2bb418a8af0842f0adc118836f0046085c1b883ab22121bbc38b888b11222224449878d279a1db441e88590212100493d9259046a086c9958ae915b22b0c3788ace846b2b7c5768ac915aa0c542b1906d04690eae15b8231150a442453f8a430d662cb21b8c2b704620dc4377871711161e345ff93cc86e3007c5214217856e08c410b82b704620dc437791090e2e222c35e8ab5279e2b5c3598aba86e329dc2fd8a7a842f085c377910906e21c5c44586bd156a1aec9e74371957610149544217950a29dc20283950c0629cc432952b1076085c53c436f804629c415b823122124cac535413d8dc6141c25195890e16088c748802a80470adc1189109027a190c1b7839507360dc48cb8ddb21be17b402b81d11c5e19dc90b8023003e1ed4130908129c62b12011c6431bb6437c71785ed03a21ba40118ab7080a1ff47818ac486e30c545498a530eca4e2c71740238736008c55b92e1275226fa011c02309e61d94529436f94d60c54536413d856e08c488486e90e66443c810888b112222242ed86c10d8621843f488490eda40343018401080a04f41ca839b063204241b8927b211a49641d584d5062a1ccc887888b10920eac449885906de140c0e8924908ca19dc97e90811579140e86f8a8b236e303a26aca9314a62b3c0e8840788ca4bf21d5ca8f149e2b2c55f857d03a10dc61cd85db14922ad49e78669054247149248769192219dc34d8ab707421e4459c8ab0827b08c4887888b10c2180c20284071126216437490210bc2177c360910914b6232c4638a6b14c2140c533891314c6158c45185a920ca245c1b883ab0752135409e90b68a07101453084010ad64234286804f1479139e3bb807088d71014292436f949e21d42698a54856f4eac1b781c726124cac15b440996be0e6452d42b7838e0adc235874f081111ae1bc83f38026326c52242b780260adc1f984e7271e11aa273d3dd0ade12465f889aa88d726a42b78a3687e711ac0e380132756124410d83f28923071c0098a4507721d3c15b871b112621642488ddb146e289c89e95a08923004c5918a4488d719a43c9440986f201e442a801b08110fce31f86432a0253121b7c013136107de08883f2838f071c00993ab1361071e0fb82b7038e004c9dc836e88130de41428e13200202641608727120d0dbe1b7856f08d6279a1b7c7fb15bd071e9dc836f03ee10242b781c7271e2fc2204c1c7056e0e7413041c7856e07dc0e384092772004c248440983ee0dbc273856f002610249dc89d4881310241b784e700262234269887d14d60e649c78b7e89cf004c15b938f27b9124648994cc88d70e744e1440986de38841b2866f09cd0dbe0fb8013056e30849dc856f135107de00982b703ee0444321888d0eb2198c18a89ed17f21e4c26884f709ca29146108c430e324e041ee41f783ee0dbc1ce839b15324e3c52c436f83ee004c5388399073e2e149c78b0a83ef0adc2358395073a0e6ca75840903ee0dbc1ce839b03ee0e54982889310b2222480688910eda222c41186e9111a4e3c91f867b2b4244a43c888cf1c560b4485641f7a60a224c42c8889201a22443b686e90026376c46188c5148e19ec3dd95a122521e440fb8e2b296910263ac82b708d60e74a758395260a222480681c7081219bc5f5881f271e2a32235c01308d62f94556446b8a064c14449885911124034448876d1116208c37481c700260adc28f82a9111a4e3c7e293dd183e020cad093c12252134c33d867d2476124406b85a505da0f94235881b0fbd147e982889310b2004c6ed8c2109a64f04a1385a9153e244ca3e4503a7720adc204866f12ae42fc604836509cf23443c944098026139c18a8c368807004c5ee831517b10c7e0098b9317220c5633188d0846b2bc447788f30f75071e9dc80132756071c18f82351606146c5484235863e0e741ca8235038e044400993ab11b222dc38982b70eae044438d889310b20c5428d8a86846b071c18f811104690c7e0e383650222004c09893ab063e4eac00981c7022223644ba86e9271e187a18fd3151d79071e00993ab063e071c201888d0c86292a201c1c7063e004c9d58c6913c61c4c15b831f038e4eac009839d0eae1c6c449885918d20e5445b82b7062a0dbe9c78a86862b1c4c3ab8847271e1c820e3c2b7063e004c9d58b71038e0c545e1940b179e277c5c78a69262a215c5cf43158c8631ac8cc8ba3062a2e4a0e3c01316e20adc18f93ab0a7e1c5c4498859038e2f0ca0589df171e4b9453441c7a756004c0e3831f80260adc9d5836f063e198c93a868517f210dc3c9839d07362b5c9ce89c921290c7e1b7823580264eac5258713056e0e743ab871b111620dc0098131063e08d450f86bd157508d69d58013073a0e6c28f90bf242e1ba411a938f279d08d638d888b106e3d4c41a84090806044ca4b88d70d8a140c11a8ded1d66034c92a451f8e2a2b5a1b7c013056e4eac5b8836f0cc649d434284370f262b5c5818aad080a18fc4de909486df004c5b88013056e4eac38b889310b20dbc5e1940b13be29a458181f30b9213443b2436f8026187c9c7836e86bf485c8ad845a856f4b8415b434786be04d215bd3ab056e) (ReplayFast.packedGroup 6 0x2a1208ec11703621d3c1d581b10276008c9ee836327aa15a4377871b1ea6222c4498401109221640de81c12656433408e8ec307322de20e0d2b50ad21c6c44583630dde07041cc8b790946501411893b91355070652e8a650ee629aa0dec74f06524c0c36480931c5106c609d8091004629c45b88ba7042e2f2c38b82a1034e15a444590d5178220dc424911b038206f49178bb508ca07444be9425088a310a09dc0230cea167491886cf0d960dbc0118091042e06c41b9836327aa1bbc38b888b219a1ee427f89ab1c7204ec52e811d0ea60e8434b41b18eb606c4277421794e20e645c24117822e024450480230e9e4aea08eca5d14b629945358a6305f618ea08bc0910046085c08e8a09148a0e6c333839d15ae293c2b4871b111620dc424811706e2140488d85831276119488a8a52823b085c0488023023a29045858afb160215a438d888b148a20dc08b8aff22360704a618740823b085c8fe80910806085c5228a090046199c38d888b112220dc424876d073e2c546ed8ad71196296c463927f0dde045c53285012236160c232911528fa1774884888504660acc17e86b1023a20743fc41178b32045a10bca4500460244504875b0b3a54cc8ce4091802602420f9c09508464c0a048c0230cce443c444900d1116212437483a90122102420181f3073a0e6410b84d72262169433b873b0742560c86f867916fe17b407985050a022ddc8ef93d489af1ba49ee8261a71e3ef426a4217a21e22248068bbd16f2135436c85ed248653a45dd41f38806102404883a90046199c8878889201a222c42486e904c2135c89885a50cee1cec1d0958321be0d8c33c83a303e617b407985050a022a2c8ef821689af443c444900d15a229941ca8a8d09aa1b642f6924329d22b3a26ac2a11326199c1b7944920cd09861d48260881302441d480230cce443c444900d111621245228a4d0806376c2048a2b073a0e7c89889510cee19e44e289b70bda03cc94385050a020a9454f8b4315ad1026526910f1112403444588610bee22c489886790812176c2f687c50bf910268878889201a293445891310cee199c445884901e61414280865915ae11948ef860507362a7a079d13101e64bf2201c66d004502461d4802306661d6404881a727ba0d8c902885d0f5e143c33b8f4f2102149a0d3c475126625f2048c02306661c942cc8475148a069c90285990cce1ccc0cf885d0f5e273415286d30db64b2c04891e48753008c1bac59d0eb64eba1b8d49516690dbe1509243238a43546214363965a102218fca6d177a2e8c5e3856922360c7c2bf433386521b3442e431f83722082011c5f70045098e2d48abc846b16a49e0421795622abc59b8a8883e72b6453f8acf166e2a4a011c01300450436939943d24d21a24625402383e6008c08686430c7e0dbc18a8216821b08d40f98023056e08c4131831f0dde442410b87172042222c2ef85e1279a0e7449b8aa715420adc11886ef0e2e222c3f4839505f20e7454388d7063200f4444900d11221db43b883330cd2015c35982a10cee2aac64891e30d5a19ec2d783a909ae03a485b8805021a103211ac2350c8607cc011836306df0e7455343638c1a0e6c1b1423584c607cc0118235063e1bbc17c82b704621dc419985ed20421c5c1ce83950bbe1784445889111ae24dc5538a870f1a4f343b6801f24921acc01e8a9b0cee2aac086879723c64a84356876103c20ea425980db0f1d0c7e1ce8a7484c70c5411ac1f300460adc1189109042f0e7455241f3804607cc321863f063d07ce01181f3171a2d843778a5f056e08c438b888b111221241cf900d15f219a410b85ed20422f8c36082a103a21acc2328b9725fa32445c583a108f638bc025929e842f008c15b823116c21bbc38b888b10c226145c841f3804607cc30882170c860c7a10bc1f30eb6008c5b086ef14be0adc11890210e2e1b04444900d042e2e1c5f18e390b860a8435989d50cd22e5c10593d31921085e52f801f0b8507ce01182b7046244245c8402380460e7410b864303e6086ca18953683e7085c01182350c7e190c20181f32a6e2f1c6ed90df0cd2015c15093a11c5e19dc03b80e12102538c5d841f38eb20c5433186b9178a134461889e118ee07cc2b7937e846b2dc410b8643060a376c00f92e1174646641ba421780460e7410b8023056e08c41cc8235073e4424131836f06e24cac251c74f22122dfc1d5c3b918390dc652294e528f90dbe5b88bcb17ba2c2c5c290210e2e176c448876d0945098e3518315080651f41318b7e846b0adc1189109046a1c5c44588610c061004202836f0b36007c84688bb1cd62824286894302590dbe9ea8b51174e1acc56b42358dde2d945b8952b16bd085e3748023056e08c41ce910f07324424810888b112222241cf85db10c21db480686030802101410b823506de0dc41d584d51226140c28f84d30f2219dc02b922321b9147e33486e90d86443c44487f106664034448876d0bb6249c9ee9249054219dc64891e3121e1aba281c733162a147c2b18a9e89ab2f145bf947d09474d143c843ab978e2c1c5c0882524922ff45de43718cc61d646ef8315178a2eec5bf947d268a44c21b7cb5f16ce2dac57a87692492304c5b64235a21e22443b68b4b15ae2e845ce87692492304c5d14217856e1d6c10b908b211a))) (q (q (ReplayFast.packedGroup 6 0x37fc03b80c5095a0e841b2946b0b720da419a81111d7a3e0c8098677291208b4223861c866b0d945058ea71d5e3adc16680db04a20aa417687e5106645bc75e425186ca3abc75b80db0776431c001828704a24ac410890d31d550b5e1b2833502f10b4eac581c1802a05e409881c084a33abc75b8ebd01b61aac8b788310fc60bd44e382a920d63aaa125c6ab16b1070613a8b47077a0ecc1b2930904f20da40e08111060a0e8475e822da62a3e0c8cc863b0f2d07066ff8a0b1d6e0c145058eaf1d7a1aac60d401586ca05e43ad86e30b360054116823d1c6604b407a835107760702116c17904ea1d6c5a381c1877a37fc71b40158b364e8c84686d30a1a109c1b8801482f305e4098836506d205e416a8eb904963f620bcd30902f201d41b281c10e1a54641b885ed26850706116836502f20da403b82d70dc60a1c11882d30cc20ef40108f0b07760314a358075025a413409b9543237a086437385150952044438b81c11fb908b61b2817900ee0b5c16986e300ea09c413a827f131a12241a1834b0dba01dc1de80c507660da416b86e306ca413409b91bd043208b416094610cae15f2116d0c7198208b415b825089130d941eb924d07f209fc191848900ce0b1a244c36504e250f4a3483652ada0c0a16bc36504a50b4e3718075206209c411e852e84a741644c84179a6120d94ad1817884a31f1c7788ca884970444505417986ca05e414641c1a03e070211ec6d309ad0706129833f03824f2c2f741c18382092a0bcc25107660da41b2915902f20b540988fa31dde0b5c0ef8fd682f30d94169848904a246f428a83b322b209c41de83a106d212ec09b8219051e08c42118697057605e40888f3d1c1e3c9464691cf1ced05e63e3817904791a5e8be874b268115f68aa857c8c3f0adc254448984a20b4c1d99159077a0d9424481b30c3d0b4e12883bd209a083c0738ea484a30d94146836506d2094416982d51f6e3e8c77781dd02620b5e7778e0b064e0b5c75c928501da4b02169c36504a255b413a83f90d2e50f4357828f05a60aec94c42d384a203041b2836907ae45ec13a82d3055250f40f18c2728d214bc25d844f1be21a840e6956d07f2196423e84a908fe107c0888fbf1f723e9c7078fc31fba39dc01d80d3059e12f487246af86ca0fe41eb86e3209a463475241679f723e9c7078fc31fba39dc7798ebd059e12f40f081668d2f0d9412882d304e245ec2c1828e84a30d948bd83d706d2269c92681e502b604042c6869705aa3f5c7db8fa31c163c8475c81e1143a2ea406982cf00fa00c40899137132a12e425982508d2f0d948bd83d703ca056c080924d0a5d1a26012801904bd19f67b784bd1eed197608890128c7746647c186791379187e6fe8a1d1c1a3cec79191911d75098e2d2826287934e649d0422b87921424111822a8c1b44ec22090448c0b131c70e4603a7da32ec8ad82568bff25e485c45b1a84616c2292c6e10a4917861b485668bbf0ecc1ec45b189d23fb4338842127ee40da28ac75907760ef49194429a1664eac9b2841927190cae370870921664eac2f3866508521084121876b189247940a386dd065652fc28a45258e1a4ce413c85e523810c0e2d892a30605030e37090b32756179c332842908321084121876b0a4a030c38682792135149616a8b3f0a49030e2d880c30606476c1dd917b0a060d422eac04b263d149650581310a491726505813116b916be2f387ae8b07097c47c949c8aff2ccc08a8a568afb107c899456b80063a8415a8ea882af0ef40ab83508acf4b0c56d453f873a2702116c0b908de261c116452782ae0b4c93c4525a6121f1c764422f861208ba23bc477082e53e228fd2cb2a1d140e4d3858c89df004c48c44d78dae1b6c8e044d597b618f45eb44a9a00e2e0c1ce8a96894f01e4ad1432f8e1a09e419744a397924f445d2422b84560b02117c23f045d0ffe2cf83ff095111ce13c947888db30bc5d54423809e097a204c3071855100e96592868797198c21f43a9889250b21b9c46d01890d3e0629507088a2cf4a1286db069d0dc6012830904e2554a1b1c7f32282099a194d13f22550bf612f821f23690bee239802a85d7447c76d42c58bfe5352130c9d70ada15bc5ce42338f0e1d8c60241c1aa4a4c420dec3a110bd06c63ac833282770c3c4ed411d8cce0a8416280950126264c833928929320f2c3db846f0cb90246009802301220474336813b0bda1354a09400b8bda199c2cc81f308ea0bac87f800b033e0a7c0158af725964554253413b8c7e190c586411d8122190c2018dda8123004c048411789d238da048c11d0dc6045c01186750b3e413c048801f027606c41ce8a850dde09820d8c091022e047437180230cea167c827801f153204ee0118a7116e22f2c38b888b112621241cc8859170a069c5e081b10ac604ea0d8cec30277477c5da411d822e047409d874f075606c43778362836306c409d80230e2e222c41b81bd073a4f741ca93cf0ad22a3496b893b26562a4a0dec74f066506c6011813b06e6008c1ce8b2d072a4f3c3778a8d285e1ee45f8413b8122008c0d881bd034e04ec3778717111620dc424839d15762b548888adf0a024b6488d9267138624ec2ed8aed03a211947ff92490542435496594090ffd06f633a859d24621b3c365836e8363024454c413b873a) (ReplayFast.packedGroup 6 0x3dac7888e070b123b6401791e71ee203f4277816308fe121c0ac89a71eda0d348d1822310a5169e3558f788ad7037414640639c0e57047a340019eee00040318f711ed20b44165856b1ef50a5e8798eda80c7151c7b984b30b4e20b441590f310363da42a38f73059e0b2c7b58f67052e39640318f6d1db6170e2298e0680c74e5c2bc857b00c63c4214bcf670a8e3dcc6b680dd01be381c79980732b82457c0b18def1e8e3a9c15d82968b4f151c7b9823b8b4e3da2000c5471ee63ddc259823b1cb2037406f8f690b4e381c79985471ee6031c000802d82ee3dd2000c059105a20a4879802d000201b211dc5471ee63ddc25980c704763ccc0718e071ed200bc037877f1066169e8b78f788b13381c01785471ee612cc4bf423b80f6151c7b98f77096608ec2c4802c8477151c7b980c70eea20a426c84871eda3dd42298e07005e08ea2c4c05900ee381a2bfc5ab1eed15ae32a8f668a8f0394146451f8a723dda281c6551ee113be04582af256e3d9a26acd230e6110be0098b9e85ef516c04b85e7033e0a9421782f689174fe45ed4439802610e45eb438ba4860a844c9838b072111ce33482a12b0625f49f4844586024e8221fc36507bd10e61ce8aea88534c540488a0a87e30b948009298877f0e74572435f8b52453c379434f89aa2f42195c6eb24be515a181c56b09150a8e00d8e8284a34a2c014920a845b1a9426d414797f602445f9410d86fa19942f383650026005c21493ab0ed6030c195934704860c2c0a38473060502f600980bd018610a40868013017a0d9406184ef02624f245a383bd07760efc1d0875b04a208bc33483df19760314151822d1a2640ac2228375069e0d7c9ef42a38e1e0fc2128c013017a030c3878b47077a0eec15180c504a20fc62f682790a3d094600b83650eb62d1c1d083bf07760ef405e8013018613bc08682a307e2031425693c9026216e41168dff0872408c1288284845b08b45054439a62e1114397942525310fc60628dff262e111422c859d25fe0fc4ad942a386ca32ea086cb47077a0eec1b2810d1976428a04ec0130185005e1d9801306ca02740b3801701861c3c907854682cf0c1c9848ead013a0d94313899f0546146ca3483b307f245ec21f843902ce04441b283d71406078c009867705a60c041078fe70dee1c5c444900d0a063f4c2c4857f141116267e684831ced15fe2e18aa10b522a72281cfd11f9639d439b8483164e0e7c555443f813a0d9498486271d5a267c151851b087e059e0b38658887f0b4c1808667228910e6009851b0bc1071e2bf8b0882f3004c2b341678dae1b442c58546813b059ca34830726120dbc3ad83651d5a004c4cf82a30a360ecc1b483d70c7210fca1d927702f2081c955846f08f202740e387c71eae3f447d28e75056a10e20b3d469060e0d943138013133e0a8c28d83b306d20f5c2ea843f287649dc13f897902f2081c95584790692059c0888566887f0dbc3948725133e195c18382a328d2507c986858908f2140c10392aa86df0ecc88643258bce4ff4150948320ce0dba119c37b1c4107be23d904524f5040e081914a83b3096c123802a82b717ac3184153874608cc6f1860a82a30b14598414b82b6474c0ac410389e619ac85993ab00a60fbc26193270bce1a8c37085f72b2a13dca33810323a6052c38195a710a6054407a8fb501ee1ca4a0393690c3a4c740f788730026054c0ec81110c320f320ecc84b072a128a0d4c6351859054e22b8fd91c1639cc0888de482a31b4c27b81532ade16340a887351435054e0d48602829742cc9d580530dc20fbc2f391d317c213dcaca866b20e2169c36e91e50a2e162410e821f048e4df421f814b03ca4a3416a81d91d3204442e48a568207130c2f393ab21664c9c1f78053064a169c08190b32756014c2f381528b4f1f3c3e641538b4e419c0a945a78dc2090c8f241538442388a081c66b21660c949d584c3264e179caca805307de1b842d395a710a6476c8d287cd02061634394861d09ee054a30ec6550d69054e0a98a448b4f0fbc2f386e12a8609249af432589ee179caca90b32756130c99387d70da60c941218451270a1b4c27b84c3264e214c2d3858d0e524da498e861d22e61ca41ee461d8aa607bcab7871110e6455a2d3c1a901fa4c742a993690ea21c42192c21d21ce214caaf900f0e520c942d343a7897a0e9a305ca3f074627d2081c6dd0446040c4294603a63a1d649b445df8792229a2d8c0df28cd166e166936a8afb1c9c340432f865e0242297c11101210d2e1a58c75191114960b6816f1c010a9e10f9369054d145610f801304bd0eae3a783aa89af251436c81d089130de41ef43358eb61b8419a40f391162224424900d01e5111e06690e2874f034c1668b20874b12bc24090b486e300c491343518f3a20342a284bd29224dea1a5cc7507490d0e2de8a10866b19c480d40278e06009a16bd4151d5d0b4e26386a081870d9400a930901861d6c30588df0a4a0b4c2f0811102623af47c1863b074d0b4e1b28e570c05030e1b29309245a4c1c1b283690d2204441be80c282f300540bc81c184fe4eaa0bcc01502f248b40984179802a0d9475881790bc2044475e836506d20444348875b04ea27242d893ab0bbe4ac4a3792ee82f348b400ac01502620b5c0bc9309002a070416983bb077a)) (q (ReplayFast.packedGroup 6 0x496703802d23ce1dec4038c951eea14646b685f11eee16ec2bb802325f500867bc8f7500763dcc016812504ba10941a6838908a60a54010817f144628a4321832f045100867bc8f75005a3a940b480c11eee008429d8ed8852b1d2482085ff05290e267bc8f7500763dcc0168f6f0a3e27dc50884d3142e455c9c28168869b00ec092825d1eea3dcc28c834d08c2004ca10434d8002456c72c8537005a114c7038343a3ce1dec40382bd82fe15c212ecf751ee600b47b6882508b215647b8848113f205fe2dd8f76824b00ec2cf841f264a0af205fc0bf28ee28c205fc63f0249011624388011cb100ee05f8f6d04ba3dc41f280450a3200b40008f75068604a44008e59007612142068805101620343bf91e71c0e11540bf8f6f22c63b621a1c0bf04ba3dc41a68825008a0d0a1a6cf6d07ca14640168537297a127472c803b090a1034402880b101a1dfc2a591e71ede115470343439eea0a543a4802d00023de48598687218a13ec0b484c51eee14e47b7425d84ba3dd214ac02d143a3dda12ec045098602fc28c882508fa55542ac801d07c214b47b7802d1ada117c0d7818904d902fe022802d000214a42288f751ede115c7bc825d204e130c27d851f052a02fc7bb821903564aac0f493551e6640a41a142958d463dbc00080c50e6a0b247bd8f8f097e205212ec4571c0e01142288f6f1eea14647b88f7707ce00b429c897102fa3ccc40c8e5883af4d842b9417da67e479a022c0450b3e11fc28c802d000235b47ba841f1eda30a470c88250da61b5c36d84df03ae1154a798e07281a00d412e817d230e3ccc7bb8efd0b7a09943bb877b0f82201c20980910aed097670380351eea00b476c9005032e0d247bb8f110a7638243cf87a70f82211412e841283af3dd420f8f6d008a386423f8519005a3dbc1f181d71db2401429e8f7706a2201441f840b04bb02442b941d7805a05f40d7cf3312e23dda0b4ca1525d228620a5c53b1eed022e1a88f76808b477c26f802d00021fcc42686d31eee3b5c50e402d805a3ccc0b48e071fbe3dd40ba8ea70f9603d40f280451ee6000404584e30296075c1e281ae83af3da40168f3302d2381c7ef81e5008a3dcc04584e30002052c77b8f6705963ddc2dc8f7502ea3a9c92685370f96075c72c80c900b2058c6b68f11263228047b890a704b9052e0228f73005a3ccc0458f7709d216e47b481691c0e3f7c7ba81751d4e493429b87cb01ea07940eb8e59019201640b18f6b0f623bf4aa282cf0296253c2ac8f1114023dc2045c02d1e6605a47038fdf03ca022a0b4c0451ee6058c22b802d1e6605a42e582950a6a010c15ec01305090a560228f7302d23ddc7ba84571eda115427987231ef23dbc1f185ab101e1f04009816302623a9c22684110c86282a0b4c0451ee6058c22b802d1e6635b40b48ea70086004c1368285826204b407d852c84db004c3978729231a413409881e706c650f483941699eea00b47998169207a3b62135d21718f2431a022c04503af00b47998163051a004c0338ea71eea05a476c921706ea40f2045c00102c6083a02fc09d02bd01167b480451eda3964067807b005a3ccc0b180011ada004c04580471eea3de414386ab08a63dbc02f84b104da3b640b48ea70c1e04b4098802501ee41642128f110b06075c154826b05e23d9c16782bd1ed6079c989426d808a3db4045800102c63da47bc86ab005a3ccc00981e504da3a9c142842505290c8e6358b2e852b058c10788df08990a160168f3303ca01147b6808b0002058c2298f6f09623da47bc86ab050e011c72c80cf041e16e48b788310fc6271c17a8f6705521452136c453249a183c9d8408b808a3db4009802d1e66381c14280531eea3f7c0ba8c3f1d4d011672c80451c0e121c13687770f0647341cf8876808b3964045804500863d1c7538f790bf2121c01d8297052a2024209851d1ee90a5624380cf005a3ccc0b18785105a473426c81bf0b720c8c788408b9ef2004c72c84870076100406784d1005a3ccc0b180011ed20a1c35582951e22078c14b84db10561e0c04582a9055e083c7b38c510eb614549f2848f23323a9a14ac6ab090e033c0b1829509b60a5e2598f76852b121c01d80cf105a20ac4048783239a022c0df82a9055e3a9c7b381310a2a14642fb8412805b00b476c816d1ee905ce243878a805b00b475381731ee900b60b1802d1c0e010c116c0131879076e00981308347068c788414b9eea3f7c0b181752ab63a9c183920c818f12bc7b84063896a08b2000c0010a8e3dcc7bb85bf1e66038c14640019eee00047b7856b1cb20e2479980e300c616247b8406381c6381c017834d0a8e3dcc25991271ed2038c703807b00be151c7b984b3018e02e405a8d6d08fe121c32a86511eda3d9c1f7932705960a543ea90e90fb243cc3c7932323ce018c0ed8ed902c6014c78880fd02950a5615782cb00be0a5484182111e8e214c14b844703b6077c78880fd1db10e2603d805f0a8e3dcc1c485b50b4e3da21c4c34d0a8e3dcc2598f69059e0b2c7b58f6709de20b441590e1103619547b883e70906152c44c84670a8a3c442bc8ed907124292277c5471ee6031c26c84830a050d367bd8f6900f6017c2a38f730966031c05c80b51ada0b4435490d90b6a20b441588291e6643cc3c1885b01d24624071806303be) (q (ReplayFast.packedGroup 6 0x12647b98f6d13124f141f540eb8a720084753802d21520adc7b6851d03ae16aa030cf77019639640758f73051a01047ba85bb09660084753802d0002485c23f84991eda00f428e811909b220b487087a1101221042d585e3081a104c2bb8f6f1db20f8404884c90bae018480892b2823303ac7b980ef81b63da2075c0cb1cb2125490b828c819703ac79980cb1eed03ae14680ef08aa03bc2298f6d09923dd40108ea71ee6004424381bf1e2203ac76c8f77019e12cc29d814a81df3dbc7ba80211d4e00b407784571eda3de428e81191db2060c7bb85390b56203c4098799100e4dcc2b98f110222556a08ccf6f00423a9c7bb85e3209616aa077c0211d4e072400840eb83c640f407e912f249d032e14680211d4e3dd401680cb03aa07142de801103f6115c3de8f6d21c216ac097408780423a9c0f281e903463cca01dc2b505a21a9c0434011851a0084753801101da3b640778f1101d600ec7b98f79005a3da435581e900f2269c0ac8377022228ea008c0211d4e00dc01680111c0e04648f340118022114c7b981431ef205cc3558f6882e73dcc7b784b1019e00847538037005a1374416882b0f361e0c8e5414382fe3dd208dc17f09b1046608c888680233dcc7b6802d00423a9c7ba91cd0f0a1e6c067851d237200440b9403b9ee6033c0108ea7006e00b47ba803b1eda14748e681730f0a004408d403b80763dd43518f7300423a9c01b802d1eee16ec2598d7d0b8500ee7ba86a31ee6033c0108ea7006e3dbc0c48f3302863dcc7b784b11eea1a8c0168f770b7635f426e8e0710520d4401d8ed882873dcc3518f751ede12c40108ea7006e062479980cf005a3ddc2a985bb1afa381c0c181428313033c01685c1123a0e2441741439ee63dd47b784b10a6e1a8c01694ff1eee16ec26e882d108215c428c8143137105a6824937b1eed052e03d80211d4e00b400080ed03be2044aab82c90f3e4aac3c193751e6504663bb87990736046201dc1e500750516010915f1d4d035e06b81f8825314e47ba4045808a114c1464063a8ce0ada02fca21227e0e92022d26f008a3b647b68f7500423a9c28e802d029627fa022c5d103ca118c01dc18300bd0086010803b1eda04a476c80631ee605149cf8e07052e01120a2d08b249a1742031c0631ede00ec7b6814508aa381c01a825c828b1ddc3e080631ede00ec7b680210002115427484f31c0e20047bc8723006a39640a283e107ea110c7b884851876103a0a2c0631ede11540948ed901ea35b40a286db0daa414c145414580c63dbc000802109d2200472c877b0f7e04a476c85b9005a051479981cf1e2204a476c802101ea07a4897800100c63dbc8f88145898a49348b987cb0a9e0eec1a9412980763db47ba802d025203dc78881451c0e00d4205825c828b04a4010803b01f622ec1a1412f88aa3dba094c13902523c440b4812f1c0e010c009943e825f3ccc01d8f6d1eea00842dc802d000201a404581970ef61efc0e78e590092427c400812f025a026c8eb814482d33ddc0948f111eea00842dc802d0a76466c3d39049108a1dec2b8851902d2381c0c481da82d300ec7b68021005a000451091e71ee639642e6909f100240d4ad8412982d2483401d8349104a04a4105802082d33ddc0ef8f7500c63dbc01d8f6d004216e40168f330ba21154703808b0ef61efc6644129826204bc0279046811700d413240639eea00842dc802d00c614640948ed9163e022c41f41298042018c01d908b0a323db41f18f75005a49340d7406380c6008401d843309d2116c22381da80c700044008e59086604a476c867d00c504a67ba803b1eda00b49cf8e0723ce1dd4406857e80c73dd401d8f6d004216e4016853d23ba204c82488071c1215d478882b701ee0a5201dcf75005a08ec7b7803b1ee642a472c80631ee205a40948e0682d300ec1a6406380763dcc22b8e0707de124c8548e5904763dbc0288f75005a479c3ba877b0f3a201c031851908624eac0b480f501ee3b64788853d1c1105a6124813480c73dd401085b9005a147c2b8403b84761344230823b068614647b7832902d2381c06a80631eea104401d8e5882d314647b78f750962134401085b9005a147c2b88723084a20fc7bc880d087618440b4844783121742194c52909a200849d885d08477170c11d84511ee508ee1948e59004200b48f3877f10660a5c2dc823a865300b48548f7308a6381c06a8329082342a47b98001100200842dc80d5018d049601684531c0e0354092440b8eea1e748cd8f7680c7018c4164045804216e40168044878b115c70340c788fe126406384d887133ddc3df9282869b115c7b942bd9732128a010c021057a381c1a1c07903b50cbe03c82d4857b01a4146429580264e0a12ece07005a01c2114d0a91cb104a628f817c824b11fc24c8f71095e4742022ca210efe20cc02290b480c7381c0169192808b000423f80448077147c016834280433dd401d8f730a3200b40008f790042018c8ef83771002396483e8129100e1dec8f38e0708a6062441294bd1e661cbc2e0841d024904a629b802d0579018e010803b20fa48b4010803b00c649ba092d2170ab239c461a8c330222008a031c02102523de401d8f73005a000420f85290a56105c8ad84531cb2381c06791e70efe20cc0928979205a3dc47bd848300c5) (ReplayFast.packedGroup 6 0x17420bececb1c2e3a2c7f2817d1e85062600993db16f5060e00993dc82ff19e432092a082fb071490a4169822201340b38169087105ce4e78b0902262cca0b4c113017d059e0888c06817706845a281a10e9a16540b381690b1611e42ca874d0342059c0b4858b01761b243a192411c521a5432a958101c245f20b4c6d30a2e18bc3a141678e9a16544a786cd01750576009853f0285056e13c80908297288c50989fb145e08d451941438286277c0a5895b13c9052e4d58145802e02420a1d3ab049e26a2097c33702b904a61ce8b94824b5584304411b85aa3ae208cc7b70e89042e224870b0ab64e2488986d71f1903b65059228804703b46ed802301e7093c9c740ef8bce0744123825b2ac611ec01540ed80464eac1278b16812f108404b40eb85320ed41c84023979e03bc5d880231746157c9b3888b106e03b45e3897b01220c9c4498859111220f437684ff126229b4226810b01d62f742d49081114650047e0854905b612fc0ee81f481df2f3c08c8bd528ae2f3c0778bc701e6008c5d1811917aa177444588610e020dd45c94119979e10b404840f38a5e2f3a077c0ef179e008c5d195370bf62e4c0488bd528ae224c42c888b109220dc079930917b903ce01185b9192e0c7a077c023174615a45e78091022217ec38d8b9300462e8c333927d0bda2f740778c97177903be28080f28197476c42e402381960adc11880ef179e008c8848bd50c4e437a077c0cb056e093c6ed40ed979e02f404840eb979e03669848090819f10ac85940cb8b3e1b8c6ed90df0cea48c4192816701222f3a063c0492871028e37588670c41021e5729197221e2b9a02fc029003a097a026d4c5069d011602f86ff06f61d540268b2b04661d2438f80450da2494c62b405f98ba017c043809118ad021e026837d1655017e0268b2b0a3630141ca805e80c7079c908405f80262e72022cc5918be25844b28c5b0cf218f40268b2b008a3174048865d28322394950832b03c2224416688aa809b004ca86404598b21d54009837b173a23c41188395271e301201ec59d056d00b616a8dd2804f13342638458804300f43ae8eec80230604512400180023db401384511ee601147b8802109063964026847f0022418c7994021805a00f470380211d4e00c401380011eda11447b980d500da1dfc41980451ee212bc08d8f7480030084753803d1c0e00c401684e700423a9c7ba851d005a00f470380451ee20f940188f7911363d1c00087c1081a11fc24294671cb100f601384531eea017c7b980451ee200847538f6d007a0f94240851d081a201440187f880bf1154013c0c7010e3dbc0088f33008a3dc40108ea7005a009c7b9805f207a381c01880d52535017e0138f73018e0044799808703ca3dbc0228f71000235b42dc805f0306018c72c80cf090640ba031d21704d6127c5db405f804e3dcc0228f711ede12dc02f8e06804f031c0438f6f00223ccc0228f7100423a9c01680630b72172c7ba8f77004e028c0c18e0702fa39642a590a910263db440392808147004479981e5008a3dc40108ea7005a057c0ac955b2012483c07f8f11064215ec225402780c6021c6b680cb014600447998063010e032c9848021115e009c2e58ea7284a4024aa2870f1f06282c1d083bb09f2197431b863a8197004479980631eee3dd406380871ede01147b8802d0002060c703817d1cb213a4a3380ea80c7031c0088f33010e01147b88f6f07ce0084753802d000240f470380311eea05f472c854b12d242a440987c11eda201c1f5851d08fe018c2b940c782323dba051c23d0145017e0088f33008a3dc40108ea7005a00c406a805f00da3db43bf883309b211fc24190691cb1028e01093a31eea004479981e5008a3a9c016815f134e51a41b488af1e22164450589b5141e06744f840879ede3b64ac38ed9008a3dc47b7854b00423a9c076802d02d2204a008cf77010e3dcc2df80d9008a3dc425c80211d4e00447b6803d07ca120426c882d10120fa47ba401181463dbc04380111cb23ddc7b985bf000204948ad40a3810e004472c8f771ee616fc06c80451ee200041f380c71eda3dd429c843521c2028a063c0451ee20f9c7bb80871ee616fc06c84b909021364416811921c210d2051c82d018d021e7ba80451ee202040778f6d1eee12e40ea80870196381c0108ea70a3a0f94016845512e23dba043cf770286021c0518e06823304a47bb40a388aa04a47b7408781460b240108ea701de3db401e8f77005a04640368775010e3dbc1a88ed9025e3da2043c0211d4e00042628f750bc63b6406280451ee207a43d480868287028c0a18e0700423a9c0778f6d007a3ddc016806d0ef6201c7ba85bd2501050e0228f7101de3db41f28f7700423a9c01684551ede47a47ba412f80020b3c1688f6b230e3dea08cd0490ef60512077cf7501de3ddc0ea80211d4e16f41e2803104ca43d48c240ef80423a9c0e28228818f031c8ad40cb80b20344850808a80c3227c64587dc8023008475381c50021011608c80cb1cb20a340208f7700c23c447ba80211d4e00b40008099092a126474e8f731eda16ec28e80ef0ae215dc29b853b0e26011476c815b207a06e479940ef8b7612cc0208001013211fc420882d01de136208cc0cb1cb20a340208f771eea008475380011ede14e404c847f092a))))) (q (q (q (ReplayFast.packedGroup 6 0x37418c9433073a1b0c35f8a7d150607dc81040dd810e49640238029009e04b407a82570976256c118810900ca244c8458825297a477c3718143009a042c4c8917b021e019c826826d237e249473880dc82170a0c085846301ce018a043d08b12b649640238029009e04b407a82570462019448991df02360a0c085846301ce021c1ce8143009a018a043c7ef112a1fac4318087012210e49e58aee8237422c92c80470052013c09680f720ae52f4032899122f6251443f40dd81ba046c1ce943314e9046e0a181d7046a15bc3ed410b899e117a014d4bd0e5e477c92c8825058e485c24e845b0882256c014938f0256187a06ec1291551011e06e925923be20940148b550a6253b422094bd0e5e042c32a917d27421274023410ba3be037441280290236286ca5e40298052042a08dc0dd0a620de406e9259297a2d5412384410e52422c8ef8122821719a42fa810a81bb1b8c06e958f0241037606e91df00ca1ca4334848920d2079c1e482071c5e0a6c01d83ce81bb046c45380dd024319a420b85071d221b8c804904f024222cc0158669082e477c371829f236603ec115870b0889046e33484170a0e3a448ef906901ba4024090917d058e087c015410b853e03ea06ec7292589030633785de80cb004c032830906160374060810b00560fd489d812c82170194184830b018200ac20b80c100ca0c2418586d929da00aa060d1df01ba0144060801300ca0c1c06e804f0c3d0376032830701ba141c341801324b2014c15b81f9095103ee32d91010cbd0376032830b061200ac20b925880cb037492c85070e1e1b8c0328427117d03763878013261e17d42f980fb0a0e1b8c82280dc81f705543878e4481bb19a425d9053078e04b2060d4bd0e520db203ac45311b501960aa883880c748d402ac525069d011e06e845a807709ac8e440398e0e1d3c28793090df645ac91e87432ab607b49a4858102b2194439689f2801b0a1c147828100aa00343ac83df01c60f6417181e7007200ec8688f80807749cc31684588073115c347400d80aa0194140801304fe00e413b8273001a00ec3ad8cbb07be0814023403b9d3a537c4ad80fb07ae10a474e807500ee018c060803a80c747dc03140fb9d3a537c4ad8429207a01d4031c10b0235011e062803ba2aa125a006c039001a038c13f8b9b00ca099c140905b0026256c01d875b0852344c8ce403b8502004c4ad803900ca011c0068267082a09fc5cd805504e6018c1ec802b0e4a10a401c806504ce0a04229845700aa256c75c832f0e160d2431282d706450036032805504e60a044c88039237a0d341ef875b04fe49141eb845304ee004c4ad842900ee0034454811a807309fc02a803b248a0adc140801300ca09cc01c85e912b603ec087834d085203b47578eb91d460ad446a410fa2f6018c4c840fb84fe0154922827300ca0a04009895b0eb632ec1ef80fb04a6172c21480ed1d6e3af47578ea3056a092a07dc0cd069a10a2066cd130e6100ee13f82810026019402a82730072256c39783f9237a038c0f392110076537c22b924e80771cbc15b85e9069a4b2c21480ed1d7e3af47578ea3056a3b3a01cc0cd06fa256ca309217056e1cbc1fc91bd057e0d3407181e71f0e10a407692111d5e3a8c01c89fd1d7e1a9c190803a819b0df44ad8ebd28c210a4397834c80ab09fc80091a703820194140801304fe015415b866d04ce256c2148ebd1d720a5c2b6824080ab070480080650502004c13f895b00aa19b413380cd1d7a3abc7558ea3055645fa066c2c902e63d647d382ab1f2101560e0900100ca0a04009827f12b617a40668055059203eca1e405580aa39dc7d38f91255e273c58482cb021e435a07dc0fb04de0a0408f926901c6079c06293b313fa4842066c3031d5e3aac7518003161203343e940fba0020194140801304fe171413d83d922f650f4172834d0eb61d3c4ae93ab12b603ec04893591d720b247ec40fb88720da40b980fa86d33d5419181510cf23d6c7c982ab1f510d3629a8047206103ee46a8eb880cb0a0407d91bd002609fc1a68065058d0d36009827f069a0da2006c00d01890da6009895b0acd0d361a682b681f7010c009836901f604b21b4c281008609fc8f0827f0502004c03380e3008641643f9852d08ae105c1b481e707aa38dc9084369825a03dc15b895b07f240541638b188443088410f944b20bd0b6e29b8abf0b520b6a1b1c5350086096a1a9cc43071d04bea77812f0db90d3e6fb81771da50d36098804306c50d2628991aa8687009c70d432bab6646a2194c013175d0c861ce8234863f2a7c1cd91948623004c58142db8b462b520fbcbf70c8607da164c29700260134087919705334fc4572424184ce059e0b38241180e02443208c60852f02fc51a8a2d052b190c21c428b86ce129a142c5e7088a257a135c69d1bd108561658215222d019690b804900c9097e009849084bb044438b425b850a14d2124c3a329ad035e0e980d6848f142c23b423d83ce149a11dc6430d59003e070800e825f03fc097423580462f6a006c699001908ce3668c5284534c2418841fb9bce14ca0fcd0090e521c720fac111221d076e37593b483af256c0d141cf874207261c5847283472c541be81a3178506be20c930083472f240a293d8834303bc9c74117883e13a408b857d220a) (ReplayFast.packedGroup 6 0x1c2c2248348813f02e403d80090e2e48b432081cb04ba1c640098091013e0df4050839b11fd028603d800901721c6412e900b0ac6157c45a83db0089027e05c85ed243224a4a5280a70dc248b409281af122a246c4f7855f123d01ee05c86ef0dd201ec04f8013261224e204fc013122101ee05c86eb03961ba4377839500f6252ca72893c80f70e5405c86eb0396189c05c86e92612256200cc0b90142024400c807b1332199405c80a1003201ec4a386ef01222664370800912d6263c8128719117a15a420e896c80f702e4004807b03b6072a03dd47501720284048800900f625dc8058c4511720f6c4c5407b8216004c9de93ab04aa0df403e807b284606bc3b59067035a0e4c04f8e4b05b2195472686a71c81029e9d5824f01f102860098009017204440fa930912721c5c37581cb0c4e0e544ac407f801202e418a821b293500663368009017201fc08881f5014e028400c93aa814f02e404383652612388448640a1a612266a03fc0090172024403f808192820c1418a898b1862409445c407f86fa01fa00cc07d010201ec3708efb0cd6519c7428e771c96040c2c383d28013002400c8013014251140a280b8814324a41ce88e28033004c00c402b91be179c9168e1f0b410066015888b014e02841be8759109201fc0d892bb2776006203fc5e70dc219ac3ac873100fa01ec03f896f01520ff406380fb0b0e38fa063c0a90caa258a054c96f2756179c3358f810cb2072c495810f2b4a452a053cead014324c41ce88e880570df40158013020d00ae00988f70736245200cc07d01020062004c0090056028400983ab2889028605c80910142238c009839d1251028605c809100560aa49db86a31112403400980a10cee02a44888939049224540538325271e558c0d781d8815302842f380b9012200ac15493b70d46511c0539447064a4e3c0e880ef22924c02053c2a1064a0a12050c02b11161fd4050801300fa01fc488893922a20e0c48a40a1872a0e748a888d2805702e4048802b120a4edc9d586e11116212403e80810142240491788fd014e23ec3af874f0eb624349358902814f020403e888b109248bc47e8823247e239c48140a18dc2222c41180a111f648fc4b589028143179c2d78599033e0b8417b92b080570e6c00990768033246c9178922801302e40908087002e0d940908123005602e4088807d0012097c05080a70032031c15d80df01520ada06fc07d01023c742eb8eea818f01f403f8f150bae3b72054c0a1092a024c04a829f0caa3b9414d846f13d60bea053c0b9010201fc7558eb50576195415b849505ad006609c81651e7a3c940f180df1c5a47540d9820f00320414831826906e60d5c1718354814302e4088807b1ced00260908123064e028400480a7015201ec0b180c70bae03dc71d813f0f4a1f8c1768e6481ef031c17480b9022202047e681b30172044403f8f9101720aec32a9213056d031e351807d010201ec03f8f1d1e2a390c32a8f271e324b7c35487b51e3d00ae4458121017200ac0278049056e19d4163402b90c200ac2fb86a3025204b41b280f7002e031a07bc131002b019400a40c7818e195405c807d00f604d407b8e4305760ba415b945f0536227209ac6a300fa01ec7498135133a04dc7218f270f6a3c643548f1e826f07bc0da40c780fa01ec03f899f1cbe3c5409b82e9018d04b603e807b00fe0094151813506ce267414f899f1cbe3c549ee87b523aa3cd2094c02b017204440aa81290bb617f411882b706ca01f4040807b0259055603e808100fe0a8c1b38f1d1f120a741748136825300ac05c807d010201ec09481cb279608c415b8365025b3c7473780f7016504a6386812906ce04c43718df482531c3403e808100fe368478e8f892a8608cc95b840922f62c92015c0b9022201f404086e50c560d7417f8f09115e091411889850bfa072c2ed870d0dba00ac1198f1c80571c34372954307f600aa091c5f7017201f403d807f028a23dc1ca88f50c560d7478488af0a2a397c78a90fd026d0486086801312520e5400b8952823f004c49c411b892a096205cc95b0171043e040807b1cfa396a085c0132889041e1ca80f9872e23d205cc01311da0e7449a40b78026051452240878026024415480171489011e68e8d110d523492006c759001a27b4a1e83b7076a4c72006c3050cc6058c00688e11c42021c3ac80c32466055c023902306b1021e1dd93ee808f08f415c400d82c6256c18a87591c4227b49a5811f08ae431c859800d06c60a9c09884291d5e3aac0018eb9055e2352014c913002600a4213804700ca41e40858091010e402409680f901ee25142544087a0f2019408580910052004c21384170b2e02dc043802b044212a205bc065021e00a48ef938f0e521cbc16391c720d202da043c0290a56165c397810f20f2019408580910026105c02391df0a0e12a41508c0b020e4e8404380b90a21043e085907900ca02440098707247a12a2085c013008e31040148417008e477c032850702160a8460586d90da20e4caad8554821700a421280c180264212043c6d10aaa556c78680c1088900a6009825712b64964014804f008e415c032812d01ee021c3b284e509ee0d4c085408784ae01940438707247a256c085c4a901bb02448424087810e256c12b80290462496408480651226)) (q (ReplayFast.packedGroup 6 0x10e33c87330c7a17741938043014650640bf91090cba22442cd88690eda43dc73394bb0962036c06f404b83a60b3c06b87bf01610066021801904ba1bac376804b072a49f400b8c1080970974021801300321bac376927d175d010e009825d0222443c37687ff00330064021921b0222443c00980651411010e00c80650222443c9848043009603ec2f294af0026084a025c0432612006403281110e36443c2b7804b265e27440438a32809716dc021d3090032019428386e302221c6c12e86eb0dce443c5ab8cb7010e15bc6618a3927564994111860c8033010c00c81110e360974375910f26120ea49c840438032044438d910f0e264c240a8401986ca0444887825d0dd64c2438d804327f651d40258449002e01844aa819d002604c47c180191d2d010e3ad825d0dce082c1b3814f032624fc421804301fe022407e80e505d2031207fc361068d03f649f85d904fe00f207dccb3010e2d22030cc0d0ada097a004c00900c103e6004888281ef002489a40e9801203a2077c009226d037e00492b88163002405840d98012216a063c0090f2902b600482f0815337ac6d240a7a66a10e2044c2e307ad00ae0158ee88097012c05380a901120eac1be80ac8173044c36240ad872a036460a40a9814e012c04486fd0756305a053c0131499029682e83b90dc21d3c91686650bce1cc48ff85a1041a0462044c6fd00262efc0098b3500264c241be80911771012e025895b1955012e0258b4101120df4651408981220e5400b8c188097004c5e04037806e0ac415a8d7e806f355c1578d58801f02a407d800f006d004639283dc801f12e425e80c7001e3f247d684ad0022012c74082b51ebe01ac79f801301de3b1407a8181070901ae0f28f7c80971934170865301c241d48b981e91e7e3cac8c88ec503020124116401185521f0c7cc82af05563a047af804b2216199c00982fc801f0294154800f1b2a19546c2918f055e358c07c8d02801f12b425e84b9018e0fd405682a90caa194400881630112003c2a680a71ea206140c0836b199e397474c806b24c1029e03480de801f029c25e84b9018e004432a82a9240e1124007834501fe3d4419b8c2502c1029e25684bd0972031c1fa8651011200440b1865500d20294154845107ee25e4859854f22561dec3df80a705ce1a2c34f80b901bf03e414440b982c602940568f51030a06040be94fd028216b40fe9260814f25e42a78149029a4554868931d0ab203841808f4b0026088c114408985ca18b490582271c2100463288655097a12e406384ad01123d44053801101bd029e328865501ce079405c92cb0e6a15641fb84fb014e253a06fce691e963d4479c80ef01bd0226154800e802302b42568f510022022423a80b91ca203dc72480fd03d24e4c0db955a81ef3d2c8c880dfa3de2d7205cc0e703ca02e420180f6811339847a582a90ab2029c724821908a239ec8599221015e1dd45ae87ad2322037c728810101ce253c2a14011814a02b4044855908a2004201bc0fb015212e426082a91fe637547d98037001e3a3415781031f3e3d1432781e52319040e2608fdb01de0ad47668f6501ea040a01bc4c11fb612e47f98163030a06047a28ecd006e003c74640fb89823c1c25c8eff01520aa407d8ee6815f289418e91ba815312cc78084b9097a12cc26082a91f9e3fdc7f78feb07ea02a42a6854f020e04140578ec6820b372407a90531ec219547cd82ab1f5d02be2598dc909723fbc2608ff7015e3d0405c810a815f00c425980a5015a02bc0b8924b00d61dd43bd81b90fee1efc79681fd272604142eb4107897a12cc7f580a90a9e15346e484b91fde13047fb8fcf02c606140c0814d1e823b1c083810b8ca21b72083c0310966029405680af249601ac3ba877b03721fdc3df8f2d03fa56a41c381058b5a0dfc1d78fe2815312f42598feb09723fbc1fa8dc909823fdc7e7806912f202a490586290c463f8c7bf8463020a06140c08f411d8e03bc743849925f104166e489a7025e3cb419387c90caa3e6a081c31d070903ee32a8ee1055e0aac71e8ed501f3012c08d40f787ee37ec4bc40ef82e200da06fcd030af2029c87d8e491cf20e040d2401181063d2c1578f95104a48843ba87ad01be2d7407a801081bf15e46c287b31e2e029c0b18185006e3cda044c0831e960abc017847f0926067c7ca92210eee1e0c044941f23de3c5c0df8b5c818f3fa47d580c71cfe0abc32a8f96818f0aa408d804b0caa3d741558f9681730cdc07f912281530cec0f68345063500de0e2803703aa01aa053d55b134e0cdc98640a1852e0c8c21b81fb0c7a10e200ac0130029027e5058111085102160428fa90d563f52042c6a50d4e3e82040c2df1f0e327a03fcc47190d01f6200890a80f72e545378085161100668528552801301ec00480b9003202440a281f50f1225641ca811e803301ec00c800901720484040407b80f602e40048019133202440fa930913490066009807b003224c41be89088033006405c914b12c60df49d5807d022242cc18a902708a2440c0e5892b021d01f69a3807e80f702e4004807b04ba024400c807d0e321c5c32081cb013e2604050837900f24b844c592390ad225dc4b3813d2771028605c88b9201615b44bb891312cd027e00480b900f61c5c32081cb0cca1b842f6876b013e) (q (ReplayFast.packedGroup 6 0x2bc15b80510dbe1b8c372858f00f60a3c08195b51a1621c41048175022a350c2ae81fe82071b8436486df0dc61b948b082b5038e45fc9998d0e81fb1cac16386df0dc61b946af8d911a02346c15a81c681c702bc0718ce924ba124c07e405585ca0152071c4512682038c05780fd99b2337c66882b50e560b1c37086e322ee1b7c372935f056e071c66940e388a2339c1f384b7015e336466f847f093633449b68781100611a2038ccd90bf2339201bc03719f633dc1558cf880370b9400880af0dc21b2c36487250dbe1cac169828f00721d0c19c900104f60b0432f801b22fe046c01b8cfb01fe33da02ac6cb0e560b7432d4051815e0a22008c6cb0e5601c46e98cf1002202bc028805480c7039c7c340559b32359c069803300de1dd43bb879d21761e0ca398d7b025a0b8c6b38d990e56089402a80e701c235541638d05134245e40dd8d4080ab47dc7c38ff11bae34dc031919b1a810146057805108a200fc6788d9901a601bc3bb87670eea1f4430880111ace366499b8289200217146c38211055603f2028ccf1015e1cb4392872b1b32359c22f8dc101a600cc02a85370412225c26a8dc700a2040a02ac0af0c22004422f8d671b321cac99b82892002171417182c11b0e00948b888eb22060aac77c847f03ce015407140718986131c32c4011815e359c67880111b8200cc6cc8db301a60b3c6eb81e10251019e0c58066805b1b94037826500e203246a3816302ea019c6884011824a02bc6788dd31b76112400893b9005900466b380331b32034c037877b100e1ddc3c1872d0e4a1cac2dc84e9025e004426a851d02ea0adc2bb4011802249346eb853b1a6d04be39687250e56082426a812f10320f72097cd671b321b84371872b058e341415a936d125a2ca2092c0af0e4a1b243a18dd71b6607846788d670066366416780d3025237042288125068604b68b08d86825312f4077412599e236646b38db31bae37640698033059e078426080ee821f0bac9b640ff99a2458467c40c981a6032467d40fd8472085201fc0fd19ca00fc66c40af8d961b2439286df0e5603fc057805308a2040c13e8637021e10e409184c71c3a1d0c07f80af04fa1b24365805308a218dc08786df0872048c37286e102061cac17e865f024a33c415d8d05005e35ec6cc82cd01a637046e384b71c6a375c6aa81d501dd049636f86e10dca01341ce8298824735ccadb410f81fe02bc13e86c90d96014c2288637020600e4365872b0c0a1962057c10f015d041e30b8438818f346430b8d0c815f041c06380ff0dc21b8c6768d951b6e034c910877d0fc6048c68f827d015e35dc15482cd05d9048e37086df0dc61b9404f4107818e03fc37086df0dc61b9422f81070232027c66941198dc61b94098410782421b84371816f020e09f451280af01ea0aa46968d2b059a0462083c12102ee05d40b7872d0dc21b2439286df0dc61b3468b8d071a1200d413e83d103ca343409181250682269c7dd858d020e1d0c690863d194104960f281230dc21b3c36f86e30dca1124050804d218610e42748615187234941ca840500d60e34611412382221614224815e82431b8436f86e3052e0574224852f188d047e37086df0dc63634688851d02ea2814297815c823304643f090f300e648840b78d328233034c17640c781fe1cb437087250dc61cac22f8dbb19e2366401a80d3018e135413e8d7b059a487c3be87e306f2430405740c7818e043e1bc80fe818f117c6e98cf102ea36ec28e86e30dca031a085c3270851041e6888327067a041468641038dc21b8c1f78493086103fe08186e10e561b946708d9d00a60a3410e8da911f211446cf80ff0c22184c8618dab12560444083925d0caa0b0a083cda519c2362c06986cb0dbe1b8c39586e51b42197c15d8cfd005e225c29e85611a5e057403580a481ff36742288d9f1b16034c39686e10e4a1b8c39586e501fe56cc1f78da106e22c740668817286e1dfc0b1807281ff362c0698d9d092603fc9688da0820b0b34858921e8207040439686e10e4a1b7c371872b0dca362c6708dab05a200d41468da9043a1a9c49782a9084603346d2851d02ce318c63795a301210406392947e81ff367424d8cfc81fb00d40198d5a81f7010408d40e598fe1d1a016c6df0dc600b2071ccf1258e341206fc2371765021e37086e326b2021c46640dd873645fa06bc13109a9031e0a1839d1365030612a93aa81770c34900402180424572044c6d10daa490c39e924880bf017c195403b88da06a2010d32b00420dec01c8013095200841bd803900260eac2b3402180721d2421c874f07e64c2433483d907820f0c4f480e300761edc8d9827b004225e45f7403981120df401c40a5a83a066201cc013148a022401c80a522b9022604480132612037201cd309012200e4060803901134c24048801307562c0a01cc0bb011200e205dc37d1689025e1bc938d00f25072044c74f077202248ae4039a756093c0638039012e004c5228ad7298649b418f4097818e004c04b821b2331025e0638039012e02ec3a7801306fa27244d48a4515ae0e7c1cd94c30772129452f831f26ce224c1ee885918f900e605d871300720b52063d3ab0b2e1b843a78e8f104902c662181ab071d028e16d8abf04c62b22044c2010e890196194839d1585018606d84b3018d) (ReplayFast.packedGroup 6 0x1b8c355861b05de11fc3f095b321c20fb46738617163900de0178053005a1b841548515055a3372017c007051100b601686e30dca00bc098402d805a00be1bc8d8a805b344437086df0dc61b9404f8d988037157c1044007800e004400d8d93005e00b401b82ab009a360a01bc011000e1b8436f801b1b9a00bc13e86e30e561b9402882c120020dac0b4803382623472017c0111b46006e00d8007005e00fc0198037009b0d948004037855200dc038804d06f21b8436f86e30dca0a5c1648d0b220a01240998d4301ea05ac694404d817e1b9437086df009a1b8c11b8cc50d5601ec1b5816900a901ee05f86df0dc21b940268237198a1aac3528d9b05ca09ec01283790dc21b7c37186e5059253c468840719b32359c1558d86806700fc01780110036500c003872b06ca400416080511b32359c0198d8680ab1b8c7018d1080a31b8436f80bf22fd00fe017828e806746b4165877d0fc62d8a017c01b000e004413e802f1b1609f46d480bf04ea0874a0186ab00664c2415486cb0e564a6415d8cfd17d23b6a019c6df0dc2331439686e30e561b9447c93c71b3a12ac2c9402f84fa087400387251999006e00d827d19c1006e0038cf1017e1b7c3708cdf002233ac3558cc513461b9402680db0e560a3c66c80712a4e08dc16382c124ba40046749337067a12bc6718cd5059e07740564007800e33c4008803f0036001c308872b1b9a00cc6ec862d1b8211746d4827d005d00fe00d8007002200fc028862d1b9a3764019c0331ace09f46d4403380661aa416882b3125d0146008803f04e6006c00386110dc21b946e0948d08ba23e46b38033243e1dd44068b1d1b8e1954096403f800e33c2017c2c71ace4974019921f1b8e45a486d401b9b32001e00d800704fa362a00dc01b000e337c0088d930c223564ae0877d04f2213c01f401b800e337c0088d9301aa18443528d9b0c5a363c22e84b1003609f49128d592b8200cc3bb92270f061d9c6c8925d19f6195401b918a8037362c003c011000e1a9c3558dcf0c5a00442304007803618440088279005e0b44028827d007e500c308886b10de20343bf806f235a001c0168d6910f218b46ae4051805e0b44308801b002209e46d180511b5621ac437862d101a1dfc6cf95ab000e21e2017c6110036004413c802e80a3184401f402fa80600bc01fc64901221912017c86d227100b66b0827d1b45006e0088ceb0d5633b4008872d0e4a1b7c37194e30b9e32e2008c6e10dbe1b8c0578011005e117c0168cdf19da01c4144801b1182112467986a7190a331200dc0af002200bc0168cdf00e20a2437086df017e3314353801b19e500b6008802f08be02bc01f86e10dbe1b8c0288d951ab236342fc802d0efa213c147828900aa02fc662807b01ba0de405040dd8dbe02fc21c86e108e2050458886791b3501ee6ac85f9098a1b8436f86e30e5625e422780e51b22007427484f51dc633ec03d8ddc80ab117c39686e10e4a1b7c3718611089209dc32380e51bfe080c6234051815e0a2402880af005e00fc069801100de1df4427845f0dc21b7c37180550c22230422480dd0d4e35a46de85f90c8e039427482b681bb1844324815b0c890156057802f007e034c008806f0efa1f8c8758011017e1b7c3708051005e02bc37186cd00aa037416e900126de02842d9834081bb1b7c3708cc50d961b8c39586e505822d64a9380371ab6164c24a865e817f1b2c395803902220fc48d84055802202bc36f86e10dca0134028802f08be1cac05f80551ad20b94169807b00720b0406e40bf8c7a0a5202ac0110dbe1b84372804d072a015203dd0c30dbe1b8437182dd200204449b780a1024226b42b08c8680ab004405786df0dc20a3c028802f007e034c03787750fa2117c26286cf0dc6085402a82dd2002044419c936f067a308c0508121071e13d40b781772556349a02ac01b1b110146057802f007e034c008806f0efa213c3f18d631b6e17e402a8dc500a202fc06f86a71baa195403d40df8dc21b7c66283ad022240046c240bf8c22230432286a71ba901560578d63002200bc6db85f9007e034c03787770f82117c2628ee307ca340c20780e108fe13ec02a828905ba01ee8b08d8480ab1cb439280c5040a174a017c011015e11440178ced00f601546e2407b9b2a358c37086e30e560fbc92e84930d1a0b1c68182b7020501560178ced1b2a02bc6b18033243e1dd440684511b7e014400883e7211e410c308801b1ba900be0178451268100be06f917100f6038c057801108a2014402a80c901da03f46ae8cf7005e02fa07ec0c90e560b1c37086e322ee45c402a86df0dca00cc05f8cff056a4d7c15b81c71a3102fe37086df211e225c30890c304f615849b780be81db02bc02880551b1e35640198897244e14f43088d2d0ede09ea06fc07b01c602bc00884510dc21b7c371847f09d2126c06480df1b1e35640198897244e14dc65c863d01c9037e06480df1aba33dc01788970a72359206fc033243e1dd43bb88030f064db467f84b707ce11a203dc0e3015e01ec23f84930936357c6c8810f1a0101ee22893410dc21b8c8bb80e3015e114436f872b0dca0b1c9af82b701fa03b46ac8cfb1a22163c03d80df038d03b666780af056e1cac16380510d921b7c37186e5023633dc07680ff26de4ccc800411b8022)))) (q (q (ReplayFast.packedGroup 6 0x1b8c00086c90dbe1b342298551065d002637087250e5636546e48d530d72374c3558111012232ba002c005000201e46d28da900021b8436486df0dc61b9436682d50a6e02a44c180f50aae4b7422a95170141001e03c8000800b04048fd40018002001436686c9000e1544004802f06f200ca004c00f000e001400084eb006600b402c86a30dc21b8c3728dd11b2a36bc6df80d3059e078425e80d90eea117c6e9917700e60e9c03780f70012058c6bb80310a8a3544a5988711a0d003e00380050002139427b802d0e4a1cac35a91870156004469a8dd11aa236fc0b5800f22590046003845f0002001427586cd0dc21b8c8bb86c90aa21b94017935f0321003e1a88774800f00cc016800500021c9439584510d6a001c00782e7002234cc6dc8d8d1b6e077c29d80d3263a15040f580f11a79004639587250d6a0b9c36486cd0aaa139427584f309ee1cb4055931d039a07ac2c685590022365c6968d951a8e34e46c8853b0b7a31ca008c4eb0e5a1b342c68559006a1b242aa872b0e4a1ad491087750f3a004469a8dd11aa2371469f816b0972450c07c832704a235da008c379005d003e36486cd000e15540028451000213ac2798033005a1b8436f86e3001e00446988dad1b5e14ec072802f007610141b580911899004636486cd000e1554000872b0e4a001435a8451006600b40088d331b1a36dc069816f005e4ddc1b582511ae100460008005005a1144003800f03c21c9436487430d9a155427584f300b21b8436f86e3006a00446e98d371b3214ec0b780e50076034c167840500da313c02287750b5a0362008c001000a00b42288007001e1b24366855509d613cc37086df0dc600446968d950a76039401d84050a5e3132008c02d006a00040028451000e003c0f087250d921d0c36685550e561ad427584f30d461cb437086e30dca034c167918101de0aa425c868500be25e46af858b0bf20d2a007c6c90d9a155437184f30d461b7c3728d971ba236e46d882cf057a0e6c8c0400780021cac39280050d6a114427b802d0d46461c0038d971b7236c406982cf0ef24882003c0010d460014016803309ee13cc39587250d6a001c3648743001e150c6a4400f80021a8c002802d006613dc279872b0e4a1ad4003813903c200dc01a80111b2a034c167892f001e03ba008c0010e561c9400286b509e613dc019802d0d461b3c36f86e3002235546cc818500d605449908d8702a60a448288d7a802300b401a80010e561c9400286b508a213ac27984f700661b3c36f86e30022351c0c2806b0522054408f93211afe35ac0a98819019246ba008c03503c204e435180d3059e4884077877d0972213c342803f030a00446a682090a6e25e201fc6e10dbe1b8c0a884370b5a171c325403788a21b3c36f86e31b1a36dc6a5818500d60a440a893211b0235c40a99050800f114406880071b1a36dc0bb9187225636b458d877c800f001c6ca9221230e1df458d8dae800f16f40bb808b0ef61efc0034033800a000401986cb0e4a0f648fc81ed01ce139403183ca80671b2436685551b4e34bc016800500021c946d2816f09ca00bc0cb819509ee13ac40c8cfd23ce1dd43ce919b1a764da4955402d800a1b243668cef005a335467685550a7608246698001005e1b8436f86e309e60394670818b19ae16f4641836b012100b6002802d19da337c00086df0dc61cac372802f0a6e082466980f529e24a3466882c719b20ad427988d4805f1b7c37184f305a900b66708cef000a1cb439286e3030a06046768cd70ba6334c2de8209008a14e428e8ce708a23392008c0110316060469340119a120614683400783aa3322002d517000300041bc80048003004437186e5000200cc003801100021b8436f82c91b99001e0088007000235d4017802d0c22046468e86e10dbe1b8c372803102160412000c02d00021aac0028011005e500c003872d0e4a1b8c39586e51af600dc3ba806f0062035a01bc2cd00b2375c25980e9231203646d98d4103be4e4c69b4005800e0a32000c00123f2000436f86e5046a00440179403005a001c37087250dc600dc166836506f20f74179814707421f8417c90f321ee46b403780050062372ca1986f90fce1fc4198912d0262342201bd4031aea35141bc803700de1dfc419903b1af10006008802f280600b400386e10dbe00041b2837907a2051c01f82a9009a35bc16782f30fc243cc0378037806200da026c6e10dca0b3417987e121e646b403780310232342c68a8689065a448c683403fa806016417a87e10fba43cc0378031006e0b3408c8d1d1a2a03a469040378dc61b940988d0c800300440179403005a001c00082cd006e058c8e140378dbe1b9411a872d0e4a1cac08c80cd00620e6ca08402f99c20de401b802f19ca0044676851d19da33ac3718cef23f616ec02240378232334a017c01119d600b401786ab19e100be016802f00a600dc668803f000e336c166801119d6036c37086e305de1f7c3c1804d047e014423f848322ee214c67440518e5600dc0088ceb005a036c0178cd100a600fc0038cdb059a0bbc3ef87830fca20cc02682c30c3644842578cf30caa33a2026c6df0dca08d437086e3124211fc1ce808c807f1b8415482af0a2a337201bccf1006e0044675925d19d212bc017802d000e336c16680db0dc2) (ReplayFast.packedGroup 6 0x19dc022402b8026024408880390e2644341d083b3017a0ccc0d1800926c6085a006c67506ca004c3ac943d001a0ef41dd802b09c2241c39a9270808f08640044045a4260022020c5050de6223c450819b1092101c26b4037802600da01fc6750b3a00c2000c00113dd00ee0009206806b00048194031800248c2008c9af1512044c52e400792b6033c01a80110122004c00390848023004c2548007909a107c0188267002222ec04d83b117ce143400380b28063199c0098030800f001c09540318b3e00c420f803b04ce096c0278049058e159a01dc84d007d00c601d80350122107c42691df000e106c8598bed0012167c1a585ef0062222c42480130bde4bec83284d1094211947fe935a807700e4426803b02ba004c01fc09b04ce47cc2b3403b883e167c29a8163109a05e408e905700b900de1df8bd0806b004c8ef80c30b3e107c333807906d6099c5aa8127083614b401a8271045e3bf4802909f07fe0d6c23791870102196a01ac41f00ee13b4231403381460e745d44031a10e3782017c1a7034100b6000896a8057004c0a140278cee19e405340258002407200dc4050c0211aa008c11704cd00260098008801f1d64015400980360e74526800906fa2ee2004c01b073a00244ad8bbe801317dc008800f0011006e00d895b15a5006e00d80110012293404880f31599006e0088017001100461ca9428801f003c0a28acc801f0e740a28bb880132a341ce8b78800f17d401282a5061a02ec0cf944a800b004c5e940018d9a1cac37186df0e4a1b243968001000a001c03c800f08aa52340048001001e001422a948d0e561c9435a8079000e1b7c3718341140e048c1408dab1b161a9c6d4400f8d921b8c000800f273e1b342aa80070dc6000403c86df0021003e00080790dbe1b8c003800f0a6e00468fd82d4801f00040078007000a1cb4392872b041202a46928d17008e0a0c1408d0b1a1a25cc26a400f80020014229948d000e1cb436487250dbe1b8c39586cd00f2003c004c5370aae08249cf8d251a3213542c28008801f000403c800508a6523439587250d6a115c00386df0dc60d045038123050202146d44007800a1c9439586b5000e001400086e10d961b2436f86e31ba601e49cf8da51a3e0a0431982c88013184c21c40078002002436486cd1a6a15546e884551ba600146ea8dbf291a001a004c009000a1c9439586b70d921cfc39686cb0d9e1b346ea8d951a6a15542e78dd11b9236fc16884c100b6077c03086a910a20cfc98589790c2219fa004c00508664e24a468dd51a6a37446e980078a8a184c032400580020014141800700021b7c371800f041214dc004845523f60cba004c007001200b2007cdd30013002400280010022006c140800e8037004400280010d961b24ace801b000e000403c82090a6e1b8436f802f0591006e0038011000a000437086cb0d921c9436f872b0d72006c31b80790591006e14080008023001c004800108aa114c00880270e4a1cac35c86df0dc6147400d8c6f1ab21aac6b040278e4a1cac35c80090dbe1b8c3728d8d1b6a1aac245401b8dc21b7c371851d0bf23192008c7250e561ae437086df1b2a358c6e48db70d5617e4662400f9aee374c36586c90dbe36fc31b8106800f0014003800f0232347a007c00f0001001e37186e5000e04c4395801b058e001c004800500021cb437086cb0e4a1b7c37184d50022235446482812342533c8bf401b8dbe0024003815d000a000439686e10d961b8c39582810036009c0188033006a342c68885f918ca07ec2b091a100fe331445694cf0d560d0c70e8d1d058203ea01ac0010082001439686c90e4a1b7c37186e5286e019c4c1802509e2174c16a40338002001439687250dc61cac37284d500ce4e7c6aa816d1a6d006e00080050e5a1b2439286df0dc61cac3728457003613540338983273e01d484c40318002001437186e51a2e019c9cf8d4b02da34ca00dc001000a0a04004872d0dc21b2c36487250dbe1b8c39586e508ae114c35c8637014210e42ec8067018d00466858d11056a000a004c005000200240f8818f003600c43718039000201a437086e5022214bc0088c6714662f4c5fa811302f61eac7c5403180020014004818f003600c46e986e300721cb439285cf058900c6371803900021b2436684551ba61544506401b8036374c002801b0cee31ec00080090506063c37086df0dc61b9429780310066019c04f8d1e80671cac16386e10dca365468182cf056a41ec8a6403180020a0c6b1401b800a0004004818f0cee004488788910eda006c002800100120a0c0c786c90dbe1b8c39586cd05aa021c9fa8551058e0b0426682e11c49006e00086e10d921b7c37186cd23f6134427984550aa20d0411d8c468023000439686e10d921b8c366852f26b2311c857924e801f063468f4009a8a2001400086c90d9a004400484550aa2003c00d802d9bae374c6e085390411006e00280110dc6000437086df0dca027c0c393ea801f000436f86e3065e347a004c0050022514437180390cee1b94004800f003636546a88dd11b92036c2598d53008a075c252811511ba2b7c0258c7a80371b8c28e8d4f0089003e008800100f2347c39686e10e4a1b8c39593590a5e1352004c6e30012353c022800f0036345a008c0010dc61b940c68130801f)) (q (ReplayFast.packedGroup 6 0xe009803b0212256c001804e807f0054452873900c2014a01dc01f0026256c02a403580260152004c475001100ce0d58008806311ec004402f8b2e0022008c053002200dc11a40118cd20a841d58023004e005c01886f5005e002401680570bda1a6c34c81d108ca004445087370e7216941d08b3903ad00b69c78231054219cc00086a300b206f40e4401180220eac01140119092208c01780090542004401681d724d6066c0e18945072203ac91d86d9076e012c8e290d5018900b6424802f0012208c33482a1003e00fc016804b0066123426883c90ba100be0d3802e806748bc0e18010805f4e3c1508033005e528401a86d900be22ca01ac0330d4600bca508509054249240e891c508f64b8c8be90670602038490b803b08c100ce044806303a200cc23d813a805f018c33486a3005e0a8492481d108f656cc9d0917d011e0c04070921720ce00d4314845c80c70a8436c85f3072606b44ed40618cee015a02fc1ad072500661ce8018806f004c01b82a100a500de01b87590cde467c9d040378eb219bc9a74001800200da013c001004d0176000954c80b700040ae4059800210e202ac0010acd014e00084a880a30004803404f8002282a026c0011859012e0008b9480930004554404580022b72021c00115dd00f60008a56807300045c1403180022dba016c001174900ae0008c00804700045ef401980022a5a00ac00115e500460008a6e801f0004563400d80022a0a005c0011571001628480088003003c0058001000a498c3ac80110cde0a84a3240058022000400f80110072003400080150052008c00c94170009008e0008007056e093411f800b06f238bc2d8898d1322325200cc001000e004c0068bed0bde1c64449885925f6052c01e935a802b005c0054011801a0c42005c00b001f48b4000400b80260034842400180160df4006800f00224d6401c8013169e1ba498a800b0002005436295ad210900463ad8011002b0004006945880230034009800f002215b44dd401180221ba40068013001e4c5400580010d8a08c401282b6802300340008039282d003e005837d001e000401c800d073a2b9c37492e129d615a438c888b0fd200e4000839d0016003400992e129d60de48428ae70cd2010c150938f14fa08c4710941b286601140848009034e0f2491b400f800200341ce8ab306fa002e005800f00020e74524400f87360002005c00b0ad2003c01c80131841002e00886ef00021c6400593ab04621b1408480b9002626a44458837216610048309387001219949d582550486004c522831f1292181a008c00b021a290c000400f801604349d5823100221ba4007800127524eac00989a906f200c2008c01300722822007c01315ad002e000800d14a1000e03c8f0e8003004c00680011606004c006800114d210bc02486e90cd2000c00780430015003e009802d25c20024a028142801700340098b690046075c02285690012421c00a888b0bda002c411908503a22e3c5ad8e2e80070034000842f0092004c00190870ad20c140eb4003801a00040098315001e222c449883710b200ac33683050eca30c40eb938b02620984001400f8002004c006899680030df4024801315ae19940008335005a0adc859840108320044589843d210d00060098ad70092075c2b4908711221db40098a45001e376c33285e70182449485994a50032100420c947d0ffa000418f400f8bce19943ac89630ed6003c77d8293061e02c439a40498072004c5048039001a0df400240458dd215a48438889201a19ec44988591116212441b800d0b4a446ca07938727822202021c0172109000e5cf8b8f14d2050c98a942b0a46121c001403d801a16a44a690651546134c571403383a20a8401a4031841601e412a83db13ba029200cc6410cf21e445564015801a1c4c11a8bcd1e9242740e78b7c8023082c04b400d801a0adc1188091022200644458861130a004c01880b70bee0d940a28015094e004402440318122010c019801911160444006814500622a1c1ce801316e500c60a280b70cd221842fd8b4d030608c401e8030808700cc00c888b10c204440068043169a08c415b4043802600341ca839914bd00ce009814527ad00ae1b28e20802326149cd400d801a0c4c0488019111620dc0038011006604243dc802b001205149ee911b279d00ae05b81f3005500ce05b8033012a010c015c02b0195010e04880110086051400680070032222c41b80090f721a4c1ca93cf062e0f3496b4043828a024400c888b022200343c68395008a0044003803906262dd4876804305164e6a022c0b70066024c00880910cea13ac93882e90e6900ce00880910032222c08880b700661ca433a82c705d20b0c118829b00fa4f32019c00700221ee404883670072003418981450666129c21f86930dee07c4019839527ba3b7ca548c028023001c05b803f001a0c4c0228395028a0042022c00d008a0e7401c94ea808b00340488019111604443c68231072a02dc022839d271e2a22022c0910032222c41b911b0ad2002429084fd10b90046008825e80570a7c3d1400d81221c4c00980b700320034011802b0eb6068c1b2803911262164444900d028a085c021804507420f5c0f8804904f23bf442e8009207e169489886a91f4901265bf839914d50116088865d26c6) (q (ReplayFast.packedGroup 4 0x19dc01c839d008a003c00a804909a601041af802f000a00c42b2949f25c6016c1038032801b0004145801d0005000600580010013004c01b40018012000c9168001000e0164009801b007201540088395001a00ac02e887a801b004c02a8039005a002600c801300460e7400a4003806a0094001831300a5000e01d8017073a003401080150dea00f400182a1004e0114189802d22fa015c2f68699010600240e883a11886119401f90d5104e48ec00f402780420e7401d803d0cd200541508027002e003437a917d271e002411883a125ed000e001803a80570624269802a807b004c01e8037806e015201ec013007308d41ce8042803300640098050806701e400d95931cba011a00cc019006900a600980528033004c1d580190071007600d809c80130a841c6830d061e560c4be84cb072200a40048033003a025417d401d81320074949400985420e34187897d072219a46f98009274100a6150838d061e0e444be80b5011e37cc0189066804b004c008401f809a0454024401b802641e401480548017256c00980550007256c3ad804b0006009402440038096004c4ad801100061d6c029800b06de00f4006400b8fda20ec3f588630006007c9c780f3001608c400d80008097004c4ad839d002100f6a1995ad00a500ee1cd839d0079) (ReplayFast.packedGroup 1 0x256c00c800b0052000c0038013006a0044001801b001a002400085ed00ae4e3c15091c503a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33259 : (runProg 6 (evenMask 217) (s33259,get4 s33259 0) p33259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h96 h100 h108 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s33259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z790 96),Z4860,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6791 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4963 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨Z2850,(R Z7023 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5201,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6078,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z7283 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z575,Z4627,Z575,Z575⟩,⟨Z1461,Z5337,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6462,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,(R (R Z7627 u108 108) u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4882,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),Z5574,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2635,Z6888,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1058 117),(R Z5005 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z5826,Z1971,Z1971⟩,⟨Z2876,(R Z7084 u88 88),Z2876,Z2876⟩⟩,⟨⟨Z470,Z4282,Z470,Z470⟩,⟨(R Z1337 u94 94),Z5263,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6158 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7358 u28 28) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z620,Z4707,Z620,Z620⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R Z2396 u78 78),(R Z6546 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3425,(R (R Z7692 u28 28) u88 88),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R Z4921 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1793 100),Z5750,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2671,(R Z6921 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z331 71),Z4046,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5023 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z7155 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨Z1377,Z5291,Z1377,Z1377⟩,⟨Z2202,(R Z6286 u116 116),Z2202,Z2202⟩,⟨(R Z3259 u125 125),(R Z7479 u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4749 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u96 Z1588 96),Z5396,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,(R Z6646 u116 116),Z2472,Z2472⟩,⟨Z3489,(R (R Z7751 u28 28) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4942 u78 78),Z917,Z917⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5774,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6978 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4095 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5042 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z5990 u28 28),Z2059,Z2059⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7234 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z545,Z4561,Z545,Z545⟩,⟨Z1423,Z5316,Z1423,Z1423⟩,⟨Z2246,Z6382,Z2246,Z2246⟩,⟨Z3319,(R Z7557 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4794,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5428,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z6717,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R (R Z7768 u28 28) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,Z4865,Z802,Z802⟩,⟨Z1732,Z5548,Z1732,Z1732⟩,⟨(R Z2608 u116 116),(R Z6841 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z4969 u78 78),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5806,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2854 117),(R (R Z7031 u108 108) u111 111),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z440,Z4243,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5206,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6110,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R (R Z7290 u111 111) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z583,Z4646,Z583,Z583⟩,⟨Z1487,Z5364,Z1487,Z1487⟩,⟨Z2339,Z6490,Z2339,Z2339⟩,⟨Z3378,(R Z7646 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4887,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),Z5708,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2656,Z6892,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),Z3955,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R Z5010 u78 78),Z1076,Z1076⟩,⟨Z1975,Z5836,Z1975,Z1975⟩,⟨Z2888,(R Z7107 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z482,Z4291,Z482,Z482⟩,⟨Z1352,Z5268,Z1352,Z1352⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z7373 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z638,(R Z4734 u78 78),Z638,Z638⟩,⟨Z1571,Z5382,Z1571,Z1571⟩,⟨Z2407,(R (R Z6562 u28 28) u116 116),Z2407,Z2407⟩,⟨Z3437,(R (R Z7696 u28 28) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,(R Z4927 u78 78),Z899,Z899⟩,⟨(R u100 Z1799 100),Z5756,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6928 u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4058 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5028 u78 78),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R (R Z7167 u108 108) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z523,Z4362,Z523,Z523⟩,⟨Z1384,Z5297,Z1384,Z1384⟩,⟨Z2212,Z6314,Z2212,Z2212⟩,⟨(R u126 Z3291 126),(R Z7501 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u30 Z669 30),Z4774,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1592,Z5401,Z1592,Z1592⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6674 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,(R (R Z7755 u28 28) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R Z940 u20 20),(R Z4946 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1894 u53 53),Z5780,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6988 u88 88) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4111 u78 78),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1186,(R Z5048 u78 78),Z1186,Z1186⟩,⟨(R u100 Z2067 100),Z6006,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3019 57),(R (R Z7246 u88 88) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z550,Z4570,Z550,Z550⟩,⟨(R u96 Z1427 96),Z5321,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2254,Z6398,Z2254,Z2254⟩,⟨Z3326,(R (R Z7578 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4807,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5472,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7819 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4869,Z811,Z811⟩,⟨(R Z1736 u36 36),Z5554,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2613,(R Z6852 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z286,Z3862,Z286,Z286⟩,⟨Z1023,(R Z4973 u78 78),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z5815,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,(R Z7043 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z453,Z4255,Z453,Z453⟩,⟨Z1282,Z5228,Z1282,Z1282⟩,⟨(R u121 Z2123 121),(R Z6126 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3069,(R Z7322 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R Z594 u108 108),Z4666,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5368,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z6510 u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R (R Z7650 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4892,Z864,Z864⟩,⟨Z1763,Z5723,Z1763,Z1763⟩,⟨(R Z2660 u116 116),Z6896,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3994,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5014 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7124 u88 88) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u78 78),Z4303,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1364 u28 28),Z5274,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2186 u108 108),Z6198,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z7393 u108 108) u116 116),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4740 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1578 u32 32),Z5387,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2413,(R Z6590 u111 111),Z2413,Z2413⟩,⟨Z3446,(R (R (R Z7728 u88 88) u108 108) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R Z4931 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1845 100),Z5761,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2757 117),(R Z6942 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4066 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5033 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7198 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,Z4390,Z531,Z531⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6334 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u126 Z3301 126),(R (R Z7518 u88 88) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4783,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1638 96),Z5406,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2502 u108 108) u111 111),(R (R Z6690 u108 108) u111 111),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3517,(R (R Z7760 u28 28) u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3800,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R Z4951 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,Z5788,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z6996 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4118 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R Z5055 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2072,(R Z6022 u116 116),Z2072,Z2072⟩,⟨(R u57 Z3029 57),(R (R Z7254 u28 28) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z557,Z4586,Z557,Z557⟩,⟨(R u96 Z1432 96),Z5326,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2264 u36 36),Z6418,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z758,Z4817,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R Z7837 u108 108) u111 111),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4874,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1741 100),Z5565,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2626,Z6884,Z2626,Z2626⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3868,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1051,(R Z4978 u78 78),Z1051,Z1051⟩,⟨Z1957,Z5820,Z1957,Z1957⟩,⟨(R u117 Z2863 117),(R Z7064 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z461,Z4274,Z461,Z461⟩,⟨(R (R Z1312 u28 28) u58 58),Z5233,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7343 u28 28) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),Z4683,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5373,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),(R (R Z6526 u88 88) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z7674 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z4897,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1789 u36 36),Z5740,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2664 u116 116),Z6900,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4027,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1099 u54 54),(R Z5019 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u88 88) u116 116),(R (R Z7133 u28 28) u108 108),(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z493,Z4311,Z493,Z493⟩,⟨Z1372,Z5279,Z1372,Z1372⟩,⟨Z2194,(R Z6250 u88 88),Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7440 u88 88) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4744 u78 78),Z653,Z653⟩,⟨(R u96 Z1583 96),Z5391,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,(R Z6618 u111 111),Z2454,Z2454⟩,⟨Z3458,(R (R Z7739 u28 28) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R Z4936 u78 78),Z908,Z908⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5769,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4082 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5037 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),Z5974,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4419,Z540,Z540⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6358 u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4790,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5411,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R Z2506 u108 108),(R Z6710 u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3524,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3825,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z952 84),(R Z4957 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1911 117),Z5793,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2830,(R Z7005 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),Z4210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5197,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z6054,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z7273,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4602,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5332,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2295,(R Z6438 u111 111),Z2295,Z2295⟩,⟨Z3353,(R (R Z7595 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z779 u32 32),Z4852,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1701 65),Z5502,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3608,(R (R (R Z7849 u108 108) u111 111) u116 116),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4861,Z791,Z791⟩,⟨Z1720,Z5542,Z1720,Z1720⟩,⟨(R (R Z2586 u54 54) u58 58),Z6794,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u84 Z1010 84),(R Z4964 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R Z2851 u53 53),(R Z7024 u111 111),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4227,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),(R Z6086 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R (R Z7287 u108 108) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z577,Z4630,Z577,Z577⟩,⟨(R Z1473 u61 61),Z5338,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6474,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,(R Z7635 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4883,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1751 100),Z5575,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2651,Z6889,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1064 117),(R Z5006 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨Z2878,(R Z7085 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z476,Z4283,Z476,Z476⟩,⟨(R Z1339 u94 94),Z5265,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2160 u58 58),(R Z6162 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7359 u28 28) u111 111),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z621,Z4721,Z621,Z621⟩,⟨Z1566,Z5379,Z1566,Z1566⟩,⟨Z2402,(R Z6550 u28 28),Z2402,Z2402⟩,⟨Z3427,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z4922 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1794 100),Z5753,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2677,(R Z6922 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),(R Z4053 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5024 u78 78),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2007 71),Z5856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7484 u108 108) u116 116),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4750 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 Z1589 96),Z5397,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6650,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3491,(R (R Z7752 u28 28) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z4943 u78 78),Z932,Z932⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5776,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6980 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4099 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5044 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2061 100),Z5994,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7236 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,Z4562,Z546,Z546⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨Z2248,(R Z6386 u108 108),Z2248,Z2248⟩,⟨Z3321,(R (R Z7562 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4796,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5465,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6719,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R Z7787 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z803 96),Z4866,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1733 u36 36),Z5549,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2610 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4970 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1946 u46 46),Z5809,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2855 117),(R (R Z7032 u108 108) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z447,Z4246,Z447,Z447⟩,⟨(R u121 Z1277 121),Z5207,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z7292 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z584,Z4651,Z584,Z584⟩,⟨Z1490,Z5365,Z1490,Z1490⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z6494 u28 28) u88 88),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3380,(R Z7647 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z4888,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨Z2657,Z6893,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),Z3967,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,(R Z5011 u78 78),Z1077,Z1077⟩,⟨Z1976,Z5837,Z1976,Z1976⟩,⟨Z2897,(R Z7108 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z486,Z4294,Z486,Z486⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u126 Z3204 126),(R Z7384 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z641,(R Z4735 u78 78),Z641,Z641⟩,⟨Z1572,Z5383,Z1572,Z1572⟩,⟨Z2408,(R Z6566 u28 28),Z2408,Z2408⟩,⟨Z3439,(R (R Z7714 u88 88) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R Z4928 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,Z5758,Z1805,Z1805⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6930 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4059 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5029 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5867,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z525,Z4367,Z525,Z525⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨Z2213,Z6318,Z2213,Z2213⟩,⟨(R u126 Z3292 126),(R Z7508 u108 108),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4775,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1594,Z5402,Z1594,Z1594⟩,⟨Z2495,(R Z6678 u111 111),Z2495,Z2495⟩,⟨Z3503,(R (R Z7756 u28 28) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),(R Z4947 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1897 u53 53),Z5781,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2809 126),(R (R Z6990 u88 88) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R Z4114 u78 78),Z387,Z387⟩,⟨Z1198,(R Z5049 u78 78),Z1198,Z1198⟩,⟨(R u100 Z2068 100),Z6010,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3020 57),(R Z7251 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨(R u84 Z1428 84),Z5322,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,(R Z6406 u88 88),Z2255,Z2255⟩,⟨Z3328,(R Z7588 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z4808,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5478,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6744 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7823 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4870,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u36 36),Z5557,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2619,(R Z6866 u111 111),Z2619,Z2619⟩⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,⟨Z1044,(R Z4974 u78 78),Z1044,Z1044⟩,⟨Z1951,Z5816,Z1951,Z1951⟩,⟨Z2859,(R Z7049 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z456,Z4258,Z456,Z456⟩,⟨Z1288,Z5229,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z6130 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7328 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z595 u108 108),Z4667,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5370,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6514 u88 88),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3386,(R Z7651 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z4893,Z871,Z871⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z6897 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1087 30),(R Z5015 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1986 7),Z5842,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2925 u116 116),(R (R Z7126 u88 88) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z490,Z4306,Z490,Z490⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,⟨Z3211,(R Z7413 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4741 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u96 Z1580 96),Z5388,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2423,(R Z6594 u116 116),Z2423,Z2423⟩,⟨Z3447,(R (R Z7729 u88 88) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z4932 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1848 100),Z5763,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2758 117),Z6950,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4067 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5034 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z5958,Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z7200 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z532,Z4399,Z532,Z532⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6338 u111 111),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u126 Z3302 126),(R (R Z7520 u88 88) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4785,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1639 96),Z5407,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z6694 u108 108) u116 116),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3519,(R (R Z7761 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3818,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z4952 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u117 Z1903 117),Z5789,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2816 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4119 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5056 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2073 100),Z6026,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3030 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z559,Z4590,Z559,Z559⟩,⟨(R u96 Z1433 96),Z5329,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2266 u36 36),Z6422,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z771,Z4819,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5496,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6760 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R Z7839 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4875,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,Z5566,Z1743,Z1743⟩,⟨Z2629,Z6885,Z2629,Z2629⟩⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u117 Z1053 117),(R Z5002 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,⟨(R u117 Z2864 117),(R Z7072 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z462,Z4275,Z462,Z462⟩,⟨Z1322,Z5258,Z1322,Z1322⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7349 u88 88) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5374,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2386 126),(R Z6530 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R Z7678 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z4901,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1790 u36 36),Z5741,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2665,(R Z6907 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z4031,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5020 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R (R Z7134 u28 28) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,Z4314,Z503,Z503⟩,⟨Z1373,Z5280,Z1373,Z1373⟩,⟨Z2196,(R Z6254 u28 28),Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7450 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4745 u78 78),Z654,Z654⟩,⟨(R u96 Z1584 96),Z5392,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2459,(R Z6622 u116 116),Z2459,Z2459⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z4937 u78 78),Z909,Z909⟩,⟨(R (R u100 Z1866 100) u108 108),Z5771,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6965,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4086 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5039 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u36 36),Z5978,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),(R Z7223 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z541,Z4535,Z541,Z541⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z6370,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7530 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4791,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5415,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3528,(R (R Z7765 u28 28) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z4959 u78 78),Z969,Z969⟩,⟨(R u117 Z1914 117),Z5794,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2833,(R Z7012 u108 108),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5198,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2080,(R Z6058 u88 88),Z2080,Z2080⟩,⟨(R u57 Z3034 57),(R Z7274 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4603,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5333,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2310,(R Z6442 u116 116),Z2310,Z2310⟩,⟨Z3355,(R Z7596 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z780,Z4853,Z780,Z780⟩,⟨(R u65 Z1703 65),Z5506,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6775 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R (R Z7851 u108 108) u116 116),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z794 96),Z4862,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1729,Z5544,Z1729,Z1729⟩,⟨Z2605,(R Z6795 u88 88),Z2605,Z2605⟩⟩,⟨⟨Z267,Z3835,Z267,Z267⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4965 u78 78),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1931,Z5804,Z1931,Z1931⟩,⟨(R u117 Z2852 117),(R Z7025 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4231,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5203,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6094 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),(R (R Z7288 u108 108) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z578,Z4631,Z578,Z578⟩,⟨Z1484,Z5339,Z1484,Z1484⟩,⟨(R Z2321 u61 61),(R Z6478 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3375,(R (R Z7639 u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4884,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1752 100),Z5576,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2652,(R Z6890 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1067 117),(R Z5007 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5831,Z1973,Z1973⟩,⟨Z2884,(R Z7091 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z480,Z4286,Z480,Z480⟩,⟨(R Z1340 u94 94),Z5266,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6166,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z4727,Z625,Z625⟩,⟨Z1568,Z5380,Z1568,Z1568⟩,⟨Z2404,(R (R Z6554 u28 28) u108 108),Z2404,Z2404⟩,⟨Z3428,(R (R (R Z7694 u28 28) u88 88) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z4923 u78 78),Z895,Z895⟩,⟨(R u100 Z1796 100),Z5754,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6924,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4055 u78 78),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1127 u94 94),(R Z5026 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z5860,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7159 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1379,Z5295,Z1379,Z1379⟩,⟨Z2207,Z6298,Z2207,Z2207⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7485 u108 108),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z663,Z4768,Z663,Z663⟩,⟨Z1590,Z5398,Z1590,Z1590⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6658 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z4944 u78 78),Z935,Z935⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6982 u28 28) u88 88),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4102 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5045 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2062 100),Z5998,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7238 u28 28) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z547,Z4563,Z547,Z547⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5318,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2249,(R Z6390 u111 111),Z2249,Z2249⟩,⟨Z3322,(R Z7563 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),Z4797,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6720 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R (R Z7792 u108 108) u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z804 96),Z4867,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1734 u36 36),Z5550,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,(R (R Z6845 u28 28) u111 111),Z2611,Z2611⟩⟩,⟨⟨Z271,Z3860,Z271,Z271⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z4971 u78 78),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5810,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2856,(R Z7033 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z450,Z4251,Z450,Z450⟩,⟨(R u121 Z1279 121),Z5211,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7299,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z586,Z4655,Z586,Z586⟩,⟨(R (R Z1495 u94 94) u125 125),Z5366,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6502 u88 88),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3382,(R (R Z7648 u28 28) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R u65 Z856 65),Z4889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨Z2658,Z6894,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1078 30),(R Z5012 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7114 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4295,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R Z6190 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3205 126),(R Z7388 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,(R Z4736 u78 78),Z644,Z644⟩,⟨(R Z1574 u32 32),Z5384,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2409,Z6570,Z2409,Z2409⟩,⟨Z3441,(R (R Z7719 u88 88) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4929 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1808,Z5759,Z1808,Z1808⟩,⟨(R u117 Z2749 117),Z6931,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4062 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5030 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7169 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z526,Z4382,Z526,Z526⟩,⟨Z1386,Z5300,Z1386,Z1386⟩,⟨Z2230,Z6326,Z2230,Z2230⟩,⟨(R u126 Z3293 126),(R Z7510 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z705,Z4777,Z705,Z705⟩,⟨Z1595,Z5403,Z1595,Z1595⟩,⟨Z2500,(R Z6682 u116 116),Z2500,Z2500⟩,⟨Z3505,(R (R Z7757 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3795,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z943,(R Z4949 u78 78),Z943,Z943⟩,⟨Z1899,Z5782,Z1899,Z1899⟩,⟨(R u126 Z2812 126),(R Z6993 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4115 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5050 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2069 100),(R Z6014 u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3021 57),(R Z7252 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,Z4579,Z553,Z553⟩,⟨(R u84 Z1429 84),Z5324,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3335,(R Z7589 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4811,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6746 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R (R Z7827 u108 108) u111 111),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4871,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1739 100),Z5560,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2620,(R (R Z6878 u108 108) u111 111),Z2620,Z2620⟩⟩,⟨⟨Z292,Z3864,Z292,Z292⟩,⟨(R Z1046 u53 53),(R Z4976 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,Z5817,Z1954,Z1954⟩,⟨Z2860,(R Z7050 u111 111),Z2860,Z2860⟩⟩,⟨⟨Z459,Z4259,Z459,Z459⟩,⟨(R u30 Z1293 30),Z5230,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7333 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4670,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5371,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2377 126),(R (R Z6518 u88 88) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7663 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z4895,Z873,Z873⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6898 u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4011,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5016 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5844,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z7131 u28 28),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R Z491 u78 78),Z4307,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R Z6218 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3231,(R Z7424 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4742 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u96 Z1581 96),Z5389,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2426,Z6610,Z2426,Z2426⟩,⟨Z3452,(R Z7734 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨(R u84 Z906 84),(R Z4934 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1851 100),Z5767,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2761 117),(R Z6955 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4078 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5035 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,Z5962,Z2045,Z2045⟩,⟨(R u121 Z2957 121),(R Z7211 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4403,Z535,Z535⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6342 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7527 u28 28) u108 108),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4788,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1642 96),Z5409,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2504 u111 111),(R Z6698 u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3521,(R Z7762 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3823,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z948 84),(R Z4955 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1905 117),Z5790,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2818 126),(R (R Z6998 u28 28) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5193,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u100 Z2074 100),Z6030,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3031 57),(R Z7256 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z561,Z4594,Z561,Z561⟩,⟨(R u84 Z1434 84),Z5330,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2267 u36 36),Z6430,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3351,(R (R Z7593 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z773,Z4824,Z773,Z773⟩,⟨(R u65 Z1698 65),Z5498,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6761 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R (R Z7844 u108 108) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4876,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5570,Z1746,Z1746⟩,⟨Z2632,Z6886,Z2632,Z2632⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3880,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1054,(R Z5003 u78 78),Z1054,Z1054⟩,⟨Z1965,Z5823,Z1965,Z1965⟩,⟨(R u117 Z2865 117),(R Z7078 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z465,Z4278,Z465,Z465⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨Z2151,Z6150,Z2151,Z2151⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7356 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z609,Z4699,Z609,Z609⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5375,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2388 126),(R Z6538 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R (R Z7683 u108 108) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z4902,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,Z5744,Z1791,Z1791⟩,⟨Z2667,(R Z6913 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),Z4039,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5021 u78 78),Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z5852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,Z4315,Z509,Z509⟩,⟨Z1375,Z5283,Z1375,Z1375⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨Z3255,(R (R Z7451 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u30 Z655 30),(R Z4746 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1585 96),Z5394,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2461,Z6626,Z2461,Z2461⟩,⟨Z3471,(R Z7743 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R Z4938 u78 78),Z910,Z910⟩,⟨(R (R u100 Z1867 100) u116 116),Z5772,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6967 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4093 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5040 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u36 36),Z5982,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7228 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z543,Z4546,Z543,Z543⟩,⟨(R u96 Z1421 96),Z5312,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2243,Z6374,Z2243,Z2243⟩,⟨Z3317,(R Z7548 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4792,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5416,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u57 Z2509 57),Z6715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R (R (R Z7766 u28 28) u111 111) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z4960 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1919 u69 69),Z5796,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2834,Z7016,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z424 65),Z4215,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),Z5199,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,(R Z6062 u28 28),Z2083,Z2083⟩,⟨(R u121 Z3045 121),(R Z7275 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z573,Z4614,Z573,Z573⟩,⟨(R u84 Z1440 84),Z5334,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,(R Z7615 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z783 u32 32),Z4857,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1704 65),Z5507,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),Z4863,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1731,Z5545,Z1731,Z1731⟩,⟨(R Z2607 u116 116),(R Z6808 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z4968 u78 78),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1937,Z5805,Z1937,Z1937⟩,⟨(R u117 Z2853 117),(R Z7027 u108 108),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z436,Z4235,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5205,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),Z6102,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3056 121),(R Z7289 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z580,Z4642,Z580,Z580⟩,⟨Z1485,Z5363,Z1485,Z1485⟩,⟨Z2330,(R Z6486 u116 116),Z2330,Z2330⟩,⟨Z3376,(R (R Z7641 u88 88) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4886,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),Z5584,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),(R Z3899 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1070 u69 69),(R Z5009 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1974,Z5835,Z1974,Z1974⟩,⟨Z2885,(R Z7097 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z481,Z4287,Z481,Z481⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),Z6174,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3201 126),(R Z7361 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z637,Z4730,Z637,Z637⟩,⟨Z1569,Z5381,Z1569,Z1569⟩,⟨Z2406,(R (R Z6558 u28 28) u111 111),Z2406,Z2406⟩,⟨Z3430,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z4926 u78 78),Z897,Z897⟩,⟨(R u100 Z1797 100),Z5755,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6926,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z334,(R Z4057 u78 78),Z334,Z334⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5027 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2013 71),Z5861,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7163 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z522,Z4359,Z522,Z522⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨Z2210,(R Z6306 u88 88),Z2210,Z2210⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7491 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u30 Z664 30),Z4773,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1591,Z5400,Z1591,Z1591⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6666 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R Z4945 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6983 u88 88),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4103 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5046 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z6002,Z2064,Z2064⟩,⟨Z3018,(R (R Z7244 u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4567,Z548,Z548⟩,⟨(R u96 Z1426 96),Z5320,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2252,(R Z6394 u116 116),Z2252,Z2252⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z4798,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5468,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6727 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,(R Z7804 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u78 78),Z4868,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1735 u36 36),Z5552,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2612 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z4972 u78 78),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5814,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,Z7038,Z2857,Z2857⟩⟩,⟨⟨Z452,Z4254,Z452,Z452⟩,⟨(R u121 Z1280 121),Z5221,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z7303 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z589,Z4663,Z589,Z589⟩,⟨(R (R Z1496 u94 94) u125 125),Z5367,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6506 u88 88),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3384,(R (R Z7649 u28 28) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z4891,Z859,Z859⟩,⟨Z1757,Z5718,Z1757,Z1757⟩,⟨Z2659,Z6895,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5013 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5840,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7118 u28 28) u88 88),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4302,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2185 u108 108),(R Z6194 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3207 126),(R (R Z7392 u108 108) u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4737 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1577 u32 32),Z5385,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2411,(R Z6586 u108 108),Z2411,Z2411⟩,⟨Z3443,(R (R Z7723 u88 88) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z4930 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,Z5760,Z1817,Z1817⟩,⟨(R u117 Z2755 117),Z6938,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4065 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5031 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2024 u111 111),Z5872,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z529,Z4386,Z529,Z529⟩,⟨Z1387,Z5301,Z1387,Z1387⟩,⟨Z2235,Z6330,Z2235,Z2235⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7513 u88 88),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4782,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1605,Z5405,Z1605,Z1605⟩,⟨(R (R Z2501 u108 108) u111 111),Z6686,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3506,(R (R Z7759 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3799,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z944 84),(R Z4950 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1900 117),Z5786,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2813 126),(R Z6995 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4117 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5054 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,(R Z6018 u111 111),Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R (R Z7253 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,Z4582,Z555,Z555⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5325,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z754 u111 111),Z4816,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1692 65),Z5488,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7833 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4873,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1740 100),Z5564,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2623,(R (R Z6879 u108 108) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3866,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R Z1049 u53 53),(R Z4977 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨(R u117 Z2862 117),(R Z7058 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z460,Z4270,Z460,Z460⟩,⟨(R u30 Z1305 30),Z5232,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7339 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),Z4675,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5372,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2380 126),(R (R Z6522 u88 88) u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7669 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z4896,Z882,Z882⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2663 u116 116),(R Z6899 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4014,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1093 30),(R Z5018 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1990 7),Z5846,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u88 88),(R Z7132 u28 28),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R Z492 u78 78),Z4310,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1370,Z5278,Z1370,Z1370⟩,⟨Z2189,(R Z6226 u116 116),Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7430 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4743 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1582 96),Z5390,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2427,(R Z6614 u108 108),Z2427,Z2427⟩,⟨Z3455,(R (R Z7737 u28 28) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z907,(R Z4935 u78 78),Z907,Z907⟩,⟨(R u100 Z1857 100),Z5768,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2764 117),(R Z6957 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4079 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5036 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,Z5970,Z2050,Z2050⟩,⟨(R u121 Z2961 121),(R Z7213 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4414,Z538,Z538⟩,⟨Z1391,Z5306,Z1391,Z1391⟩,⟨(R Z2239 u108 108),Z6354,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3304 126),(R (R Z7528 u28 28) u111 111),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4789,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5410,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z6702 u111 111) u116 116),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3522,(R (R (R Z7763 u28 28) u108 108) u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3824,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z950 84),(R Z4956 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1909 117),Z5791,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨(R u100 Z2075 100),Z6046,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3032 57),(R Z7263 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u84 Z1435 84),Z5331,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2268 u36 36),(R Z6434 u108 108),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3352,(R (R Z7594 u28 28) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z776,Z4850,Z776,Z776⟩,⟨(R u65 Z1700 65),Z5500,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6762 u116 116),Z2560,Z2560⟩,⟨Z3606,(R Z7845 u108 108),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4881,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),Z5572,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2634,Z6887,Z2634,Z2634⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3881,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u117 Z1056 117),(R Z5004 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,Z5825,Z1968,Z1968⟩,⟨(R u117 Z2866 117),Z7083,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z469,Z4279,Z469,Z469⟩,⟨(R Z1336 u94 94),Z5262,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6154 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u108 108),(R Z7357 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5376,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6542 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R Z7684 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4903,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1792 100),Z5745,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5022 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1996 7),Z5854,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z7136 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4334,Z514,Z514⟩,⟨Z1376,Z5284,Z1376,Z1376⟩,⟨Z2200,(R Z6278 u108 108),Z2200,Z2200⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7475 u108 108),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z657,(R Z4748 u78 78),Z657,Z657⟩,⟨(R u96 Z1586 96),Z5395,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2463,(R Z6638 u108 108),Z2463,Z2463⟩,⟨Z3472,(R (R Z7746 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R Z4941 u78 78),Z915,Z915⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5773,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4094 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5041 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),(R Z5986 u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7229,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z544,Z4554,Z544,Z544⟩,⟨(R u84 Z1422 84),Z5313,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2245,Z6378,Z2245,Z2245⟩,⟨Z3318,(R Z7553 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4793,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5417,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u57 Z2515 57),Z6716,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R (R Z7767 u28 28) u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z4961 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨(R Z2848 u53 53),(R Z7018 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4219,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5200,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z7279 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,Z4618,Z574,Z574⟩,⟨Z1447,Z5335,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6450 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,(R Z7623 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z784 u32 32),Z4859,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1706,Z5532,Z1706,Z1706⟩,⟨(R Z2584 u58 58),(R Z6789 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33259 ok33259)
