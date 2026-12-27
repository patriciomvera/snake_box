import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s13330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 891813890416492552) (lf 90117) (lf 90117)) (lf 11437512784544503578662) (lf 3195139) (lf 810733699129049116)) (node (lf 1433759) (lf 44535120453701) (lf 3457381) (lf 819749697698054188)) (node (lf 14966579355) (lf 1108003719927611542) (lf 100064886882358) (lf 1053942375476887606)) (node (lf 58827831877675) (lf 1892581) (lf 8633778871607937433624) (lf 8053801024))) (node (node (node (lf 1597603) (lf 882806692101259286) (lf 1597603) (lf 1597603)) (lf 1414162721943142426) (lf 3490073) (lf 8633913981795782049820)) (node (lf 14161207443) (lf 128656686538890) (lf 3424633) (lf 1035922479141044268)) (node (lf 88521290481808) (lf 745501) (lf 6040322059) (lf 8634040096878999814198)) (node (lf 1351106279510458380) (lf 62129856929871) (lf 837753099614896152) (lf 117654187327564))) (node (node (node (lf 1122439) (lf 738678305724858400) (lf 1122439) (lf 1122439)) (lf 175926222913568) (lf 3391797) (lf 1035913683047907356)) (node (lf 118209782145171) (lf 62127843434569) (lf 963853892201398296) (lf 98962086821940)) (node (lf 55528894275589) (lf 1859683) (lf 8053686283) (lf 900822186498523194)) (node (lf 1450033) (lf 811059) (lf 83569326784536) (lf 125351842578508))) (node (node (node (lf 1663115) (lf 936845485422542896) (lf 1663115) (lf 1663115)) (lf 15369543875) (lf 3178821) (lf 1026906484464451612)) (node (lf 102815008792731) (lf 1728709) (lf 94563100622859) (lf 8486466143189543338036)) (node (lf 88859811120685952352403462) (lf 195719848542276) (lf 9060679776) (lf 1053944574500405306)) (node (lf 12148170915) (lf 2023655) (lf 1035911484024815640) (lf 7516979290)))) (node (node (node (node (lf 548875) (lf 7674737322161552801800) (lf 548875) (lf 548875)) (lf 9076653869361651925158) (lf 3514795) (lf 810733702350274588)) (node (lf 3288473609) (lf 44535120453641) (lf 3441003) (lf 94564040310828)) (node (lf 35736342749209) (lf 53332287348761) (lf 100064887046198) (lf 8633977046484216512566)) (node (lf 90068884478223274941366282) (lf 1925227) (lf 810731500911099928) (lf 7516979264))) (node (node (node (lf 9463472261) (lf 891795195497594902) (lf 9463472261) (lf 9463472261)) (lf 102816283967642) (lf 3162407) (lf 85767947288604)) (node (lf 1482899) (lf 5436448843) (lf 3539321) (lf 1026915279752134700)) (node (lf 3422855203) (lf 1826911) (lf 109960223260744) (lf 1053942375477100598)) (node (lf 792728653582860428) (lf 13503521126143398363182) (lf 83569326686232) (lf 6443188300))) (node (node (node (lf 9739988966106397196292) (lf 891800693055733792) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 13624713411) (lf 3359031) (lf 8412679153700431380508)) (node (lf 7896026202252887867526) (lf 62128917192777) (lf 1053925885017407512) (lf 900818887963639860)) (node (lf 15369281699) (lf 15504023779) (lf 117656804851798) (lf 1035930175722324026)) (node (lf 62126769446929) (lf 2023635) (lf 83570400526360) (lf 117654187360342))) (node (node (node (lf 253963) (lf 114361558040656) (lf 253963) (lf 253963)) (lf 1630279) (lf 3342663) (lf 7379508371979579588652)) (node (lf 2214830107) (lf 48934106488855) (lf 94564442800139) (lf 1053941275965472820)) (node (lf 127005875298467) (lf 15369789637) (lf 128651921129578) (lf 117653516156992)) (node (lf 12282388627) (lf 16577781943) (lf 8634103130781108699160) (lf 125352379449434)))) (node (node (node (node (lf 1204357) (lf 7453178237092054122508) (lf 1204357) (lf 1204357)) (lf 12416639157) (lf 3293449) (lf 819740900128636956)) (node (lf 9731940489) (lf 12101460473106039095364) (lf 3457393) (lf 94564040409132)) (node (lf 35736342732825) (lf 66526963769417) (lf 100063074762763) (lf 1026920777310109750)) (node (lf 6862972516324592599178) (lf 1630361895557480490) (lf 8412526029114077249560) (lf 109957203198024))) (node (node (node (lf 1351813) (lf 6272640667264605274138) (lf 1351813) (lf 1351813)) (lf 35738356211759) (lf 3326247) (lf 1053928081825726492)) (node (lf 1286277) (lf 7449747535) (lf 3383707) (lf 7896026217641687826484)) (node (lf 12013838499) (lf 122609909481630) (lf 9328918604) (lf 1035927976699232310)) (node (lf 3288719403) (lf 16040911023) (lf 7896107267041817853976) (lf 7516930124))) (node (node (node (lf 1138699) (lf 936838888352776228) (lf 1138699) (lf 1138699)) (lf 14161600707) (lf 3277119) (lf 1053928081825939484)) (node (lf 48930482233367) (lf 14027391120) (lf 819740903416971292) (lf 98962489573428)) (node (lf 15369412773) (lf 15772475619) (lf 126450683035659) (lf 963872581281824826)) (node (lf 1466419) (lf 1728691) (lf 8486466127796380549144) (lf 117655261151318))) (node (node (node (lf 1187979) (lf 8191291226307494019142) (lf 1187979) (lf 1187979)) (lf 98531217821735768159698950) (lf 3359063) (lf 8486313016404165951532)) (node (lf 2214846487) (lf 103367511432038939215151174) (lf 98961147199499) (lf 8486529193584326639668)) (node (lf 12416589989) (lf 1892455) (lf 6862891440528599253016) (lf 7516815424)) (node (lf 1482805) (lf 206716307161176) (lf 7379472334386467536924) (lf 128650914381920)))) (node (node (node (node (lf 1335435) (lf 738672808166719510) (lf 1335435) (lf 1335435)) (lf 101717040857240) (lf 3293455) (lf 7896044218846057807900)) (node (lf 1812127763) (lf 1663051) (lf 3391859) (lf 8486466138791496826924)) (node (lf 53328528744465) (lf 6376087635) (lf 102263910301754) (lf 963870381855916086)) (node (lf 8633913991695749628042) (lf 130857655943338) (lf 819738701105381400) (lf 109959216578632))) (node (node (node (lf 73735) (lf 7305676349792728727578) (lf 73735) (lf 73735)) (lf 12819292335) (lf 3440941) (lf 963856087936237596)) (node (lf 47832447000599) (lf 13893198023) (lf 774702701744422923) (lf 837768492777685044)) (node (lf 15235113123) (lf 6510288977) (lf 126450682920971) (lf 8634103147273783115830)) (node (lf 7449600047) (lf 202317723467824) (lf 8633977029991542095896) (lf 128649974775884))) (node (node (node (lf 614411) (lf 936839987864404006) (lf 614411) (lf 614411)) (lf 1613893) (lf 3440961) (lf 1053928081825988636)) (node (lf 12416393367) (lf 1728707) (lf 810742494416699403) (lf 98963563315252)) (node (lf 56628540137507) (lf 15772442787) (lf 126452897726560) (lf 102262098313274)) (node (lf 3691405347) (lf 8121147447) (lf 1035911484024766488) (lf 1053959968065929302))) (node (node (lf 1695889) (lf 7896134315035445444742) (lf 3440993) (lf 7896026213243641315372)) (node (lf 6375858207) (lf 122609976533143) (lf 98965106982964) (lf 8412553067204515938358)) (node (lf 1515697) (lf 13208400238163494748198) (lf 702645110793535512) (lf 6443188288)) (node (lf 20669964324) (lf 1958079) (lf 8412490002516081475612) (lf 720650713075810312))))) (node (node (node (node (node (lf 155653) (lf 936849886690279432) (lf 155653) (lf 155653)) (lf 11437512784544503578646) (lf 3318163) (lf 7379508363183486566428)) (node (lf 1695919) (lf 48933166964805) (lf 3539301) (lf 837764094731173932)) (node (lf 12819095703) (lf 1108007568553853078) (lf 963870381587218443) (lf 100063074844726)) (node (lf 58827831894059) (lf 1892553) (lf 702645112269930520) (lf 125351037239360))) (node (node (node (lf 7158066364012550996100) (lf 101165136805910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 104466155454634) (lf 3277083) (lf 837755300114546716)) (node (lf 14161240211) (lf 128656485138570) (lf 3449251) (lf 1053936877918961708)) (node (lf 88521156264080) (lf 794701) (lf 9060483136) (lf 963870383332311094)) (node (lf 1351104630041640972) (lf 62129856897103) (lf 8486340027006813945880) (lf 1026938369496236108))) (node (node (node (lf 1237127) (lf 747685504979615776) (lf 1237127) (lf 1237127)) (lf 4765294659) (lf 3424565) (lf 85769423781916)) (node (lf 118209782210711) (lf 53331750395977) (lf 83571944194072) (lf 1026919677798383668)) (node (lf 10773132750418740527108) (lf 6913040483) (lf 117656804655190) (lf 963872580610654266)) (node (lf 62126769446959) (lf 679987) (lf 1026904284635693080) (lf 126451354222668))) (node (node (node (lf 95118293049477) (lf 936857586492899398) (lf 95118293049477) (lf 95118293049477)) (lf 15369576645) (lf 3227973) (lf 8634112140179386712092)) (node (lf 102814874558611) (lf 1720516) (lf 94567328743468) (lf 963869283820683316)) (node (lf 12282290339) (lf 195719848542244) (lf 1053967664244621323) (lf 102262098362426)) (node (lf 12148170899) (lf 2023639) (lf 1053925882802733080) (lf 8053850202)))) (node (node (node (node (lf 548899) (lf 891787498916200456) (lf 548899) (lf 548899)) (lf 9076626847213796245654) (lf 3547567) (lf 7379517370382741323804)) (node (lf 5435957257) (lf 48933166964745) (lf 3285391) (lf 7896107278036934131756)) (node (lf 53328528793625) (lf 66526426882121) (lf 1026920777309929479) (lf 963870381587398710)) (node (lf 102815948431523) (lf 1630363545429098570) (lf 7896017195049270280216) (lf 1035953265466703936))) (node (node (node (lf 1155205) (lf 936831191771381782) (lf 1155205) (lf 1155205)) (lf 855786745484361882) (lf 3211559) (lf 85768349941788)) (node (lf 1286297) (lf 5167996997) (lf 3187075) (lf 1035922479141093420)) (node (lf 2886000675) (lf 53332690034775) (lf 9060433996) (lf 100063075057718)) (node (lf 96768634470540) (lf 16040943847) (lf 1035911484024553496) (lf 125351037190220))) (node (node (node (lf 9740205138888510980100) (lf 936836689329520672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 14161584323) (lf 3522871) (lf 8486466129995403804700)) (node (lf 7896026205551422750854) (lf 14027440328) (lf 83572212760600) (lf 900818889037381684)) (node (lf 12148121765) (lf 15772459235) (lf 9328918618) (lf 1053944574500241466)) (node (lf 11215908654132681342992) (lf 2023603) (lf 83570937397272) (lf 1053959967663145046))) (node (node (node (lf 385035) (lf 936853182003937342) (lf 385035) (lf 385035)) (lf 56630687899719) (lf 3457353) (lf 810742496027377708)) (node (lf 10805813389) (lf 47834326425623) (lf 94567328907308) (lf 98963563429940)) (node (lf 8486322024707295297670) (lf 125909316706469) (lf 128652189565034) (lf 6040420416)) (node (lf 12550824099) (lf 16577650871) (lf 8634112137980363456536) (lf 126451891093594)))) (node (node (node (node (lf 1335429) (lf 7453250294686092181516) (lf 1335429) (lf 1335429)) (lf 101717107974297) (lf 3162383) (lf 8486322014807327686684)) (node (lf 10805715085) (lf 12101460473106039078920) (lf 3482023) (lf 94564443062316)) (node (lf 53328528777241) (lf 53332287234073) (lf 100064887177270) (lf 1035927976699068470)) (node (lf 8633859947400709554314) (lf 131407411765419) (lf 8486313005409049673752) (lf 109957605851208))) (node (node (node (lf 1613957) (lf 7453232287984164061210) (lf 1613957) (lf 1613957)) (lf 35738356211743) (lf 3195179) (lf 85769423683612)) (node (lf 1482909) (lf 7449731147) (lf 9328754695) (lf 819754094268170292)) (node (lf 15235063971) (lf 53332690018385) (lf 125351037075467) (lf 1053942375477149750)) (node (lf 3288719399) (lf 62129856716849) (lf 900803494800850968) (lf 8053801036))) (node (node (node (lf 106507) (lf 7453250308979743342630) (lf 106507) (lf 106507)) (lf 15235342531) (lf 3309887) (lf 85769960767516)) (node (lf 1261056276323049494) (lf 1728595) (lf 85770967449628) (lf 1026919677798481972)) (node (lf 15369281669) (lf 15504007363) (lf 8053800971) (lf 102261024571450)) (node (lf 3691421747) (lf 135255098540210) (lf 8634040080386325397528) (lf 8486529212276024311894))) (node (node (node (lf 1187975) (lf 999913472794493008) (lf 1187975) (lf 1187975)) (lf 118210990497987) (lf 3391835) (lf 810742498443296812)) (node (lf 4228128799) (lf 103367511432038939215151126) (lf 98965375254580) (lf 1035926877858742324)) (node (lf 1450149) (lf 61029808136231) (lf 702645109048705048) (lf 117654187327552)) (node (lf 169328347856932) (lf 25233924184) (lf 774704902915325980) (lf 7305586267904576503816)))) (node (node (node (node (lf 1597579) (lf 747680007421476886) (lf 1597579) (lf 1597579)) (lf 1531963) (lf 3227927) (lf 837755298638151708)) (node (lf 3422740499) (lf 58829979623499) (lf 3252619) (lf 8634040091381441675308)) (node (lf 53330676293657) (lf 12765570287405265141786) (lf 1026922976333217803) (lf 963870382258569270)) (node (lf 1417261) (lf 129207784521898) (lf 819738701508034584) (lf 1026930672914923592))) (node (node (node (lf 188423) (lf 7453250302382673575962) (lf 188423) (lf 188423)) (lf 35738356162593) (lf 3457325) (lf 85767947386908)) (node (lf 84023517438318590189256710) (lf 16040714443) (lf 774702708119928856) (lf 837768493180338228)) (node (lf 8338730055520019054755) (lf 6510288929) (lf 128649974611979) (lf 1026920778115612726)) (node (lf 11745452199) (lf 974947) (lf 900803495874592792) (lf 7516979276))) (node (node (node (lf 1155211) (lf 882806693846089776) (lf 1155211) (lf 1155211)) (lf 55530505183301) (lf 3473729) (lf 85769423945756)) (node (lf 12416458905) (lf 1728659) (lf 819749693805658123) (lf 963869282344288308)) (node (lf 56628540203047) (lf 8634112179769926238370) (lf 128649974775819) (lf 102262635184186)) (node (lf 3691405331) (lf 7986798679) (lf 1053925882802683928) (lf 125351037239386))) (node (node (lf 1302667) (lf 8486430125394151096454) (lf 3514795) (lf 819749696221659180)) (node (lf 12819112095) (lf 1108007568553951430) (lf 1026919677798285323) (lf 100060658925622)) (node (lf 1515657) (lf 15504007367) (lf 702645111196188696) (lf 125351037190208)) (node (lf 101167217918116) (lf 16040845503) (lf 8486276978811053899804) (lf 7305658325498614562824))))) (node (node (node (node (node (lf 155659) (lf 101164197281800) (lf 155659) (lf 155659)) (lf 101717107957911) (lf 3449251) (lf 810733699934355484)) (node (lf 7600842271574581133446) (lf 40136939708425) (lf 3457383) (lf 837764095133827116)) (node (lf 14966579351) (lf 53332287348809) (lf 100064618610742) (lf 900819986133090358)) (node (lf 58827831861283) (lf 1876169) (lf 7379472332187444281368) (lf 126450683084864))) (node (node (node (lf 2483101701) (lf 855766398478565398) (lf 2483101701) (lf 2483101701)) (lf 104466155454618) (lf 3195173) (lf 85767007764508)) (node (lf 1253523) (lf 1053955576127045770) (lf 3473785) (lf 94565516918828)) (node (lf 2617548835) (lf 794653) (lf 9329049664) (lf 100062001315894)) (node (lf 95119232770189) (lf 61030076833871) (lf 963853888912883736) (lf 1035945568885194828))) (node (node (node (lf 1368199) (lf 101165807894560) (lf 1368199) (lf 1368199)) (lf 5033730115) (lf 3473717) (lf 963856088204754972)) (node (lf 6715326495144419672198) (lf 62127843418185) (lf 1026904284635267083) (lf 1035926877187342388)) (node (lf 10773348923200854310916) (lf 7181475939) (lf 117654187327499) (lf 102260621803578)) (node (lf 35737416605713) (lf 1666396739890462770) (lf 1035911484024651800) (lf 126451891093580))) (node (node (node (lf 702640716170477700) (lf 108863999901766) (lf 702640716170477700) (lf 702640716170477700)) (lf 15369543813) (lf 3227975) (lf 1035913683719208988)) (node (lf 837756402512576650) (lf 52232775721031) (lf 963864884028997643) (lf 98962489688116)) (node (lf 15503515811) (lf 1603336999258325028) (lf 125351842578443) (lf 102262635233338)) (node (lf 12550856883) (lf 2023607) (lf 83570400690200) (lf 1035953265466703962)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936823495189987336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9076653869361651826838) (lf 3178761) (lf 819740899189112860)) (node (lf 5436088337) (lf 44535120437257) (lf 3309935) (lf 900814489514475564)) (node (lf 53330676293663) (lf 48934106505241) (lf 1026920777309929483) (lf 100061598548022)) (node (lf 129204227498147) (lf 1630363545429098538) (lf 810731501850624024) (lf 1053967664244621376))) (node (node (node (lf 11074117765) (lf 8191291199919214952470) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 3260711) (lf 1026906483658850332)) (node (lf 1253509) (lf 5436465223) (lf 3219847) (lf 1053936877919010860)) (node (lf 3422871587) (lf 12913153249393756454942) (lf 9328869452) (lf 100063611928630)) (node (lf 95119165653132) (lf 16040943823) (lf 1053925882802470936) (lf 126450683035724))) (node (node (node (lf 13490135177) (lf 7674737337554715590692) (lf 13490135177) (lf 13490135177)) (lf 15235326147) (lf 3359035) (lf 8634040082585348653084)) (node (lf 1253401) (lf 114912791167120) (lf 83571944390680) (lf 963869282075770932)) (node (lf 11611185285) (lf 15369789635) (lf 125351037190155) (lf 102262098198586)) (node (lf 11879702701) (lf 1859795) (lf 963853889181499416) (lf 1026938369496318038))) (node (node (node (lf 647179) (lf 936856480538820676) (lf 647179) (lf 647179)) (lf 56630687948871) (lf 3490121) (lf 7896017206044386557996)) (node (lf 87971467575436) (lf 52232641372183) (lf 819754091852234763) (lf 1026919677798645812)) (node (lf 11879637157) (lf 15369543845) (lf 6346382606463792283672) (lf 6443073600)) (node (lf 12550824083) (lf 206716307161176) (lf 1053925883205468184) (lf 128650377511002)))) (node (node (node (node (lf 1597573) (lf 7453178242589612261398) (lf 1597573) (lf 1597573)) (lf 12416639129) (lf 3244303) (lf 8633895967397272535068)) (node (lf 11879456909) (lf 13490512069) (lf 3539313) (lf 1026915279751970860)) (node (lf 53330676293661) (lf 66526963769369) (lf 963872580610506763) (lf 1053942375476985910)) (node (lf 8633913991695816810634) (lf 130857656139978) (lf 810731503327019032) (lf 963880277863219272))) (node (node (node (lf 13221798021) (lf 828755800259641370) (lf 13221798021) (lf 13221798021)) (lf 11732412989545260630046) (lf 3260715) (lf 900805692481929244)) (node (lf 1482885) (lf 6375989319) (lf 117656804573195) (lf 819754094670823476)) (node (lf 11476983971) (lf 53332690018337) (lf 125353654517836) (lf 100063075106870)) (node (lf 4228259887) (lf 202317723713616) (lf 8412616101106624823320) (lf 125351037239372))) (node (node (node (lf 221195) (lf 7674737338654227218470) (lf 221195) (lf 221195)) (lf 15235375299) (lf 3350935) (lf 1026906483659112476)) (node (lf 1261056275853262856) (lf 6107619411) (lf 1026906483658555403) (lf 1035926877187440692)) (node (lf 125906229502117) (lf 15504007331) (lf 125353386082400) (lf 1026922976333479994)) (node (lf 3959857203) (lf 8121147495) (lf 963853890657894424) (lf 8634103164865969160278))) (node (node (node (lf 1302673) (lf 1071971067906162768) (lf 1302673) (lf 1302673)) (lf 127008023060679) (lf 3211615) (lf 6863008545114027376684)) (node (lf 2080595991) (lf 103367511405016791359471638) (lf 963869282075574283) (lf 837769591349788726)) (node (lf 1515685) (lf 13208400242012121219142) (lf 702645109854011416) (lf 1035945568885194816)) (node (lf 20669964338) (lf 2023615) (lf 7895981168451274506268) (lf 675614716802023432)))) (node (node (node (node (lf 1335443) (lf 7453250300183650320406) (lf 1335443) (lf 1335443)) (lf 1414164371814629418) (lf 3277079) (lf 837755299040804892)) (node (lf 1237139) (lf 99739700883462732043010058) (lf 3375481) (lf 94564443177004)) (node (lf 88521290514584) (lf 794715) (lf 5100797963) (lf 8412679167994082541622)) (node (lf 26941055131685) (lf 1957999) (lf 8633895965198249279512) (lf 1053952272021405768))) (node (node (node (lf 319495) (lf 7674611231267590848538) (lf 319495) (lf 319495)) (lf 175926223028272) (lf 3211569) (lf 85768350040092)) (node (lf 84023517546408279781031942) (lf 14966972615) (lf 819738698689216523) (lf 98961147297844)) (node (lf 1351717) (lf 6510223393) (lf 9060614220) (lf 8634112154473037873206)) (node (lf 12819226795) (lf 974899) (lf 963853888912982040) (lf 8053850188))) (node (node (node (lf 1269899) (lf 891813893100847152) (lf 1269899) (lf 1269899)) (lf 11953832472922519257092) (lf 3522881) (lf 8486529180390187106332)) (node (lf 828750302635278472) (lf 14430134467) (lf 837764092583575563) (lf 963869282746941492)) (node (lf 10846928735012479320070) (lf 1876069) (lf 9060614240) (lf 1026922976333529146)) (node (lf 12282405043) (lf 7986798647) (lf 83570937511960) (lf 126450683084890))) (node (node (lf 1302663) (lf 8486466154191170060422) (lf 3391845) (lf 819749696624312364)) (node (lf 10671579287) (lf 999917328870719638) (lf 98963563118603) (lf 963870381587300406)) (node (lf 828759099600830600) (lf 16040911047) (lf 8412417942723020161048) (lf 128649974726720)) (node (lf 1499191) (lf 135255903944894) (lf 8633850931400998748188) (lf 828759097586614280))))) (node (node (node (node (node (lf 286731) (lf 8191237149027105013768) (lf 286731) (lf 286731)) (lf 7010591510958326464662) (lf 3482023) (lf 810733701276532764)) (node (lf 2214731785) (lf 48933703852103) (lf 3391851) (lf 900814488306450476)) (node (lf 18144022470681) (lf 66526963769431) (lf 100062001020939) (lf 900819987475267638)) (node (lf 90067113590792198824411146) (lf 15436906696) (lf 774702704831594520) (lf 128649974775872))) (node (node (node (lf 4630814725) (lf 7674737329858134196246) (lf 4630814725) (lf 4630814725)) (lf 104466155389082) (lf 3309861) (lf 963856087936139292)) (node (lf 1286291) (lf 44535388921925) (lf 3506553) (lf 94566053789740)) (node (lf 2885984291) (lf 630813) (lf 963880280480464968) (lf 1026920777310224438)) (node (lf 96768634470564) (lf 61030076833839) (lf 83568924033048) (lf 117655261069388))) (node (node (node (lf 1630343) (lf 882793493800976416) (lf 1630343) (lf 1630343)) (lf 13356277955) (lf 3522869) (lf 963856088607408156)) (node (lf 7895918115861830975622) (lf 62128917192781) (lf 1053925884748972056) (lf 98963563216948)) (node (lf 11611185315) (lf 7181492323) (lf 1026938369496236043) (lf 102261024456762)) (node (lf 62126769446957) (lf 2023651) (lf 1053925882802569240) (lf 128650914381900))) (node (node (node (lf 139275) (lf 111063023157322) (lf 139275) (lf 139275)) (lf 1026930679425286276) (lf 3293511) (lf 1053928082228723740)) (node (lf 1286173) (lf 52232775720983) (lf 94564040146955) (lf 1026919677798596660)) (node (lf 15503646887) (lf 195719848296484) (lf 128650377510923) (lf 109957605818432)) (node (lf 12282388643) (lf 16577781975) (lf 8486529178191163850776) (lf 125351842578522)))) (node (node (node (node (lf 1138821) (lf 999873890375893000) (lf 1138821) (lf 1138821)) (lf 9076653868811560468630) (lf 3211529) (lf 7896026204447548293148)) (node (lf 5436219409) (lf 48933703852041) (lf 3441009) (lf 963864884029259820)) (node (lf 18143888220177) (lf 66526426882073) (lf 1026920779927552054) (lf 100062001201206)) (node (lf 129205167038635) (lf 1630363545428901930) (lf 810731502253277208) (lf 1053968763756265536))) (node (node (node (lf 13221601413) (lf 7453223280784909303834) (lf 13221601413) (lf 13221601413)) (lf 35738356244535) (lf 3309863) (lf 1035913683047809052)) (node (lf 1482905) (lf 6376005711) (lf 3416479) (lf 819754093328646196)) (node (lf 11476967587) (lf 14967038159) (lf 9060483148) (lf 1026920777310273590)) (node (lf 96768634421388) (lf 16040943791) (lf 83570400428056) (lf 128649974726732))) (node (node (node (lf 7379382255801213173892) (lf 891802892078989348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 13624729795) (lf 3391803) (lf 85768350154780)) (node (lf 18143619768329) (lf 114912791167120) (lf 819740897712504843) (lf 98962086920244)) (node (lf 15369347237) (lf 15369789603) (lf 125353654517850) (lf 963872580879171642)) (node (lf 11879686289) (lf 1859763) (lf 963853889584152600) (lf 1035945568885276758))) (node (node (node (lf 81605370723245044590002182) (lf 936857580050448454) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 98531217785703672605851654) (lf 3244363) (lf 810742496966901804)) (node (lf 2214846491) (lf 65426780905495) (lf 837768490630152203) (lf 1053941275965521972)) (node (lf 1515687) (lf 125909249589412) (lf 6641530511643681980440) (lf 126450682921024)) (node (lf 6863008549520194945170) (lf 25233924214) (lf 1053925883742339096) (lf 125351842578528)))) (node (node (node (node (lf 1204363) (lf 720658409657204758) (lf 1204363) (lf 1204363)) (lf 12416622745) (lf 3260687) (lf 819740901605031964)) (node (lf 11879587985) (lf 936859236700815496) (lf 3359091) (lf 1035922479140929580)) (node (lf 35736342700049) (lf 66526426767385) (lf 102263641866298) (lf 100063074943030)) (node (lf 8633913990596238000266) (lf 130857656139946) (lf 819738700165857304) (lf 109957605965896))) (node (node (node (lf 1105927) (lf 7231889373497756303386) (lf 1105927) (lf 1105927)) (lf 12819325111) (lf 3391789) (lf 900805693824106524)) (node (lf 810733705035399300) (lf 14027448523) (lf 9060483083) (lf 819754095744565300)) (node (lf 12013887651) (lf 53332689952801) (lf 126450682920967) (lf 8486529194683838267446)) (node (lf 3154468903) (lf 202317723713584) (lf 8486403077401597247512) (lf 126450683084876))) (node (node (node (lf 352267) (lf 891803991590617126) (lf 352267) (lf 352267)) (lf 8338874188302428700867) (lf 3408193) (lf 1035913683048071196)) (node (lf 10330573015638421454856) (lf 1761491) (lf 85770967646236) (lf 1053941275965358132)) (node (lf 1368103) (lf 15772442819) (lf 125351037239307) (lf 1053944574500356154)) (node (lf 3959873587) (lf 8121147479) (lf 83569326899224) (lf 8634112172065223917654))) (node (node (lf 1433745) (lf 127008023044291) (lf 3318163) (lf 7379517379178834346028)) (node (lf 6375596055) (lf 103367511432038939215052822) (lf 98962086723595) (lf 837769592691966006)) (node (lf 1351817) (lf 13208400242012121219110) (lf 7895909108658213191704) (lf 1053959967663112256)) (node (lf 169328347856932) (lf 1958111) (lf 774704903854850076) (lf 7674566185375712411656)))) (node (node (node (node (lf 1597587) (lf 792716003695263766) (lf 1597587) (lf 1597587)) (lf 1414164371814629402) (lf 3408153) (lf 8486340029205837201436)) (node (lf 10403111059) (lf 113263322349706) (lf 3408249) (lf 1026915279752085548)) (node (lf 88521290514576) (lf 745549) (lf 9328754752) (lf 8486466144289054965814)) (node (lf 1351106279510458404) (lf 62129856929895) (lf 837753098675372056) (lf 117653784674380))) (node (node (node (lf 581639) (lf 7453376403172240179226) (lf 581639) (lf 581639)) (lf 175926223028256) (lf 3375413) (lf 1026906483658948636)) (node (lf 118209782161559) (lf 1712209) (lf 900803497418096664) (lf 963869282075672628)) (node (lf 55528894341157) (lf 12986944728738332016672) (lf 9329049676) (lf 102261024358458)) (node (lf 16040452267) (lf 811091) (lf 83568924131352) (lf 1035953265466703948))) (node (node (node (lf 1400971) (lf 891809489148756016) (lf 1400971) (lf 1400971)) (lf 13490495683) (lf 3547567) (lf 8634103132980131954716)) (node (lf 85232590831888008332066826) (lf 14430134419) (lf 900814488306286603) (lf 8412679166894570913844)) (node (lf 10847144907794593103878) (lf 55531981545509) (lf 9329049696) (lf 1035930175722487866)) (node (lf 12550840499) (lf 7986667575) (lf 1026904284635856920) (lf 128649974775898))) (node (node (lf 1695879) (lf 1646665) (lf 3424613) (lf 8412535047308448284716)) (node (lf 12819095707) (lf 1108007568553951382) (lf 837769590141796363) (lf 1026920777310011446)) (node (lf 1400875) (lf 9076870067985174806694) (lf 8486204919017992585240) (lf 7516930112)) (node (lf 34638307581975) (lf 3162371) (lf 774704905331245084) (lf 855785093397463048))))))
set_option maxRecDepth 524288 in
private def p13330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x482214c09108521582236c49f08821a52166c27f00fe01cc166846d0a5d0c36023804510ae0c3442a4479909e0a3c426446d808e1574162886f08530c2c1e3c46f0a850b0e1e2849c819f09641a0836906c21552048c0cf0586133413f804101222032174c3cd078e0c02141c46d094d07fe03f807d00820b8c16b8331101e0a0c40340cf89820a2c23c82c304fe01fc039804505d20b3c42c817510a20094092817910c202240d980cd009210a420681ff1122057a066c043105601f403980cd019e048442544d7812221b2260c4c1099b0c4418984cd01560c9426b44c1858609fc03f8073008e0b3c437441d87ce107225fc44103f111e6161827f00fe01cc25f8047058609fc03f8073051611e225fc2cd10d1120e13f809088f30b3443142c385920b0c29e446f87c610721fdc34306c10dce23c83f2861b011c0228041050e0a3c3fd424b849607ca184c4830a7107fe0238043105621bc0ff837310d60fec43a4305860a0c242a183130a4d0c26184830d0a510c1626184bf060a130220ec04700861aa2174c043008e0bf403f8073059e21cc416887105160ba429340bd82c2107405e4463808a010c11b81e5041d024603f8073059d013e1e683d1027500a60148091009d0a7614e825d08c611ba464c249053d03e607c81b90469231e01d80f70831231608d88c3847e0fca12ac2550549230624f847d06c122fe16b83eb07a522f61a283609177096c1b04895917610d41b183bb0782225245dc445094a22e60fb83bd07dd22de1f582fa916b0e7c1a3838a895f11dc2474483895e120a459c05b00be05540d64495809a037223cc49f0882226a213c3e709290ea615983a9084e10621efc3df08f122c620383b48817080c20583ee915f0d141b148ad829606b2455c3d904060fc4205c40b095103b602d805d01d922a61318480826f04dc09c83d2828704940a14191825e0642453c367114b21fc1f741cb8086072a451c467071922861db889f880e1292447c23f10f91aa616b83008397011c17e41b1848e0b8a006c00d081d01be01d806e812706c40e58093030d032e07e809f01951546116817f044514e61a183628963052c0fd44af888e07ca256c1df045112ae0c7822885970b2c1f844a3893e0fc224dc34f069a008a1c7c05900ae0e3a11fc89d047d06860e381a0892f14e418f85508927063c1cb448d831e088a110c1d50441122e02c805708c9119e250848888cb0d141c8441587c60ff201ec03d08ce11942018415000e057a242c351072910ce06c80c484a70d64219425184a609441e9448185ae0b8a214c125091610a40ae447f83ba07ea23dc105018910fe1a5839a887b0084133424b878a10fa01fc243007d0836126824b07a501960158064840f081c1e5820c81e300f424d408781e2021a137c1b70879012e01c804a809300e4024415d807a05720c4c0570311037e02a80de807f00fc1374271807e09c20b0c03d02c102f601d80bc853b016414e4477894611fa21bc4af086d117e25586a887ff12ac1ff445d88be1172223c45f088d11b623d846c88d7124c242443b892611aa21ac49309010f1625883c4884f11dc246442588ee109a006c4ad001910062568424878b125c1e2400d880200321ffc3ff00190b4602f82d0853f018414f42a380c20a8a0ccc05f0331064602f81908327017c0c9419580be06520cbc05f032d09ee023827a818b010c06240cb8086032a027c041009d032602180c8818f010c063427d808e09f213cc04704f1048e127812282d701140b5406581d60192219c357004510be249843a812710bc219406580b6024c0324417882e08d2211c4350845114e23b8452892b09d4180415f807a057a20dc49508be117412040bb842a0822037c06f083602ea152c0610549104e03784130956103402546a9882601ba24dc6a902bd105e20b806e893312bc24c83c4891700e40128048882f105c228c48b08a111a602f888e88c7126c231445588aa11a20c3c057030d113e257844e886b122c21a489d89421162239c4af08e5128625184a088331064037489b83aa07d244cc88503e5225e0ea81f2912b07cc449c88507dd124612c82e2887b015c01e812b087a062421582b7895a10ca150c061056e0a8220ac41500dd119624d8464887b04ac0af442f895a10f220dc41b09361052043c03b004a021c067804900de12442064429885e10a2448c4ab0851223e0978198883b1074245842c885f12ac2064403880610ba243c4af090d1aa6217806f08061062072c05d013e0392248c4ab0825101e203849088970174072440b8816112a226c6a90899223605f820a88e311c4226488b83aa22261f8888783ea221624f8441895e1102202c4a1080a116411e4883838208f2178c3db04d60bc2098c1310045112625884488d5312c421f469583a607d223cc0b90405108635483230d291026204842088e312c424e4443896211c2181c4a308850bce1ef830901720bca168c1bb03250b2e25084a308f101e6165807905a10ae603082b9049e0a92099c1df03f504c6098813307a5048e02382b904f10476039807d023d01d6091807502390bf618183c905f922061f7836310ff127c23ec4af08f921f61ec83f090f70b6416d802290f3071c1dc421d83ae08bc10e416b826a06ec0b5419f838e067a43bc26b0521) (ReplayFast.packedGroup 6 0x92c392428386a60a0a111c0bb0f7a1f8a106c0bb01661b4205dc31d017501fe03f8362817702ec2338139819e22fc16b83eb0dba214409c80b105c608341b040bb88ce08dc05d8222892302ac111424b827e092c169836488cf2244233887506460b5c25a83410e1a0d9609f81d303e6111421a849106c9119e44887b306461a4409f8719015617342334891816611ba447c1c710f20cf4120471987ae0f6438c45cd860e0c542e64885886e115a03fc43500fd128e1ec84a290ff0c7c3d0424b83a6092a43ac3230d2121ce0e38808871b0d141c6441b88360ee2257c4af0771107e220841e90d30834133485785ba12d23dec31f0f790cae16e83d285e70b5419582f2876f071c1db4809823609023cac8a307dd1b7602e80191011173e1a7814906dd16ce1a3839f0719064e0c980b3097d163e2d9858f061e1b722d9c315060e162a25fc6d108df0c8c18e86ce8327064c132826304c202ac29e84bf0b660b5c1f1887508de0d822d9c5b30f6616c618a8307062216c22d9c22303e2086403c886906460c7443987b0897f02ac29e819304c2099413184bf03960d841a785b305ae12d22d9c2230f660cc4405887f111114f6038807b024203b21b0c1cb0046038c404422390ae038c111433186620c3c18b8794866316cc18585ce8447215c29e80e1018d072e0f581ed004502ee1f280bb0445064e17187b3032602ac0e582d706620c1c18a83230b790cc6182830d86460c74386419383ca08dc1f282230662064c1868136866308dc0f28223037e0d8419882e29103071c11e41cb83961eca198c2d70661202e1eb83d90e35072e24081cb05c514f60f2823707ca202c10741cb9102072c442433187a2088c11281010662020c29e41cb85b60f441e4823710ae088c08081cb041e02ac063488185c62204442c29310bd220e2eb831f0b8122061e88361046e088c0df8880861b0f441e68237061a088a440c3d10a7a088a43fc1d310bd1f1e19187c690eb07ac1a783d28b730c5418880ab0b7121ce164879082e705cc1b7487186461ec2437c3c303e921b60e881f289e30fa4278486b894a0b14458486385a60b8a430c69d063e1a4a42fc72510b30c7c387485783ca08dc112485582fe21460f282370445213e12482a2889b11340fc40bb839602ea426c82b105b0c8c18e87ae90571f7c18f87b88a8720a4192854290531ee41938658904f0c8c18e87aa8f671ecc18f831d0f791ece3f183230f65203e1f4880d86aa0f4a368c6d1063e1b92405c1cb044520261148225037a064a3bcc76b0eda0c7c3bc476b863a0c8c3b548078f6a0c7c3ed47fb90f60b8a3fbc1e5117d1fce1e782228f9b0c2c3e6479b85c61be612c85488d5321fc1f6465187ce0f4a167c215059d18fe17182591179177e2ef862586460c9431f46078c0a1db4193862a8c0b0c8c19286248bbf1ed41938654851f0fa414745b58b6a1b4419386068b6b0c8c19286048a7b14f40c94405880a0fba115c1e50455152645288bc8a870c74328453d869e0c32251c1d30932128a167c167059d14be135830b07e2129423583748a4f0d0c1ea888087bb074c1ee83c48a3708b444144f7827e12de25b887c89e3059c05d44d787aa0fba266c13f03ed0b3e1f482ce898307040d341bb849206ea25fc0030a5112de0e98898896b0f8c1e94483913607d40e986f888f30f9c1bf4467866a0fc222fc0a70045113644283f2886710cc3cd83170bbd10ce18883150b6910ae08a8580885308bc44741f783a607da206c3d907dd0d8611b836081230d1c1ea809086c30f941fe42a5857606fc152433787c20dfa152c19900420a9215ac3d5056a22d2044c08904810cd625f849e85bf0b7c1e942218442113444b433384d60dd2186c12f06dd0c16236887c8377053c1b74135826a06ec0cc42ef862a23120a1c02502850bb60ef82228523040414842e78a360b9602a805704410b4609f81a2859f079410442cd89220d82161c4f1063e13da15ac46707e10abe1dc889f07e50a46051844a851f0f4c106828386aa008a0e5c13505a106ce04e8205086503de0c781a681b7100421540cd87aa0d0c46083ee81230b0c1f74089913a0fca043c1c7048101fe25283f280df060410e404985060a4201bc3d707e1000e048807f09060b340018037009201f403984c105dd012601b8329039609fc020828705ca0c142a180db059d00de02380410652072c021880910161fcc19982e70a85000e16683290396011c0218003006e0a3c41382e70a920c442a14037808e0c34021886f10be20a415781b302ea11e42668849066e12dc04340038652072c022804305160a2442c882b10c2033415a803701ee0bb425a80890366117c037840d00060122167c3350fed01fe13f807f00e605e416782cd808e0b34214828b08c70a24434442990ca1076147886285df0ca40e5804300821fe440687f5066e0bb42a142cd808e01044008805050e200a149c3d903ff224c34a40cf87ca118a048c2cd01221584023804503fe0a2414584d70a5e156420e854307ae0fb424f84a508fa101c06783e106fe0e741da855c83ff0b3404885610086010421487f503fe14bc2ac841d0a860bbc1f68259094a10ec29382928a5f09ac1e344d7850a0a2413f84d68a4f1574162852e859b02441668560899b01f403984c181b6)) (q (ReplayFast.packedGroup 6 0x149c13784a50126101c04783b4836f0f54261418984e20aec249412b825606dc0c4438b8856190c19287ba854f0a9c1c540c58d16161433b80c50cd1160e0c683590b9901ee03d837e8a5f0c94297456b86421f6a0d8c2d7078e06c4052456187561212297c31d064618ea23fc3230c8105360a3814d004510ae19183270cb5049e1178126879710ac3c386590222178a05ec5e50b5e04542c140ad87960f4405e40a5814a02b401140fd85ae0f0a072c0fd01c902860f480a084930f5c297413183ce203a018c031026100be017824904cd115605880a7050510ae2158113023618c2215c42b0b59112e1178278883f02e4225403f88aa00fa0b4c169027509e60eb83de84df22841f7424d850209320e5c30f03950946100826f043909361a1837483670f5423f84d6820b04fc18440d986a20d540cc40d38692194204bc09702410276180809d088d031605c80d2803f0b5c171803304ce007c126824705f60c0408280d9018a06cc45f411f83ae126206bc03b0072035a01bc307006d01ee128827880e301c403d811e82c7058c2484155893605541b740d381a6107c34a455d87360aec46442c7831e06b2147c2c70769084e16b83c705c602b40528277051d01fe2ae869d07aa1f741ec872507021f6c1eb87c907061e5c0b383bb087a1b940ee82110426175c18b807f027a07ea2aec7a907b21c941de83930dca0f543ee83810fb60eec0fa8445086a0e0c45d87968ab304444614555813a031a2a7c13d1129112e1f980d30812129a109c1dd042612421c9c14b0725109632783270f51005600f8015016d0406080844a85bb079416e4411873e0ed203ec39d00f90ab643f87c884e3063c1cd408b824a00940458145084a104201fc2ad050200fa01ec34b06dd002601e800904e102f609b8198800b001400380bc8117022c025454b8c0a16a229ac2d70ca111c643e8471043914c602d805f115914b629a831f0a9d14ae2958531063a14b2295c31f0646152a294c05b00be06aa115c2590901017602f805d046e08aa007c01b001e099a256c05f00ba12b2291c021003e07ba28bc3e1101914161eb84f98d5222f221fc43f0ea60c9430d443f86420c7430e406180be018421f44d38296069a096c125025a07ca0fbc3d9112607da11fc3d9047d130e1a3839f0f2913061a883ab072d12be117821d047a05fc260447f893e011c24e443d827e2252009c01308790b7e16f8022882712bc1b3428f898e0a3a1e3c2d70b950f1618f8638878700cc1714393842211fa0dfc1bf03310afe1e182f4808301041dc40df863e17da04cc09901bd087e00882be824f075c10f4093824e067404942bf803e099a14bc611063e183204fc6570afe046c317400b813e15aa004c009001603c210bc217023604542bb42178b4a044c313417d805205f20adc09d0191047618e869081bb1a4418e8692809301241f64035806a15a2067c039082501f61a5839680e70c1c1eb888a808b0d44249404382b60dda001c003063a0c8c295400380060f1a020c89f07dd000e020855900060e0c2944041808214142b083d7000614a41c28555008601cc27c4043808a010c10881dd07ca082a039c56107de127c1a1849d019e145c023c44103aa21bc1e2404180e615841eb80b90986010410b807c808303742b083d7008a01040be81c10ac2011c020800307de14a42528385080e15742aa80cd0772096415f829681bb15841eb813d00060fbc294849f070a11f429c855480e715841eb80dd00e6085410b850500fb07fc27c40738ac2010c261830f00e6205c03e8523022202cc269407d8ac2130c18780dd07ae13e410c888903aa033c28b407380fa01cc09040dd8ac2010c06e84c3061e208a06ec04300820374055811c801b0034025420183ae08bc10042a587260a921d4c05907511776394831f0e2908fe11f83ee85ff0c84394427b81820c0413d82fe85bf131c16f45cd82c604ea2e5c3eb017e0c022dcc0ab0a790b760f4844a84af0b7412b432b87d60caa2d8c5b10ea60c7c3a345b1863a0c8c3a2456980c215a22b5c0fd018d065e097819681ff03fc22545698492008a0dec1bd033113de10582090206031a13dc2bd04f513261f484c707a50cc62d883308143082c05083d285bf0fac16f41e383c2078c01144c783ce07a40114495888221b2248c3eb111906ee0c7834b07360e5c15d81bb053d11ee070822688df02fc10a849488cf0f441714447860211ec17d43658e0216b405c877686c70d1445d43338dd60c7c36c43138dae0c7c374427d8bba0c7c2e5424b848e09f2111c3450715072e05c8822832709640664139873e0cca05dc1930176201c0c98827017702ec0e881df03ca072c09c86ef0fe21ab4399813f03e6111c254840c8273088c1a281cb017607941e8813910c1088e05d81df0da2072e05d81ed03d60f44111824b05c602ac05883130b720c5412f84c70992072a189c56b0ad217bc011831304be1e72125c223017607941258363063a1ca427b86a286c7088c3e34361863a21d2111c0bb044607941e8831d068a21d41b283230e19092e05d822383be11ba106c22d115504e61b2885e817702ec41580bb10c2088c16b8345041a02ec1b2813910bd088e05d886104460d141b0820d04460d1405d84911016092c42c4361841a02ec3e4849107ae) (q (ReplayFast.packedGroup 6 0x1872081c347036e0e7c1d0817f06ee07040d4815702f903c611e814f06ba066c063827507da07c445980a9019201d403c808b0796055413082650bee078c17081fb02f205bc0bd84d302fe062c09b83f5052e12742218449093e121c08185b3017a03c4089821705e6046c31441038c22082c081408b9082212c422816f02f6210c3fc808b051a0a24423824b1091055605480b502a9093634a8312847b031c1c34223896e0d7c2d442118e761cdc39c81390e39078645e83630e2e0784389420b8b5618bc089833e8413197c2f4878d08561f520f0c39f049a10420efc5ed0cce10ac3ec400580d600120c1c05505bd00e62ae8396801b00e4006400580d200120b2c30b0a090556459815482730f6c09c40c78706031a0a2c3d7008d031e1c080c681b7036c0a240c783c2024c0ef83f30952117424f844103061134182837303ea04f40e883bd0412120c39d86ff0a161434063867f010e071c1378404818f143c0c180b1014e11540b280c684130fcc24f844d027a0dcc182847d117a0d8c21e8259041202ec33a42098162140437a83cd05c5078603784be83bf0e04049806f06260fcc24f844108fa0c140fa8739078222ec38a41cd858a21e20dac6d9010e19aa0c2c3f3093e11042e6418380de16d4182829680df02bc03740ef8642176c3e58729083e04443be406f81de077c037814b016a12b40548283079a0f841e9415f8b8e0c9c2c0413b835e06b40e6819882670c843104125909a22f43114103904a206440f881b0fea06d40928103028503be03783930706024c059837107160f7c30380ef052d040e06d815e818f0f8409d40a188ce12c2037c38100dd01ee17083d280df02bc03781dd07d208440b382090416040c03d8183018e04cc050418387d207741088167041208b426884cb0a4a0bbc2af41818706024a09dc2830c1901be03d81810cae17542e583ed093a112424f844f01e20c94059806e81e317943e887890e6a112c3b1407b815e0f8403d80f103ba08440b385548267007432a40f180f6077429584d080f70e0c0f08183017601ec1eb83d901e2202a03dc18507da12a422e849f090e11f405d81df095a0f8404986070a86088c1a288af117a22ec09e8259026602a4171816f016a0a0c2d7813b02fe0e341ce807b06fe0af41fe822d047a071c06e4223817618942b58646830b02bc1984183815e088a078c3250c1d03be1ec83ed0952117424e8449094a101c24f844f087e150c2388429045e049c10082c100ae060c0c2823d01de0724078422383c20e0c04983df0166181c21f854307e6127c24e844f089203a414b41e1815e060616b8181095a077c1a941818706024c059854307be06041ef84d1079e07842ef829704ee0f841ec83ed09f2127c24e8259090e112412b829904460e741bf81570c0e080421f418184f2181c21f8181045e13ac17784ba89a30b5c1a9c5350a2e0d4a1efc311062e220a15fc0b9057e0f7a13cc4d1064a1422074c181024e08bc21480e90bea09e42b64655802e0d4a324c15b039505960b286548c7b1cc419187128c47209c40345ff8c7a1922106c0b90419099e13387d080df185c33385ff0c6601bc3114655831604ea1e6c3cd0b5d18f619387a28bc30c7431e45cb87ae0f6439143cd83160f321f3c45f04be172a19fc7cf01721782165c2cb067d09d61ea8686813b0f9c13a82d701390a5e32a82968d0f0f5c1ec871e8cef0c7c19187dc8cd31dc419386328cb31c5c19386168caf02ec1c541e183c217da32ac325064e1c3a060c3e705ae030413b809c8ca31c4418f87268afb15f419385c28303060423846478176195216ec2dd041d0a7e1d6829e84f7099413084c7117e0b5c13d849a8c870c7c34e46398f4a0c9c325463582a605242e5427b87d609ea308c09f022204542f0447f88fe1842316c62f0c3b0c9c3b7461b8cba0c9c3df46118cae0c9c3db447f864a11fa306c5af07a500ae01581ae86a70d4c2fbc0b50bed181632383210f911556104820b020615522eac5d50fa20c3c2f245d5862a0c1c2ea426786461e9a060c0fd04ce1202001c0c1000517de05480228be318b4190877a89ef02c422f400b8016083a050c0a109ed121613a83c68247048c24241b3868606ca2f7c111010d178e1f0828307a516162c28637064618d20e7c1cd039e02122e6c3450b5321bc251409381260c8c18e8790879b0594027407b879a0f4403d40938b521e4a001c003012506c600181b08063000c018414d80060532052c0030149115600184548427000c109415580060552141c003050500d600180348993000c264449b8006126a2e5c0030ff515a6001856888bf000c22f41e38006078a263c003098d021600180848047000c01145af800621ea2d6c35710ad16a618f87968927094c249412382460dfa2d2c181033d0cde1a883ab02ce0cda2c2c32706421e42138c18f0fe609c2062c6870b0a031408885f0859f08dc167441787a6094e0018252808b0eac022407d82fe01f2137c0f304de01040dc82b1011a105a293c86b07d904e61a38138883f0c3c20f44c3873e0eda215c30f0222107a1d0c3d5073e09ba195c1d703aa1ad2160c3a105820ed2153c39f054e0ed216fc05300b22042049c3eb06020ba41e880928577015c02980591025024e19582de811f0f541cf84d7036e) (ReplayFast.packedGroup 6 0x12a422e864d03be1dda006c0a1018e022c025809f001a086413a83ed093e11040c38649060a1642050c0c70116012c04f800d043209d41f6849f088211f445e8223014219242b783270b110286063827507da127c23e88bd04b20d1c2528407090e02f437182a70d99003600680250be209fc13a83ed093e121c23e88af117a122c013854b07da1294235804f0086129c20480a1015302e420f80d5020e043c06740a1817218ac20f80d50232042c06740258c4e0c943b9400d829609d41f684a508d6010c050804f001a15f405480c907da129c20480b904fe206420f80d50222042408b802509aa033a006c2750019024605c841f01aa042408b80ce809f0d1c1d2826d06e900361f6849f08fa22bc45e802704b2121c245834704fe0b8c16983d1016a047c04884b103b60764027800d0b420c842b840a184ea0fb4050849e80870d1c1d3804281430d1c23e82750bfe02d445e825905c60b4c1e8811f0962013c3a783210c31027e0ce820900960d0c063827507da127c05a80cd04b20b8c16983d1023e12c402781330ead012e04580c704ea027c050804b0c5a0fb424f847d090e129c20484a908ba035c30d83ed093e11f44578345117a009c12c849704fe0fb424f82e305a612640ed81d9001a15fc19085d8801b0fb42538409093a110c05c841f05ea035408b82430019035e34c87750c9617443e98111115e021c06b40a1843202840ac81850c92164a050c3050dc1012e0cd80c704ea0fb424f847d013e022c253840903e202a40648639014218bc2d5878b115e22f40138649017209fc20f80d5021e012c207816f0802050c40d40a1818e09d41f6849f08fa027c31c80f9117a096407480a081f3197421585e681d311f413a8345117a096405a82e305a6013c08f85a30856187a027c2e3029612b40b785af0316013a04fc1a90cc5022e049809f018e09d41f684a508d6044c0a8808b0dfa04e4381408b813e044c0a88347018e09d41f684a508d6101c045817d0432055c074816b04d60de412483a70206127c220812d02ba10b42288403074a04e4340851101f105ae33c84c30e45040e35881390d6d03a613a814f0206144c39180e904d6092c43240f9849209ac1f6849d0886127c220886f008e0bc417a88c701f20714202415784ea0fb4252840708d6127c23e827503c208420a8c09f0bb9044e04f80c70c7903a60a780c586de173c1a684f6813f024c04580c704ea027c08980b302ae0d1c1f684a508d60544062409f82fa027c0b580e9018e09d41f6849f088206d434a826b094a11ac09c849d088608c405c82f705ea0c6437541b584ea0fb4252849f08821a54203846b0dc6130c10541878d2a1b7a0bec0b3011505ae074808b018e09d405983ed060a129420386f30ce221e416286d482b30c1437840e981d2024a0abc3050d8903a6063827507da1294235808b01d2044c05983050189044e13a83ed093a110c1b287770f1e09ac17a82d50ef903a6063827507da127c252846b0116027c059844101d2044c34a8230822703a4063808b013e02cc10c8275068e066c1f6849d08861124252846b022604e413580b908960bd41bc82bf05ee0b540ac82330f620d1c12483a7074a129421d849f090e0c8c1968475056e061c1c882a9055621da089c267068e0fb4252840708d60e7c208810306ea149c09e814f0502229c3d140e9818e09d41f6808b013e02cc10c846d0de61b5413a83ed063e127c23e8363094a101c16283b903821f940a781a7035e05ac0be409f8116031c13a83ed093e1104059824c8117031c045827507da1294235815701d1022e0458113064e027c0fd40c58d7e1b1409c86c6813f031c13a83ed013e022c089819d036a03142528407042e16dc26185ba842f12a422e849f08821a5408880870d9506d6089809f0116031c13a819d07da0c9c252846b036a08f410b42318b2a04e42c54217860a164a0dac1b507d9082e33681390ce507ee18286bc836b12a422e849f08821a5408881b4833b0c1418941138116044c18286008227022c08983050c05054624f8441033a1272089c0c704ea0fb424e808b0432054404f84a5093e101c22081fb068e044c304819d90de0f720a8c07507962112045c0c7011605440abc27507da129423582ff064e1c143858713027219620a8c08b018e09d41f684a508d603a630a81570c15022e04f80c704ea0fb40458585033a03a40a8419d818e09d42c283ed093a110c0ce808b013e031c13a83ed094a082c089838a82a30fb4252846b064e19a43b781390ed103a624f8327093a1124252846b090e113c07481510462085c11ec5bd0272172210bc1110ab208b410b42318e9a04e43a1421785da05fc20f85b30f4d05462e28111042d022e11e815106ba031c13a83ed0952117403a83cb00f2022c30380870715085e254845d0f86021c34b420b894a101c0fdc5fb0cca073432041df8d36174c2f787d883531f5c2f5842b0f1d067631586270ae60bcc314417b8bc218ea0abc6170c1e04e430940d78222156412080d7046608c40e2819d08ca0ea41c64113880e11ac1cf8139076e17d2078c1110482077c0e3841f0d3502f643184a2813f031c13a83ed094a11ac11e814f01e2086403a88450796027c08180bd0666044c0888327060a1bea089c6330236196a04fc09f0c22)))) (q (q (ReplayFast.packedGroup 6 0xf3c0f381e901fa0b5c1cd805f0046120412388b7079e0fdc1ca403181aa0e5a015c0230a7a02da00ac3eb018e22fc1ac83570056005407e8023011605c40b685b9092202da00ac2d70a52029420b80b1002900ae053808e802b14a400a8031005602da0b4c0ad0355040608082fc82cb024c1888164816b02d404741658f9a024a05ac1630156220c18787c9063e02d20b1c31506460c1c05585bc8253031c25f403d82ea00f207ac0c70431004612d81288007004400140a38792028a04cc0f50131045e10a811681a3098c13d40a3814603420afc14d112d053e0e38088825b0fbc24f84a5086e101c03ec19f00fa0eda024c2d70259010629185ac802f005c1c0875f0ec61d941ea80170e821d1c03d82c5029e010434281c70e7d005e3b28741018e005c3a3875d04b603343af815f07be0fcc24f847d0ec622ec1b182c507761d840248269066d057e12d80cd0ebe1464109875101d205943b040178d760a4c37b4003802e00740014085810a124a044c15f067a0ce4044415f855e0cec20d415d829e04ea0acc7eb063e1f120abc0b10b5d05560068855036d05460a7807a801713c4005414d827a01ea0a5c89303f1051e0b681aa8207062c0814143878e09cc052413382ee0dba071c35701c6094c0a68063058d04660f38118825b0f0c1f34129858a104a091c1e5046e123208cc1470b05045e0f3816282270d0c12440e987ca03a2088c345008d043e246851b01ed03a61d58167070603a2083c1cf01ed040e1aa8106818b156c191853a80f7040c04785b9018a09942dc8261098e0f9422f834f00f5002e0f2800b0449042e055808e8213039416e40a184ca0984050410783ce05a2081c02701f3031c1ec81ff097d03c61b0886081df0dec17440198032006c1ad40e986a2048a042c3af075a021206fc3d903ae102a06bc39b072a0ebc0c840d5853e0e6a068c0ff05220ff2063c0b3011d03060eb822f115502f62b482e2816b0c3c18a87a0815302a44328463100902be42e885b050a1ff2054c0a910060a1c40040a985161072050c49b098e22fa04ec6770f5a0c743db408f811e05ec19283210f51026e04d832701bd026e2f983210d21012e232838d048a0acc14e400d80960034048c0ab052d022e02f805b0359012e025808a811f0c9c18f83230c9d022e0068293015616d2037c74306461d42025c0af001b0034025806f0b3a0c3c18b87210e12120404e88a904b21cf4066873880df012c045806f02bd022e037800d062a012c414406f80960f6405981ff0625012e037804b0b2e0c7c2cc406f801a012c1878317062a01bc38d88a90e0d01be006804b061e0c5c18a872f0e361c1c04e848103261cc2025c04b014202d2025c04b001a0c3c18b831500de022c04d808f11521d043c980bb0181023e3a880bb0c09022e037800d062a0c5c187808a80df003404880b3062a0c3c037404b811e003405e88b3015205541b4833104c2099416b804a817b031c05083d9001a02f416b879b0af902f605e857b060e15da063c00d062a0c5c187808f014201bc054879301830c9c31b406f87b2181403785de8153098c0aa40a18166023e04783d907de127c2208695013f163418f858881370f641f7849d0892075c117820301a208fa047c00d07b20fbc24f844101220c5418b808f0d2a1b22047c8a9011d0246006831507b20fbc24f844108fa024416b82e304b21a5445e86ec81230f641f7849f0882023e34a858e81171dcc454876680df1be4240404f869214d2021c0b1014e126a01dc22b019900360068027861a217a006c00d0086150a006c04f07b20fb42528407004e00ec0378043001a022c454838b0b0a11fc15a84c308220aa416486928117010c303404f804e00ec298800d05ae0554132826106d2012e0f184b4808702cc01dc3d907da127c2208695097d009e013800d10fa127c23e80b30902096445e85de804f003401380c1070d009e00682d707b20fb424f8441070600ec02180270d2a1b4a013c3ed094a101c24f8487064e1974013866080870f641f6849f08fa18fa01dc2d70902029c14a83e3088d0096261868e801b022c1c2800d0bba00940068296804b02cc10c800d0116031c13a83ed093e056c411802507da1294203849f090e1cdc388873b004f0e7c45a82a90769009601d827f090e11f44578345117a122c013825905c60b4c16c82a30932219c094809b048a0ffc23082ab04b900360458385001a022c06380b3043209d41f6849d093e110423e824d02b6208c01286490086096414a88bd10ca179c2c882eb068e0f72021c2e305b20a8c34a88670b120a6c2c64025804a096445e8186804b0b8c16c82a30d2a219c366829b0db5003604583850116031c13a804b013e003401285f107da127c23e88bd04b222bc013848709161294235804f00860d1c13f84a708120b8c169811f011e18cc05483210b4d003600680c70116012c04f8275014202441f684a5080e0354193842b0b8503562fc84c30cc1024613a83ed093e11f445e88af004e121c24584a508d6013c021827f094e102404880b5816a02f619383210b7d02d62bc831f0ae90286050832706421e7a050c3c50c89027e04f80ef0c61027e0638275001a027c05080ef0b0102860ad827507da12a422e80b90c9205e40788667103e071c2fe409f87da) (q (ReplayFast.packedGroup 6 0x1e06380090006113c21b8001002e001c00e84d905ca135c26e83ef092e0f641eb835109b61fdc272401d805e014c02b81a109fa04fc2b24007886e001a004c437002e01ec09e80c7000f00c40018441002e22e426c4003818e0b0c22782e50b6211040018005827a07e2001c003002e10dc029805700f6009c1688022800700bc254845d08820004001813d021e07440fa4003800206ec0138895002d000606280170002122c2448477117a096425083f3090202d2000c003092e000424f8487002e015c00281b70189001602c80570ace0d1c1c840038002127c2438473089e005c00683e5018e015402c80570702158c0198237071e0e741c883fd077e00d42a64001802e00341f783f307aa02d424b800103ca0b3c00b8003115200da001c04f0865000600b800d07de0f5424b800102ce005c00683f3016a0fbc1ea83d703fa016402b800701ca000c15c881d000a214a003c017001a07f4003806b00aa016402b883b1062213c15c82a102c220dc41c883d007e10c2000c017001a0f9409a80010012020411c81088013039409a8199015a007407f820e800304d40168017001a0fbc1ea849707e602d40fe8009032a036400082b9054a11e2000c19b000e0004035805500b220bc41980db02c1002600b800d07de0f5424b83f3016a0f5c0fe806700da01a4035805500b2020c11c83b1082a00e44198005102a002417c883e805b005c00683ef07aa125c1f980b507ca00b40978135032e11a40df81bd034a02040418109030600e615c825508f100b600b800d07de0f5424b83f3016a014401c80e5000609dc15c82bb01de0df401680a30991000e0728003020100e602a805702ea20d201bc4c5062a155a01ac329063500ce17384fa8063014c02b81a2805f147418f85208033014c02b80188057049c27640278a660c7c2a6402389c20c7c27340198342221404340178aa60c7c2a04013802e0c8c1ae8021001a009c047801b0b72007c1718013043e008c12c80cd101616c41f7849f095211f4227845d06ce04f400c8785095e1cc200cc01706ba00840068027011e006c2dc801f05c6004c10f80230126202c1f7849f08fa22ec1a083e100320f4a013c029004e03e433e40278646005e01480dd011e0084006835d0b72007c171821f0026008c00b80928047008c0178035058d008e0c7827107f20e6200bc08f001a16e400f83c3011e00841ae801b001a16e400f82e304b2005c1888013043e15a4129839507360e740bf80230226009c015874908e21c4a015c5610019009e1d5876e80471da43a184710e15007e16d82d9003e02c40114017819a00a4006801b10160fbc24e8449093e113c387876d00420e243db8251008a005a010c779004e00a40158861006e008401980cb0062023c015800d0156063c05980f5097e00ec3d485c105aa0c3c05c84a3096e0d041af8039104100ee04780e10b72003418f85d7061e038c25b8189027a041a01bc02b00420ab2019c02b011e003401885b9006e00cc01486428067063c01940378056023c0188021001a00a434987a10156063c25585c1044e0744187820c80570c8c010802b063a1e7a015c031011e0c8c1ec8029006e0c74254869108ba02cc01586ce806702c411481eb07cd00c6010803300de00c419180330042023c05984bf03660e0c3e74033806216c419180330076010604780ab110500ee18780b9018100ce1eb808f0122166c059830f0656222425f4031811e0084018803300761bd405580f502b6072c2cf403b89ae1274224849f06860f540068389011e039c014803b018e06cc357403b889e08bc10e81270402047c06f812b05aa108c04c40318042023c01880338f421c2c3a180ab045e0bbc2de403180620e0c3a44031801a031c01483d707de1274224849f089e0e24128870f00e61aba015c00d011e153c0c780f7058e043c04581c1012a018c0f68405010a08b423d402180420e0c015803100520472018c383064600ae014803b0d5500a621e81288037023c0558029001e00c401980c70162029c00d802a8067031c02040318052008402281bb070d00a6007800d0f650086085800f0f66023c006853d0092007e010801b86b206340184019818e07ba007c029003600541f582d7003e02fc240800f084e006408b8142801f007c0148013001e06c200fc029003600541f582d70066023c05980a70162120412c825f00be0064011813710a2007a00cc01907a5017e04782d70162029c00d85e30a7a023a02dc3f3093e11f409240338052006c1f58481006621a2014c48100360b5c45f80d306d6022c068401f897e16c444d8445086a049200dc48101fa079c0f4801b00b6008c12f8247078e00a405083eb003e019200dc3eb05ae03f40f381e90036008c1238301040a097c02f806502ee06ba032c0790152024a02fc3eb05ae03f40f381e90036008c123830101860bec19781ce8037017c0ee81e901fa006c007806501da02da032c01b08dd017e0f381e5002a057200dc0fd003601c4263401b83ce006c0d8805f03ca005403a806501d601dc04080c301f602b40a3820680ef048404b807702d101960f381e5002a019202fc1e903ce01c402f802280cb019409d40718b7201c202fc1e7003606c403a804903d20fac24080a1003d005616b801503ce07a407e80bd002a) (ReplayFast.packedGroup 6 0x110406380110d2e14dc005400f800e188a006c007070a188a005c21b000307f400c84a50952101c22e83b710f2021c44081b90001001e007808f0026006424f847d001a0f440e881dd000e002c31f83128017221c00c4007800e00340ee800b0036000c18e84bf0b6206cc07487b6801b006424f844108fa002c003800d0b72005400f83e507a60d0416640158e96031c44d8312801b002c003801b068a02cc00c85b1097e127424f8145093e110444d8742800f002c00a8017001a0064003849f08fa22bc09e802102aa0272010c08f001a01740f283e9004211541e940218206023c02e8156800f005c00387b8802f002c0918012802b001c3dd40118e92225c36a400b805203c2004c01100120db400540118012003403086350015003e18f8002801701ec004c0130126031c00486ff0d860f640e9878306222222004c6510012002c00d842080170f6404780c702ca0fc424f8441014e02ac34a80c901ea1b7c0e5809e8013023c05580c708660024182809e80130f6421983f10126129420380090f6a07343f740098952117419188730f81001e18e8002800b098413284c680071ecc003815100121ecc002800d0032127c23e80c700060c4c37383630d9d002600280090f5e0c8c3ef40098016188c3d980070036000c002800d00321294235849f08fa12741a283630f3e0f5c09c80470f5a1d1411b800880171ecc0028003001a006424f847d0fda1f9c1b187b08013059c1f481e50015001e00280070012003c00886a30f66003400c849f08fa1a7c1a2800311761a42008c7b3001a0064254845d094a101c21e877b111e1f6a007c009000a003c3d980270019003e0a687b280131ecc004813d00f61ecc06380208013002400387b3000a003400c849f086e031c36083130cde169435c4009800e1ecc002800d003212a422e849f086e079406386c1002219ba003c007018e1baa003c0050f66003400c849f0882008c0f880090176057c3ac4005800e04a43d98005087a008c007802b0116006c058801300320464074849f0b5e11f4171825907f60272002c0050c45003e09e87b3000a003c00a88950ef500563d9800503ee22543938019002a127c21c84590882225c0f9875503a2048c34f8011833e1544440400f827a031c36080050dce1ecc36780030022096c0e388a70cde0f5c00d86da800b031c3d98151000a1dfc36080170d1100163d9807b0f6600b4007872b0032127c22080c7000a1baa007c02d0f660d2c00e806102a200bc018813d029216bc007867b00320f9424f849507a5003e3d981c7001d00c603d87b2805f054406386b30cde006424f84a5086e101c0a6807c805b1ecc0a880c707b201ec09e802d025a07dc337402d8f6601ec09e81f70dd500ae43a869c804f0cd400c40238a5e1092010c66f00521b9a00ec15300f500661f980190169005e00b807a80330fcc00c809306220c5c020401987de0f54047809d05ae04c42958048800303cc158808d046a114c0004017827a0054247843900fa1de200ac303094222e2000c0010831000e001800680131bac352843d0fcd001e43887e08007001c3d98151000e1ecc00180930042002400d85b1024602d402d8129112a050400d8021002a02d41f9849f090e16c4191885102fe012c4264015825201fc2d883ef0246214424f88950fbe05fc2438141068a15241c882ab0095002604980210252002403f83ef093e127400d81b30fba03a408887de8013023c0048129012622540a0813d00420fcc3b58323093e022400d81b308fa121c0e0809d034e03a40bf882d00960492004c01b02c5001e0048799070a1a9c3c0800702521fa409f80170e5a074c2668105088a11040ac842f08ae067c043817f0fc6130408a8014802f1a9c09f81c710a205fc0cf87e3087210bc23b845b0a7220240ac82cf04f9005605d8652801304a40048093070a10f43bd814f0fb50026094868d00121a7c03d813d002a052a004c689000e00240098001046e0f94346801507de129420381c3039204a444a81410d3a0e0c35080cd04b2026c00b83a3003208ec086811b019e161c02682150ffd00661ce83fd06520ecc24081630595005e1478690802b0f5400a400981121a72003c1290126001c1c286a70fd21d6c09f81d50011001e0948093070a001c21e8002800f001c34f401587061a82007c12d011201fa004c30907060562003c683070606cc35040038fb60c8c3d54001802e000c24f83ef07aa125c1c08007002e000c24f83ef07ae031c0008547087a13d2000c007002e000c24f800107de0f5424b83f30052155c18a8311098a12140494007802e000c24f800107de0f5424b83d707e6001c27284e9062a0c4425c848509bd001e00b8003093e0fbc1ea84970302005c0008003093e0fcc18883ef07ae003c2a240018006127c00b840d000e000400a850d0376136c2838009005e006408a811b099e02ac25e40158026005a004c5110012005a003c017000e13fc004c003093e1032003c003093e005c206801700aa015c06384ed044204f4009807b0a19000e0638007000200540918003002e00241f74015889e00bc02a8015003a00ac277401d802a000c227801705ca103427f4015800e000c227801707de0f5c00a82e50036145200ac001002a13d2004c007002e0f641eb801b0a05))) (q (ReplayFast.packedGroup 2 0x14b4006800902a20c7c00c849f0882031c28f853f09c613cc259815f0001002e001800b001d00460f283d28017010c03d8153029216bc0068009063e002c1f283d2801701ec09e8151001a002400c849f0882031c002886d09020ccc18986bd00120064252840708d6024c1c0800b02720092005c019093e) (q (ReplayFast.packedGroup 1 0xf94007815100f601841a5801d027a05242d7801107a6035c0e88005098e07cc0998173049e0ccc01e8003063e02bc33581c70d79000600180070016) (ReplayFast.packedGroup 0 0x7b3011e00340048019093e110404980c70002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13330 : (runProg 6 (evenMask 217) (s13330,get4 s13330 0) p13330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h102 h106 h108 h109 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s13330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6841 u28 28),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1363 u28 28),Z3319,(R Z4939 u96 96)⟩,⟨(R u71 Z330 71),Z1819,Z3780,(R Z5219 u120 120)⟩,⟨(R u71 Z746 71),(R Z2239 u108 108),(R Z4328 u102 102),(R Z5439 u96 96)⟩,⟨Z1032,(R u116 (R u84 Z2696 84) 116),Z4747,(R (R (R Z5630 u96 96) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7249 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1472 u30 30) u61 61),Z3437,Z4975⟩,⟨(R u65 Z428 65),(R (R Z1921 u102 102) u109 109),Z3860,(R Z5287 u109 109)⟩,⟨(R (R Z809 u96 96) u112 112),(R u62 (R u46 Z2358 46) 62),(R (R Z4439 u96 96) u109 109),Z5477⟩,⟨(R (R Z1100 u30 30) u54 54),Z2828,(R Z4818 u109 109),(R (R Z5718 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7407 u108 108),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3564,(R Z5007 u102 102)⟩,⟨Z535,Z2036,Z4014,(R (R Z5344 u96 96) u109 109)⟩,⟨Z884,Z2507,(R (R Z4547 u102 102) u124 124),(R Z5525 u112 112)⟩,⟨Z1182,(R u57 Z2946 57),(R (R Z4852 u102 102) u112 112),(R (R Z5740 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7723 u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u106 Z1746 106),Z3632,(R Z5044 u120 120)⟩,⟨Z628,(R u106 (R u74 Z2171 74) 106),(R Z4211 u102 102),Z5385⟩,⟨Z943,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4666 u112 112) u124 124),(R Z5568 u112 112)⟩,⟨(R u121 Z1270 121),(R u127 (R u121 Z3055 121) 127),(R Z4884 u112 112),(R (R (R Z5820 u109 109) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6864,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1389,Z3337,(R Z4949 u120 120)⟩,⟨(R u7 Z340 7),Z1825,Z3805,(R (R Z5239 u96 96) u109 109)⟩,⟨Z764,Z2249,(R Z4344 u112 112),Z5450⟩,⟨Z1046,Z2719,(R Z4788 u102 102),(R (R (R Z5635 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7274 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1498 u94 94) u125 125),Z3498,(R (R Z4983 u96 96) u109 109)⟩,⟨(R u106 (R u74 Z476 74) 106),(R u46 Z1926 46),Z3864,(R Z5292 u112 112)⟩,⟨(R u1 Z819 1),Z2401,(R Z4486 u112 112),(R Z5484 u109 109)⟩,⟨(R Z1125 u118 118),(R Z2850 u63 63),(R (R Z4831 u96 96) u112 112),(R (R (R Z5725 u102 102) u109 109) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7470 u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u65 Z1692 65),Z3572,Z5023⟩,⟨Z543,Z2047,Z4036,(R Z5356 u112 112)⟩,⟨(R u84 Z894 84),(R u121 Z2535 121),(R Z4614 u124 124),(R Z5537 u102 102)⟩,⟨Z1202,(R u121 Z2956 121),(R (R Z4856 u102 102) u120 120),(R (R Z5789 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z7759 u28 28) u108 108),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1765,Z3651,Z5196⟩,⟨(R u46 Z656 46),Z2198,(R Z4227 u112 112),(R Z5393 u109 109)⟩,⟨Z958,(R u116 Z2589 116),(R Z4714 u124 124),(R (R Z5599 u96 96) u102 102)⟩,⟨(R u121 Z1277 121),(R u121 Z3059 121),Z4890,(R (R Z5826 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6926,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1422 84),Z3357,(R Z4958 u109 109)⟩,⟨(R u71 Z361 71),(R Z1839 u52 52),Z3829,(R (R Z5260 u102 102) u109 109)⟩,⟨Z770,Z2259,(R Z4359 u120 120),(R Z5458 u102 102)⟩,⟨Z1070,(R (R Z2744 u54 54) u61 61),Z4793,(R (R Z5655 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z7320,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1558,Z3506,(R Z4987 u96 96)⟩,⟨(R u106 (R u74 Z484 74) 106),(R u7 Z1987 7),Z3881,Z5318⟩,⟨(R u65 Z845 65),(R (R Z2449 u109 109) u112 112),(R (R Z4528 u102 102) u112 112),(R Z5489 u112 112)⟩,⟨(R u7 Z1132 7),(R u127 Z2869 127),Z4840,(R (R (R Z5729 u102 102) u109 109) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z7557 u108 108),Z194,Z194⟩,(R u65 Z1700 65),Z3610,(R Z5032 u109 109)⟩,⟨Z553,(R (R (R Z2082 u102 102) u112 112) u120 120),Z4064,(R (R Z5366 u102 102) u112 112)⟩,⟨(R u84 Z905 84),(R u121 Z2544 121),(R Z4631 u109 109),(R Z5552 u112 112)⟩,⟨Z1235,(R u121 Z2963 121),Z4871,(R (R Z5799 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7824,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1791,Z3716,Z5203⟩,⟨(R u7 Z710 7),Z2210,(R Z4271 u102 102),Z5403⟩,⟨(R u84 Z1007 84),Z2613,Z4737,(R (R (R Z5605 u96 96) u102 102) u120 120)⟩,⟨Z1288,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4925,(R (R Z5848 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7211 u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1443 u96 96) u124 124),Z3388,Z4970⟩,⟨(R u1 Z398 1),Z1871,Z3835,Z5280⟩,⟨Z776,(R u46 Z2296 46),(R Z4396 u112 112),(R Z5473 u109 109)⟩,⟨Z1075,(R (R Z2769 u118 118) u125 125),(R Z4805 u109 109),(R (R Z5685 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7336,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u127 Z1597 127),Z3530,(R Z5003 u102 102)⟩,⟨Z503,(R u71 Z2016 71),Z3983,(R Z5332 u109 109)⟩,⟨(R u65 Z856 65),(R u46 Z2465 46),(R Z4535 u102 102),Z5495⟩,⟨(R u7 Z1149 7),(R (R (R Z2904 u52 52) u54 54) u64 64),Z4845,(R (R Z5734 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7623 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1712,Z3616,(R Z5038 u112 112)⟩,⟨(R u74 Z575 74),(R u121 (R u106 Z2117 106) 121),Z4191,(R (R Z5370 u102 102) u120 120)⟩,⟨Z932,(R u121 Z2551 121),(R Z4654 u112 112),(R (R Z5563 u109 109) u120 120)⟩,⟨(R u57 Z1250 57),(R u57 Z3022 57),(R Z4878 u109 109),(R Z5811 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1813,Z3760,Z5213⟩,⟨(R u7 Z725 7),Z2233,(R Z4286 u112 112),Z5425⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z2637 u52 52),(R Z4743 u109 109),(R (R (R Z5625 u96 96) u109 109) u112 112)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u128 (R u127 Z3246 127) 128),Z4931,(R Z6789 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6843 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1364 u28 28),Z3326,Z4940⟩,⟨(R u71 Z332 71),Z1820,Z3783,(R Z5227 u109 109)⟩,⟨(R u71 Z748 71),(R Z2240 u108 108),Z4335,(R (R Z5440 u96 96) u120 120)⟩,⟨Z1038,(R u116 (R u84 Z2702 84) 116),(R Z4748 u120 120),(R (R Z5632 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7253 u28 28) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1495 u94 94) u125 125),Z3446,(R Z4976 u120 120)⟩,⟨(R u65 Z431 65),(R (R Z1922 u102 102) u109 109),Z3861,(R Z5288 u109 109)⟩,⟨(R (R Z810 u96 96) u112 112),(R u62 (R u46 Z2362 46) 62),(R (R Z4442 u96 96) u112 112),(R Z5478 u120 120)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2831,Z4821,(R Z5719 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7419 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z1663 1),Z3566,(R (R Z5009 u102 102) u120 120)⟩,⟨Z538,Z2041,(R Z4022 u112 112),(R Z5346 u96 96)⟩,⟨(R Z885 u20 20),(R u57 Z2509 57),(R Z4594 u112 112),(R Z5533 u102 102)⟩,⟨Z1191,(R u57 Z2947 57),(R Z4853 u102 102),(R (R Z5744 u102 102) u120 120)⟩⟩,⟨⟨⟨Z290,(R Z7749 u28 28),Z290,Z290⟩,(R u106 Z1752 106),Z3635,Z5047⟩,⟨Z631,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z4212 u102 102),(R Z5387 u120 120)⟩,⟨(R u84 Z945 84),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4679,(R (R Z5569 u112 112) u120 120)⟩,⟨(R u121 Z1271 121),(R u127 (R u121 Z3056 121) 127),(R Z4885 u112 112),(R (R (R Z5821 u109 109) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6865 u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1391,Z3339,Z4954⟩,⟨(R u7 Z341 7),Z1827,Z3823,Z5249⟩,⟨Z765,Z2250,Z4345,(R Z5455 u102 102)⟩,⟨Z1054,(R (R Z2740 u54 54) u61 61),Z4790,(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z7283 u108 108),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1499 u125 125),Z3500,(R (R Z4984 u96 96) u112 112)⟩,⟨(R u106 (R u74 Z479 74) 106),(R u46 Z1929 46),Z3866,(R Z5293 u112 112)⟩,⟨(R u1 Z823 1),Z2402,(R (R Z4522 u102 102) u109 109),(R (R Z5485 u109 109) u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u127 Z2862 127),(R Z4833 u96 96),(R (R Z5726 u102 102) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7479 u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u65 Z1694 65),Z3579,Z5024⟩,⟨Z545,(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z4040 u120 120),(R Z5360 u120 120)⟩,⟨(R u84 Z901 84),(R u121 Z2538 121),(R (R Z4624 u109 109) u112 112),(R Z5538 u102 102)⟩,⟨(R Z1203 u20 20),(R u121 Z2957 121),(R (R Z4857 u102 102) u124 124),(R Z5792 u109 109)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z7787 u108 108),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1773,Z3656,(R Z5197 u102 102)⟩,⟨(R u74 Z689 74),Z2204,(R Z4228 u112 112),(R (R Z5394 u109 109) u120 120)⟩,⟨Z969,Z2596,(R Z4716 u124 124),(R (R (R Z5600 u96 96) u102 102) u109 109)⟩,⟨(R u121 Z1279 121),(R u121 Z3060 121),Z4894,(R (R Z5830 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6976,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1423,Z3382,Z4961⟩,⟨(R u71 Z362 71),(R Z1844 u52 52),Z3830,(R (R Z5261 u102 102) u112 112)⟩,⟨Z771,Z2260,(R Z4360 u120 120),(R Z5459 u102 102)⟩,⟨Z1072,Z2761,Z4794,(R (R Z5656 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z7326,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1559,Z3519,(R (R Z4988 u96 96) u120 120)⟩,⟨(R u106 (R u74 Z485 74) 106),(R u7 Z1993 7),(R Z3930 u102 102),(R Z5319 u109 109)⟩,⟨(R u65 Z847 65),Z2459,(R Z4531 u102 102),(R Z5490 u112 112)⟩,⟨(R u7 Z1135 7),Z2888,(R Z4842 u112 112),(R (R (R Z5730 u102 102) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7572,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1701 65),Z3611,(R (R Z5034 u109 109) u124 124)⟩,⟨(R (R Z569 u10 10) u28 28),Z2083,(R Z4094 u112 112),(R Z5367 u102 102)⟩,⟨(R u84 Z906 84),(R u121 Z2547 121),(R (R Z4643 u109 109) u124 124),(R (R Z5559 u109 109) u112 112)⟩,⟨(R u57 Z1239 57),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4872,Z5802⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7843 u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1793,Z3735,(R Z5205 u120 120)⟩,⟨(R u7 Z713 7),Z2212,(R Z4272 u102 102),(R Z5409 u120 120)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2632,(R Z4738 u96 96),(R (R Z5618 u96 96) u112 112)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4926 u102 102),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7223 u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1447,Z3425,(R Z4971 u109 109)⟩,⟨(R u1 Z401 1),Z1879,Z3854,Z5281⟩,⟨Z777,(R Z2321 u61 61),Z4399,(R Z5474 u112 112)⟩,⟨Z1076,(R (R Z2770 u118 118) u125 125),(R Z4806 u112 112),(R Z5687 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1614,Z3531,(R (R Z5004 u102 102) u109 109)⟩,⟨Z515,(R u71 Z2019 71),Z3984,(R Z5333 u112 112)⟩,⟨Z859,(R u46 Z2467 46),(R Z4539 u102 102),(R Z5496 u120 120)⟩,⟨(R u71 Z1167 71),(R u57 Z2939 57),(R Z4846 u120 120),(R (R (R Z5735 u102 102) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7689 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1724,Z3617,(R (R Z5039 u112 112) u120 120)⟩,⟨(R u74 Z584 74),(R u121 (R u106 Z2119 106) 121),Z4195,(R Z5382 u109 109)⟩,⟨Z935,Z2556,(R Z4659 u112 112),(R (R Z5564 u109 109) u124 124)⟩,⟨(R u57 Z1251 57),(R u57 Z3032 57),(R Z4879 u109 109),(R (R Z5817 u109 109) u112 112)⟩⟩,⟨⟨(R u71 Z324 71),Z1814,Z3763,(R Z5214 u109 109)⟩,⟨(R u71 Z739 71),(R Z2236 u108 108),Z4291,(R (R Z5432 u96 96) u102 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u116 Z2642 116),(R Z4744 u112 112),(R (R Z5626 u96 96) u109 109)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u127 Z3257 127),Z4932,Z6811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6844 u28 28) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1370,Z3333,(R Z4941 u102 102)⟩,⟨(R u71 Z333 71),Z1822,Z3789,(R Z5228 u112 112)⟩,⟨(R u71 Z749 71),Z2247,(R Z4342 u112 112),(R Z5443 u102 102)⟩,⟨Z1041,(R u116 (R u84 Z2708 84) 116),Z4772,(R (R Z5633 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7261 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1496 u94 94) u125 125),Z3489,(R (R Z4980 u96 96) u102 102)⟩,⟨(R u106 (R u74 Z470 74) 106),(R Z1923 u109 109),Z3862,(R (R Z5289 u109 109) u120 120)⟩,⟨(R u1 Z814 1),(R u62 (R u46 Z2364 46) 62),(R (R Z4460 u96 96) u120 120),(R (R Z5481 u109 109) u112 112)⟩,⟨Z1108,Z2837,(R Z4829 u96 96),(R Z5720 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7449 u28 28) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z1666 1),Z3568,(R Z5021 u109 109)⟩,⟨Z540,Z2042,Z4027,(R Z5347 u96 96)⟩,⟨(R Z887 u20 20),(R u57 Z2512 57),(R Z4595 u112 112),(R (R Z5534 u102 102) u109 109)⟩,⟨Z1196,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4854 u102 102),(R (R Z5745 u102 102) u124 124)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z7750 u28 28) u108 108),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u106 Z1758 106),Z3645,(R Z5048 u120 120)⟩,⟨(R Z651 u109 109),Z2194,Z4219,(R (R Z5390 u109 109) u112 112)⟩,⟨(R u84 Z947 84),(R (R Z2585 u54 54) u58 58),(R Z4683 u120 120),(R (R Z5570 u112 112) u124 124)⟩,⟨(R u121 Z1274 121),(R u127 (R u121 Z3057 121) 127),(R (R Z4886 u112 112) u120 120),(R Z5823 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6874 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1392,Z3351,(R Z4955 u102 102)⟩,⟨(R u7 Z343 7),Z1831,Z3824,(R Z5250 u109 109)⟩,⟨Z768,Z2251,Z4347,(R (R Z5456 u102 102) u109 109)⟩,⟨Z1056,(R (R Z2741 u54 54) u61 61),(R Z4791 u109 109),(R Z5639 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7284,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1553,Z3503,(R Z4985 u96 96)⟩,⟨(R u106 (R u74 Z481 74) 106),(R u7 Z1984 7),Z3868,(R Z5294 u112 112)⟩,⟨(R u1 Z825 1),(R Z2425 u63 63),(R (R Z4524 u102 102) u109 109),(R (R Z5486 u109 109) u124 124)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u127 Z2865 127),(R Z4834 u96 96),(R (R Z5727 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7547,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u65 Z1695 65),Z3589,Z5025⟩,⟨Z546,(R (R Z2078 u102 102) u112 112),(R Z4042 u124 124),(R Z5364 u102 102)⟩,⟨(R u84 Z902 84),(R u121 Z2541 121),(R Z4627 u109 109),(R (R Z5539 u102 102) u120 120)⟩,⟨(R u84 Z1209 84),(R u121 Z2961 121),(R Z4868 u109 109),(R Z5796 u112 112)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z7808 u108 108),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1782,Z3658,Z5199⟩,⟨(R (R Z702 u94 94) u110 110),Z2207,Z4255,(R Z5397 u112 112)⟩,⟨(R u84 Z997 84),(R u116 Z2602 116),Z4734,(R (R (R Z5601 u96 96) u102 102) u112 112)⟩,⟨(R u121 Z1280 121),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4898 u120 120),(R (R Z5832 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7182,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1428 84),Z3385,Z4962⟩,⟨(R u71 Z363 71),(R u116 Z1847 116),Z3832,(R Z5262 u102 102)⟩,⟨Z774,Z2261,Z4387,(R Z5460 u102 102)⟩,⟨Z1073,(R (R Z2766 u118 118) u125 125),(R Z4796 u120 120),(R Z5673 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7333 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1579 u63 63),Z3522,(R Z4991 u102 102)⟩,⟨(R u106 (R u74 Z486 74) 106),(R u7 Z1995 7),Z3939,(R Z5320 u112 112)⟩,⟨(R u65 Z849 65),Z2461,(R Z4532 u102 102),(R (R Z5491 u112 112) u120 120)⟩,⟨(R u7 Z1137 7),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4843,(R (R Z5732 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7613,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1704 65),Z3613,(R Z5036 u112 112)⟩,⟨(R (R Z570 u10 10) u28 28),(R u57 Z2095 57),Z4099,(R Z5368 u102 102)⟩,⟨Z908,(R u121 Z2548 121),(R Z4650 u112 112),(R Z5560 u109 109)⟩,⟨(R u57 Z1242 57),(R u57 Z3020 57),(R Z4873 u120 120),Z5803⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7845 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1799,Z3752,Z5208⟩,⟨(R u7 Z716 7),Z2213,Z4279,(R Z5420 u102 102)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z2634 u52 52),(R Z4740 u102 102),(R Z5620 u96 96)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u128 (R u127 Z3244 127) 128),Z4928,(R Z6760 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7232,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1469 u30 30) u61 61),Z3427,(R Z4972 u112 112)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1893,Z3858,(R (R Z5285 u109 109) u112 112)⟩,⟨(R (R Z807 u96 96) u112 112),(R u62 (R u46 Z2351 46) 62),(R (R Z4427 u96 96) u102 102),Z5475⟩,⟨Z1077,Z2825,Z4809,(R Z5703 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7338,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3546,(R (R Z5005 u102 102) u112 112)⟩,⟨Z519,(R u71 Z2021 71),Z3991,(R (R Z5341 u96 96) u102 102)⟩,⟨Z864,(R u46 Z2469 46),(R (R Z4542 u102 102) u120 120),Z5499⟩,⟨(R u71 Z1169 71),(R u57 Z2941 57),(R Z4850 u102 102),(R (R (R Z5736 u102 102) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1734 u42 42),Z3619,Z5042⟩,⟨(R Z597 u108 108),(R u121 Z2123 121),Z4199,(R Z5383 u112 112)⟩,⟨(R Z938 u20 20),Z2560,(R (R Z4662 u112 112) u120 120),(R Z5566 u112 112)⟩,⟨(R u121 Z1265 121),(R u57 Z3033 57),(R (R Z4881 u109 109) u124 124),(R (R Z5818 u109 109) u112 112)⟩⟩,⟨⟨(R u71 Z327 71),Z1815,Z3776,(R Z5215 u112 112)⟩,⟨(R u71 Z742 71),(R Z2237 u108 108),(R Z4303 u120 120),(R Z5434 u96 96)⟩,⟨(R u84 Z1017 84),(R u116 Z2645 116),Z4745,(R (R Z5628 u96 96) u109 109)⟩,⟨Z1341,(R u127 (R Z3263 u125 125) 127),Z4933,(R Z6829 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6860,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1388,Z3335,(R Z4945 u112 112)⟩,⟨(R u7 Z339 7),Z1823,Z3803,(R Z5235 u96 96)⟩,⟨Z759,Z2248,(R Z4343 u112 112),(R Z5447 u112 112)⟩,⟨Z1044,(R (R (R u116 Z2713 116) u120 120) u124 124),(R Z4776 u109 109),(R (R Z5634 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7273,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1497 u94 94) u125 125),Z3495,(R Z4982 u96 96)⟩,⟨(R u106 (R u74 Z473 74) 106),Z1925,Z3863,(R (R Z5290 u109 109) u124 124)⟩,⟨(R u1 Z817 1),(R u62 (R u46 Z2368 46) 62),Z4478,(R Z5482 u109 109)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2838,(R (R Z4830 u96 96) u109 109),(R (R Z5722 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7464 u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z1689 65),Z3570,(R Z5022 u112 112)⟩,⟨Z541,Z2044,Z4034,(R (R Z5349 u96 96) u120 120)⟩,⟨(R u84 Z891 84),(R u57 Z2518 57),Z4599,(R (R Z5535 u102 102) u112 112)⟩,⟨Z1197,(R u121 Z2955 121),(R Z4855 u102 102),(R (R Z5748 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z7755 u28 28) u108 108),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1761 u102 102),Z3649,(R Z5051 u120 120)⟩,⟨Z652,Z2196,(R Z4223 u109 109),(R Z5391 u109 109)⟩,⟨(R u84 Z952 84),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4711 u120 120),(R (R Z5591 u96 96) u112 112)⟩,⟨(R u121 Z1276 121),(R u121 Z3058 121),Z4889,(R (R Z5825 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6878 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1393,Z3352,Z4957⟩,⟨(R u7 Z344 7),Z1836,Z3828,(R Z5259 u102 102)⟩,⟨Z769,Z2252,Z4348,(R (R Z5457 u102 102) u112 112)⟩,⟨Z1058,(R (R Z2743 u54 54) u61 61),(R Z4792 u112 112),(R Z5643 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7314,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1554,Z3505,(R Z4986 u96 96)⟩,⟨(R u106 (R u74 Z482 74) 106),(R u7 Z1986 7),Z3875,(R Z5316 u102 102)⟩,⟨(R u65 Z843 65),(R u127 Z2444 127),(R (R Z4526 u102 102) u112 112),(R Z5488 u112 112)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u127 Z2866 127),(R (R Z4835 u96 96) u120 120),(R (R Z5728 u102 102) u109 109)⟩⟩,⟨⟨⟨Z189,(R Z7548 u108 108),Z189,Z189⟩,(R u65 Z1698 65),Z3591,(R (R Z5029 u109 109) u112 112)⟩,⟨Z551,(R (R Z2081 u112 112) u120 120),Z4063,(R (R Z5365 u102 102) u109 109)⟩,⟨(R u84 Z903 84),(R u121 Z2542 121),(R Z4628 u109 109),(R Z5551 u109 109)⟩,⟨(R u84 Z1220 84),(R u121 Z2962 121),(R Z4869 u112 112),(R Z5797 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7823 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1788,Z3665,(R Z5200 u109 109)⟩,⟨(R u7 Z707 7),Z2209,Z4259,(R Z5399 u112 112)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z2611 u118 118) u122 122),Z4735,(R (R Z5603 u96 96) u102 102)⟩,⟨Z1282,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4899 u124 124),(R (R Z5840 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7198 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1434 84),Z3386,(R Z4963 u120 120)⟩,⟨(R u71 Z368 71),(R Z1866 u108 108),Z3833,(R Z5263 u102 102)⟩,⟨Z775,Z2262,(R Z4394 u112 112),(R (R Z5461 u102 102) u120 120)⟩,⟨Z1074,(R (R Z2767 u118 118) u125 125),(R Z4802 u102 102),(R (R Z5680 u109 109) u112 112)⟩⟩,⟨⟨⟨Z88,Z7335,Z88,Z88⟩,(R u127 Z1592 127),Z3528,(R Z4995 u112 112)⟩,⟨(R u74 Z487 74),(R u71 Z2007 71),(R Z3947 u112 112),(R Z5324 u120 120)⟩,⟨(R u65 Z854 65),Z2463,(R Z4533 u102 102),Z5494⟩,⟨(R u7 Z1141 7),(R (R (R Z2900 u52 52) u54 54) u64 64),Z4844,(R (R Z5733 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7614 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1706,Z3615,(R Z5037 u112 112)⟩,⟨(R Z571 u28 28),(R u121 (R u106 Z2112 106) 121),(R Z4114 u124 124),(R Z5369 u102 102)⟩,⟨Z917,(R u121 Z2550 121),(R Z4651 u112 112),(R Z5562 u109 109)⟩,⟨(R u57 Z1248 57),(R u57 Z3021 57),(R (R Z4876 u109 109) u112 112),Z5807⟩⟩,⟨⟨(R u71 Z321 71),Z1805,Z3756,Z5210⟩,⟨(R u7 Z723 7),Z2214,(R Z4283 u109 109),(R Z5424 u112 112)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z2635 u52 52),Z4742,(R Z5621 u96 96)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u128 (R u127 Z3245 127) 128),(R Z4929 u109 109),Z6788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7244 u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1470 u30 30) u61 61),Z3433,Z4974⟩,⟨(R u65 Z424 65),(R (R Z1919 u102 102) u109 109),Z3859,(R Z5286 u109 109)⟩,⟨(R (R Z808 u96 96) u112 112),(R u62 (R u46 Z2356 46) 62),(R (R Z4428 u96 96) u102 102),Z5476⟩,⟨(R (R Z1098 u30 30) u54 54),Z2826,(R Z4815 u102 102),(R (R Z5717 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7377,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3563,(R Z5006 u102 102)⟩,⟨Z529,Z2030,Z4002,(R Z5343 u96 96)⟩,⟨Z882,(R Z2479 u64 64),(R (R Z4544 u102 102) u120 120),(R (R Z5514 u96 96) u112 112)⟩,⟨(R u71 Z1171 71),(R u57 Z2945 57),(R (R Z4851 u102 102) u109 109),(R Z5738 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7714 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u106 Z1740 106),Z3620,Z5043⟩,⟨Z621,(R u121 Z2125 121),Z4207,Z5384⟩,⟨(R Z940 u20 20),Z2570,(R (R Z4664 u112 112) u120 120),(R Z5567 u112 112)⟩,⟨(R u121 Z1268 121),(R u57 Z3034 57),(R Z4883 u112 112),(R (R Z5819 u109 109) u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z1818,Z3778,Z5216⟩,⟨(R u71 Z745 71),(R Z2238 u108 108),Z4315,(R Z5437 u96 96)⟩,⟨Z1023,Z2665,Z4746,(R (R (R Z5629 u96 96) u109 109) u120 120)⟩,⟨Z1358,Z3317,(R Z4934 u120 120),(R Z6839 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13330 ok13330)
