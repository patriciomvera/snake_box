import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s13337 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7969930296323065118788) (lf 155659) (lf 155659)) (lf 93091568025196665124454420) (lf 8121147479) (lf 117654187327528)) (node (lf 1695879) (lf 4765294659) (lf 3539285) (lf 963872582892437562)) (node (lf 972865490711117960) (lf 1728707) (lf 9329115176) (lf 8781370831999322030092)) (node (lf 102815948431523) (lf 13134604253569890156580) (lf 837768490630152220) (lf 7453376403172240179226))) (node (node (node (lf 4630618117) (lf 8191327260602071187536) (lf 4630618117) (lf 4630618117)) (lf 1107989974220161174) (lf 3449251) (lf 810742496564248620)) (node (lf 11879587985) (lf 12027736546106338197510) (lf 3441003) (lf 126450683084884)) (node (lf 6375596059) (lf 9076770979996205891734) (lf 9060679776) (lf 8781541973183208931348)) (node (lf 96768634470564) (lf 16108011748) (lf 102260219002908) (lf 7969849211738563002400))) (node (node (lf 1630343) (lf 11584834534455804051498) (lf 3244321) (lf 837768494790950964)) (node (lf 83572884127876) (lf 1053955576127045770) (lf 3187075) (lf 8855473100950141190230)) (node (lf 11476983971) (lf 14564376728) (lf 774702704428941336) (lf 7010555464011580047382)) (node (lf 16040452263) (lf 132507192090831) (lf 819749693805658152) (lf 8781442903887011250214))) (node (node (lf 79174300680324) (lf 1564735) (lf 3260741) (lf 8634103146174271488052)) (node (lf 2214797335) (lf 6375989319) (lf 9060679691) (lf 7674584199774221926408)) (node (lf 1368103) (lf 1859683) (lf 1026904285978066968) (lf 7010483408616565243930)) (node (lf 3691421747) (lf 811059) (lf 963870381587218472) (lf 7969885249331675054128)))) (node (node (node (node (lf 1106053) (lf 7674755370644922777670) (lf 1106053) (lf 1106053)) (lf 99517749035156) (lf 7986798647) (lf 117655797940264)) (node (lf 7600842271574581133446) (lf 13624729795) (lf 3408225) (lf 8053751884)) (node (lf 837756402512576650) (lf 12544308436063486623764) (lf 98965107179572) (lf 7674737324360576057356)) (node (lf 8633859947400709554314) (lf 125909249589412) (lf 1026919677798285340) (lf 7674755346455666966554))) (node (node (lf 11074084997) (lf 450601) (lf 3195149) (lf 94566053675052)) (node (lf 5570224147) (lf 15503777987) (lf 3457393) (lf 1053967664244621396)) (node (lf 10671579287) (lf 53332287348821) (lf 128652189565034) (lf 8781623037976501747732)) (node (lf 1433647) (lf 1630361895557480490) (lf 8053686300) (lf 8781532972581023940640))) (node (node (lf 106507) (lf 104466155454618) (lf 3424565) (lf 1053941275965358132)) (node (lf 84022336846697872777953286) (lf 44535388872717) (lf 3416479) (lf 125352379449440)) (node (lf 55528357437477) (lf 14966939803) (lf 819738703118647320) (lf 7674638250666331865110)) (node (lf 62125695672361) (lf 1080995317645164718) (lf 98961147199528) (lf 8781532978078582079530))) (node (node (lf 647215) (lf 4228341815) (lf 3260743) (lf 1053941276905127988)) (node (lf 2214797333) (lf 13893198023) (lf 83571944194072) (lf 7969786148149640167432)) (node (lf 1035923583015338118) (lf 15504023779) (lf 94560953106460) (lf 8781370839695903424538)) (node (lf 12282405043) (lf 2023603) (lf 1053942375476805672) (lf 8781623053369664536624)))) (node (node (node (node (lf 1597573) (lf 8191291226307494019142) (lf 1597573) (lf 1597573)) (lf 7986405399) (lf 8121147481) (lf 125352379449384)) (node (lf 3288604689) (lf 1613893) (lf 3391845) (lf 1053968763756265548)) (node (lf 10478020867438799962124) (lf 52232775721031) (lf 102263910498362) (lf 8781587004781436207116)) (node (lf 11068316686594672508964) (lf 13208400242012121219110) (lf 98964099989532) (lf 8191327230915257237530))) (node (node (lf 11074183301) (lf 434201) (lf 3326223) (lf 8486466138791496826924)) (node (lf 14161191059) (lf 1712325) (lf 3424627) (lf 128650914381908)) (node (lf 1318945) (lf 53332287348761) (lf 774702701744554008) (lf 6272613643467817746454)) (node (lf 7449600047) (lf 129207784521898) (lf 8053751836) (lf 8781559994178788212768))) (node (node (lf 1155211) (lf 4094124085) (lf 3350935) (lf 1035926877187506228)) (node (lf 100615582834835) (lf 1695823) (lf 3539325) (lf 1053967665184194660)) (node (lf 125905692565667) (lf 122609909481630) (lf 1035911484024717336) (lf 7305766419586253045782)) (node (lf 132503030849709) (lf 202317723467824) (lf 1026919677798285352) (lf 7969930282029413957674))) (node (node (lf 1302673) (lf 516157) (lf 3342667) (lf 100063611879478)) (node (lf 84122774184073) (lf 62127843418129) (lf 117656804573212) (lf 7453178237092054122508)) (node (lf 2751782921) (lf 15772475619) (lf 810742494416699420) (lf 8191120065332397817882)) (node (lf 12550856883) (lf 135255098540210) (lf 128649974612008) (lf 7969930293024530235454)))) (node (node (node (node (lf 1335443) (lf 7969930299621600002122) (lf 1335443) (lf 1335443)) (lf 135802505322663) (lf 210014640652350) (lf 1080992560946429992)) (node (lf 10805715085) (lf 15369543875) (lf 3408231) (lf 117654187327572)) (node (lf 2214846487) (lf 103367511432038939215151126) (lf 9060679764) (lf 7010438369321756573716)) (node (lf 97318390292621) (lf 16175128805) (lf 100062001020956) (lf 7969786161343779700768))) (node (node (lf 581639) (lf 991273) (lf 3326231) (lf 1053936878858616876)) (node (lf 46732801187861) (lf 1777801) (lf 3424633) (lf 1080981565830070358)) (node (lf 10805821584) (lf 66526426865689) (lf 83568521183256) (lf 7969714098252183502870)) (node (lf 11745452199) (lf 7584211051) (lf 126451891093532) (lf 8781623044573571514400))) (node (node (lf 1155085) (lf 499741) (lf 3547567) (lf 963869284357554228)) (node (lf 7895918115861830975622) (lf 7449747535) (lf 3441023) (lf 1071953476190060592)) (node (lf 125906229436549) (lf 53332287299617) (lf 8486466127796380549144) (lf 7674755344256643710998)) (node (lf 1080961229026328720) (lf 974947) (lf 98964099989544) (lf 8191210149419573297200))) (node (node (lf 1433739) (lf 499745) (lf 3244369) (lf 1053942376416755766)) (node (lf 720660063086346376) (lf 5839167571) (lf 100059182333963) (lf 7231844329804901122060)) (node (lf 10920688686960707141640) (lf 15772442787) (lf 94563637493788) (lf 7969786158045244817434)) (node (lf 12550824083) (lf 958517) (lf 125351037141032) (lf 8781623061066245931070))))) (node (node (node (node (node (lf 548875) (lf 8191291225207982391364) (lf 548875) (lf 548875)) (lf 99517816152213) (lf 974951) (lf 1026938369496236072)) (node (lf 1433759) (lf 5033730115) (lf 3408215) (lf 102262635233338)) (node (lf 1269787) (lf 1728659) (lf 819754097288069172) (lf 7305676342096147333132)) (node (lf 129205167038635) (lf 1603345245796859940) (lf 98961147199516) (lf 7674737332057157451802))) (node (node (node (lf 4630683653) (lf 8781623070961850581072) (lf 4630683653) (lf 4630683653)) (lf 1107986125593821334) (lf 3482023) (lf 8633886968994110799916)) (node (lf 1204243) (lf 12027736550504384708614) (lf 3457387) (lf 131948912312404)) (node (lf 4228112407) (lf 9076798002144061472918) (lf 125353386246244) (lf 7969930269934786052116)) (node (lf 96768634470540) (lf 61030076604459) (lf 963872580610506780) (lf 8191210140623480274976))) (node (node (lf 1122313) (lf 11584834534455804051482) (lf 3408169) (lf 98962489573428)) (node (lf 810731505810817156) (lf 44535388921925) (lf 3219847) (lf 1035945570093285462)) (node (lf 12013854883) (lf 1663131) (lf 7895981166252251250712) (lf 7231916392896497319958)) (node (lf 16040583343) (lf 132507192090799) (lf 1026915279751708712) (lf 8191210143922015158310))) (node (node (lf 139275) (lf 4228341815) (lf 3162439) (lf 1026919679140855860)) (node (lf 48930482233367) (lf 7449731143) (lf 83571943735320) (lf 6494001586253917896712)) (node (lf 56628540153895) (lf 6913040483) (lf 1035911485232824344) (lf 7305631313796454940698)) (node (lf 3959857203) (lf 13651122103079349665842) (lf 100062001020968) (lf 8781541988576371720240)))) (node (node (node (node (lf 1138821) (lf 8191264204709729747014) (lf 1138821) (lf 1138821)) (lf 12148048020) (lf 16577781975) (lf 128649974775848)) (node (lf 2214731789) (lf 14161633475) (lf 3490145) (lf 117655797940300)) (node (lf 18143888236557) (lf 12544308434414017740820) (lf 98965375615028) (lf 8781541968785162420236)) (node (lf 8633913991695749628042) (lf 1892455) (lf 1035926877187244060) (lf 7969930273233320935450))) (node (node (lf 10000375941) (lf 450585) (lf 3162383) (lf 963864884029325356)) (node (lf 10134659219) (lf 15503909063) (lf 3482023) (lf 125352379449428)) (node (lf 12819095707) (lf 66526426882133) (lf 131950456012912) (lf 5903651740395191353366)) (node (lf 7449485359) (lf 130857656139978) (lf 125351037141020) (lf 7674737335355692335136))) (node (node (lf 221195) (lf 104466155389082) (lf 3506485) (lf 98964100186164)) (node (lf 84023517438318590189256710) (lf 1495239061920104516) (lf 3441021) (lf 126451891093600)) (node (lf 55528894308389) (lf 122059885199514) (lf 83570937397272) (lf 7969786155846221561878)) (node (lf 7583703085) (lf 62129856716849) (lf 98961684070440) (lf 7674737340853250474026))) (node (node (lf 81605370723245044590002182) (lf 105015911309471) (lf 3342663) (lf 1080962874669400116)) (node (lf 1677893641) (lf 16040714443) (lf 83571944390680) (lf 8781442887394336833544)) (node (lf 1035927981061849222) (lf 15772459235) (lf 98959536488476) (lf 7305676349792728727578)) (node (lf 12550840499) (lf 1859795) (lf 1080963973643681832) (lf 8781532989073698357310)))) (node (node (node (node (lf 1204359) (lf 8781587036667273412678) (lf 1204359) (lf 1204359)) (lf 105015642841255) (lf 1693419988264583256) (lf 1053968763756265512)) (node (lf 5436088337) (lf 55531042086981) (lf 3424613) (lf 126451891093580)) (node (lf 10478020865789331144716) (lf 48934106488855) (lf 117656804573268) (lf 8781623033578455236620)) (node (lf 11068316684945203691532) (lf 15504007335) (lf 837769590141796380) (lf 7231916398394055458848))) (node (node (lf 13221666949) (lf 991285) (lf 3211543) (lf 8855401020266358947884)) (node (lf 10403111059) (lf 1777861) (lf 3252619) (lf 131949449314388)) (node (lf 6509830173) (lf 66526426882073) (lf 810731499300388888) (lf 6493974572352735019030)) (node (lf 11879702699) (lf 1071985919098699946) (lf 117655797940252) (lf 7969930276531855818784))) (node (node (lf 1269899) (lf 4094124061) (lf 3408193) (lf 1053941275965423668)) (node (lf 100615985504407) (lf 5436465227) (lf 3359103) (lf 1053968764695822438)) (node (lf 125906229436579) (lf 53332690018385) (lf 1080947480969510936) (lf 7674701301061115166742)) (node (lf 132503030833297) (lf 16175194289) (lf 1035926877187244072) (lf 8781623050071129653290))) (node (node (lf 1433745) (lf 516145) (lf 3490125) (lf 963870383869182006)) (node (lf 119307280507029) (lf 12396716465226540220432) (lf 9060679708) (lf 7674539165976971395084)) (node (lf 3288670245) (lf 15504007363) (lf 819749693805658140) (lf 8781415875692177211418)) (node (lf 12282388643) (lf 991349) (lf 8053686312) (lf 8191291221909447508030)))) (node (node (node (node (lf 1597587) (lf 8191291228506517274698) (lf 1597587) (lf 1597587)) (lf 135801968320663) (lf 210014640521278) (lf 128650914381864)) (node (lf 11879456909) (lf 15369543813) (lf 3457383) (lf 1035945568885194836)) (node (lf 4228128799) (lf 9076798002144061571270) (lf 117656804655190) (lf 6493974571253223391252)) (node (lf 95119232770189) (lf 1892581) (lf 1026920777309929500) (lf 8191147090228696973344))) (node (node (lf 1122439) (lf 991257) (lf 3375389) (lf 1080958476622889004)) (node (lf 46732801122309) (lf 1663051) (lf 3449251) (lf 117655798022230)) (node (lf 10805772432) (lf 66526963769369) (lf 83569326489624) (lf 8191075027137100775446)) (node (lf 12819226795) (lf 7584211047) (lf 128650914381852) (lf 8781650066171335786528))) (node (node (lf 42334217805837) (lf 4094074925) (lf 3178821) (lf 1026919677798645812)) (node (lf 1253401) (lf 5302214727) (lf 3473791) (lf 5534689829625983565832)) (node (lf 810742502000967812) (lf 1585320401457315920) (lf 8855401009271242670104) (lf 7969903249436533407766)) (node (lf 131953275027600) (lf 974931) (lf 837769590141796392) (lf 7969876242132420296752))) (node (node (lf 1695883) (lf 401441) (lf 3391829) (lf 1080963974181027894)) (node (lf 972865490711134356) (lf 1761491) (lf 125353654517800) (lf 7453205258689818394636)) (node (lf 1400875) (lf 1876069) (lf 963864884028997660) (lf 7305793443383040573466)) (node (lf 1482805) (lf 2023543) (lf 128649974677544) (lf 7674737355146901635140))))) (node (node (node (node (node (lf 548883) (lf 8781587035567761784900) (lf 548883) (lf 548883)) (lf 12148162724) (lf 974935) (lf 1053959967663112232)) (node (lf 1695903) (lf 5033746499) (lf 3490135) (lf 8855473085556978401338)) (node (lf 12550660251) (lf 48933972254741) (lf 963869285364187188) (lf 7453250294686092181516)) (node (lf 129205167022243) (lf 15369789605) (lf 98961684070428) (lf 8191246166121964421146))) (node (node (node (lf 9463472261) (lf 8781650092559614853200) (lf 9463472261) (lf 9463472261)) (lf 1107989974220062870) (lf 3383707) (lf 810742498980167724)) (node (lf 1543675923) (lf 12027736550504854511622) (lf 3285391) (lf 8053850196)) (node (lf 6375596055) (lf 9076798001593970114710) (lf 125353654681700) (lf 8781587009179482718228)) (node (lf 95119165653132) (lf 1630363545429098570) (lf 1026922976333217820) (lf 7453367399271520305184))) (node (node (lf 10268844169) (lf 105015911211163) (lf 3457325) (lf 1026919677798481972)) (node (lf 98966046916740) (lf 44535388921869) (lf 3375485) (lf 1053959968602800214)) (node (lf 15235080355) (lf 14967005387) (lf 774702706844860440) (lf 7305703369191469744150)) (node (lf 1450033) (lf 1080995317913796814) (lf 94566053412904) (lf 7969786166841337839658))) (node (node (lf 253969) (lf 516155) (lf 3211591) (lf 8855473082258443518004)) (node (lf 1677910025) (lf 7449862223) (lf 810731505138958360) (lf 7674593206973476683784)) (node (lf 127005875364007) (lf 7181475939) (lf 1053925883742339096) (lf 7674566195271317061658)) (node (lf 3557187619) (lf 2023651) (lf 1026920777309929512) (lf 7969930285327948841008)))) (node (node (node (node (lf 1204357) (lf 8781560015069509140550) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 16577781943) (lf 8053850152)) (node (lf 3288473613) (lf 15235375299) (lf 3514795) (lf 8053850188)) (node (lf 15944730714125) (lf 12544308436063486509076) (lf 100064618610742) (lf 7969930265536739541004)) (node (lf 1417261) (lf 56631493189671) (lf 1053941275965161500) (lf 8191291202118238208026))) (node (node (lf 11074117765) (lf 991287) (lf 3244303) (lf 1053936877918912556)) (node (lf 10403094675) (lf 127008023044291) (lf 3359091) (lf 1053968763756265556)) (node (lf 12819095703) (lf 48934106603545) (lf 83565568294936) (lf 7010456384819777716246)) (node (lf 4228243499) (lf 130857656139946) (lf 126450682986524) (lf 8781541979780278698016))) (node (node (lf 352267) (lf 102816283967642) (lf 3359035) (lf 98962489638964)) (node (lf 84023517546404981246148614) (lf 1495239061920104460) (lf 3473789) (lf 128650914381920)) (node (lf 55528894341157) (lf 1826911) (lf 963853888913047576) (lf 8781442895090918227990)) (node (lf 7583703081) (lf 202317723713616) (lf 963869282075574312) (lf 7969885246033140170794))) (node (node (lf 1187979) (lf 105015844126878) (lf 3195211) (lf 837769594302578742)) (node (lf 2214797321) (lf 8781650092566125297862) (lf 83572212826136) (lf 6272586616372495335436)) (node (lf 2751782949) (lf 15369789635) (lf 100059182333980) (lf 7674611231267590848538)) (node (lf 12148170915) (lf 1859763) (lf 100063611633704) (lf 7674737351848366751806)))) (node (node (node (node (lf 1204363) (lf 8781623065464292442182) (lf 1204363) (lf 1204363)) (lf 100617327796375) (lf 25502318652) (lf 1080990361923141672)) (node (lf 5436219409) (lf 11953940561512599404548) (lf 3457381) (lf 128650914381900)) (node (lf 10478020867438799912972) (lf 52232641372183) (lf 9060483156) (lf 5903633724897170210836)) (node (lf 11068316686594672459788) (lf 16040911015) (lf 100060658843676) (lf 7305703374689027883040))) (node (node (lf 1105927) (lf 8120606761) (lf 3227927) (lf 963864886311043116)) (node (lf 1220629) (lf 1613961) (lf 3375481) (lf 1026938369496318038)) (node (lf 87046200935750735069642768) (lf 66526963769429) (lf 819738698689347608) (lf 7010483406417541988374)) (node (lf 11879702695) (lf 1957999) (lf 8053850140) (lf 8191291205416773091360))) (node (node (lf 1400971) (lf 499765) (lf 3440961) (lf 98964100251700)) (node (lf 118209782161559) (lf 5436465223) (lf 3383707) (lf 1080990362460094566)) (node (lf 99517413499013) (lf 53332690018337) (lf 83570937462808) (lf 7969849206241004863510)) (node (lf 97318457409680) (lf 132507124760752) (lf 1053941275965161512) (lf 7674701315354766327856))) (node (node (lf 1695889) (lf 516129) (lf 3178833) (lf 1026920778652483638)) (node (lf 88520954912905) (lf 12396716473473078771728) (lf 98965375057960) (lf 8781343810401557757964)) (node (lf 2751766537) (lf 15504007331) (lf 837764092583575580) (lf 7305703371390492999706)) (node (lf 12282388627) (lf 958565) (lf 117653516222504) (lf 8781587032269226901566)))) (node (node (node (node (lf 1597603) (lf 8781587038866296668234) (lf 1597603) (lf 1597603)) (lf 855784546461073558) (lf 210014103650366) (lf 131949449314344)) (node (lf 10805715081) (lf 56630687883331) (lf 3359083) (lf 1080981565829988436)) (node (lf 2080595991) (lf 8191327264458147414166) (lf 1053959969877868630) (lf 7969786154746709934100)) (node (lf 97318390243469) (lf 1974503) (lf 100063611633692) (lf 8781442900588476366880))) (node (node (lf 1237127) (lf 1531963) (lf 3490077) (lf 819754093865517108)) (node (lf 99516071190675) (lf 99740291179273090748661770) (lf 3473785) (lf 1026938370838528086)) (node (lf 11208532131) (lf 12691900407449987481624) (lf 1026904284635398168) (lf 8781370837496880168982)) (node (lf 16040452267) (lf 7449960551) (lf 131949449314332) (lf 7674593222366639472676))) (node (node (lf 81000834017446539126980612) (lf 4094074909) (lf 3195205) (lf 1053941275965521972)) (node (lf 18143619768341) (lf 6375989323) (lf 3506559) (lf 5903624711100845686792)) (node (lf 1026915284114751620) (lf 1585320401457315872) (lf 963853891194765336) (lf 7969930271034297679894)) (node (lf 131953275011216) (lf 974899) (lf 100060658843688) (lf 8781532981377116962864))) (node (node (lf 1302663) (lf 1441185969645944864) (lf 3424597) (lf 1035930175722389562)) (node (lf 972861642219094152) (lf 14430134467) (lf 9060679720) (lf 7674566187574735667212)) (node (lf 58827831877675) (lf 1603345245797105732) (lf 1026915279751708700) (lf 7674728324857902694426)) (node (lf 3557187605) (lf 991351) (lf 131948912214056) (lf 8781541999571487998020))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8781623064364780814404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12148162708) (lf 974903) (lf 1080981565829988392)) (node (lf 1695919) (lf 13624713411) (lf 3277145) (lf 128649974677580)) (node (lf 12550627475) (lf 12544308436063486623812) (lf 98965106982964) (lf 7305703363693911605260)) (node (lf 6862972516324592599178) (lf 15369543845) (lf 98962489376796) (lf 8781541976481743814682))) (node (node (lf 10000343173) (lf 450613) (lf 3178765) (lf 819749698234925100)) (node (lf 1812127763) (lf 13893165251) (lf 3408241) (lf 1035953265466703956)) (node (lf 12819112095) (lf 1777753) (lf 126452897874022) (lf 8191327227616722354196)) (node (lf 96768634421388) (lf 1630363545429098538) (lf 102262634922012) (lf 7674728328156437577760))) (node (node (lf 684626317392527492) (lf 104466155454634) (lf 3375413) (lf 1035926877187440692)) (node (lf 1237015) (lf 42336231399437) (lf 3391869) (lf 1080981566367072342)) (node (lf 1351717) (lf 14967005339) (lf 810731503863889944) (lf 7453277321781414592534)) (node (lf 3288703017) (lf 1080995317913796782) (lf 819754091852234792) (lf 7305793452179133595690))) (node (node (lf 385055) (lf 516151) (lf 3227975) (lf 1035926878395613236)) (node (lf 5972893719) (lf 14027448523) (lf 83571944095768) (lf 7969741112153366380552)) (node (lf 819750800901554310) (lf 7181492323) (lf 1080947481506611224) (lf 8191075029336124031002)) (node (lf 3959873587) (lf 2023635) (lf 1035927976698888232) (lf 8781587024572645507120)))) (node (node (node (node (lf 1335429) (lf 7969930297422576746566) (lf 1335429) (lf 1335429)) (lf 4228309015) (lf 16577650871) (lf 1053967664244621352)) (node (lf 5435957261) (lf 8338874188302428700867) (lf 3375461) (lf 125352379449420)) (node (lf 10478020867438799962132) (lf 1761367) (lf 100064618807350) (lf 8191291194421656813580)) (node (lf 24741897609229) (lf 61029808136231) (lf 1080962874132037660) (lf 8781587012478017601562))) (node (node (lf 13221601413) (lf 434217) (lf 3260687) (lf 94566053740588)) (node (lf 12013707411) (lf 1630345) (lf 3391859) (lf 126451891093588)) (node (lf 14966841503) (lf 66526963769431) (lf 83570937004056) (lf 8781343815899115896854)) (node (lf 7449468971) (lf 130857655943338) (lf 128649974677532) (lf 7674755349754201849888))) (node (node (lf 614411) (lf 499771) (lf 3522875) (lf 1026919677798547508)) (node (lf 84023517546408279848181766) (lf 1495237412451287052) (lf 3506557) (lf 131949449314400)) (node (lf 99517413499043) (lf 6510338135) (lf 83569326850072) (lf 7231979443291280621590)) (node (lf 7583703057) (lf 202317723713584) (lf 98962489376808) (lf 8781541985277836836906))) (node (node (lf 1187975) (lf 105015575691422) (lf 3244363) (lf 100063611813942)) (node (lf 88520954929301) (lf 62128917192781) (lf 9060384796) (lf 7305604284502109274124)) (node (lf 3288670247) (lf 15369789603) (lf 8053391388) (lf 7969759136447480545306)) (node (lf 12148170899) (lf 1728691) (lf 102262634922024) (lf 8781541996272953114686)))) (node (node (node (node (lf 1335435) (lf 8781650087062056714310) (lf 1335435) (lf 1335435)) (lf 105015642742935) (lf 210014640652382) (lf 126451891093544)) (node (lf 9731940489) (lf 11953940565910645915652) (lf 3506533) (lf 131949449314380)) (node (lf 2214846491) (lf 103367511432038939215151174) (lf 128652189450324) (lf 6493929535256949604372)) (node (lf 97318390292645) (lf 16577781927) (lf 100061195714588) (lf 7674638256163890004000))) (node (node (lf 188423) (lf 335897) (lf 3277079) (lf 1026915281094344748)) (node (lf 46732801155093) (lf 1712265) (lf 3408249) (lf 1053959967663194198)) (node (lf 10805821592) (lf 53332287332377) (lf 83567984312344) (lf 7674566193072293806102)) (node (lf 12819243183) (lf 62129856929895) (lf 125352379449372) (lf 8781587015776552484896))) (node (node (lf 1663115) (lf 499757) (lf 3522881) (lf 8486466143189543338036)) (node (lf 118209782145171) (lf 6376005711) (lf 3408255) (lf 1080992561483350122)) (node (lf 125906229502117) (lf 53332689952801) (lf 963853889584152600) (lf 8781505945485701529622)) (node (lf 131953275027628) (lf 974965) (lf 1080962874132037672) (lf 7969849220534656024624))) (node (node (lf 1302667) (lf 4228259873) (lf 3211601) (lf 1035927977907241014)) (node (lf 119307817394325) (lf 1728595) (lf 100064618266664) (lf 6493974566855176880140)) (node (lf 3288670217) (lf 15772442819) (lf 94563100622876) (lf 7674638252865355120666)) (node (lf 12550824099) (lf 958549) (lf 6443139112) (lf 8191327250706466537534)))) (node (node (node (node (lf 7158066364012550996100) (lf 8781623067663315697738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220161190) (lf 3260675) (lf 810742496027377708)) (node (lf 11879456905) (lf 12027664488512300269574) (lf 3391851) (lf 117655797940308)) (node (lf 4228112411) (lf 9076798002144061571222) (lf 117656804851798) (lf 8781505944386189901844)) (node (lf 792728653582860428) (lf 1974501) (lf 102259682131996) (lf 7674701306558673305632))) (node (node (lf 1368199) (lf 34638576050203) (lf 3522845) (lf 819754096281436212)) (node (lf 99516071190661) (lf 15772246211) (lf 3506553) (lf 8634112172065223917654)) (node (lf 11476967587) (lf 14564384921) (lf 83570937102360) (lf 6494019608349008805910)) (node (lf 12819226791) (lf 132507192090855) (lf 810742494416699432) (lf 7969786164642314584102))) (node (node (lf 95117487743109) (lf 4094009373) (lf 3227973) (lf 98964100350004)) (node (lf 1677910037) (lf 7449731147) (lf 3539327) (lf 5903633718300100444168)) (node (lf 1026919682161262724) (lf 1585320401054597152) (lf 83570937561112) (lf 6493974574551758274586)) (node (lf 1466419) (lf 811091) (lf 100061195714600) (lf 7674737344151785357360))) (node (node (lf 1433735) (lf 1597507) (lf 3490133) (lf 102262635135034)) (node (lf 972865490711134344) (lf 14430134419) (lf 8053391371) (lf 7969714092754625363980)) (node (lf 102816082665643) (lf 1603345245797105700) (lf 94566053412892) (lf 8781532969282489057306)) (node (lf 3557072917) (lf 8121147495) (lf 8053751848) (lf 7969903274725300846660))))))
set_option maxRecDepth 524288 in
private def p13337 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23960f5824885470a0415148e3806203122d0c24f0b41238614988a291bf097412f8624813f027c0ed4189849a065c0c448dd81721362349c6af05261a4a04bc35905e9009604b802491b715dc2be82930af123661ba801e878f04b413743c5878a021c1e348d78306068246ac1b502d1234e196833106661a92289c8d30a2a0cbc28948d3866a0cac28d435f88f612241af489d913a0d7a0bec17d04c500062348467086e10b400080ca8f870fac1f283208e2b0ff420b46df88f612241ae46dd816a1b6e09880f881db0be418340eb84ce1f0a070c0e10db5037e36f80df0db9039607680eb01ca1c52442c157110a0812468c03f007a07a411146eb82e21baa467c18b03e20922466c23704621762465c41f09460e92464c03f02d2005c04448c787fe104a462c40f07e1230e207831a91830a6414d801e899b015c02a84cc917f014402a81570349037644e835c800f001c06e48bd87be082c05a830a917711fc18348b9876a1062089c415087e044a45bc36506fd22d6254841e9167107c24a837c9163109420c48af8846107a432c86509951e961f987a4915b06e40a08168915706d4454c13d02d1091605f820a821304ac1228108914f100c20c48a580360302269c4d30969228e1b28380837706ec04480530499228621184bc913f0e8c15e489d8916131a0ddc05503760222035c03700d5226e1b9840d07e1224e1d381dd84c205ec12341d783ba01cc0eb427984f2224a44cc6b9082d168612c85a0912f0d8c1bf489585f20ca418444d985f21362449c32911230d3c430888f86ba223624584dc89b30ca44308309107a1362445c267107d22260568108910f0ee420c43d1883e108c1e8488587da0e22441c34f10c209d41ae488183d6093243fc47b09220df41ef830690fb07ac1034325881e0c9243dc1e910e521e620782208753107c25183a890ef12dc4194875896e104a439c40f01aa0882438c157107121be0c1824c90cf10fc20a4865907a0c22419c3fd082518661b7836d003d07460e886188877113421d481b83060eb23d2c865082512e60c182468943095c20f442789721282088c133022100be0178060811b10a42324021811a0b1c01084268df71bec16487a4804b00940304471825202cc084405d811e0084164805c86f30de4238480b90160b5c17088089017206c16a880a89ab07a410244d183e20932267c20702bd13361b883b089930a0414f44c387820222260c36b076112ee0f18240800f10dc00341c383860f22258c281054112b622b841481eb20dc1c0409d813a03d401388508957131c245835a844b0364207821e843b08741f48224884f01242134323817e0c8a050c0a11065037608c80dc87030fd41c0405d80920172151c03905450a8601c82a0857b013c15e429f80720a7a152c0390549032e01b80ca819b00dc06640cf806e033a064c037019108061fc8200861b0fdc186430b87ee0c2a184c3f706110c1e1fb830686fb0fd41be437f87ea0dfa252c4bb0961124e25d8492891b132425644598982219a22bc45908ad113e22c844e887f116421f448b891a122a242c48d090911fe246847e88e71234239443d891a10f2251c4ab0945126e255849a892b12ac24a43e389aa0f8a24ec4d50939121e252848688bb130c22e441589a21052263c4cf082912b62638414883f133420a43e3895a0f8a003c41f000d214e053803710a5059e01f81668583015c160416b807e05aa0b4c03f02d1062e02a818a830f01540c3406180a2018206cc03d01b10426029810888e30ddc00f445188a211c206ec0a501ba0322436c13d02b921ae155832090d3027c0da81da884f109c02e485987960bca236c4c308d918660e9808880d701ac42c80ca8c2b18541de8618885701ac21584c108ea0bca218c43100d520c61ab883090cf10ac03544af899212bc1f144b384ca176a22fc4b308bd11ae228846a884f109c035483180d60bd4418842a909700fc4254865882a12dc26484c6808f01c403e8046909706d442544b9897612e2431c485091a137223dc4c908f52186202834f0835134e26a84d31089113626a844c8853130c214485f884a106a213c42b0982109a216c42d00d5217603582a1085a119e259846690b7029c2174047804e011a217c42f00d510d6259843490b310d4259842c885f10bc21b80c890af04ac1364855837609b2429c11d0191214601d804688c71304231484f837e09b224fc4c9093d213601f81bf109704f40b34849807e06fc09e816889530f3c211c423095120a61fe84191052104a0a2c011003a056a0a1c143028a0fc2423c0d5044521161fe841a898b07a4103442589a6109423ec4c50829108623e84210997132c20a4843839a0f3a420c02d02b920fe203841a896312c41f1483d897611f2224c4bb08910626124824d00aa04fc0dd8188907711a421bc4a5086d20e60f5820487070fd41c18837882a124c25d84ca906b02ac060413b80de01f409c4137827601c409b483383b6020c09c4831898211d2191c0bd029e007a18ec32307ce0c72417c2fd05fe0fbc102882d82b2054c00f41878282061a415c4b70923132424841918322111620a844509561332414c4b50d73135426946a390521a8c19586b890530cbc19a869c84c7079c1318827849e09022f5c22d047217aa209c3f30825) (ReplayFast.packedGroup 6 0xf520c7c113050e0a3447d8113050e0a341fb82bb031e0e64119857f0b72096c166418f82260a1c1468233051a0b3c12d82bb0b52063c2db42cf87ee15f446d82550ac90a361fb82bb0ae2163414683990b1616d425184a0851b163415d85830b12095c0c7c29307ee131c26588ff08e6124c167818f11c10a1e1cf8113050e0c74119825d057618e434a805b0da20fdc149828c863b0aec311825f073e0fa2143c39f050d0b3620f84a30b690a1e143831d022602e412e83f705761054263848d087e11cc26b82330b760d0c2e4824b049a016c22b826103e20b3408a86750d920d5c41f45c987ee0c6c34745bb84ba18a422b8636863705344a84287873e0c6a0eac01d00220a1a0bfc08700ea07540bf45b586ce0ef41d2456586ca22ca18dc31b0226237c331836507ee132c249864b09030a4c1be431b82260aec2b28481063515961fb890d124d120612c845785260d941fb88b286370fdc30f825f073a0c6a18ec113073e0c7422b8585122208cc1fc817b057618bc12b85b488af0c74089839f02f612041fc825d08ae0fe40bd82bb0ac9120615d811302f60e7c18e848088af18b434384570d51159612e890711e20e7435344818c42097c484431d82260e7c0bd82bb063a15941fb848104aa16ec2dac8ff0b6d120624086688acb0c74089839f02f608cc15d858d09030fdc24082570ae1120647f8588863b044c18e88df07ee0e7c0bd82bb1272120431c869508ae1b42240c17b0576244c15d817b04b20fdc47f80b9026618dc347841500b610fc08a4457829a064e02d8192863b044c1cf823304b20aec0bd831d07ee0fa447f865a87d30fdc31186610c920a4c1e3c05b051b131c23982ce850f0a34143815b07110b2e016806082270b2c08989010b09044e165811312160f1c1fc8233082a1a9408881f112b10f1e32a8917082a0f1c32643d591960ef41ce8650878f04440f8863c861b24ac119895685d3254c2c842cb873e0b2a088c43f08ae04cc12c824d048e040c130811104fa01640e281a28597044c15d82cb05d21b34119865c85d30fdc17486c90b6a1a3412c83c685d30ba4119858685d3096411983f70cb60f1c32142cb87ee0ba415d83d5120a0fa436886690d2a16ec05c8293098e11f4239847f0d720b2c186856506a6222c33c43e9920a17221eac3f702260aec1f484810b2216dc2d4829304aa131c20f8473092a0f52240c3f704b204cc2ea84150172115c21f8903022a040c02c824b0346098424045d587ee198c32583c7898e107c1498473092a0b3c1e388a287d30cd418e82330b12160c1b2829307d1172619a83f711e912060e2827c87d30df4415883287ab238416783c7828e01640d243a990fe21da18ec33507ee096447a431b8c8a191c1de88ca85d724443294113873e044a173c22f0be5060611c85c882ff0b9c17583d4822705ec15d85d50902175412a811305f617540bf817b05d20aec18e831b03010c7608982fb0baa05fc0bd82e905760ea418dc32706360c7446183e9078e0d0c12443a9929a0fe41d484c707be11fc18480b911f9044e2ea817b0576044c240c90b0d6e243a089c5d504aa044a210c34f0dbe2252089c5d507f205ec15d8113120e060435a85bb0d2a1b1405c829305f224ca0c0c90707f223ec05c82330d2a0a4c210830c822717540c0817f057625341fc817b02261ad436483290d79044e0bd88fd0226040c11988dd04c2099c4678674822708cc34786c90d7a0d7c24082c90225249e47a83350cb5175615d817b124e24e41fb85d492b707c444d491b869e0372174c28905d20b022eac5d5123609642b5491b91fe174246ec25511ba1aac35bc90712211ad619a832b0d6e23fc35a48dd91ba246c36648dd87f223fc46e86c89273198c49c89070cd12566113867092af08bc30649558bb208a431f4953845e15ba4a8c365129f20dc1bf48cb86ca232a042c08504dd241612a8904929b08cc368494b87e60fe42844949845e18724a3c2390b9524ee17e801e8acb0c9c19b83290aca24ec3624945880e099c20c463d845a18f22c0c2550b01250e23f8496928309642c5493f84aa24e249ec2ff003d24ee06a831c90530eec414493984b2164247ec3f911fe23f249bc133022924d61b188b292671084185466587720ef4332493184ce1362497c2ff07e124b605582229257173c11c865e885702542154929845e08cc30d45d1847217422b5c2390ad5249e4858908924b175433448f991f208cc491c2270a1d248612a84ad895a09f248fc47f097e20ca1afc329017204cc1af8894923b0ee441448dd8b6e237435e491b8b762374362458f84b2163a48cc4a309b6106248bc3f307ee19522ebc2390bad24561dd88a68a0f141c11985209227095448982330d91244e1fc88fe922308cc358490f8bf208d4355490d84b21622485c25504b21612484c64f0ca6241e1fa88fe920b09642c64481817212020c5c1410372062a2a6c32f0a9912061868481087e240e099810e920308cc2d848ff86ca0ea247ec2330b6d23ee11985ba82270fdc12e80b9022523e628488f7845a140a47ac48d10ed160612c824f0b01175611c85d4919b08ec46648f383d6091a0c3c1b9030d23c61b383a8832711140c948ef82960dfa476c3b9079d23ae19f831c8887124422148e9827a05aa473c3ef0445)) (q (ReplayFast.packedGroup 6 0x134602a805309a104d6280822f0a15042e0858134833301540298880811306640db824d02560222260c05500ae130226ec18311ae134e0d2809b00c111161f988b4830b20e443e8031030906562228194895f12bc32a44bf84661b7a257c2930c95033605280cc894b08bc3314269880e09a412988b088130dc41d64185830606140ae41638812058a24dc669003d120e43f887483df07bc00f4121823a045c090873a8837103c06a832084831014252841a83cf09a40f38240874f0ee41d3441786e220aa196c6c30ac60cb435743fb87ce1a9a1c7c3f709190a1608d872c81d30a1416d82a081c303a409880e501c10e36026804b0dd90d7616c82e30e1106e62be8570828305040dc81668253030c014807310a102ce059812885e70b4c179433183da007c05e8206862f0be4195891f06110c3e0f488410fe50b861fa87a507b2253a14ec14709a907962a086348277126c26d40eb812a2162061c13d02cd02ee17084c8816f0b5418984c8815301540dc808880fb0dac1d640078026001c01f803d046601f411682230a0501f603f803f045a140c0f88660806b0dc440d4013800e00fc01e86530f4207c4111400988d210dc0654007827603dc003800906760cd4193858b09cd002628480f7000e0c9c01e803b0276030c28f833101fe13aa003c4bf015202dc284825512960fec003851905f20c5c2468482800f12fc05b80a901020c3c03e8351000e004c01f803d0a1203dc01d8519001200d4130821c806b224436e84d8802701fc03e803f0a1e09bc0754007897e02dc0548509129603dc28c892305f213841fd8035041a1034293829d071e0e3420b865109ae137423d84af0916225400981e506ba02ec00344bf815212fa05bc0a9016e12fe284851f0187103c49140b7869e03da054c233015203dc47b840f069e1412054c03f007a08cc1168503043a0984269401381520294184400981ee12fc040807d06a2147c28985190026002427580c3068202dc39344bf869e147a07bc0f70a3612fc286840f11a2141a25fc22d0a4103de29084e9113612fc07b889c897f226c1938521080200f401d80f9016a145417c830908fe12fc2098520913b00f401d813b01f1226e290889909d308ec2744899807a00ec09d80fe91271034468488f9036060c18e4513861e144c28c83290a412236262815e9117096448142dd869a0b72217c037085d000601b800090ef0c1414b435b86b6223420d486382660d72269c4d3106507be35a81ee90b703540bf83ef10f113b627682310a15139611d823309c91e8635b88f88d2b1a543eb827b0f41213e2078320908f0fb41f282208b6b07c4326453f881e16d2299c5330a7d12ae1a784aa8a6708cc29942e785ce192a0adc15b108304f4326483f83d2226a415c3bf0759090e132824290170bec46241298252036216ec2dd101512ee12884ba8f37088c10f812d01b1171e3cd81ef0b8d209e30b822f0ccd1fde1fc89168fe7035432688790fb306fc0b4479b83d22312112c225043912ce13384b28e2b196436fc22f0c111b46119894683df103c49741ed83da07bc00f412f825e213a35ac1f30d691ade01f807f0cc11ad60fa801e838307040b443d584660f5217fc40f05fe07d41f846a981aa0872353c3ef043d1a5613982750f31163613288268a8f151c139827b0f45151e3ec82750f3514fe2a388cd0b1914ce46682390a6508ae34a8229045614fa34ac549046e17b229ac23b045a08e429a46878bfe08bc32a4669815e02c41f84661807a01f4136821c894316ac25089548c5719ac0e685d88b5708cc2d545538666154a2a1c6b30ace0cb436345418a820cac19c85428a8318ac19985408c6b18bc31a832d0a89151e46685468cbb01cc038826e829b05340a585c4837709ac0dd465b836e09ba1d4c2930751194e49185088ca310142528416884b099c2128914827f04fc420464f88160fc41b9c37311b10dd61ba801e894b218c18c41d583aa123a0f0c1e1080e1292326c40f108d192617e889a8c8f0cd412b87a48c8b104c41588b68aaf0ce419585568c87250c470463d911e106a316c2ef1139188e12b83f5091a129c0e588ec8c43246430fc365074d058e0b183908bab051c41c45cd87ea25422e4c07506a1171e17e882c8b7f08e42ee45bb83920f3a2dac2fd07e116be24684d7082d0f361e688a1118d16b612a82570c4916ae11682390b8d1636117853e8b1700ec01e80fe8b130d9c1db83a68b0b095c2df458380a60154125457d8afa1fcc1ac87a28afb0d541a9879e8ae31e843f883570fed07de0fb81f9003d159611984a1844e08bc2f6447387721c5222bc03710b511561b383bd1126229a1e6c3bb07990e961dc83a507b21062210c3290841112617783d087d311f420183bb069e22621f1c27510bd0dd6206837507e10f5611c85cc810b021c042431f87e623d218ec3ed048d0c6e20583f085d722ec24b42cf92522492166c49308a90a361de8403082d0a1e149887e84b7107c2658495089208041f0837e83ab0be41f1418f881a088a0bfc40f01aa0c7a089c113031e05fc2c283f90b5e15e412d82bb083e128c2da85ad03aa0e642d541d58b5e0fe412d831a82ff063c1758113050e07540bf82c0850f063c08982bb050e19541fc825d0c5e0c6c355428784660fcc310864f04be) (q (ReplayFast.packedGroup 6 0x4a619b854c81f719ac3ce4043827a00a41cd815f099e010c0f48128808700a41cd84cf07de04f40af839501a2031c0a3816105720e7444681410812130c06380fb0262077c43e80430bca05e40dc819d045a08a430441b983aa06e433685ed0cf219ec12781cd116e0b3413e41d587ea084411682290c3617fc1b281d5116d05e6107819d04e606e42f68679088605e20dcc401033608e419586450bd106762f082390ce5066e11c85de82730c4c188403980720b8c42e40f1881a03c2068c0d1027a066c0b488e905720abc09c80870106171c1a84139827a1a8c0cd87d901a209440b4808311aa011415c82b7027206741ac81b904ee1cea078c1e90441034609e819b02d201e447486a3005200ec078821b042a034444686190605094609e819b02d201e44748029007609444468385052e086c10a8302852f1a8c0cd88e9005204f4128888d073e0704456807d06f61f6446a82b9055e0adc06d82b50cd20bd43a2874b0e2e1d0c3a6802305020c1414b845b08c2118c24384b1067a08e42fe83b70bf50bd604a835508be11e417a82730ead0d56139835486af0c14011829686ab1c643a887550e9e008c140887684a304f40cd87d911aa1a8c04e80f104a209d413d874084a31ccc1398734833b0d340ce835509e906761ab875c83371b3c35d813d00520e6c0af86a3111a02744368395073a0ae415b803b0dba01440ce819b04a21b1c20486a706d10d663a4873306b21d2a1b4c3a30cc61d24399874b06b20da2331c27b0e6e1ce4331873c87471bdc37e83a304f61cf21d1c3a30eb6198c3ac46fd84f61cc237bc73f0e9a0e8c3a346ed84b2173236fc0570d4e094236ec6d50d9d1b5e0c581a28dab04f4014839b02be0e5c0f4816510da0e4c1ce803b013e068c02a83028d9f00a41cd813d02be0e4c1cb803b02ce01e436786d384060c0a1abc3570e711b3e09e86a30d76059c0418045057204e407d430387e20c0618183008d8f130c17e893c8d7704f4014839b10da1a8c078888d0282212c01281a28bcb1aec33a82390bc91aee11682290c2115b62b68229047216722b6c56d045a15ba353c28b107d0c06180801e8d4704a4014885100e622a409e839b02be131445281290052214403988a9081a01b409e8393004d04860638119024204943b3469984f61eb2329c6530191042e3f087950eea1c1c1ac810a8c030cac19a860085a70b5416c82d3101919ae17987e2899f04f426746698e9209cc3a9452d847214b20e5c61d03961712331c3cb05090bd616c83cb05e919861718506835b048c0d646538626141a023c0f10156011c06c465191c600cc1c4456b8ad624fa142c6a30d9e1b1c19486b2823f0bcc3bc4117822e047408c81230ec1045e1428117023e1cd2142c2850e5516262c4873d022e1cba2c4c11d02321da22a9c1830345126e195855286230c44046c08d00b9109e46384270b11009e01d8027093510ae16c842a8bc7178c2f683350bbd182e433888a8ba3006c00880c48b8f103c19085418a8206fc24145158266043a276c6b9114d037609980dc89cb08cc2e844a5929219aa12ec4a50c21060611981808217045c085410f84ba043a0cac4030329130e20584c285e7024c28a40e381c60bca04bc093012d03ae16c80ea86230b54264413f833604fa05dc311017502a601f80a8871b01241c643f987f224820f0c3f903c1090e12782428457139427640998a6a08aa017c099005d042e045810a82d705ac0b4820d035210ba241c3e711cd03b61b1832b01d90ec6149833509050d6e1a7835a81db0ec407644a987ee21921e4c27309510ec64a1837c8723247c07643698c1608e4366410f8172043a18dc31b0daa0ef436b431b87720eec3694251866202fc262419586ce0ef41c8405b84be016c0ca41bd87620eac0de83c884030da418d41e383c6094410041438442088c0df81428a9f07a42e3415b83e221ca0a2c0d5028a153c35a815a871f09641c7464d898a135405f886c8c6b0d841ec88b90759162e19483068afb0994430457584ae093c2ba451b85be146a2b8c37b0741158e058893a86eb07a441f837480c31ebc16386fc805700ac03044c3867e21aa006c019001a05721dfc183034900d61df803487870f0c261455d83d2081443c815501ae007a2abc3db10c9110e22188b68a9f00c401480fc867707a4326433791a60cdc19c833b0d310cde46986bb11a60cdc34f454d8a9a157c2aa83290ab915362a685570a9d153619a854c8a830f9c1f782208a43020c0b443c784be0f1a0c9c25f03250c1e17c8293060d147e0c183b087cb0fb41f2821e8a33024428c451b8506227a0ecc1eb041106ce0d981d88287050c0b44519835610b228ac2d50232038c1898515000601aa28ac0e30232144e189800089630b54258429f86d60e22000c001053d1436189806a8a0f10e423582a483b3065c0ec40e78626039c067442b879610aa282c2d71061140e10284c50062030227ac73706a61cea23bc3290d0d0bce08c8313019d025e16a8096857b029421741ad809a06b2095c02b0189039616180e5074611dc23682bc806700cc06240e585860bca035c06b0002001414f40e1849a04ac12340df81ca038406f44e980ae01541d844e7846613d2256c24f095906b60d6842e89c3014402a81a2821b1c6c37b810d0ebd) (ReplayFast.packedGroup 6 0x27415a813d005200ec46a88e902d2070410680790106002400282d700920c5400080cf012a024c21c879901761e4a024c049012a0422024c2d7024a00dc0258787023e1d8c3b583cb009a1412002c0db02ce04c4002827b0f5500161728125062a00040678063012210e421a87b308d605aa001c2af056e008c35180db0572027406882b5027a01cc00288d511d222b40b487d90092000c098809104e61e7a001c04f00c20194001827b0fc9019613a87ec80070b8c189800180d6000c00040618f661e9c3d582e30502144a027c11902461e7a024c0c70b8e1504043808300f20ed404e80290092019408c8123022e028c1a487a28093083404e8049012a024c3cc87950f26039c05b4049813a031c2e38087010601e406d82d9041a012c01b802900760094004838d023e11641e5847506a21d9c3c880970f0900260568889003e23cc2e84005804600a409e803b072e0e6c1c9815f04060324004807300520ad40688023013a0ae435180db056e0abc1c58397072604f41cd815f0406009403082d90116046406680930076001410680e4800b00dc0258049086210bc235800505421e0416286ee8093012402786f08097012c22b40cd804604f4014839b02be080c1c98397004d022e04586fb004f015c1f8828b004d022e16282c30df1018604587a70f6a0fc41a2806081170464045870906ba1c3c386831301960fc405383470de5022e08c80490116033440087fb05c61432066c049058e05e44088809068a0fc2039c009055e0adc15c8023013a034415a8029027a01cc1cb839b07260e540af8203004a033441288050e220fc416383451039033606680e305e6201c164871281c71ff4164870a819b1ea4164870080e70abc15b80230d460ae404e80d1018e0ad4014813d11aa23a445681690fb2070403c8083010e15042e380e302cd002615782b700461a8c15c809d01a20ad409e802900760024066807301f604843ec81c102cf1fd413a87b68243036c09e839b072a057c41188130f6e1f9c40286df062604640488281103a0b6c0004073804600a409e803b02ce23a403c839700e503ee00480cd055e008c35182b9013a034406382b5005204f401d811d115a05a43ec81c100f2020c04385410b8e038e07d80e30ff209dc3dc40e3812a083406d80a301c60d243dd82f3102d038e04a80c7022e048407182d50d31038e01b842f085a029c21a878701c61da2090c04d00961dca051c0c7108e083406d803b051e0b4c00f80a3015a045c21783510359047610680db018e04f41c5839707360e4c1ca815f04061b7c06482d30b1203ec04a811d103e203417987b081f703ec3f4411d809e00dc218842f08d6029c074878681d70eac36b40cd915606d41ce809e80130abc01186a30572027406882b5005204f401d80cd072e0e6c1ce839302be00240758869040604f405480e582ce01e418140a985b20e2c06d820d0dbe032405480e5054a03a425883130ffd039608e87810ef60a0c16c811f0ed61e043bd83cb012a039208ec2d9006e012c08e80a7085610bc084c0930f2903ae1cd8141027e1b52054c46908ce10dc23c885301d6047a004c023027a00a4066839b02be080c35180bd10da06341c9839d072e0e2c1da82af056e011406d82b9013a034406382b50076002402a81b3028204fc013820d01e21b7c1d5827f0212062c13580a905a2010c1508469086e214c3c580e30ec9010e02187fa80431df43bb86f300421e22004c38b027a0024064c053060500260048121023a0322090c78b0eda1e0c3be831305c60fc4152834508ca04843c440c9806e012c05381cf0f961fec3d583f1068a202416f851b08de114421a843101920244106884b0fbd073e17180cb062620043e883f105020d14150881908ca0486236851a8197141c065400990222084401878d02420c4c15180a7001106b6026804b0ee1033615c802311d2034406382af027a05a42e3808701061f6446a809d019905ae01b82e30626132428c87a682631e5c13a87d4823f1dd408f875e819b0d442a340bb88d602ea052c077033209b2039c39b07261b4c0af4043806e1f7c38488090f5606ac16f81190041008e15c80730262008c02188e9005204f4446839f098a04f40e088ad11d2223403e831b059e1b441de83b906561b02039c023027a010c0e088ad11d200a40b4807310a2223403e837b01b606a4043820d0fb2235406882b5056e0abc06688130fc61c843f787cf0ffa02540528123035a0324169843308ba0d5c13f82c0819b0c4c066816b0fd61f743e488050246025402682d500d5033606680cf02461c7a0b5c281086610e422e846b06ae02dc3924131827a010c474802902d201e406880c700760abc20783210f860fbc0984023827a010c0e088ad11d200a40b4807310a2223403e837b01b6083446a80d1056a0adc157839f02d60c6c01181d482d707043ec88ad10461fa43fc87290fa6205416a809502460294026816a80471f6445681ef041e0b8c09180230e461f943e880a5009a073c0b5402385c622b41e587c50e3a1f6c02680a500460a040b580c905e210cc22e8294841f1fc41e587d683df203c1e587e083ab08e430a40e79076039a0e3c1c7039a18ea0dcc3f507ee1aaa0cec04d0092013c382408f811e024c37f4179850200e2098c53f03dd)))) (q (q (ReplayFast.packedGroup 6 0x994342409d847202720dec6d106560f520ddc6d107220f52069c3eb01a506e615a8388836b07cc021419b85660e22080c3b9088902ae1f983fd116100ce15a82b3020202ac01940e38942021e02584d51072066c11c856d0bca025c1f9841f092a105422784b307fa22c41da80ff01b2038c11685dd0b820a4c1be83c706c20f8415d80870b19066e0cd823901b2025c1fe83f309660e7c2f5841511620eec22783b500fa0e6c0bd81e70bcd06ce11c853c80ff071c0e5406580fe01920d7c0bd017e007a0d6c25902bd020604088b683571a0c33f83290d0106a61148676833b05240af40ed8bf6183c2f886130c0a0a4c076419b8472038a0c6c6a505261a3207ac3f501e905160a2869682d305a400f418b8d861abc19486ca82f3096412785a682ef104c25b847b0922191444b86bf0d220c1c35640a7814e092207bc119050e03da0b4c07f02d105be1bf8495097a05bc20941718f4a05be1ff840104761562079c24701c209ba074c0e90a8503ae2d080f301d505ae12b82590afd05a615f828e82cf0a2415381bc82c7134c0d040f3875203ca0afc3f5129d051614986b282870a4c1e34141828205d40b887bc82831b840b686e4827f052402d413d875a0ebc02b8012827304e40b781710dd104e637381770f7d004600d80110181000e0cc81eb0005045e1028207006220d206cc22d01b208e42f4410b84e60f3a07fc22d0335036611680d90472178a06cc0ff02161e9411c83ff07360362085c0ff045a12840858871022d03fe2f284a1045a08e409c85cd028e082c05a85e3045a1e9407f85de827309642cc85950b36009c2cb413186fa0f7c185412586ce0ef40b1412384b215b2090c25904ae0464195857a8097055c45f8885040a0a6414d804a823f096412a8586823b012c102411984b2095c2bc411784b2093c2c9410b84b2095c2b94027866a009a084c3f3037103fe1eb855680c307a4281405180a2018205bc0b7065903ee0f487f28147093c05140f784ae09642bb40f384b2093c2cf40a580f20292078c2550b0903ae12782590b4903a624d869d0672156a073c5cf066a172a072c255128102ae08080ab01fd00fe0f5803f10f9038e11685da81bb096412b856881b308b42f340bb8176068206bc3fd0831034e1f6814281a307c422a40cf910e185420c40cd8bfa0cac303409d8c020272065c36b05fd032645681c10759031e06b81428187034c135821c81770b2c0d140b7816e1a6c1998550816f0ce4195855881670be41a7824109b218f405a80c70db502b61198656815303cc34a40a781660872038c0710b91028e12c85a2813b17d419785f6812f09642ba409584b20372048c1e9098a00fe01f8204811f02b4060408d84c218d2045c2bf0a3d02260bd8634810f05ec1d9408387ea22ca040c48f093a187a001c003060501fe001830080e7000c0a2406f80061572035c0030ac501a6001837280cf000c327406580060dd2031c00307850186001808880bb000c30c404f80060cc2026c0030a9d012e00181ec8093000c35a4045800607da021c0031181010600181d0807f000c191403d800620b201dc003105d007e001801e8073098413e40378026206a014c1470b99009e14983b107b20f6c175837c80470a1c43a402183060c7428f401380060de2004c0ab01b1001e17c84a8800b0f7c1c04003800608b411c84f70006001401f803d043a120c130800900260c9c07b80070d6e21f405a802109e21364277402187fa09643d2401391320012001c00300250026020803d067e213a001c0090a56020403f806f007e00f401d84fd03b608a40e6850f043a224c29381c300050026004825909e50026004839d0a4d0026004839f0a4500261fa883709fa08a4117850f0a12225c2ea86b6800b001411d823709f90016275823909c5000e1dd86eb0f810006012803b005204f401186a3055e00040d488a901860e5c1c983950736057c10180d101920ae406d8045056e0e74002886d031a08341c5806900ce027415a80030012009c40a88070e2602340104027804e029c429865308661ff4385842900b9009e3c3877f02721bd2004c06900ce06bc0d58027006e00e4189800880731dd40d9876a806f029c4298653086610d42148441021606cc381805d0f8d009e0138853087210d423584410042042c0d987cc804f1de40d9876e804312c407487fe801319840674005841a0e2c0348067027a032401081af035600240d987df0fca00143bb40218f1e208c002881280131f443b687cb000b029c32940038d4600040d488a9018604f4014839b02be00ec36f4001827a00043ec839d10d200143518023027a00a400087d90736057c4368393109a084c10c82b7013a000c15780d105720ad401d802701920024191827f004a04f41cd815f072a0e4c1ce838b041a0d3406388eb024a036c0ce8021023a0124054803905e20a14047402185ba0e6c436818d0716049406d80370242008402180a7062a032a004c05103450016011813d005200043ec839b10da0e541c9839d109a084c10c81bf00060d3415782b70d46011401d813f0366009c07582ed0375000606880c7027a00a400088ad02820e6c078815e8003008c06880c7005204f401d8001072e0e6c1c9815f040603c407240018d460abc0688003024a0adc01180db0572) (q (ReplayFast.packedGroup 6 0x6000839d004e016402a800980120e740004009804e016426a8147098a02d40f48003001202440168035002222dc24784970d72122c04080a90d9500d61bb808a805b051c01a40118d621b1407786cc801301640018027098a02d40168129068213540a781e900120f9c0aa8147011e0044044886f049a0624456813910a201d403882c106950226001803582f200d2034c2590add018611b854a801b00342e2405980020e740018059028e05ac0af838306c61a4a016c60d0bfe03bc304400d846e1512000c02706f60004016800c8073187411b8566805b0354037809109aa0bf4261830e801b0004013800d098a02c402a400d804e0dec02c800d00c100060138001098a13540aa814f0ae200b405e8064805b15c40d980268003009c0f4800306f605ac03f81d700b2051c2b8840d000200b4326821f031e011c13083f502be0e0c1ec8145031a0f4442f835300d100b62628026800310341bd800d000605ac01381e9026e1e6c000886d02ca00b4018887d030e00e410b885701be157c2978133021900e601381e910fa103400183f5044211c41a0812900721f143bc823f0fad016626a802680731a0c0d5809b0d0100d61fa815f09960f7c1b1883d0d5e062c18440278006009c49f80390caa12bc1ce80c2804f00e4051830d00060fd449f8953004e07c401a82cf0b9a10540a381ff087e038c49b81330206016412481a704c207141fc403583e2000c4a98533006a12e404485b50fe6212400784dc811312e41308183097e218408884de804f0c340018953127e028c1fa8027059e02e42e640278006028c06b893f07ea123420a8089004d035e1868953127e0fd405cc14b03fe17bc099826501ae071425640a38072000c05c85d90c4a0524051408982be135c0fe844f011102e6001814d0b5a02e2051c62507ea164446f85cd02be0b3c1b18667082e05ec0c9864a8073000c051862b0cbe14cc2c8893f01d619040f886550266000c1fa80ed071e1964229803910e503ae00180a30cbe1644099862b07ea09942564089845e17bc044858c814714cc1868003129224fc1fa80b902961a1c07580ed0c2e028c25f40b9804e1a1c11780b90add03be26c8275084103b6194809b04e209e2075c3f504aa0272004c0090fb224b43cd40098442087c290800881cf05cc0b681750dc502061de819503ba020206bc0d703c6051c0d381a100b205ec08a843b0975035e223844b089a10f425d811502f601640d140c988fa1ae424e845481870fd449a866707ea0e0c26581ff092620f409840b38912135c44140a98d86062c441409d88060eec20f83c9116102361dd808c813710141a783e312350236085891480d30fd4034829305de18b434f8275013501a6344868b016609d448d402787ea096a001c02707fa000c11d82390a6214e4323853a804f009c001837b00d201be326833a80d30c3400186d1066a00de11c80f1063d009e00183fd013a039c209814705c203dc25b4023899a13a445583e4802708cc11c85d28007000c1ce802703d20814009802300aa005401b4055881e07a4102814f098a004408b806f1092088a01bc07700f2029445482248047000c1ce802703d208140a38013025220cc25a86b9096e12441fe8161004605dc0b78897011a1a6c350857d0cf9004e01381e9040a000c009839d061d004e01384c5017a07a41028147006202d4001801300aa0664270806907a6173409e8517062e1472009c003073a009c26283fd017a07a4102814f028e00c405a837b013a191406b80eb006e004c09e81970186032405440c386f6051c1fe809d0c8a03ac09e884901862152075c23901d9030e1fe809d018601a43d240d7804e0ff4262809d082612d435c81e9040a053c00183d30382035c054c21d01de02a206bc3b504c2035a001c00306f60e8407581b3898a02c60f4840d022e01840c780b107260fc2075c53300070dec1d0800301470aac19f82fb0835000e073837b00060e82034c5a1062e028a001c147081a009c0aa814f098a02f404e80eb09a201a400140eb86f603ac170402781a20c3401386d082cf0aa40b34185877a020207fc0ff0365048e0c2841681ff039c0a3812307060a4c07f408d83d612e40c1808c836708b42df4195912e13b42474101847606ca073c10109aa039c0c0c25504b215aa0b0c23b047214da055c3bb015609cc22240e78202135411c823301ce0c7a09fc23b0a59047e149830a811309940444101824608e42d58839096614d406c83f3015611f41da844d045a176c1058205017a02fc0ef813d02f61632072c1c9027d00fe0cc803e8167101405940e384b2182a068c18105cd026e202835a80a3026c02840cf8c0a0c5c2fd40878736021a065c10104e6221a056c23909cd021e04380cb019e02b407181bd082612dc25a849f0d72034418f40cf8196021c07183f301ca16041cf848d063e0c9c20880ce81cb021c368808701c6032c1cf80e5066a047c04380e301960e7c0728411064e0fcc24680cf89ae1264067853281cb07c418f890501ca058421381dd1239032e043829f0522065406580e2832b06f40dd416184aa163a068c9050b02034407240cb81960dac14f84c1036a202a056c40107fe02b2067c2cf02c209840678419046a19920b0c0d510f21aa442d81f102c20d340ca8473108a) (ReplayFast.packedGroup 6 0x154c02a865b036e0384096809f004e003a010c023030600841a1824a8057060c123802100be0afc022402380160034000802b077201a412c8023009d00ae000800b01220074006836507ea107c23e849509461ae4018803911de00aa018c1eb00ba101c04940298052002c014803700b20fdc03f8089003e107c211804b00620f3a01bc03903d600dc1008087007500de014801d021200dc0068089083e002c211862300c200f44214037807207ac205837105f60fc2014c039005200dc1cc8122806f0e7c00f8089003a0d8c084841f092a0204021803700e100a601c8839001a025c1cc801d011200a204bc089007207ac00f839f001a0424064408189020dfc040814900d500be017800c8127012c02d40878332021a048c871002900c61dd8030800b001400e405d874e077444340398096017200cc015003200040048038811f012c03a4019802a060c0068261073e007400c808d873a007a015c22700b5006600c83bd0806051c310817b005501660258042801b012c02c400b801a002a001c00d0005007e006801e80d30034034408b801a05e2044c00d02d501fe006807e810f00342854083801a1a7a040c00d0c5101ee006856e80f300342d44077801a19c203ac00d0c1901ce006850080e30034317406f801a19b2036c00d0bdd01ae00685f280cb00343044061801a171202ec00d0bb1016e00685ec80b3003430d4057801a16ca027c00d0b39010e00685fe807f00342d8403d801a18ec1dc8638801b00540008013007e007406c84c1010e05640a9800d0036013a006c15302b20dac260839f0086003401e402380462512002c293000a047a015c1d9034206940e9802a80ab049c32d402389b6108c42140078046001a029c04d023a053c027404d82aa0912025c229045e08e400140498c86162a023c3f70829008e0008047004608e427c4047845a008e01184fe807f000407f40398cba02ea01bc363033900c6018861c804708bc0114035800215b2013c0af004d00ce0008564806300042f5400b801607ec011861c805f0d9407a402d877a049409d8944804708a4001400f81f2004a001c0010c7e003c33a804b0c4e17b4338859d07ee097c313839f073619ec001801e801f000431f802f0a92003c313859d004619b441c803f028e00d43768678804700042ce82530cde19c4149802c801f00042f6800f0cf61674011866e801f00042ce825f0002003c0af8363073a007a017c0db0025001e202834f05f20ca41fb891b000e12ac26385af10be046c049848505b206c415e8318805b0fd41c184c70106051c23f88bc804f080c471401f803e185a011c3f501c9007e00081a8803b00042f2400983d6002200cc3bd0329005600084a08027000404c401187ee107a007c1490bd9002607981b711e50006004800f00220004052887a8003002400080150736004a00ac00900f601dc1a88011014a01e4036805700a623241fd834a802713ec11c8524802300240568134801f004c007839b03d2002403d807900ee01b400a88c9014a0892007c22b001300641cd8009001e07a400c86490022004a00cc00f0032002401984c50062054c00f804c80330024007801301f60074008c09100dd0026008839d00110046004839b001e004c01680bd017e0024008800f002600b405a800903d200040eb80190212009c011818f008e039c11c85b700fe016c34740238c9a003a004c02f073e00bc007802d00aa00241fe83f3016a008c0908037091a135c11c80cd0196033a01bc00f005e0154019802d028e054c0ac8009006e02f40d7805d0086003201bc3f3016a07a40478161027e016402480a7049a09840bd819303ca01ac18b8633105218c2011c23900c90026017839f001e00bc02a807f03ae05ac019802d02b2054c0a38387001202f40d7805d001a0f1418d86d9116a00da006c16702d1002602a807f02d607a4047800d00c200e4004824d07ee008a035c119063d019606e87a480c317fc30e861707ee027202cc09700b203a405580b680b3025c0b84039812e003403f803900c200241fb848d00b6129c26b808d0b7101560ab84d4805f00b405a802e80671354007402f8002009c11c86bd0d5603bc364402d898a003a013c6030c220c5c2fc40198b8608e431b40138002040430882370ac1003e016839f004e00b4009800f00320dbc0a88055073606e40cd82b1061a14cc00580c501a200cc07e82ef014200bc06a819f115a0162009c02d0736004a00bc6d10d0d004e299802d0026103c06a87f3067e034c1f781f508360abc32880fc8027004c18681bd08ee1c52009c013002e034202cc08702821c5434382e906be176200bc00b061a0bbc1e687f7061a1c5449f80168027004c413400b80161292024c8ad0fb2091a00fc3eb06da103c02480c7003d01561b78151071100b600084e5005900de31d85bd00b61a5a016c00104b9009e013853300021394016830d07aa0cbc01b402d867e01cc0434027800209741cf87f701a216b4186807f08921292011c17b0321005e1f4848d050a02ca005c2330bad000e1dd88af0b75000600080170006009c1bd800b09aa05740a381990a221384052824f004617342944011812200740324009846e1552000c02700b2131426a8155029e002403580010122035443d833b061e0ab44ad812f0649))) (q (ReplayFast.packedGroup 4 0x340bd83af00fa0aec0a1801c800f012c02181fb0006099c0098007073e01b400e824f00e6014c00d804d07ee101c03580470526113c45881e7076a05ec09e802f028e058a007c00900510006000806e800f0244004800f000e023c00c88e5020607ac00e800d06ca005c01080b50412051c0d64021803a0fd407140178032239408388f302f607ac0068583003a005c17d80210412051c0aa8067030a007a010c07b003207ac006802102aa0812010c58300ce030400f815b005a013a00bc03f00ae005c0ec84d5016a24c40274017828e012403c40078012024400e800f001a0d9400c83f500720604265801705ee0fbc17d81e10492040c1868021007e015c1188006804300741fa8415087e008428a8082802f02440078009061a060401c8019002e00fc1138231009e004c00381f110e6015a00bc01d07ea0604263848b082a10fc01c80210046218c099834d002e044c08781030695008e193800d07ea060420a843f0072089c0998023069a044c1a58103021e01dc041817f0025008e0c0847d0d720a340464021803a0fd41a780950652005a007c0090032060c1258105111e0f042c18063008200ac2a940098002008432e8023030602ec0138021010a008c0c1800900a2015432d81f9025a04ac012800e804f00840118183077e) (q (ReplayFast.packedGroup 3 0x2403f825907ee0984479817b009601841338191053a016a000c3f704b2105422780030001001e12c83f70002001c20a844f0007012c001806d04d2109413183b5003e05ec2044007816a21f401c400180b200341fb83b9000e0044045848d09ae25140004011801a00141dc83f70012022424684a700fe0f3a003c3f7047a022c0238011089e128c006823d0116123426b83b904ca012c44383a5083a0f7420282bb069a090c081834b05f60192002c01503f6012c0018043080e099c1fb800700c2095c0358011008e125422788b1098e0ed423f8035002601b441c887d028e02d41cf80048027095c1fb817d03ce) (ReplayFast.packedGroup 1 0xa002c0198059006a001401c80070002003c001804b00ca136403a4003800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13337 : (runProg 6 (evenMask 217) (s13337,get4 s13337 0) p13337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h84 h94 h96 h100 h109 h110 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13337 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z7808,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1313,(R u57 Z3021 57),(R (R Z5158 u84 84) u112 112)⟩,⟨(R u71 Z329 71),(R u1 Z1663 1),Z3715,(R Z5557 u124 124)⟩,⟨(R Z598 u92 92),(R u121 (R u109 Z2126 109) 121),(R (R Z4184 u84 84) u124 124),Z6945⟩,⟨Z1054,(R Z2585 u54 54),(R Z4938 u78 78),Z7377⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7843,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1390 u92 92),Z3333,(R Z5198 u106 106)⟩,⟨(R u71 Z368 71),(R Z1788 u36 36),Z3805,(R (R Z5769 u106 106) u112 112)⟩,⟨(R u7 Z720 7),Z2239,(R (R Z4666 u112 112) u124 124),Z7157⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R Z4969 u78 78) u106 106),Z7457⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1469 u61 61),Z3471,(R Z5338 u124 124)⟩,⟨(R (R Z488 u78 78) u106 106),(R Z1920 u102 102),Z3866,Z5808⟩,⟨(R u65 Z849 65),(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z4774 u106 106),Z7239⟩,⟨(R u71 Z1174 71),Z2854,(R Z5058 u84 84),Z7587⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z1553,Z3637,Z5404⟩,⟨(R u28 Z552 28),(R u7 Z1995 7),(R Z3967 u124 124),Z6801⟩,⟨Z917,Z2507,(R Z4892 u124 124),Z7298⟩,⟨(R u57 Z1239 57),(R u57 Z2946 57),(R Z5093 u84 84),Z7714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z3033 57),(R (R Z5163 u84 84) u124 124)⟩,⟨(R u71 Z333 71),(R u65 Z1698 65),Z3759,(R (R (R Z5715 u102 102) u106 106) u124 124)⟩,⟨(R Z646 u78 78),(R Z2159 u46 46),(R Z4306 u124 124),Z7017⟩,⟨Z1072,(R (R Z2611 u118 118) u122 122),(R Z4946 u78 78),Z7383⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R u28 Z1399 28) 32),Z3373,(R (R Z5266 u102 102) u124 124)⟩,⟨(R u1 Z402 1),(R u100 Z1794 100),Z3829,(R Z5775 u106 106)⟩,⟨(R u71 Z742 71),Z2243,(R Z4716 u124 124),Z7169⟩,⟨Z1129,(R (R Z2744 u54 54) u61 61),(R (R (R Z5010 u78 78) u102 102) u124 124),Z7467⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1496 u94 94) u125 125),Z3566,(R Z5369 u102 102)⟩,⟨Z514,Z1937,Z3875,(R (R Z5841 u112 112) u124 124)⟩,⟨Z877,(R u109 Z2336 109),(R Z4811 u124 124),Z7243⟩,⟨Z1195,(R Z2876 u127 127),(R (R Z5077 u84 84) u102 102),Z7666⟩⟩,⟨⟨(R u7 Z316 7),(R u63 Z1566 63),Z3647,(R Z5413 u124 124)⟩,⟨(R u28 Z558 28),(R u71 Z2016 71),(R Z4022 u112 112),Z6835⟩,⟨(R Z966 u84 84),(R u121 Z2535 121),(R (R Z4904 u78 78) u84 84),Z7306⟩,⟨(R u121 Z1265 121),(R u121 Z2957 121),(R Z5098 u84 84),Z7729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7824,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1351 28),(R u28 Z3081 28),(R (R Z5181 u84 84) u124 124)⟩,⟨(R u7 Z342 7),Z1712,Z3776,(R Z5743 u102 102)⟩,⟨(R Z676 u46 46),Z2194,(R Z4416 u124 124),Z7030⟩,⟨(R Z1098 u54 54),(R Z2635 u52 52),(R (R Z4950 u78 78) u124 124),Z7392⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u28 Z1406 28) 32),Z3390,Z5280⟩,⟨(R u65 Z422 65),(R u116 (R u100 Z1856 100) 116),Z3837,(R (R Z5784 u106 106) u124 124)⟩,⟨Z758,Z2249,(R Z4751 u84 84),Z7190⟩,⟨(R u7 Z1149 7),(R (R Z2770 u118 118) u125 125),(R (R (R Z5019 u78 78) u106 106) u124 124),Z7478⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u62 Z1507 62),Z3613,(R Z5377 u106 106)⟩,⟨Z522,Z1977,Z3879,(R Z5858 u124 124)⟩,⟨Z897,(R (R Z2452 u112 112) u127 127),(R Z4863 u106 106),Z7258⟩,⟨Z1212,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5082 u84 84),Z7678⟩⟩,⟨⟨(R u71 Z320 71),(R u32 (R u28 Z1607 28) 32),Z3670,(R (R Z5471 u106 106) u124 124)⟩,⟨Z574,Z2046,(R Z4086 u78 78),Z6926⟩,⟨(R u28 Z978 28),(R u121 Z2544 121),(R Z4921 u78 78),Z7340⟩,⟨(R u121 Z1274 121),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5144 u84 84) u102 102),Z7787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1385,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5187 u84 84)⟩,⟨(R u71 Z362 71),(R u100 Z1741 100),Z3786,(R (R Z5754 u106 106) u112 112)⟩,⟨(R u7 Z710 7),Z2212,(R (R Z4582 u106 106) u124 124),Z7044⟩,⟨Z1105,(R u116 Z2693 116),(R (R Z4959 u78 78) u112 112),Z7440⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 (R u28 Z1412 28) 32),Z3430,(R Z5308 u124 124)⟩,⟨Z459,(R u116 (R u100 Z1864 100) 116),Z3860,(R Z5799 u112 112)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2258,(R (R Z4758 u84 84) u106 106),Z7198⟩,⟨(R u71 Z1167 71),(R u63 Z2827 63),(R (R Z5049 u78 78) u124 124),Z7485⟩⟩,⟨⟨Z247,(R u62 (R u32 Z1516 32) 62),Z3620,(R Z5388 u124 124)⟩,⟨Z541,(R u7 Z1987 7),Z3883,Z6529⟩,⟨Z910,Z2472,Z4871,Z7278⟩,⟨(R Z1231 u84 84),(R u57 Z2939 57),(R (R Z5086 u84 84) u124 124),Z7702⟩⟩,⟨⟨(R u71 Z325 71),(R u32 (R u28 Z1618 28) 32),Z3691,(R Z5504 u124 124)⟩,⟨(R Z593 u92 92),(R u57 Z2086 57),(R Z4131 u84 84),Z6938⟩,⟨(R Z993 u52 52),(R u121 Z2551 121),(R (R Z4927 u78 78) u106 106),Z7349⟩,⟨(R u121 Z1280 121),(R u62 (R u57 Z2972 57) 62),(R (R Z5151 u84 84) u106 106),Z7793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7809,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1322,(R u63 (R u57 Z3029 57) 63),(R Z5159 u84 84)⟩,⟨(R u71 Z330 71),(R u1 Z1666 1),Z3718,(R (R Z5570 u112 112) u124 124)⟩,⟨Z599,(R u121 (R u109 Z2128 109) 121),Z4254,Z6975⟩,⟨Z1058,(R (R Z2586 u52 52) u54 54),(R (R Z4941 u78 78) u102 102),Z7378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7845,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1391 u92 92),Z3335,Z5204⟩,⟨Z387,(R Z1789 u36 36),Z3806,(R (R Z5771 u106 106) u112 112)⟩,⟨(R u7 Z722 7),Z2240,(R Z4686 u124 124),Z7163⟩,⟨(R (R Z1126 u94 94) u118 118),Z2735,(R Z4970 u78 78),Z7458⟩⟩,⟨⟨Z141,(R Z1470 u61 61),Z3509,(R (R Z5366 u102 102) u112 112)⟩,⟨(R Z490 u106 106),Z1925,Z3868,(R Z5809 u124 124)⟩,⟨(R u65 Z851 65),(R u110 (R u109 Z2330 109) 110),Z4775,Z7240⟩,⟨(R u71 Z1175 71),Z2855,(R Z5067 u84 84),Z7602⟩⟩,⟨⟨(R u7 Z302 7),(R u32 Z1554 32),Z3642,(R Z5406 u124 124)⟩,⟨Z553,(R u7 Z1996 7),(R Z3978 u84 84),Z6807⟩,⟨Z926,(R u57 Z2509 57),(R Z4896 u124 124),Z7300⟩,⟨(R u57 Z1242 57),(R (R u57 Z2948 57) u61 61),(R (R Z5095 u84 84) u112 112),Z7717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7820,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z3058 121),(R (R Z5174 u84 84) u112 112)⟩,⟨(R u7 Z336 7),(R u65 Z1703 65),Z3762,(R (R Z5723 u102 102) u124 124)⟩,⟨Z654,(R Z2161 u46 46),(R Z4308 u124 124),Z7021⟩,⟨Z1075,Z2613,(R Z4947 u78 78),Z7388⟩⟩,⟨⟨(R u65 Z66 65),(R u32 (R u28 Z1400 28) 32),Z3382,(R Z5268 u106 106)⟩,⟨(R u65 Z415 65),(R u100 Z1799 100),Z3830,(R (R Z5777 u106 106) u124 124)⟩,⟨(R u71 Z745 71),Z2245,(R Z4722 u124 124),Z7173⟩,⟨(R u7 Z1139 7),(R (R Z2766 u118 118) u125 125),(R (R Z5015 u78 78) u106 106),Z7469⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1497 u94 94) u125 125),Z3569,(R (R Z5371 u102 102) u124 124)⟩,⟨Z515,(R (R Z1945 u46 46) u54 54),Z3876,(R (R Z5845 u112 112) u124 124)⟩,⟨Z879,(R (R u109 Z2347 109) u125 125),(R (R Z4857 u102 102) u124 124),Z7244⟩,⟨(R u32 Z1197 32),Z2888,(R (R Z5078 u84 84) u106 106),Z7668⟩⟩,⟨⟨(R u7 Z317 7),Z1591,Z3651,(R Z5415 u124 124)⟩,⟨(R u28 Z560 28),(R u71 Z2019 71),(R Z4042 u124 124),Z6838⟩,⟨(R Z967 u84 84),(R u121 Z2538 121),(R (R Z4905 u78 78) u84 84),Z7336⟩,⟨(R u121 Z1268 121),(R u121 Z2961 121),(R Z5099 u84 84),Z7775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1378,(R (R Z3092 u52 52) u64 64),(R Z5183 u84 84)⟩,⟨(R u7 Z343 7),Z1729,Z3778,(R (R Z5745 u102 102) u124 124)⟩,⟨(R Z677 u46 46),Z2198,(R Z4554 u106 106),Z7033⟩,⟨(R Z1101 u54 54),(R u116 Z2643 116),(R Z4952 u78 78),Z7436⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u28 Z1407 28) 32),Z3424,Z5282⟩,⟨(R u65 Z424 65),(R u116 (R u100 Z1858 100) 116),Z3854,(R (R Z5786 u106 106) u124 124)⟩,⟨(R u32 Z774 32),Z2252,(R Z4752 u84 84),Z7191⟩,⟨(R u71 Z1158 71),(R Z2771 u125 125),(R (R Z5027 u78 78) u124 124),Z7479⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u62 Z1510 62),Z3615,(R Z5378 u106 106)⟩,⟨Z525,(R u7 Z1981 7),Z3880,(R Z5864 u124 124)⟩,⟨Z899,Z2459,(R Z4865 u106 106),Z7260⟩,⟨Z1224,(R u116 Z2911 116),(R Z5083 u84 84),Z7684⟩⟩,⟨⟨(R u71 Z321 71),(R u32 (R u28 Z1611 28) 32),Z3677,(R Z5479 u124 124)⟩,⟨Z576,(R Z2053 u36 36),(R (R Z4114 u78 78) u124 124),Z6927⟩,⟨(R u28 Z981 28),(R u121 Z2547 121),(R Z4922 u78 78),Z7342⟩,⟨(R u121 Z1276 121),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5146 u84 84) u102 102) u124 124),Z7788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7834,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1387,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5188 u84 84) u124 124)⟩,⟨(R u71 Z363 71),(R u100 Z1754 100),Z3789,(R Z5756 u106 106)⟩,⟨(R u7 Z713 7),Z2236,(R Z4594 u112 112),Z7071⟩,⟨Z1108,(R u116 (R u100 Z2695 100) 116),(R Z4960 u78 78),Z7441⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 (R u28 Z1413 28) 32),Z3451,(R Z5310 u124 124)⟩,⟨Z460,Z1871,Z3861,(R (R Z5800 u112 112) u124 124)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z2261,(R (R Z4761 u84 84) u112 112),Z7199⟩,⟨(R u71 Z1169 71),(R u63 Z2830 63),(R (R Z5052 u78 78) u124 124),Z7487⟩⟩,⟨⟨Z267,(R u62 Z1518 62),Z3632,(R Z5397 u112 112)⟩,⟨Z546,(R u7 Z1990 7),Z3884,Z6731⟩,⟨(R Z911 u84 84),(R (R Z2475 u46 46) u64 64),Z4873,Z7279⟩,⟨(R (R Z1233 u84 84) u96 96),(R u57 Z2940 57),(R Z5088 u84 84),Z7708⟩⟩,⟨⟨(R u71 Z326 71),(R u32 (R u28 Z1623 28) 32),Z3708,(R Z5506 u124 124)⟩,⟨(R Z595 u92 92),(R u121 (R u109 Z2121 109) 121),(R Z4168 u84 84),Z6940⟩,⟨Z1023,Z2560,(R Z4928 u78 78),Z7370⟩,⟨Z1288,Z3018,(R (R Z5153 u84 84) u106 106),Z7798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7811,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 (R u57 Z3030 57) 63),(R Z5161 u84 84)⟩,⟨(R u71 Z331 71),(R u1 Z1672 1),Z3722,Z5578⟩,⟨(R u109 Z641 109),Z2151,Z4278,Z6976⟩,⟨Z1067,(R u116 Z2590 116),(R (R Z4942 u78 78) u106 106),Z7380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7847,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1392 u92 92),Z3341,(R Z5206 u124 124)⟩,⟨(R u1 Z389 1),(R Z1790 u36 36),Z3823,(R (R (R Z5772 u106 106) u112 112) u124 124)⟩,⟨(R u7 Z723 7),Z2241,(R Z4688 u124 124),Z7166⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z2740 u54 54) u61 61),(R Z4973 u78 78),Z7462⟩⟩,⟨⟨(R u100 Z185 100),Z1487,Z3531,(R Z5367 u102 102)⟩,⟨(R (R Z491 u78 78) u106 106),Z1928,Z3873,(R Z5812 u124 124)⟩,⟨(R u65 Z853 65),(R u109 Z2332 109),(R Z4782 u124 124),Z7241⟩,⟨Z1182,(R Z2872 u127 127),(R (R Z5071 u84 84) u124 124),Z7639⟩⟩,⟨⟨(R u7 Z304 7),(R u63 (R u32 Z1557 32) 63),Z3644,Z5409⟩,⟨(R u28 Z554 28),(R u7 Z1997 7),Z3988,Z6813⟩,⟨Z961,(R u57 Z2512 57),(R Z4899 u124 124),Z7302⟩,⟨(R u57 Z1244 57),(R u121 Z2955 121),(R Z5096 u84 84),Z7723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7822,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1341,(R u121 Z3059 121),(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨(R u7 Z337 7),(R u65 Z1704 65),Z3763,(R (R (R Z5736 u102 102) u112 112) u124 124)⟩,⟨Z657,(R Z2162 u46 46),(R Z4342 u112 112),Z7027⟩,⟨Z1076,Z2629,(R Z4948 u78 78),Z7389⟩⟩,⟨⟨(R u65 Z67 65),(R u32 (R u28 Z1401 28) 32),Z3385,(R Z5273 u106 106)⟩,⟨(R u65 Z418 65),Z1805,Z3833,(R Z5779 u106 106)⟩,⟨(R u71 Z748 71),Z2246,(R (R Z4733 u78 78) u84 84),Z7179⟩,⟨(R u7 Z1143 7),(R (R Z2767 u118 118) u125 125),(R (R Z5016 u78 78) u106 106),Z7473⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1498 u94 94) u125 125),Z3589,(R (R Z5375 u106 106) u112 112)⟩,⟨Z517,(R (R Z1948 u46 46) u54 54),Z3877,(R (R Z5848 u112 112) u124 124)⟩,⟨Z882,Z2401,(R Z4859 u106 106),Z7247⟩,⟨(R u32 Z1200 32),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5079 u84 84),Z7669⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z1603 u96 96) u127 127),Z3663,(R Z5429 u124 124)⟩,⟨(R u28 Z563 28),Z2024,(R Z4044 u124 124),Z6920⟩,⟨(R u28 Z972 28),(R u121 Z2541 121),(R (R Z4906 u78 78) u84 84),Z7338⟩,⟨(R u121 Z1270 121),(R u121 Z2962 121),(R (R Z5100 u84 84) u124 124),Z7777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7829,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1381,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z5184 u84 84)⟩,⟨(R u7 Z344 7),(R Z1735 u36 36),Z3780,(R (R Z5748 u102 102) u124 124)⟩,⟨(R Z678 u46 46),Z2207,(R (R Z4562 u106 106) u112 112),Z7038⟩,⟨(R Z1102 u54 54),(R u116 Z2646 116),(R (R Z4955 u78 78) u102 102),Z7437⟩⟩,⟨⟨Z88,(R u28 Z1409 28),Z3425,(R Z5283 u124 124)⟩,⟨Z440,(R u116 (R u100 Z1860 100) 116),Z3858,(R Z5796 u112 112)⟩,⟨Z780,Z2254,(R Z4753 u84 84),Z7193⟩,⟨(R u71 Z1161 71),Z2825,(R (R (R Z5040 u78 78) u112 112) u124 124),Z7480⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u62 (R u32 Z1513 32) 62),Z3616,(R (R Z5380 u106 106) u124 124)⟩,⟨Z529,(R u7 Z1984 7),Z3881,(R Z5866 u124 124)⟩,⟨Z907,Z2461,(R (R Z4866 u106 106) u124 124),Z7261⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2928 u118 118) u128 128),(R Z5084 u84 84),Z7700⟩⟩,⟨⟨(R u71 Z322 71),(R u32 (R u28 Z1612 28) 32),Z3689,(R Z5497 u124 124)⟩,⟨Z583,(R Z2055 u36 36),(R Z4128 u84 84),Z6931⟩,⟨(R u28 Z984 28),(R u121 Z2548 121),(R Z4923 u78 78),Z7346⟩,⟨(R u121 Z1277 121),(R u62 (R u57 Z2970 57) 62),(R (R Z5148 u84 84) u106 106),Z7790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7836,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1388 u92 92),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5190 u84 84) u124 124)⟩,⟨(R u71 Z365 71),Z1779,Z3801,(R Z5758 u106 106)⟩,⟨(R u7 Z716 7),Z2237,Z4608,Z7124⟩,⟨Z1114,(R u116 (R u100 Z2698 100) 116),(R (R Z4964 u78 78) u124 124),Z7443⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1447,Z3456,(R Z5317 u106 106)⟩,⟨Z469,Z1894,Z3862,(R Z5805 u124 124)⟩,⟨(R u65 Z840 65),(R Z2268 u36 36),(R Z4762 u84 84),Z7201⟩,⟨(R u71 Z1171 71),(R u63 Z2836 63),(R (R Z5054 u78 78) u124 124),Z7496⟩⟩,⟨⟨Z270,(R u62 Z1519 62),Z3633,(R Z5399 u112 112)⟩,⟨Z547,(R u7 Z1992 7),Z3885,Z6733⟩,⟨(R Z913 u84 84),(R (R Z2477 u46 46) u64 64),(R Z4874 u124 124),Z7283⟩,⟨(R (R Z1234 u84 84) u96 96),(R u57 Z2941 57),(R (R Z5091 u84 84) u102 102),Z7711⟩⟩,⟨⟨(R u71 Z327 71),(R (R u32 Z1630 32) u64 64),Z3710,(R Z5546 u106 106)⟩,⟨(R Z596 u92 92),(R u121 Z2123 121),(R (R Z4182 u84 84) u124 124),Z6941⟩,⟨Z1032,(R (R Z2581 u52 52) u54 54),(R Z4931 u78 78),Z7372⟩,⟨(R u28 Z1291 28),(R u63 (R u57 Z3019 57) 63),(R (R Z5154 u84 84) u106 106),Z7802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7814,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 (R u57 Z3031 57) 63),(R Z5162 u84 84)⟩,⟨(R u71 Z332 71),(R u65 Z1692 65),Z3729,(R (R Z5713 u102 102) u106 106)⟩,⟨(R u109 Z644 109),(R Z2157 u46 46),(R Z4286 u112 112),Z6985⟩,⟨Z1070,(R u116 Z2602 116),(R (R Z4945 u78 78) u112 112),Z7382⟩⟩,⟨⟨(R u65 Z63 65),(R u32 (R u28 Z1395 28) 32),Z3372,(R Z5220 u124 124)⟩,⟨(R u1 Z398 1),(R u100 Z1792 100),Z3827,(R Z5774 u106 106)⟩,⟨(R u71 Z739 71),Z2242,(R Z4702 u124 124),Z7167⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2741 u54 54) u61 61),(R (R Z4977 u78 78) u124 124),Z7463⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z1495 u94 94) u125 125),Z3563,(R Z5368 u102 102)⟩,⟨Z493,Z1931,Z3874,(R Z5814 u124 124)⟩,⟨Z864,(R u109 Z2334 109),(R Z4797 u124 124),Z7242⟩,⟨(R u32 Z1193 32),(R Z2873 u127 127),(R Z5073 u84 84),Z7660⟩⟩,⟨⟨(R u7 Z314 7),(R u63 (R u32 Z1560 32) 63),Z3645,(R Z5410 u124 124)⟩,⟨(R u28 Z556 28),(R u71 Z2007 71),(R Z4010 u106 106),Z6814⟩,⟨(R Z964 u84 84),(R u57 Z2518 57),(R Z4901 u124 124),Z7304⟩,⟨(R u57 Z1248 57),(R u121 Z2956 121),(R Z5097 u84 84),Z7726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7823,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z1347 28),(R u121 Z3060 121),(R Z5179 u84 84)⟩,⟨(R u7 Z338 7),Z1706,Z3775,(R (R Z5741 u102 102) u124 124)⟩,⟨(R Z675 u46 46),Z2189,(R Z4362 u124 124),Z7028⟩,⟨Z1082,Z2632,(R Z4949 u78 78),Z7391⟩⟩,⟨⟨(R u65 Z68 65),(R u32 (R u28 Z1405 28) 32),Z3386,(R (R Z5275 u106 106) u124 124)⟩,⟨(R u65 Z421 65),(R u116 (R u100 Z1854 100) 116),Z3835,(R (R Z5781 u106 106) u124 124)⟩,⟨(R u71 Z751 71),Z2248,(R (R Z4749 u78 78) u124 124),Z7187⟩,⟨(R u7 Z1145 7),(R (R Z2769 u118 118) u125 125),(R (R Z5017 u78 78) u106 106),Z7474⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 (R u32 Z1504 32) 62),Z3596,(R Z5376 u106 106)⟩,⟨Z518,(R (R Z1949 u46 46) u54 54),Z3878,(R (R Z5850 u112 112) u124 124)⟩,⟨Z895,(R u63 Z2407 63),(R (R Z4861 u106 106) u112 112),Z7257⟩,⟨(R u32 Z1202 32),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5081 u84 84) u112 112),Z7672⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1604 u96 96) u127 127),Z3665,(R (R Z5462 u102 102) u124 124)⟩,⟨Z573,Z2044,(R (R Z4082 u78 78) u106 106),Z6925⟩,⟨(R u28 Z975 28),(R u121 Z2542 121),(R (R (R Z4919 u78 78) u84 84) u124 124),Z7339⟩,⟨(R u121 Z1271 121),(R u121 Z2963 121),(R (R Z5113 u84 84) u124 124),Z7781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7831,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1384,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5185 u84 84) u124 124)⟩,⟨(R u71 Z361 71),(R Z1736 u36 36),Z3782,(R (R Z5750 u102 102) u124 124)⟩,⟨(R u7 Z707 7),Z2210,(R Z4576 u106 106),Z7042⟩,⟨Z1103,(R u116 Z2648 116),(R (R Z4956 u78 78) u106 106),Z7439⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 (R u28 Z1411 28) 32),Z3427,(R Z5301 u124 124)⟩,⟨Z456,(R u116 (R u100 Z1863 100) 116),Z3859,(R Z5798 u112 112)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2255,(R (R Z4757 u84 84) u102 102),Z7197⟩,⟨(R u71 Z1163 71),Z2826,(R (R Z5045 u78 78) u124 124),Z7482⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u62 (R u32 Z1515 32) 62),Z3619,Z5385⟩,⟨Z535,(R u7 Z1986 7),Z3882,(R Z5869 u124 124)⟩,⟨Z908,Z2463,(R Z4869 u112 112),Z7264⟩,⟨(R (R Z1230 u84 84) u96 96),(R u57 Z2933 57),(R Z5085 u84 84),Z7701⟩⟩,⟨⟨(R u71 Z324 71),(R u32 Z1614 32),Z3690,(R Z5501 u124 124)⟩,⟨Z585,Z2083,(R Z4130 u84 84),Z6935⟩,⟨(R u28 Z987 28),(R u121 Z2550 121),(R (R Z4926 u78 78) u102 102),Z7348⟩,⟨(R u121 Z1279 121),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5150 u84 84) u106 106) u112 112),Z7791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7839,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1389 u92 92),Z3323,(R Z5197 u102 102)⟩,⟨(R u71 Z366 71),(R Z1787 u36 36),Z3803,(R (R Z5759 u106 106) u124 124)⟩,⟨(R u7 Z719 7),Z2238,(R Z4614 u124 124),Z7144⟩,⟨(R Z1123 u94 94),(R u116 (R u100 Z2704 100) 116),(R (R Z4968 u78 78) u102 102),Z7456⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1461,Z3458,(R Z5325 u124 124)⟩,⟨Z480,(R u109 Z1914 109),Z3863,Z5807⟩,⟨(R u65 Z843 65),(R u100 Z2277 100),(R (R Z4766 u84 84) u124 124),Z7227⟩,⟨(R u71 Z1172 71),Z2852,(R Z5057 u84 84),Z7584⟩⟩,⟨⟨Z285,(R u62 Z1520 62),Z3635,(R (R Z5401 u112 112) u124 124)⟩,⟨(R u28 Z549 28),(R u7 Z1993 7),Z3886,Z6749⟩,⟨(R Z914 u84 84),(R (R Z2480 u46 46) u64 64),(R (R Z4887 u112 112) u124 124),Z7296⟩,⟨Z1235,(R u57 Z2945 57),(R (R Z5092 u84 84) u106 106),Z7713⟩⟩,⟨⟨(R u71 Z328 71),Z1659,Z3713,(R (R Z5549 u106 106) u124 124)⟩,⟨(R Z597 u92 92),(R u121 Z2125 121),(R (R Z4183 u84 84) u124 124),Z6942⟩,⟨Z1051,(R (R Z2582 u52 52) u54 54),(R (R Z4935 u78 78) u124 124),Z7376⟩,⟨(R u28 Z1302 28),(R u57 Z3020 57),(R (R (R Z5155 u84 84) u106 106) u124 124),Z7804⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13337 ok13337)
