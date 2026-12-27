import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 8855419040162426601526) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 747674511809495052) (lf 5436465223) (lf 5436465223)) (node (lf 110621361574202983892762670) (lf 882802294054748182) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 106507) (lf 123154631229498) (lf 106507) (lf 106507)) (node (lf 11879694480) (lf 131948912361530) (lf 11879694480) (lf 11879694480)) (node (lf 102762974726246480931749908) (lf 7231817306008113594376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 7231979450987862016036) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 954875278034370636) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 8191291225207982391364) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 954846690732048408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276964839556) (lf 8855446079352376918102) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 8191048004439824875540) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 6912532515) (lf 9150666024534118629430) (lf 6912532515) (lf 6912532515)) (node (lf 14966972615) (lf 104465416757310) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171728) (lf 7231844337501482516506) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 647185) (lf 119856096297032) (lf 647185) (lf 647185)) (node (lf 12416606373) (lf 1144026463994478664) (lf 12416606373) (lf 12416606373)) (node (lf 14430134471) (lf 7305658325498614562824) (lf 14430134471) (lf 14430134471)) (node (lf 1711434936395595868) (lf 7305793449980110340134) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1237015) (lf 131948912361483) (lf 1237015) (lf 1237015)) (node (lf 139650796011694) (lf 9150593979034708475980) (lf 139650796011694) (lf 139650796011694)) (node (lf 52232909938767) (lf 8191048000041778364428) (lf 52232909938767) (lf 52232909938767)) (lf 3309867)) (node (node (lf 1279072873855746060) (lf 8855464059666025971736) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 963883583311200390) (lf 9371954915616207143002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219142) (lf 828753600833699860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473755))) (node (node (node (lf 4630814725) (lf 83566776221707) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1026932871938015290) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 7305541231908302716936) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007715) (lf 7674584212968361459744) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 963882479503720524) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 1144031961552699464) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711868629) (lf 882806691161735176) (lf 16711868629) (lf 16711868629)) (node (lf 3260675) (lf 122058140155998) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 8043600154838469885976) (lf 118209782210711) (lf 118209782210711)) (node (lf 6644359235) (lf 8634040113371674230868) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612319) (lf 7231871351402665394188) (lf 140202699612319) (lf 140202699612319)) (lf 3277119)) (node (node (lf 10671579287) (lf 1053942375476838454) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 8855464099248444571744) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 936849887495585812) (lf 131407411962059) (lf 131407411962059)) (lf 3457381))) (node (node (node (lf 581639) (lf 1116976279800709144) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1026940568519524410) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8191020976244990836744) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7231979448788838760480) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 116557293076564) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1080989262411497544) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 8191246156226359771144) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 936856486981271620) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 1143997876692008984) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926090784102505085681668) (lf 8855464092651374805076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321377) (lf 7231979437793722482700) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 88521290481808) (lf 8412634131997808754742) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344827939109294114947140) (lf 1144050653250650214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 828747003898052630) (lf 7315693645) (lf 7315693645)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 8634085132875273601078) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 855760902866583564) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 882806692101259286) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155211) (lf 131948912001035) (lf 1155211) (lf 1155211)) (node (lf 131953275027600) (lf 1117021358502264890) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112149942421) (lf 828750301493461000) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 8781415882289246978086) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 123154362843232) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 9371900864724097204300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761947) (lf 6051207673089068548108) (lf 761947) (lf 761947)) (node (lf 3522845) (lf 8191291226307494019142) (lf 3522845) (lf 3522845))) (node (node (lf 119857170497674) (lf 8043744270026546003992) (lf 119857170497674) (lf 119857170497674)) (node (lf 47834058006599) (lf 1080981565830119510) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 7010483405318030360596) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391829))) (node (node (node (lf 1597579) (lf 83571943604235) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 117653516124218) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750412361) (lf 107764488511556) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194289) (lf 828753601236353050) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187975) (lf 123154631229512) (lf 1187975) (lf 1187975)) (node (lf 12013838485) (lf 1026937269984591944) (lf 12013838485) (lf 12013838485)) (node (lf 14967038103) (lf 828755799051681800) (lf 14967038103) (lf 14967038103)) (node (lf 14093884496544902529086) (lf 855780697632653354) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47832447049751) (lf 136348770959462) (lf 47832447049751) (lf 47832447049751)) (node (lf 1144019320927797406) (lf 9150611993433217990732) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 7010483400919983849484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457325)) (node (node (lf 4228128799) (lf 1143997876692369432) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 9371972930014716657754) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081637) (lf 8191102047635353419796) (lf 16712081637) (lf 16712081637)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 918817895927611416) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 963886874261880890) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 5534689829625983565832) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 7674593220167616217120) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1026932874555457612) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 1053962166686400584) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711868569) (lf 999900281473581064) (lf 16711868569) (lf 16711868569)) (node (lf 3449251) (lf 891820490170613828) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900678) (lf 9371765728147973521432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15235326147) (lf 8265123246295321624660) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 828755799320117260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961)) (node (node (lf 14966579351) (lf 954863182198407222) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 1144037459110969440) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 7305793440084505690132) (lf 130857656139978) (lf 130857656139978)) (lf 3408231))) (node (node (node (lf 1630343) (lf 963870384875814966) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1117012562409111610) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 8191237162221244547104) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 131948912361544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 5682263784414951669772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 936857586492899398) (lf 3178773) (lf 3178773))) (node (node (lf 12416393367) (lf 1008889885857742872) (lf 12416393367) (lf 12416393367)) (node (lf 117111747289283) (lf 1117009263874326612) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 1008894837821472912) (lf 7896161326730020814902) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114897932) (lf 630578722877046792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929895) (lf 828750302432985110) (lf 62129856929895) (lf 62129856929895)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 9371972910223507357750) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 96767761621024) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374734) (lf 7305793441184017317910) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1155085) (lf 112155286896647) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 954875276826345544) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 7674566185375712411656) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039993) (lf 936845490657034278) (lf 2039993) (lf 2039993))) (node (node (lf 5704425477) (lf 1144037459715145824) (lf 5704425477) (lf 5704425477)) (node (lf 8523341883) (lf 9371909871923351961676) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 6051225687487578062860) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 6241394715) (lf 8265123213309972791320) (lf 6241394715) (lf 6241394715)) (node (lf 98530627489893313900199942) (lf 9150639020528540401750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 8191075026037589147668) (lf 15369789605) (lf 15369789605)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 116557292929035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 6845694010) (lf 100066766635142) (lf 100066766635142)) (node (lf 62128917192777) (lf 999906877670932548) (lf 62128917192777) (lf 62128917192777)) (node (lf 974965) (lf 999895884635029530) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 128652189450312) (lf 1302667) (lf 1302667)) (node (lf 1351829) (lf 1117009263874179144) (lf 1351829) (lf 1351829)) (node (lf 122609976631495) (lf 855780695350951944) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204243271902) (lf 999900283755282474) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517546408279848181766) (lf 1117024657037197323) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 21475344416) (lf 1117004865827815500) (lf 21475344416) (lf 21475344416)) (node (lf 123710025195679) (lf 6125057699778824273932) (lf 123710025195679) (lf 123710025195679)) (lf 3408183)) (node (node (lf 6375596059) (lf 100060390441014) (lf 6375596059) (lf 6375596059)) (node (lf 1477224663142137864) (lf 1144034160576086106) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2031856) (lf 882802293920530452) (lf 2031856) (lf 2031856)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 11074183301) (lf 11074183301)) (node (lf 7315218469) (lf 1053958868151468090) (lf 7315218469) (lf 7315218469)) (node (lf 1080987069898670224) (lf 6124985639985762959368) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 891809493980594208) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1026943867054456904) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950489) (lf 7674701293364533772296) (lf 16711950489) (lf 16711950489)) (node (lf 3383707) (lf 936857585956028486) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 963853888912834584) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 9150566961834990714964) (lf 14161633475) (lf 14161633475)) (node (lf 9371950412022486253726) (lf 855780695619387404) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567)) (node (node (lf 270361) (lf 1026920777310076982) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 9372063005305799114848) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 7674737328758622568468) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391851))) (node (node (node (lf 79791760533807327459983364) (lf 1026920777309929483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 1053965465221333050) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7231799291609604079624) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 101166882258980) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 1117010364392734806) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1117021358502264904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 1071971072872398928) (lf 3227927) (lf 3227927))) (node (node (lf 12416393365) (lf 1080947480969412632) (lf 12416393365) (lf 12416393365)) (node (lf 117111747289221) (lf 9371999948313946046548) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 8191029990041315360788) (lf 6913024067) (lf 6913024067)) (lf 3260747)) (node (node (lf 2885984291) (lf 9150539923744552026166) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 101164197568520) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 828752501456273430) (lf 69826438324327) (lf 69826438324327)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 1144014369366786102) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 101166210785318) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696787118) (lf 6051252716781923729434) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 112159850864778) (lf 116557292929096) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466515) (lf 112157031759944) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 828752500516749320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007675) (lf 909828290939273254) (lf 1007675) (lf 1007675))) (node (node (lf 10268876933) (lf 1117018059967332363) (lf 10268876933) (lf 10268876933)) (node (lf 96114251522628260181950494) (lf 8855419052257054507084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 6241394701) (lf 8412724187497681911832) (lf 6241394701) (lf 6241394701)) (node (lf 963883583311200390) (lf 8412724223781565628506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808365639) (lf 7305649324896429572116) (lf 61029808365639) (lf 61029808365639)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 9060532235) (lf 4630585349) (lf 4630585349)) (node (lf 19864535076) (lf 139646433034298) (lf 19864535076) (lf 19864535076)) (node (lf 101553901350691461298487312) (lf 5903588682303826657288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007735) (lf 936849887898239002) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 139647037456456) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1026938369496236104) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 936845488643768328) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148553160883421374) (lf 107764488994884) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 100615985504407) (lf 819738698957897752) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033730115) (lf 9371999943915899535436) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 8191093036038052151308) (lf 140202833862863) (lf 140202833862863)) (lf 3391803)) (node (node (lf 10805829787) (lf 981884780365168694) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 9150666044325327929434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 1071953478270435348) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309923))) (node (node (node (lf 1105927) (lf 83569729011723) (lf 1105927) (lf 1105927)) (node (lf 164933992267788) (lf 1053959967663112250) (lf 164933992267788) (lf 164933992267788)) (node (lf 6107603027) (lf 7231790284410349322248) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 909828290536620064) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 1008922873824018516) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 1117015860944044104) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475983000) (lf 8191237149027105013768) (lf 136354475983000) (lf 136354475983000)) (node (lf 3260681) (lf 882809992917844030) (lf 3260681) (lf 3260681))) (node (node (lf 1261025489527668744) (lf 83569729290264) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734412161093) (lf 8634085149367948017748) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 882806691430170636) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162439)) (node (node (lf 794657) (lf 1116992771199664182) (lf 794657) (lf 794657)) (node (lf 44535388921869) (lf 9372063007504822370404) (lf 44535388921869) (lf 44535388921869)) (node (lf 893035) (lf 8191291198819703324692) (lf 893035) (lf 893035)) (lf 3539307))) (node (node (node (lf 79174032212100) (lf 1080963975187660854) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 1053967664244621370) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 8781325793804024987656) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 855785095276511268) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1008926172358901850) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1144050653250650184) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244874) (lf 7231790286609372577804) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424537) (lf 8191237178713918963774) (lf 3424537) (lf 3424537))) (node (node (lf 12416393353) (lf 9150503878454858579992) (lf 12416393353) (lf 12416393353)) (node (lf 954875284410613892) (lf 8855419057754612645974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789603) (lf 7010456383720266088468) (lf 15369789603) (lf 15369789603)) (lf 3440973)) (node (node (lf 3422871587) (lf 9371909859828724056118) (lf 3422871587) (lf 3422871587)) (node (lf 112713499443340) (lf 666609718516678668) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438291503) (lf 7674593214670058078230) (lf 69826438291503) (lf 69826438291503)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 9150566945342316298294) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 747674512212148236) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 891809493309505558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 125351036928011) (lf 221195) (lf 221195)) (node (lf 16107577518) (lf 136347495743546) (lf 16107577518) (lf 16107577518)) (node (lf 12544308438262509764628) (lf 7305604282303086018568) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1144050661371592886) (lf 7305793448880598712356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 8634031101774372962380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 8781316788803793485836) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 7674755370644922777670) (lf 3391773) (lf 3391773))) (node (node (lf 86871821664394) (lf 8634031073187070640152) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 6051252713483388846100) (lf 59930162520133) (lf 59930162520133)) (lf 3244369))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 9372062982216054931510) (lf 3691372583) (lf 3691372583)) (node (lf 16040714439) (lf 114361021407312) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 7305631313796454940698) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647199) (lf 123151745351687) (lf 647199) (lf 647199)) (node (lf 12416606357) (lf 963886874261880904) (lf 12416606357) (lf 12416606357)) (node (lf 14430134423) (lf 7674593206973476683784) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 8191237165519779430438) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 131950724382822) (lf 30238650343447) (lf 30238650343447)) (node (lf 139650796011678) (lf 9371954907919625748556) (lf 139650796011678) (lf 139650796011678)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (lf 3375405)) (node (node (lf 1302559) (lf 9150611964845915668504) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 1026940568653824090) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 7010510426915794632724) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 83572212318232) (lf 9463472261) (lf 9463472261)) (node (lf 7181131819) (lf 1053954470104891450) (lf 7181131819) (lf 7181131819)) (node (lf 132506252353741) (lf 7453115184498247565320) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007699) (lf 792724804620042272) (lf 1007699) (lf 1007699))) (node (node (lf 7600842271574581133446) (lf 981896878281670732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1008926169741606984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150809) (lf 891813890416492552) (lf 14430150809) (lf 14430150809)) (node (lf 3293443) (lf 130854233178222) (lf 3293443) (lf 3293443))) (node (node (lf 6715326495144419672198) (lf 8412535036313332006936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13356277955) (lf 8855401042256591503444) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 7305658327697637818380) (lf 140202699579599) (lf 140202699579599)) (lf 3350935)) (node (node (lf 12819095707) (lf 1116992771199549494) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 9150612004428334268512) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 1071957876316946452) (lf 131407411962027) (lf 131407411962027)) (lf 3506533))) (node (node (node (lf 1122439) (lf 1143997877296545816) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 119853613269050) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 8781316786604770230280) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 7305766425083811184672) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 116555078336523) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 1117018059967332424) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 8781541966586139164680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 999906881764573252) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 918817891968155672) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 9150611997831264501844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 7674728317161321299980) (lf 123710025113761) (lf 123710025113761)) (lf 3408201)) (node (node (lf 1008894837821472912) (lf 8633995060882726027318) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344237589254090412032012) (lf 9150666053121420951658) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893029) (lf 7010456384819777716246) (lf 893029) (lf 893029)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 9150593966940080570422) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 855760903269236748) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 891813891356016662) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 136347495383051) (lf 1269899) (lf 1269899)) (node (lf 16107577488) (lf 1144042956669141050) (lf 16107577488) (lf 16107577488)) (node (lf 14295802005) (lf 7010483398720960593928) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161204) (lf 101166882275366) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 123152148201483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 8412679180088710447180) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 792716007184711692) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 8781650087062056714310) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 8265105198911463276568) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630151028807) (lf 1117010363385954390) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 7231844334202947633172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 119852807815226) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 107764488560708) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 7305658335394219212826) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302673) (lf 125353386082376) (lf 1302673) (lf 1302673)) (node (lf 1515685) (lf 116555078336584) (lf 1515685) (lf 1515685)) (node (lf 16577650887) (lf 7305676339897124077576) (lf 16577650887) (lf 16577650887)) (node (lf 14093884496544902398014) (lf 891809494651682858) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84022336846697872777953286) (lf 139646433280011) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475344416) (lf 9371972922318135263308) (lf 21475344416) (lf 21475344416)) (node (lf 123710025195735) (lf 7231844329804901122060) (lf 123710025195735) (lf 123710025195735)) (lf 3506477)) (node (node (lf 6375612447) (lf 9150638986443679940632) (lf 6375612447) (lf 6375612447)) (node (lf 1477224663142154308) (lf 1053962166686498906) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16644964580) (lf 792727002838024212) (lf 16644964580) (lf 16644964580)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 954846692946640920) (lf 10000375941) (lf 10000375941)) (node (lf 128654538793098) (lf 981901273039798330) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 5682263782215928414216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 111830139851395718072385586) (lf 828755800662294560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 112157031759883) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 1080983764853276744) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950549) (lf 1071957875511640072) (lf 16711950549) (lf 16711950549)) (node (lf 3482023) (lf 936856486444400708) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 83567716024344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 8412697198885266473044) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 7305676342096147333132) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3473729)) (node (node (lf 14966841503) (lf 963870381587365942) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 9150639026026098540640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 7674728321559367811092) (lf 130857656139946) (lf 130857656139946)) (lf 3424615))) (node (node (node (lf 1677795333) (lf 981884780365135883) (lf 1677795333) (lf 1677795333)) (node (lf 7449600047) (lf 1144034160575987770) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 6124994647185017716744) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8191246169420499304480) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 117656804704342) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 136347495743560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 5903624713299868942348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 999907981276201030) (lf 3195157) (lf 3195157))) (node (node (lf 88520954912905) (lf 1026904284635660312) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907840311491) (lf 1144030862041202772) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 7231799298206673846292) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 123156108083344) (lf 8043735279319965663286) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724082885) (lf 666607519493423112) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 7010483406417541988374) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303109) (lf 1053942375477198902) (lf 303109) (lf 303109)) (node (lf 14027448523) (lf 96767761670176) (lf 14027448523) (lf 14027448523)) (node (lf 1144046262788374702) (lf 7674728322658879438870) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 630797) (lf 112159246352456) (lf 630797) (lf 630797)) (node (lf 3691405331) (lf 981896874993221704) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 8191075019440519381000) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 855785095410728998) (lf 1040507) (lf 1040507))) (node (node (lf 10182981044251920580612) (lf 125353386098788) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523341879) (lf 8412697194487219961932) (lf 8523341879) (lf 8523341879)) (node (lf 761941) (lf 6125012663782550487052) (lf 761941) (lf 761941)) (lf 3375401)) (node (node (lf 1812111373) (lf 8412697165899917639704) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 9150666042126304673878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 792723704303091732) (lf 125909316706469) (lf 125909316706469)) (lf 3359063))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 872488965) (lf 872488965)) (node (lf 100067236438150) (lf 128649974579258) (lf 100067236438150) (lf 100067236438150)) (node (lf 53331750363153) (lf 5460866824533992112136) (lf 53331750363153) (lf 53331750363153)) (node (lf 958563) (lf 882806692369694746) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 131950724382792) (lf 1433739) (lf 1433739)) (node (lf 101167016476820) (lf 1144030862041055304) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976631447) (lf 882802293115224072) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204243271870) (lf 1071957877793341482) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 1144046255204073483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2621472) (lf 1144026463994691660) (lf 2621472) (lf 2621472)) (node (lf 123710025162959) (lf 792723703766220812) (lf 123710025162959) (lf 123710025162959)) (lf 3424567)) (node (node (lf 4228112407) (lf 918834384642457654) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 8855491117547673960538) (lf 1663051) (lf 1663051)) (node (lf 16644964580) (lf 891809493175287828) (lf 16644964580) (lf 16644964580)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1026904286984699928) (lf 13221666949) (lf 13221666949)) (node (lf 7315218445) (lf 1117009263874179130) (lf 7315218445) (lf 7315218445)) (node (lf 1080987069898653840) (lf 792714907404632072) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 855785095008075808) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1144026464867303500) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 123152148201544) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475983060) (lf 8191210127429340741640) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178761) (lf 999907980739330118) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 981868287690752024) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 9371927890719907987540) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 882802293383659532) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 6509830169) (lf 100062403821622) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1117018059967348836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 8191246162823429537812) (lf 7584194667) (lf 7584194667)) (lf 3441003))) (node (node (node (lf 84122371432581) (lf 100062403674123) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040468655) (lf 1080987063388209210) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 855780697230000164) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1117010363385823243) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 1144042956669141064) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 792714907673067532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 1071978769453793374) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 1116976278525247512) (lf 101715631349897) (lf 101715631349897)) (node (lf 125907840311429) (lf 9150666041026793046100) (lf 125907840311429) (lf 125907840311429)) (node (lf 106993846205060452603936802) (lf 6051225691885624573972) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293515)) (node (node (lf 3422855203) (lf 9371900852629469298742) (lf 3422855203) (lf 3422855203)) (node (lf 114362968260804) (lf 891787500862357512) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076833871) (lf 7674584207470803320854) (lf 61030076833871) (lf 61030076833871)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 8855491097756464660534) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 101166210834470) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 6125039693076896153626) (lf 1974385) (lf 1974385))) (node (node (lf 112159649513604) (lf 117656804573256) (lf 112159649513604) (lf 112159649513604)) (node (lf 12282388643) (lf 1053954470104891464) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 792724803009429512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007725) (lf 936849888703545382) (lf 1007725) (lf 1007725))) (node (node (lf 14295441557) (lf 1144039658134208523) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833775) (lf 9150566957436944203852) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 7231817308207136849932) (lf 69825498701915) (lf 69825498701915)) (lf 3522857)) (node (node (lf 1279072873855795220) (lf 8634085116382599184408) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 113263053914246) (lf 1008926170144309338) (lf 113263053914246) (lf 113263053914246)) (node (lf 56631493189671) (lf 7674584206371291693076) (lf 56631493189671) (lf 56631493189671)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 819738704125280280) (lf 1409392645) (lf 1409392645)) (node (lf 162730271342600) (lf 954875276826345530) (lf 162730271342600) (lf 162730271342600)) (node (lf 101553901350691461298454544) (lf 6272523563778688778248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 999900282681540634) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 139647305891912) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 117654589980744) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 999895883427069960) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 108864000622662) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 819738699897421848) (lf 118209782161559) (lf 118209782161559)) (node (lf 6644342851) (lf 9150666036628746534988) (lf 6644342851) (lf 6644342851)) (node (lf 140202833862815) (lf 792724803277864972) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 10805829783) (lf 1008906378532044854) (lf 10805829783) (lf 10805829783)) (node (lf 99740291233317385788735498) (lf 9372026973210245202010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 882806691967041556) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461))) (node (node (node (lf 73735) (lf 1080947482513244184) (lf 73735) (lf 73735)) (node (lf 1351139264657915916) (lf 1117010363385823290) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 5704933395) (lf 7305577260705321746440) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 936849888300892192) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 1008922871206674443) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 1144037459110920264) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354475966616) (lf 8781532959386884407304) (lf 136354475966616) (lf 136354475966616)) (node (lf 3326217) (lf 891817192172601406) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929301) (lf 1053925882802421784) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530505183301) (lf 8855446078252865290324) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348640) (lf 891813890684928012) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211591)) (node (node (lf 6509830169) (lf 1144014369366540342) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 1080992560946430054) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194661) (lf 8781587009179482718228) (lf 7584194661) (lf 7584194661)) (lf 3260783))) (node (node (node (lf 83572078723204) (lf 1080963973643681803) (lf 83572078723204) (lf 83572078723204)) (node (lf 12819226791) (lf 1080989262411497530) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879364) (lf 5903651732698609958920) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 882806693040783396) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 8043735291414593568844) (lf 136351858475160) (lf 136351858475160)) (node (lf 122060489244826) (lf 7305577262904345001996) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522841) (lf 7674737351848366751806) (lf 3522841) (lf 3522841))) (node (node (lf 6789122479188201341064) (lf 9371864807339775852568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1026932878448541828) (lf 9150566962934502342742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442819) (lf 7231817312605183361044) (lf 15772442819) (lf 15772442819)) (lf 3457357)) (node (node (lf 6644097059) (lf 8265123229802647207990) (lf 6644097059) (lf 6644097059)) (node (lf 114362968211596) (lf 666609718919331852) (lf 114362968211596) (lf 114362968211596)) (node (lf 110620845065368920025317422) (lf 792727002972241942) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 9371927874227233570870) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 96766419443724) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 936845489583292438) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352267) (lf 6845579275) (lf 352267) (lf 352267)) (node (lf 131953275027600) (lf 139646433280058) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916741) (lf 6125039683181291503624) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1144034160575987723) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 8855392030659290234956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 5682272791614206427148) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 8191264204709729747014) (lf 3440925) (lf 3440925))) (node (node (lf 981871590588432522) (lf 9150539907251877609496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47833655337027) (lf 9150611998930776129622) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134604257418382426180) (lf 6125039689778361270292) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 112155286896698) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 114361021456464) (lf 16040845519) (lf 16040845519)) (node (lf 202317723697232) (lf 7674566195271317061658) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 81605370723245044590002182) (lf 123154362794056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466533) (lf 981901273039798344) (lf 1466533) (lf 1466533)) (node (lf 14967038151) (lf 8191102041038283653128) (lf 14967038151) (lf 14967038151)) (node (lf 69826438225983) (lf 7674737338654227218470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 136348502524006) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650795946142) (lf 1026932872072429644) (lf 139650795946142) (lf 139650795946142)) (node (lf 105784551419033653416149022) (lf 6125039685380314759180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391789)) (node (node (lf 2214846491) (lf 9371972893730832941080) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 8855464095949909688410) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 7305658332095684329492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 83571943997464) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1117004865827602490) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 7674476113383164837896) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 828753601639006240) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1008918475777507404) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1026940568519524424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 909828288926007304) (lf 16711950551) (lf 16711950551)) (node (lf 3318163) (lf 882809992380973118) (lf 3318163) (lf 3318163))) (node (node (lf 7895918115861830975622) (lf 8633895965198249279512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579551) (lf 7453232280287582666764) (lf 140202699579551) (lf 140202699579551)) (lf 3375425)) (node (node (lf 14966579355) (lf 1144014369366425654) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 9371972933313251541088) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 7231979442191768993812) (lf 131407411765419) (lf 131407411765419)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1143997876691730443) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1053962166686400570) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1117009263874179083) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1144039658134208584) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 7674755336560062316552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1071964475802632260) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 954846689523990552) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 1053958868151615572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 7453376395475658784780) (lf 15101206689) (lf 15101206689)) (lf 3424585)) (node (node (lf 123156108132504) (lf 9150503894947532996662) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947084) (lf 9372063010803357253738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893005) (lf 6051252714582900473878) (lf 893005) (lf 893005)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 9371954895824997842998) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 936830094205911060) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 936849887629803542) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1400971) (lf 136348770959418) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 1117024657037197370) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 7231844327605877866504) (lf 117112082825364) (lf 117112082825364)) (node (lf 25233924212) (lf 891809494383247398) (lf 25233924212) (lf 25233924212))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 8634040108973627719756) (lf 4228341815) (lf 4228341815)) (node (lf 6510321741) (lf 828744804203675660) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 8191291228506517274698) (lf 3227943) (lf 3227943))) (node (node (lf 2214813717) (lf 9150548914451132366872) (lf 2214813717) (lf 2214813717)) (node (lf 56630687899719) (lf 1144031961552830550) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382180388) (lf 7305631310497920057364) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473749))) (node (node (node (lf 1597587) (lf 9060286475) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 123151745351738) (lf 100617059360931) (lf 100617059360931)) (node (lf 62127843418185) (lf 108864000188486) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174948529) (lf 828755800259641370) (lf 16174948529) (lf 16174948529))) (node (node (lf 1433745) (lf 9060532296) (lf 1433745) (lf 1433745)) (node (lf 1515669) (lf 1053958868151468104) (lf 1515669) (lf 1515669)) (node (lf 14430036119) (lf 8781415865796572561416) (lf 14430036119) (lf 14430036119)) (node (lf 140204310388959) (lf 909828291207708714) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517438318590189256710) (lf 1117021359777448042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2621502) (lf 1053954470105104460) (lf 2621502) (lf 2621502)) (node (lf 123710025195727) (lf 7305631306099873546252) (lf 123710025195727) (lf 123710025195727)) (lf 3522861)) (node (node (lf 2080595991) (lf 9150666008041444212760) (lf 2080595991) (lf 2080595991)) (node (lf 1477220814650114056) (lf 1080983764853375066) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1966308) (lf 828755799856988180) (lf 1966308) (lf 1966308)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 11074117765) (lf 11074117765)) (node (lf 128654337392778) (lf 1008922871206674490) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 5903624711100845686792) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 101166882226208) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1053954472319729740) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1117012562409111624) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 7231979435594699227144) (lf 15101239449) (lf 15101239449)) (node (lf 3514795) (lf 999906881227702340) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 918817891968040984) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 981901273845153876) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 7453250294686092181516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506497)) (node (node (lf 1318945) (lf 981884780365283382) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 9150666047623862812768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857655943338) (lf 8191237155624174780436) (lf 130857655943338) (lf 130857655943338)) (lf 3457383))) (node (node (node (lf 1677860873) (lf 1008906381149601846) (lf 1677860873) (lf 1677860873)) (node (lf 11879702699) (lf 1026943867054456890) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 792716006916276232) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 828753601907441700) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 117654589980683) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 139646433280072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 6051198665889813790732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 1071965575314260038) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 83569729404952) (lf 10805780629) (lf 10805780629)) (node (lf 125908377182403) (lf 8855491114249139077204) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 7305586274501646270484) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 1335331) (lf 8265096208204882935862) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 666607519896076296) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 7305631311597431685142) (lf 69826572574823) (lf 69826572574823)) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 827429) (lf 1080963973644075062) (lf 827429) (lf 827429)) (node (lf 14027448519) (lf 101165808132128) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913600174) (lf 8191237156723686408214) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 79174300680324) (lf 112155286896651) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499315) (lf 1008918473160097864) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 8781370829800298774536) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 882806693175001126) (lf 1007723) (lf 1007723))) (node (node (lf 10268876947) (lf 125351171489803) (lf 10268876947) (lf 10268876947)) (node (lf 8523341871) (lf 981896875798642764) (lf 8523341871) (lf 8523341871)) (node (lf 761933) (lf 6272586616372495335436) (lf 761933) (lf 761933)) (lf 3408169)) (node (node (lf 2214764557) (lf 9150566928849641881624) (lf 2214764557) (lf 2214764557)) (node (lf 98531217821735768226848774) (lf 9372026971011221946454) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369543845) (lf 828752501322055700) (lf 15369543845) (lf 15369543845)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 119855827861515) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 131948912115770) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553310987325458780586000) (lf 5534653800828964536328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 891813891624452122) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 136348502523976) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 981902372551442504) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 891809492369981448) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204243140798) (lf 7231979454286396899370) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100615582834835) (lf 1144050653250650123) (lf 100615582834835) (lf 100615582834835)) (node (lf 1597507) (lf 8855491109851092566092) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 828752500785184780) (lf 140202833862871) (lf 140202833862871)) (lf 3522871)) (node (node (lf 6375596055) (lf 954863182198292534) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 9150639022727563657306) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 909823891684802580) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1026904284635267083) (lf 13221798021) (lf 13221798021)) (node (lf 164929563033612) (lf 1144030862041055290) (lf 164929563033612) (lf 164929563033612)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 882806692772347936) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 963886877550231636) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 1053965465221333064) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159665344664) (lf 7305793433487435923464) (lf 123159665344664) (lf 123159665344664)) (node (lf 3211529) (lf 1071965574777389126) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 1008889885857628184) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 891809492638416908) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 270353) (lf 1053942375476953142) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 8781541973183208931348) (lf 7315742821) (lf 7315742821)) (lf 3457387))) (node (node (node (lf 684626317392527492) (lf 1053942377423388726) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452199) (lf 1117015860944044090) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 7674521149379438624776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 891809494249029668) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 1117010364661170262) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 1117024657037197384) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 828743704692031500) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 10805780617) (lf 1143997876692123672) (lf 10805780617) (lf 10805780617)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 6125012668180596998164) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 6644080675) (lf 8634040096878999814198) (lf 6644080675) (lf 6644080675)) (node (lf 936861435992506508) (lf 891787501265010696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076833839) (lf 792724803948953622) (lf 61030076833839) (lf 61030076833839)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9150639002936354357302) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 12349472885) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662171728) (lf 828750302701420570) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 139275) (lf 117657073008712) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 1080976068271767624) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 828753600028393480) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007709) (lf 999900283486847014) (lf 1007709) (lf 1007709))) (node (node (lf 14295408773) (lf 128649974824971) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833759) (lf 9371927886321861476428) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 7305604284502109274124) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 1279072873855795212) (lf 9150593950447406153752) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 117661100425350) (lf 8855446081551400173658) (lf 117661100425350) (lf 117661100425350)) (node (lf 61029808136231) (lf 8191093040436098662420) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 819738698689216523) (lf 2483200005) (lf 2483200005)) (node (lf 19864535048) (lf 981896874993221690) (lf 19864535048) (lf 19864535048)) (node (lf 123709085573325) (lf 792710509358055432) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 792723705108398112) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 954875280248963148) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 1080981565829988424) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 1071953477465128968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 111063023878218) (lf 3195139) (lf 3195139))) (node (node (lf 100615985488019) (lf 7527091320773662916632) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033746499) (lf 9372062994310682837068) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 828753600296828940) (lf 140202699612375) (lf 140202699612375)) (lf 3506491)) (node (node (lf 12819112095) (lf 1026920777309962294) (lf 12819112095) (lf 12819112095)) (node (lf 113813212455107) (lf 9372063002007264231514) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 891813891221798932) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391845))) (node (node (node (lf 188423) (lf 1080947480969019403) (lf 188423) (lf 188423)) (node (lf 164933992218636) (lf 1144031961552699450) (lf 164933992218636) (lf 164933992218636)) (node (lf 6107619411) (lf 7453151213295266594824) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 999900283084193824) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 1008922874092453972) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 125351171489864) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 936853188446388286) (lf 3162383) (lf 3162383))) (node (node (lf 10268893333) (lf 1080947480969297944) (lf 10268893333) (lf 10268893333)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401323032608) (lf 936849886958714892) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227975)) (node (node (lf 123705863954585) (lf 7822338321638029361206) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 1117021358502264934) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 5903651740395191353366) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 83572548509830) (lf 9060286522) (lf 83572548509830) (lf 83572548509830)) (node (lf 16040452263) (lf 1117018059967332410) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 6125012661583527231496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783959) (lf 891813892295540772) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 119855827959898) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8265096220299510841420) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489179290) (lf 7453151215494289850380) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195163) (lf 8191246185913173721150) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 8043735262827291246616) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 9371927891819419615318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 7305604288900155785236) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 11208532131) (lf 8412697182392592056374) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 720652914045222924) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 828755799991205910) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408249))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 8412724203990356328502) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 96766419492876) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 855785094336987158) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 614411) (lf 128652189450298) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 1080992560946430010) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916693) (lf 792721504474497032) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 828755801064947750) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 1026943869403299936) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 9150539935839179931724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 5903633720499123699724) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 8781560015069509140550) (lf 3490077) (lf 3490077))) (node (node (lf 119857371897994) (lf 9371900836136794882072) (lf 119857371897994) (lf 119857371897994)) (node (lf 56629748359235) (lf 9371972927815693402198) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382426148) (lf 828750302298767380) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 116553870278714) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 104465953628222) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 828752501724708890) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187979) (lf 123151745351691) (lf 1187979) (lf 1187979)) (node (lf 1466517) (lf 1008922871206674504) (lf 1466517) (lf 1466517)) (node (lf 16577716439) (lf 792727002032717832) (lf 16577716439) (lf 16577716439)) (node (lf 14093884496544902529118) (lf 101166882308138) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47832446984211) (lf 136347495743499) (lf 47832446984211) (lf 47832446984211)) (node (lf 1144019320927797406) (lf 8634103159368411021388) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 828750301761896460) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440941)) (node (node (lf 2214846487) (lf 1116976278525493272) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012120989734) (lf 7674593213570546450452) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 83567715745803) (lf 11074084997) (lf 11074084997)) (node (lf 95668988559498) (lf 1144026463994478650) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 8190984947447971807240) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 7305658338692754096160) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1026932874287022156) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 119853613269064) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101255833) (lf 936849886690279432) (lf 15101255833) (lf 15101255833)) (node (lf 3350935) (lf 1071961176730878014) (lf 3350935) (lf 3350935))) (node (node (lf 7896026202252887867526) (lf 9150404799263056248856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 9371909876321398472788) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194702) (lf 8191102043237306908684) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408193)) (node (node (lf 12819095703) (lf 918834384642572342) (lf 12819095703) (lf 12819095703)) (node (lf 129206509461699) (lf 1117015860944093280) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207851638955) (lf 7674701299961603538964) (lf 129207851638955) (lf 129207851638955)) (lf 3359079))) (node (node (node (lf 1368199) (lf 100064618414134) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 1080983764853276730) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 7674728328156437577760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674638256168252833928) (lf 981902375571374166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 128649974825032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 5534689831825006821388) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 909835988728627270) (lf 3326223) (lf 3326223))) (node (node (lf 10268893321) (lf 981868287690866712) (lf 10268893321) (lf 10268893321)) (node (lf 97926681115943860034904068) (lf 1080980466318491732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709957996704) (lf 8191246158425383026700) (lf 123709957996704) (lf 123709957996704)) (lf 3457353)) (node (node (lf 123156108132496) (lf 9371864823832450269238) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827939107644646129676) (lf 9372063014101892137072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 792721505414021142) (lf 1957999) (lf 1957999)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9150611981338590085174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 936830094608564244) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 999900282413105174) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1663115) (lf 139646432919563) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 1144050653250650170) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7305631303900850290696) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 909823892892762150) (lf 2040055) (lf 2040055))) (node (node (lf 5704458261) (lf 1117015860944044043) (lf 5704458261) (lf 5704458261)) (node (lf 4228341807) (lf 9150548943038434689100) (lf 4228341807) (lf 4228341807)) (node (lf 794717) (lf 7231799293808627335180) (lf 794717) (lf 794717)) (lf 3260711)) (node (node (lf 2214813709) (lf 9371909843336049639448) (lf 2214813709) (lf 2214813709)) (node (lf 56630687883331) (lf 8855491115348650704982) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789637) (lf 7674566191972782178324) (lf 15369789637) (lf 15369789637)) (lf 3490133))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 125351037042746) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192781) (lf 999906877268279364) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124760752) (lf 101166882177050) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695889) (lf 6845693963) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 1080980466318344264) (lf 12416491669) (lf 12416491669)) (node (lf 16577650839) (lf 101166882029576) (lf 16577650839) (lf 16577650839)) (node (lf 140203773386943) (lf 936849888971980842) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546404981246148614) (lf 1117024658043895920) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 21475344416) (lf 1080976068271980620) (lf 21475344416) (lf 21475344416)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (lf 3359031)) (node (node (lf 4228112411) (lf 9372062965723380514840) (lf 4228112411) (lf 4228112411)) (node (lf 1477224663142154248) (lf 1117012562409209946) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2031844) (lf 101166882127892) (lf 2031844) (lf 2031844)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 981868290710913048) (lf 13221601413) (lf 13221601413)) (node (lf 2885984269) (lf 116555078336570) (lf 2885984269) (lf 2885984269)) (node (lf 1080978823360118928) (lf 6051198663690790535176) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 882802294725836832) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1117004865827602439) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 1144034160575987784) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711852185) (lf 7305766411889671651336) (lf 16711852185) (lf 16711852185)) (node (lf 3547567) (lf 909835988191756358) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 954846689523875864) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 8855419056655101018196) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 101166882062348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522881)) (node (node (lf 270367) (lf 1008906378532159542) (lf 270367) (lf 270367)) (node (lf 8634058124478226456714) (lf 9372026976508780085344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 129207784521898) (lf 7453376399873705295892) (lf 129207784521898) (lf 129207784521898)) (lf 3359083))) (node (node (node (lf 4899151881) (lf 1008906378532012043) (lf 4899151881) (lf 4899151881)) (node (lf 11879702695) (lf 123152148201530) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 828744803935240200) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8781415881189735350308) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422724115) (lf 1080981567373705302) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1080992560946430024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 6124985642184786214924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 999913478834339920) (lf 3211543) (lf 3211543))) (node (node (lf 10268876937) (lf 1053925882802536472) (lf 10268876937) (lf 10268876937)) (node (lf 125908377247941) (lf 9150639019429028773972) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7674521155976508391444) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 2617548835) (lf 8634031089679745056822) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 101164197519368) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 792723704437309462) (lf 62129856897071) (lf 62129856897071)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1116992771199909942) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 101165808181280) (lf 14966989007) (lf 14966989007)) (node (lf 1144046262788145326) (lf 8191246163922941165590) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 918813498284261508) (lf 112159514787912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 1026932871938015304) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 792723703497785352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007707) (lf 891813892429758502) (lf 1007707) (lf 1007707))) (node (node (lf 14295408787) (lf 1117018060974129252) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705591) (lf 8634058123372137234508) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 6241394709) (lf 9371927857734559154200) (lf 6241394709) (lf 6241394709)) (node (lf 98531217821735768159698950) (lf 9372062999808240975958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 7010501419716539875348) (lf 125909249589412) (lf 125909249589412)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 136347495497786) (lf 2617548809) (lf 2617548809)) (node (lf 101553901283135817486237712) (lf 5682227753418909384712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 909828290133966874) (lf 958515) (lf 958515))) (node (node (lf 1302663) (lf 136348770959432) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 1008923970718318664) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 909823890879496200) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203706269886) (lf 104465954111550) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 118207768879251) (lf 1144050654123114616) (lf 118207768879251) (lf 118207768879251)) (node (lf 4765294659) (lf 9150639015030982262860) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 7010501415318493364236) (lf 123710025162911) (lf 123710025162911)) (lf 3359035)) (node (node (lf 6375858207) (lf 963870381587251254) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 9371999951612480929882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 936845489449074708) (lf 61030076604459) (lf 61030076604459)) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 83571944243224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 164933992267812) (lf 1008923970718318650) (lf 164933992267812) (lf 164933992267812)) (node (lf 5839167571) (lf 7010429355525432049672) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 891813892027105312) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1008922871206674439) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1080987063388209224) (lf 101717107859607) (lf 101717107859607)) (node (lf 136353804877976) (lf 7453367386077380771848) (lf 136353804877976) (lf 136353804877976)) (node (lf 3227913) (lf 936859784979284042) (lf 3227913) (lf 3227913))) (node (node (lf 1261025489527685128) (lf 1026904284635545624) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1613893) (lf 1008922871609426004) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1071953477733564428) (lf 53332555735073) (lf 53332555735073)) (lf 3227973)) (node (node (lf 6509830161) (lf 1080963973643829302) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921925) (lf 9150666049822886068324) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 7674755343157132083220) (lf 7315742797) (lf 7315742797)) (lf 3506539))) (node (node (node (lf 684626317392527492) (lf 1053942377691824182) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226795) (lf 1144037459110920250) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 8191029983444245594120) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 936845490522816548) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1144031962157006934) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297241) (lf 1144046255204073544) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 7010429357724455305228) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7674728344649111994430) (lf 3326231) (lf 3326231))) (node (node (lf 12416458905) (lf 8412634115505134338072) (lf 12416458905) (lf 12416458905)) (node (lf 1026937276964839618) (lf 981902373356781654) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789635) (lf 828747003763834900) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 2886000675) (lf 9150548930943806783542) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 909801899371872264) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438291535) (lf 828753600967917590) (lf 69826438291535) (lf 69826438291535)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 3691307043) (lf 9371999931821271629878) (lf 3691307043) (lf 3691307043)) (node (lf 16040714443) (lf 12349472891) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713644) (lf 7010483408616565243930) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 253969) (lf 119855827861576) (lf 253969) (lf 253969)) (node (lf 1515699) (lf 1117004865827602504) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 7231871349203642138632) (lf 14967038163) (lf 14967038163)) (node (lf 893021) (lf 1071957877524906022) (lf 893021) (lf 893021))) (node (node (lf 954846693886673028) (lf 131950455947366) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015575691422) (lf 8412724216084984234060) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825498701855) (lf 7674539165976971395084) (lf 69825498701855) (lf 69825498701855)) (lf 3260715)) (node (node (lf 1279072873453092876) (lf 9371954879332323426328) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117661570228358) (lf 9150593986731289870426) (lf 117661570228358) (lf 117661570228358)) (node (lf 65427854647335) (lf 792724803814735892) (lf 65427854647335) (lf 65427854647335)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 83566776221703) (lf 4630683653) (lf 4630683653)) (node (lf 19864518664) (lf 1008918473160097850) (lf 19864518664) (lf 19864518664)) (node (lf 132505178595533) (lf 828739306377019400) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 7305649331493499338784) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 954875280517398604) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 1117010363385823304) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255893) (lf 855785093397463048) (lf 15101255893) (lf 15101255893)) (node (lf 3227907) (lf 114361558761552) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145171) (lf 7822239225953552613400) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570617411) (lf 8043744303011894837332) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612367) (lf 7010510422517748121612) (lf 140202699612367) (lf 140202699612367)) (lf 3522875)) (node (node (lf 14966595743) (lf 100062403706934) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 8634103170363527299168) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 909828289731313684) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1008926169741606970) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 7674512142180183867400) (lf 5839151171) (lf 5839151171)) (node (lf 958549) (lf 1071957877122252832) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 1026937272333533268) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1053967664244621384) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 7674737322161552801800) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 891820490707484740) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 1116976278525132824) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042086981) (lf 9371954912317672259668) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 999900281742016524) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 123705863905425) (lf 8265060179407863906358) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 1117024657037197414) (lf 44535388872717) (lf 44535388872717)) (node (lf 925805) (lf 6051225692985136201750) (lf 925805) (lf 925805)) (lf 3309935))) (node (node (node (lf 1138699) (lf 9328721978) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 1144039658134208570) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 828747002958528520) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783927) (lf 936849888569327652) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 119853613269003) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 8412670172889455689804) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 7674512144379207122956) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 8191246189211708604484) (lf 3277083) (lf 3277083))) (node (node (lf 6107389979) (lf 8412670144302153367576) (lf 6107389979) (lf 6107389979)) (node (lf 8412670172895966150788) (lf 1008923971121053782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1053967672365564066) (lf 7674539170375017906196) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3178833)) (node (node (lf 11476967587) (lf 8634058111277509328950) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 738667312957390860) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 101166882144278) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p35237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234124424b811a092a79cc08d1e710936046824c828701940a1414980ca05220a5c065029501f6031807c812f022404b4099811202620a3c065028d05160328144830b022c0c241838116060a0c4c08b03110e76034839c873f01a41cf439986960e6203cc04700f1418606f8fda9ec301247b0505f80ca06ec0b08142a0bb1a4417d505b8af600c2394c7eb0e51025604480949ed3158c7b45059809a415e04480d5012941562b28450a0a706fc2b081e2a0a315940f243a180d20e82827c1bf0aa141362a6854f08d613fa825c6030d6d1dd63a187749efb011c7be504981d6053c0955047805a0dfa822c08b038a4102821c1bb01853cee09a810a8e3b07f410d46e38e3a0912272c08d1e75137e27284df1e79029637180a4a083039481fc417018540f60428ff2a0771d64369503980b6021c7f29028a06f1fb481ac7510e9e0cca810c33d20411db6405876c9fa7023413680c2879f023c1e7475d81c2078a370c0a51fa604b236ec0a50dba1b8440487f90da61d74038800507210f4e04783d2a067019c13780c2a0630ea421a502f835e020c07982bb1fe540b60578288a0530ffc02d833d205140ae02d9029874e0e4a373c6e70149409e15782eaa04b122c0ae84daa047016c0a9812ca04316dc1dd4f518aaa3d4280fc6d70f05407636e80a48fe320443f8864aa0370bcc175443b8aaa10ea80cc61b0511405e18889b88e831f743a050158c5a0a127e7c013014a3f3c35e47218f521c82809c065039212a40a247578ff21d5a7a9c6291ea51d863a18760a02318a414446df8dbe02927a8c0a508763d4436e500fa0060cca806c23920171c644014fff8cb63ffa804c3110659401e40f873990221ce2802c0d705013fae04480d71fd5400e3ff87488d8f1b1c3c246898d12400635087fd1022203a38cc7eb0e311a2e32d84590a0a1a2a366c6cd0f1d3ffe33186889f73207c3cec8110f391cde39b881d1f711ffe40087fe8dcb1b94052478990221e227fec32d0da31b4439b46ab8cda14743554ffb851e0c5c1824ff981aa3f1a40dc81d10363ec27f3c0d31fcd1c760528fcf0e393fde023807a9feb07dc2ce822a8e1b1fe438646d78ff21b5a7f9c05d014a3f4c0994ff1903a1cda03bc04500ed3cf632586a11e7a1fba7f7c6ab1fdb1a8479e881a9fd7013404a4fe990161c727f3c089008602527f2c7610d8f029436386e69fc71b840524fe18ff21d727efc33d09260e5a7eec0f31fa13f6e0238f549fb3023c7ebc41301853f567e980a49fa33f4405246f18ff21bc27e9c6f10ff21b827e8c6e31eee04aa7e3c0891f8d1bb640486ec8dff1f7437f407580c601d237ec80b0df91d6640487589f9f202c36f41878116061a387c0ab05011bce37987dd0e1d3f2637688090da51bae40586ea9ee302347e44711811e3dc2362c6c50e213f3640f87d190221f427e5c711014a1b143724fc984ee092a0c5c08b0202062a7e3c04b01293f1605580ad06513f0e033827b03fa08ba3f4c61f0d971b2c3f44fc18cc61aa4793cf270d0d3efe0248f4a9e53022c0c543238cc63ca2190c323017a0c8239ac0bf06491b3e36787349f7b081c10486588d1711f43c7868b0d9b1b344024fbb8a1e074c2ad4fb98e8a0cba7dbc13b05d93ed633286869f6705fc0cd4fb18cc63e927cccf990e6d1b263ff86c90e920cb27d7c671071a125a7d6c74d065d1b4636887449f5707fc026821a9f5319bc3554fa78e8a1cbe40e872e9f4b1a4c3554fa3824a0b123f9c7f30c953e86382878b90021e2a7cfc6770d653e763d187b50e793e6e3c3879b903a1e6a7ccc81d0ff53e5e07082809f2b1b2439982c49f27192c3cf88010fe53e4624b87870f2720743c9457f8cb200ac016857e9f1f09dc1234f8d86de0fca7c5c3c507e53e2634986a70c3a206c40e87e288a71ffc40087b08897112c05784529f0f19bc18982c29f0b197c22b847a9f07006401683789f0307fc1234f7f896e12c40854f7d80c6037403a407b80c601ea7bdc08f08360d2c1e9439b815e02fc0f1416b80d20e6a03bc06301b605ac03b4f798ebe3dde3ee86f29eeb02d405d80309ee719742c682038d421efc4008812840308041018658873301a420d83989ee310741e94f6f8d2205dc26d4f6d884a030a7b5c0ff08e93da620b8f67837e15227b2c2a90cb13d8e06d81bb02be078a7b0c0db00c605d403b4f5f82da136a0adc15b01f2047a0f5c0a9016e079a0f2c1eb015607927aec5631eb7105c2284f5985123d5e05e81e680f3018c06e80789eab018c03c4f5381c20a227a8c8090efd3d2604783451e913d3e20a854b80d20d0c1cd45478a9602fc2a34f4d882a11427a5c06301be01e27a4c3eb08260f2a7a3c41507313d16350832d101e20443a34f438432085c0184f418a0e1a5c1da85d71e7f139c350879b1e7b20744064f3b84f2092a79cc205048d3cde34b85d7076a16f279ac65b0d12161c799c7fd0f7b20443de4f3184ae3cbe35087290fd62052796c6970a0e0ed42764f2b8a0613a2794c6890d523c9e3fd8f25903a206a791c65b0cce1a2a0c2c10903091a3632d868c9e43196c334868a9e3f119c23480309e3b177c3124f1b8d320a3c18683029e33140c34b851908ba139a78bc42b1e1d3c562ef82569e27089c11c46878cb61a1a788c42d08622c82787c38d0755) (ReplayFast.packedGroup 6 0x44cc493513ba23a242c297864f0d6a1ac413f913b078a0efc30a513ba23a242c2979139a26a13f289bc35707e544d632786b5225f070c871512da23a242c297892108ca13e489686610cee249c34387fd0e721ddc89788cb078a44cc2e9891ca25f177489751338cb60f1448e8695222a44c63e787f4a22b021c04285bf0c8e4454442512f810e02041f2842d115d44b688e890b0a5e119427d84f90d6a1ac40e1827f083e18542e090f30cb1449688e890b0106021c88684ed11c6117425f88eca23b449488e912b8bc6245288ed11d110944a67f88700a23b449434f911d0106021c04285e50bb2177c465891d124215d430185c90d621acc28b830b078a0c1c47f873d0f4613aa892c50f224a2212893c6a10c721a1a892c083010a449431b83090e7a1c1c88f51258d321a84384911ea2471dec3d05113810e02148895121a22e1c1288fc0830102446a88ec677124e19fc43980851e421ff439c8f1b1109446e0ec819ca2331cec88bc7ff0d0d445604180850611444604380850bce180c88851138ada16fa888c5bd1239443e20f8614a21b1164276510b8cfa1ae2884c08901aa030a883c34307414416027809686330bfc18c5103879e0f4c1a283faa0d3038c834503f837e038c81f510180ba124c4068f79026543fe01c83a5072643f681d8070a1f709c486240438086025a87cc08b0a7214bc06190f7803e3ca287ac1c10202060a279c4f3030943ce0838182a1e30374877c0491ea943b60d982bb025543ae235852b09f143a6254814aa1cf03ec872c1b90305438e0c18187021213e2843c0e1210d438606e807ca0b703941444f0d8afa416a781cf0d080610347814f0d9e1a100478250df837a436a86ec14d21b703840f050d9817a078286bc62b0511435633f86b0a1a703840f080bd050143461a7834d0cb11b8e042826305fe1b8a867d02106f1433620a816aa1971f543cf84e6a193182435850c788b2139a387c0bd0e1d43160729014a1870d0c2568f46a183035c7e350bf80ca071c06150bd8cfa14d435a50878376421a85dcfa7065942e630686b0a16f005404a5079838e09c483c50b58c061732859c0451ea942c61399010a087019482150af84e23e5a856c2812157030422650a98c5a1142853c1cb063d429613881cb20813db60e58f6ca1470cdc1c850a18c0a030a84fc27105014276810837ca1371444350509985c60b7432c4f6d84fe3db284bc5750b9d425621083a0a127164432c50918c3616b2847c04500f542363cd87ad0ab10a861508658a11704b47bb86c0a1131054226508782c20782842cff10fed420e0268fc0a1030d0c25283a08403080410d507f892604ca325c73f0c9541f613f8616a0f71f742fe507985a60c7a836d06d063d41de3578320a0eb145481150738846152a838c6af064941be190831f0cfa41b613f86b0a0d70cdc1c950698ac6079a833c67d0d614196357827f064d4126101858aa07316541be50318f321ee2817c0d907e2025a815c59506860df2811c6a10e9e0cba810c349068e196280ec67d1ff714d43584ff5808a01d27f7c80f0f6615627efc0e308993cae79581449f83036404a4fa98d2216c27acc4ad073d3cae34082e885cf0b9c32882ee903b1a4c7f74819880e40e240bc0cf206110ee201843a902b021c810481384ce40ba408c0611fe920362048fde86471a4c191480b81c23d62404c1a7209120060d390228ff3100481547f38d323fea3f5c6931f811f863498fa880e3016c03845bd8d2a16f22dfc6950b7d16ee34a85ba8b731a542dc44ef8d2e13ba275c69709d5139e34b84e68b1319742c4458b8cba162a0c0c08303010e4e03083928773021c1dc439180c20e421cbc061072d0e5603083948457017c115413380ba04ca096c05d025904be02e812e82630174098412b80ba04aa1dbc087076d11fe32f847e8907197c24144818cbe120223ec65f08f9091604282448777021c1dd46a78d261a9a181c699060513b634b84ec89d31a5c27447df8d2e3caa184c69906110c1e34c8306860b1a64182447b8cbe11ea354c6930d51163632e858c8b0b19742c245878cba161a3eac8010fe51f2e40087ca8f2f20043cb476590021d92399c8010e651c5e40087168df3200437c47bf90021efa3dac81110191dde40887768e4b2044392470390221c0a35fc7f90d7d1dae404901c8d77202435d475190121daa3a7c7510e9d1cfe3a8873e8e5b1d44396471b8ea21c6a384c7510e111bee3a886fa8f671ed43d947a38f6a1e8a3ccc7b50f311e3e3da878e8efb1ed43be47698f6a1da2383c7b50e0d1f3e3f587d48f9b1fac3e6477b8fd61dea3b3c7eb0ecd1f063f587c08d87207436147c7903a1f3a3d5c81d0f8d1d0e3a187e08f531d0c3d547858e861e122b9c7a90ae51f763d487de8f4f1f743d346bd90161af23aac80b0ea91a8640c86a0901f205c350480d901e1a823fbc80d0d411fd640a86a08fdf204c350464b8fee192a3dcc7f50c951b0e3f7864a8ae71ee42b940138d86004a360c6c100251afe35f80128d7b1af400946bb8d76004a831c0d3008601d2355c6930d553e3e0468f8e9f0302347c04f4780d23d1a7aec0e31eb90f2e04783ca8137022404d43cd811e0f321e8c08f07a108d603382348463019c118422f80ce08ba119c0670465091e04682468493)) (q (ReplayFast.packedGroup 6 0x23413b80c2a2db03ac0798ce8a2d709c418f5169837a0c7a8b3c6bd0da9458e056831e8dc30174370516180aa00c27fdc31f064209fc7fd514b8a6a0c8289fc22f00363d52896c1c10202052a892c4a5222710841cf4fd588360e02495cd71094a35b2493c1a712173f5409848ed838609dc18f48e3897e0de2145c0d7012d0a0e14580ad050522be1138e9290b315ac2c3470588ae11f22dec7b310490f8e23584fa833f44b4471912507c6249c04180810b7a242c26884c510b223b40878457033e3e8423e45bd9a4244941f189270b7a24ac38287090f161e5c3db88af03a6216426488ed0a3a115c7c291130ab122be38487b70e0a1e2c37c912507c6249c2de892b0ab6157428e88ed09922164457810f09060ea40ac512da24a0f8c49385bd1256020c04084cb0982133c48588ed10b214740e98fbb033a44ae38187aea24b0f8c49385130a1e238c265890aa23f0d5c23d51138b7a24ac3368497074622ba490c2791f010e061a5816a86ef0ddc00e8380923b1fd43658624922b036404b48cb809e0fbc1a283788fb31e3c40744ef878a43aa1f1c3e30ffa447a1f1c3e3122a1f44277891d0baa444a277c4ef07c644aa277c5bd1256196c34987b50fb22484892890b0f3a1ddc2de892b0cc61454289912d1196238c7c583c509de0dc427c83f70a2e025434380d70ff618bc7929162a24b143c2de892b0cb61a4c3da492187c61a142d548ff8f121ef42c2864508f513be2de892b0106021c22a846508c623fc476852309dd0f8e892911f0ffa1e741f1890b227e232c8b087fb1e4a1c0c2de892b0cc6196c3498083010e02043da85df0bb20674490891d039a110c2b385170d4e13ac2f388ff078a452a8b0c5090a2623fc8b088e2a2cb1194246514186220c1a89fc515223e1ff42de892b0cb61a4c2f287b487c7447c3fe879d0eee44941f188e3227e45044658359115d450689f8357010e447c3fe879d010644943bb83e311c6436c47f850b0b7a24ac32d86930f6a177c2ec8921123a15d47c583c50c4e172289fc087223e1ff43ce8083224a1ddc1f188e321b623fc28587fb1e4a1f443c485bd1256021423d84550c8a4504465913f22af198c2ba83c509f2455c2e451638bce1a9a8a0d125223e1ff43bb879d07c6238c2858087010217941f343e3810e02048b19141091a0d5c1b788af119610ac1f151638a06143447f88cb22c311948afc36f0919457609d915b8d0212f28acc68105d5455e2f385170d4d454e3fa87cf0b7d453e14a82b28f8f1f1c3915125a24a453c28988e2a29f16f449586630d0e449428a88cb229e23fc232869f010e020404287fd0e4a1f4412d821122a60f1448e91130b7e24542b4915586de165a8a9d1250a1e242c8a788ff09f213fc298915181f6060a8a7c50922494536340813b05d5452e2f185d9122a24748a4c5750b91451e1e284f8a28b1ebc2ac51438156060a8a0c083010e115423284ed11fd44fe48e85d90b7d44f63cf913b8f1611f2892c10d0106020488f87fd0e06067a88fc5bd1ffe24aa88ec277064944563fe86868f631ebc3d887890ffe11f431e8686a22315e42bb80309a43143c88f4d05884e1562442c46509f121ce32784f88b7b21cc49085bd0f421ca42ef8081010a0962439d11d121621cc29a88ed0b7a1e843948081010a09642de879f0ffe3c8c49385a9225521ce4398603110a2472439c5bd0f3e1ffc43986b0910b16f43d087cf0bb244422dec083010e221422a85bd11fe142427645bd8b7a44744859115110a193c35886030c12182c35a883900fe020c040847108d611cc1d088ed224a13f41e684430ace06f488480c31a4234740ef8493028a3412892c4730c9e1ad4886c1c30305436e282910c910b436c47185bd223a242c88a883900fe021c0408513224a23fc27d8885084e11042248443115e232c1ac83e30ef21e2c7c288ed0cfa1ad435881c32243182c0614885a23a242c88a90db11c6144c04180810ace07340ce88850e0a1ad43ff88738cfe19dc4398f21124d221618590db11c6144c0418081010a067438088851fe20c1a86dd11d1216445486d86b5061644842b381cd097e132c4768927226b199c3439133a0060cba890c5bd223a242c88a90db0d62182430586b5107201fc22484430186232c0e1851509f6449447f50db8cee249c33f88730b7a44744859115226a448488886b721b644b48998778a1b7159c31781bd099a436a890d11d121644542de8677124e198404180810d3e179446584430ace0734890819ca26b19dc493867f10e61f4c899c7ff1e4144b60438081084e110c465851507c944660e685668b7b44744859115223216f428488ff225a1454465512d878a13f489a84f8a22b020c04385170a5e14d447f88ed08ba13ba2dec69f222a16f432784f90fb3142447f45bd923a020c04380850d6a1ac418585e70b7a1f6439f83071109445648e91150d6a1ac420f827f0c29445634f86610cee249c34387fd0e721f4488a511992424474485912511fe14bc89688e30cbe446446585dd223a242c8998699110944ce04180870102203c383877d07ca109c2b381cd0339446688e890b0a5e24842ef913b09f244f435886610cee249c88c9132a27b4474485852f227613e41e2891d077e24842ef8087010a179c30a85bd04fe1f6435a873f0cee) (q (ReplayFast.packedGroup 6 0x153c260883b0d224924925d247249631540328063249b053c637524b80ca491c0318c88a493007c00a811ea48f491c0a981551ad1491e6c381511bd1491611586f302653bce34882ef029a019441d8ef31c1e054c72e4ef380c63322489c15102a6364241dc0b7015207a2177c9130d1e1a44434806700ca008c00a8ef3099213044288863108a212c335850b0ab21eb47928fa50d4e0c2c2f682ef10b620ec2d4885306fa089c1ae8e949de71a4443480bb016e019c2a78e9d10d2244c05b80bb0a9e1a440348eef23be3bac2ce8ef29227215c3488869017602dc26784c90a9e02ec0548023002a3bbc22885a9115a2384489837d06ba3b8a921c0b9016e019c032832505cd490618987e124770cb4413c74f104d48ce45281db108945160a981551add21a63488868a1af0c2c7cf4e7b817202a486b4869a46621a42608e7b0b5245148ef862d244e48ec05b80a900c607a491e924524864904474524580c622b491b859d246a332a921d23d00c60e34484924183b648fe0378c88a47b01a403280631c16330c0a98e56a477215c422884d246e0e349185145816e02a40348ee903d2451491cc857108a0e34426523780ce3a2a91ac2371ce148ce33b80b9016e008c00a92231cf616a41be923323be0c7c7cf523380d2019c0318ee91d36331c77083a5245b219c11388ac9cf702ec0548e7aa447019c032829505d9451603280631c1a331c0a98e5a90d319dc26784c905f2488c05d80a910d239ee22880b901520a2475f4869a45a19dc00a80210b52086c011801506fa018c9188869115a2384489835d198208dc73d4869804600541be822710d24512918c06900c6330c11b8e7c90d31674034806700ca018c776838d0d5e0bbc434522f80d23aea8a2c06700ca226c44c88a5115a22ac338865f08ae142c113856b10ce0bb443e828d0d321fc48a2522d817602a40338e9b24571144914c62d1d15489e00a80210435489633890311f5d488e3588eef23bf02ec05491dea4431b643af83a707220014038521f80c63d5403e801703ba030a90ecfa7065d486e024807aa4330ffc1eb83b706c2485e3ab876ea42b3dd40b55213884605aa908c3ef23530d141e551198cfe1aca3b9c3b90bf61f743b94ffb89c606025edc1ad01e604ca5c4c46d16cf0d4c32c4b2f84c208aa540d1330d190f6e33283db15012856087832f08fa248e3c5874887b72e2485e901d04fe199449186692232285418e891f17b618340618ffb175a484418585350c7e18f431c865b02fe0c1439d873d0e7e1e2c3d186a109da0ecc25f8b6707b62cbc222856722120fda1edc3db08f544669088b89217a0c2c8d44ffb971242f418585350c7e0f8c0be83050e721d1c5c490bd0a6a0f8c0e1830b0cc244647fd5211971242f418585350cca19a431f84bf241a0f8c0be83050e721d1c50a9119a42244641975211971219848e3846b0a6a43ac8ff8b89203a107c85e827f0cc20b7485f84450cb2483e20f85c106a60f32906c5090a262d3a5c4c6650cce2e228d4c63f0c72196c8d4520b8fea1f3c2dc47a18f9e1e82904c067045e009c06152078ffa1ef42c2520588c6480e3408658a3fb17848fe52018ada16128ffc46b09f23f5425e51fd86b616128fdc64508f2162a490c575212e24842e451f9878a0fe28fbc5e501261dee3fa877b07d147d6281851b09cd411e00c9046a3e7178c10a825ca3e30c4c19751ef809e026a776cee519960e9477651ed993a3a541d28e96a3d73a1c74c85b71d3d47a632d850f0d11479e289810f0e09479610a858ca3c710b430e51e1816a029c8efc62708a13fbe2178feea3bb45cc2ad51db9a2e093c71351d98f72475e3c7847aa3ab0ed478c48c98bca23228e9c5e70d5135de6c38d77031e33d2461c5150a12230a8e8c5ff0fba1b928e7cd83031e33b28e6c24f1aa1472e047808908860fda8e4c65b0d11471e047808b0a5e13f2464c08f011a17642f188c8a38b0ed427351c388b211f28e0c08f011647027d1c6751f45470623284fe8fd31fa43fa51bd8fea1f042c251318ade176412191310b753fb67f686a8919b1fd4310c6cb0c4123264669097119146c6047808d216934a634c91a89a3334a468c4d898cd246f2694d1b11b12064c69451bf8e721cc27cacf951041346668c8e1ea37b0b1434386cf8d9e201a842c17f210a0c128ddc51b09d1347e0ca818d1a3d44ee89d87eea3731f6423d51b78c0618ba8dac65b0d0e1ff48d9c7bd0f6a19042c34d7982d2050a68ccd79032a34628d8c18d031e33da79cc2751e7146be13791a2a35b18ec3228496a3571a4c2ec85f10f6a207c8cc51a98bb2090c8d3c7f71fe20c0a8d2c20b041a19628d1c1fd045d46862b0854e872b16741ca519f81e61b828cec3e307a5466e2da8248a33319ac354519781c246560de80c2a32718b4141519181c2463e0df80c2a31b108c1cf518b84da3e028c4ce571d763b6c8c3c1bd22d546162ed88589037206c3fd4f339e661a1a463c0552139224e8c2889306ba231a8c2c35f06b222aa8c1c3d907ae33e28bbd17705f5460632d90011e4145fe30f917d8d96200a8bdc78b0fa545de33c9176a1fb43f41c84fb99f7213a2164c4230d610b06160863f059145e61a7816aa2ef06f418f8ffb015a07a28bac27b063d45ce3d9880ea2e3033c1ff86e0a2df) (ReplayFast.packedGroup 6 0x1654913415581da08a4156815518b2019c0348da5002a008411b8d991257165410d4849815242da0aac0ed109205dc03481551cd606546b3806901724014769415582aa03b44248177084e02ec05b8549125602dc0548069003e005404b8bf58306216a495c0a9002a025403483f709ea216e42d8e23032634b242dc195031a3472424c1550543048c26c415584520ea4076812300d20194150814d02aa20ec61b8e110853054c73241558542053411480ed016e02a4032815503c610a20aac15502a624aa214c06900ca37b40a88d8c854308a41d480ed00d2019c0118015004210a442484c305420df4750823704363a0a150c85b075201a40338eff1d42129c24f82371d061644150485b80d2019c0bb885b1c8e36940348067016e007c0c681831c55216e2ca80b9015201a411b82811ce921261d480ed0856048c42f88490d1a1ff440187bd0f9a216c42984db17e7118c8af485b90b6215a48fc6630d4d216e332856b0b4a1ee611b85888aaf0f142e4442984520ea40768429086610c4091817110be216c34687fd0ff620143c48f250f66155c2fec50f0ab5155e414810d091e109c05c80a900d2019c03280590aae120c425848b1dfe3844750845f1dea3ec443186af050218ba22fc2bb04ce249a114c431085603b4031806919c2247c5f9806719422fd40328c73085210cc09180bb016e016401187b9029a05c40bb8c5b191e03ac0d38c65091e134c2a4854f09ba1194351848d18d23f447f186df0dce0ae415d876d0e86333c3578ce30bfa17fc2da856f0452489422f86bf076e00ec66e8c4107de0f32634c06700d2018c650826904ce338c3578cce98cb018c034806518e6069c0758067194202e405b86e104d2099c6719071199d247e0318069010e020c66e8c8309ea23f23dcc06901da018c05b80a90f72078c64747b980c603b4034806518e6069c09184d9091e136c0338ca1085210cc48f82ad18b603ac0a787b904d2338c3148cb4923f074c48f40ed824603b42d84c3782e2242e24584da906b05dc0f4483186223ec2076c3a3074e10a421584330862048c05d80b700c6007c0768cc119b220c448585490a9a123c41a86a300c601946388067193e016404181ad102633343578cdb04d216748e8490b88ca22ae156848c9063018c1d18065074e31c426d84d31ede05340b8848f191a31640d380eb025a1bbc3b6883109ba063464084f519ae20e619e83b69063018c0328c71034e019c64f80bb016e007c2a68831106b3ca464048318106204c8cf8ccd04d21abc66d40ed874e10a421584330246019c03280631156136c269814d091e242c0768c9d199231bc41682910a7a23f463f8225835a467a076c8ab0246134c219842b08520e9c485867d091e136c0a68023002a0df42c7806700ca018c7b78171186e127c29e8659051a23f411280ed18a231246258831034e204c8cf8c5704d21abc631422580ce01940318c8518ce31ec41881ad1026467c64582690d5e3252076c28d004600541be8595074e10a4219806700ca018c2ab822518d631a4418803d03de20e463280ed106a09a463c862918d923f605b90f6907302dc0328063003e06947948c64906b016436f86e70d7a1d841c38834844b03ac0d3812d0dee1d8441a8225016e019c031801f031a3ca463e422581d60a3441882250dc120d64708925072e1a3419e87fb0f36431c47e4831810e020c41c8831106a436c2cd859f0cbe1a5c22c8f92986f1ac43148c369217048c269848f09b60534034806700ca018c4858cc9194a31dc7b78c9322ce334c7f2868105e2195c25e5167817202dc192490b8246134c011801506fa163c05c80b7093e129c32c832509a6123c26d814d053e019c032806300b23274637882d197e0a440d982bb1215419605c80b7064d3f9602c82bb04ce20ac49348ab874e22aa61bc063197522ae05b80a903ce122c05b80a900c6007c00a8095030621a64178c4d1866063c625482f905e30e40c98c7a905f06540c68c36905b018c0408087105e30fc1f78cc48f731b8441984c310510a461348ccb0c5232ba091c0b70152018c177869102460a4426084cf03d21ee41d383a31982122c92592388f73133c348806900ce3a5c91e891f0b52489c9184291817202a40348063004600541488cc324a20df42d48289245d0a4605c80a900c6008c00a83a7074633041be85a9051232ba093d2511985048e091887910ce2114264889b0cea133c44c84570cbe22943489255105a0bbc034806700ca018c02c8023002a21a42d488ad11560df4113856b1d2e32746fb8c1b1d2a0e3c06781270f7200e41488e5fa2ce01c2434c8790d220bbc05c80a900ce0a2474588690b59048e43c80b7015205340f4869105de01a4033806500c60164416923310ce395c7228c891bd2397420082bb019e048c0928e5320ca397c1348fe50729495e285855aa4ab142c03280630f1e1ecc382855b021a07340bd5253807201c41b187550da947962f191e498b301a462c83a70752372262cc06900c6316c1d18c58a4970194031924aa4a30e9c1d48edea49f176c8ee522d874e3baa48fc8510862216a43cc67b05ea488a434c5a9245a21a42188879044e247a87fc33721fd3bce03480671d193a460338e9090d321b4113890885df02ec05b806500c621a4177814d1de6)))) (q (q (ReplayFast.packedGroup 6 0x122c426882910be38546178c311dc63a8c1c683890cce124434387fb03f20afc1338ef921f63b3246cc8d91dc623e60b8924891b3008c00a837907e249240b88c651c76063c6af483b803e00547808eef0f73122c0b8811e8853007c00a814d0852122c08f442980d201943dc83a71dfe38442b084288f731ee47808e130ac2054c73347b98abe159470a81531cd10c8e07a8c6900ca048c48687b912120e3433288e90d0e1ff43c488f9074a0c8c46c84db10a220ec64548d989862364492c513090523e607a82ad18d2048c48689090cca1a1c3fd8f250ffa1e243dc838d11d203d40338063193a33242ce8ccb23be331c1d18cc10916236424185050d4e23e429e8910922f0ab407a432382e20c8a483c62d1d711ee607a87b9120e048c034806309b605c4661925118ed241e48380f518d2046c191490781ea31a40348063198605c4428806900c6327c0e88c8e8f7303d4245812300d2019c61b83299d2e31ec91840f580d2019c0318023002a03d46d28c5b0652374462c8913122e03d4034806318b631a41918c6901ea01a40318c5b065237446de8691122e24341d48c5900ce369449284c306de23a43dc8906924b01a40318c5b18b2019c47b8da4922f03d4034806318b60ca46e883a918b2019c6d28917124a133447bcc7b11ed2496031806918b601946b68dd30ac236340a98dbd0d22019c6d2885f124a135c42585350a56218c4278fff17d714143fe87890905249625f836f109a214c3dcc6670d0e1ff43fd87bd0f2646b43dc491780d2018c62d8c5900ce3694011801512270dec47ec59511ef08dc6cc432980d203d46e9855f06512386034859f9afa36340c78cfa865303d40fdc069017602a468e845081eb03d41d281fb19260e941d38cd6864701bc42841fb81ea0e941d3806700ca07ec191855f1b82369c6e586910ac2363c0669145065213346694329981a303c0338da71b8201946b78059109a20a442f838d092212541c486870ff607e415f826904ce376c6e387eb1acd0c8e0fd806700ca37646d48d711b9a15946c889130b360fac1948d8111fa13e424283228b37008c00a8379099a48e2194c3f1031e34020fdc067097e07ec6d48dcd064731ec11b8d9c83f712fc033855f1b4e334c6e540f581ea07ec262812283f731a40318c6101ea07ec263890d106e05342478bed00ce31440328c4917d6315405c80b700b20c8c7508c5f0802130c7b78c4d034e034422f89270572315c15a8c630d5e0ca20fdc48f00c6019c6288065189207ec29a852b0ac2157c6268c5f034e0344200832311fa312c04180f310263fcc62b82b520c907ee0318bed00ce31440328c4917d6016441b890d1d42317c200859b03f60ae46318c530c5216c20fdc0b70152018c06881fa8b3701940318c49016e02a40d381fb83d2313207ac06318c22384150806300ce31440328c4918aa02ec02c8561189a069c2af8c5f18b210041d180d10d2203d41c68491092a07ec19182bf0102021c0418c3318ba312c27a92108647018c0338c51017202a41348c632022314a15fc1a70dca1b1415f41fb80c631543488bed00ce31445f581ef03f607e462787bb0ff616542c48687122d0afe11582b505f507e60fd81f90d8503d60318bed00ce31440328c4917d6016441988f105720afc13382bb1fc63fcc7f0800f01ea03dc1cb859f0b3623da15fc06318c62fac19142b98b3a09a47f18fe1072e003c1a0833f1fe60afc15c88f78d0e1b0c3fd48e180c63154470817718992386031806718a231840328c491f62157c26884cd18be0e8c47b8c630b3a238247bc06300ca157c62f84cd01a20e8c20084d1029a312447b838d11c123de2f3806300ce31440328c4917d6016441988f108be0c8e62b83230d5e23da470c92511c223ac248849508fe1b343434fb198d236e6474838d121131a6031855302aa31a46dc8ea118bd3e4e3af8fe11eee3f8c003812c9d4302ec054845100c618b46294db98aa636e2741c56d0baa161a6e1c0b901520a026dcc0bb015231a46dc84510c5a370a715c063195d370e03182ad195d36fe34683b10ed220126dcc06302aa36d61568cc69b5b13d47944d9b8eda1c2a66dc56b0b0931a663482ad19b5359e357886299b7055405d80a900d2336c6e8845100d2374468ec62d1b65336e0aa83a51926335e6e58cd719b6489c6cd4cdb80ce08dc6d34cd780ce369c2ca8ca499a731ec652c2371b35324e05d80a9089a11448ef8c93192b18b46d84c9387aa18b430d83eb1926325264fc177107532560338d9e992736e46da859d04d2103c05c8021067a1dcc2da85b7049236aa634c155017602e4054806900ce00846348dc11b7a3684228844d074a186c1ea8dbb07d6477c6df8dc3080e0cf4134859d0ee616d42db82491b5931a6634816d107531a6091806518d2053491e83a509b6322e2458c7d9c12054c72a4c6982aa048c6348c7d10be1a3440287b30a1e1562634c12309a6122c05d80a900d2055464284510c5a31a41d28eb8990b3ba4641c3a51dc131f60aa8067098631dc1d28c7d1d363b84640cc7b046e39fa63ec3a5017602a4228862d18f23ae463dc023002a40e263cd235246d31de05d80a900d23ba4635c45118d318b49174c65816e45420aac15500d203b40318cc324a2018c0348cc300ce3a5c11b8e7d0453) (ReplayFast.packedGroup 6 0x7c0c142b988b60ae446cc0b70152078222dc06300d2330c0bb82b981ea018c0348c8f00d2018c0ca88d883f7194c24640f5857203d40fd845b055a3a8247bc4630919116e05d80f5015207ec22882b917d507ee15c81fb00d2018c22d8cc319820e8c663445b83f60ae422d48ef80d2018c6468c910746323a214ccb3074632e207ac2b903f603d4214806308b623ae2b28833990e1ea631688de88b70ab4419442981ea0ae40fd806900c6330c6608c890746159466340f58852154c15c81fb01ea01a403181ab08b6330c660840d07460cdc66385290f52212461f47a980c6016400f808101921b9c1338cbf031e188e8868c7e8a53018c0348cc300ca31bc249840d017602e43b087a9072e14a42ce86a30c46332a46cc8491881116e15c845b01e920d6032806318e20e8c63a483380c6316462f46238c4e185a22dc517039a159c05c90c500c60ab462944298572019c0318c9d055a314215cc06900ce0ae42148c311d2d10a615c80690852116c6de82b12461116e05c8069055a43146d9442988520ea415c80691dd20ab46e8442980d207ec15c8edf055a3722194c8030d190ae60378329074e0e9407a81fb017602a40348429106a321415c890708a10ae60338e95185630a424981b5081a0164221856508b6395426384d1019a23bc41988f105721a348be8622906b07ec1d2883502e2370c6d8483581ea07ec1d283a7065210a4249884d1f5220d42218bed1b9520d61568c931b95116e42681b50aa6131425f885f10961a343fe878908fe116c22c812d0a4b14943d486f68853019470482ad1ad50ca60fd83a5074e0ca415683a7074a07ec05d80a900d23214483844e865302ec0548dcb192a113a0fdc023002a10a41bc848b06f607ec19480f5017602a403280630b2a20d426684c302ee11344758c49189a236462f48eb80ce0e9c6528da6906b07ec47b883500de48e241ac3290d2223dc26c8015004610a40318379091607ec07a851700ca312424988fd11d620d42b348fd918202ec0548063089e23bc2168c5e91ef03d428b806900ca008c00a842906f2121425e868120ba0ca2214c32908520ca447e8bf106ae018c3488c0d18be0ec4221876710061a3447b892e981b0ca447e8bf10d22370c6db84430b6616540338d9f046e364a5f8c8fd03f60d5c6498dc31b6d23f60fd83a700c602e4054828118a51b1e363843891ef186c03188df18a520d60e68177193e12fc42688f102b21bec403868c83f70ca407a80b7015201a40fd8bf11ba223dc2a98555106a363247bc06900c6316c625869100ca35b40da8403019e019c6d280590046005447b8c0d0dce1e1447e837b07aa10e4489c61b0b6523de034806318b6019c6d28023002a244c034806318b6019c6d2851707aa317467d83ef09f2119447b4c5d80d201946b6806318b6312c0da8403019e016404086e70f0a10e46d9861b11bd313e05b80a902ee0782625c06700d236941348db31baa18a446f4c0d817601a4040808719f648446e74bf188520ca247cc2431e35239e2f685a091c31b3434648d580d20194329864d097907ee19480f503f610a40348565016e007c00a8d8d11aa24540c188e091ab01a428b80b707d60fc467d818f21c635f20fdc329085207ea194c0bb015201a40118015065223e41bc83f111aa36f46ad8c6b00d2159472b8c65031e38d246ac3290046005447c837907d6018c07a851700ca235462a8c6f198a124c5f7924918ca131c63f84fd09c6239a5f7c0bb015211445f5c62d1c5523565f7832911f203d428b806700ca31ec5f588d5092637dc11b8df097d702ec05484510c5a31e246ac023002a0de41f583572492319426384d109fa235447888e717d61a325f7c8f900ce368463d82371b2923e619480f5017602a40348065091636f46b4849317de361c2b288f897df01946b4806318aa02ec05481cd02a605ec42684bf11f342a46d7432980d2018c194848b11d331546de83a71b810ca6031806706523034663432981ea0ca40318517074e315447c8c8901a215542b3806311f232240328c6f092606d4011801506f20f544168bf117de019c64e840d00b223a49248c65029a132463f845f121a03cc15c812d0fd61bdc3d48528865301a41948ee891f305b447c432980c601a41948cc2986f195c32884bc98630ab46d248eb80c6019c628806918b6189c631859d11d523662aa849311d1206e05c80b7063d0c8e1208f1a857f206c7ff40f5864603d403182bf11b2157c1568cc891bf02e4054828891b303d415f88d9017202a403188df074630c40b88281195d30c603182ad11f2330246fc0f5057e018c6da48bd99ca0f746224893912622f41ad88de985f46b42d04c0f8a0a470a5f6c4bf2491245e2e2824891b30afc0318069122e330a15fc32301ea01a403382bf06ae0ea41d288d9190a3a9411b82af1d092366034855f055a3baa15fc32301ea01a403382bf0abe2fb40b884cd11b20ca4606cc811d350ca60348067074e0ca25f6c32301ea0afc2af8069122e23e446cd2511dc120ee72d83a71cad1ee673283a71ccd0afe15f87b9074e20ec46c88f98916492246cc17102da397241dcf010aca39a23dcc0691dfe3bac214c48b11f10afe034801f002a0afc77f87b91dd50afe066842900ce019402c83a71076236425f84cd0996)) (q (ReplayFast.packedGroup 6 0x5dc0a680590596123c264842901a2241c41b890d08be116e364868c8853018c21442cb81da07cc0bb8063059610a66e18c86859703d415c80ed03e600840aa89071b710a2606881a708023f4415d832c82ab05dc0318155051205540bb87a905950b568b9855c8597018c0ca8c8682ab018c0aa8c2b0f5230f210fc55f09ba15220aac0631b8632e205dc02103e603b40bb80f50152018c01180150176087c1bc84cd0986055414480971889055615c82cb118a23042498154859710ac6dc4289832a324210fcdc303e603b40bb8063190e00841f781f300c62fd461e40bb87d61382010c1f301da05dc07a82b91b86087c21487b9004202ec05482cb089900860a6817700421ee437484cd08b60a24165c3ed00c6065461e4289802a245405d8023079a0f2c44982890aea206c27b82d5059619623dcc063190d1ba6374840f081a018c65e8cbb0abe477a22dc063196510a615c81f30042370c0768177029a03d4214845b080e1ba60318c8701d6019c0318059034e32c464d82bb04ce3f440648529909230f222dc063196d10a607682f310350a26031882e8043020404280b900c6008442482471875087e15c81f300c6370c21441f383e6087c076817700ce0a243d48e428513370c0f980ed051205dc22d44e1817602a40118015089a13341bc445b846e08a471e428983e60ae41d280ed02ee393a0f9c21f05720e9407a814d03e60a2442480bb015211441d2845b0c5a06546a9445b806a03ac22d86ef0dd6065411b8dc3186234ca22dc0bb0152114402c80eb101243b415a81950c5a206c6a842898172008c00a84cd10920bbc1bc8443032a02e40548237051231ec69942ef832a43146a941f3843e0ae41d280f5006a053429484cd098e134442480f500ce0bbc2af80f501d60ae40338059004600541bc83d507d6116c63d8195180630046a28d471a62101c19e8493105623c437786f70d1a1db435e87610ffa0edc0fa81f3101a138433287f08a53212405d80a908a2019c31681951a75116e04080871a890bbe0ca8d40843f0ae41d380f501da05dc0a6829105de087c22d42a189ba0eda10fc3a705420e941d3821f0713370c765421f874e00d407580590046005461885950dd2370c1bd86ed07de3b5c043821e85df0e941d382ef032a08a46b1421f834e033401a80eb10122004111821f070a0e247e742ef874e0bbc22dcdc31d210bbe1d382a1846e370c73b4291874a0e9c03480670f72392411482371c810a1e23a865883d70ccc2ae87b30e9903b607680f5021a492c0a688d881db0ae407a8063002a00845f682a1198e0e8c66080ed007a24ac64c40ed83d6116c0318bed01ea019463780eb0542331c15c84010746330407681b5092632bc29486ef05de019c64e80b9015201644168c7b193207bc35e833d198a0fbc61f80cb0dc20a44143482d816e02a40f38623897e133442641eb80c62fb41508cc705720e8c66082ef016e02a4011801506f207ac2ffc4cd03c1116e5f6806305720a8466383a3198202044168c3f07aa3122076c2ef17da018c15c82a1198e019c64e8065199215840768123121a17fc43682e70616116a2ffc123121a018c664806518de019c64e82bb08b632fa294c2ef17da018c15c82a1198e03d40328c6f01d6019c64e90ed197e20ac664856101da048c486845b857e24443578ccb0b3a2422177cbed00c60a8466382b9080203d40328c6f01d6019c64e810d017202dc054805902f6322441481a701a2241c42882ef0de243b4404812d197e0ad42498cc9031a0c9c87c8c7e85df018c0328c6f034e019c64e8059003e3f8c133818d0c4632fa150c06300ca2fb46378067193a0ae41778cc1066e0a8437a86f70fba1d8422d8c89034e2fbc2a9855f0a52332222dc2b900c6330419b806518de019c64e80bb016e02a4034856508a2477c30d82911dda103c2ce85ff072e1a8c247849323423322150cc4b00c62fb415c80f500ca31bc075810d02f632240d3812d091e124c62882a085df03d4031806517da31bc07582b9185630fc01d8c5307aa0fac6628407067a316437782ef035a116c63f4c5980ce018c64e80b900b200843b688fd0772466c65442ef97da018c07a806518de30ac61f8c5305720fac0ca8c8918b2109c075812d091e124c66482ef1ed2134c232845b09fd316607a806317da30ac61f8565032a3222629c0bb0152008c00a844d06f212fc2b28c5180c601945f68c6f057203d4086817b109a124c2af8cc897db0ae41d3806900ce00540108bed190a3a6c11b892b1cfd2fb615c83a5017202a45f690151d712fb63d4822918f124be249884c905706d4249812c857302dc0548069057224bc5f6882b24a23ba42b281e6989715940f5482b81ea01940348bed1c1603ac15c815100ce3a5c01a882b0dd208dc6188e7c90572fb415c80f500ca01a4705815101d624bc6258ee9019e31442b08eeb036a100c415830b039a1bb409582b5231131460f5892e905701940348e0b00ce3a5c02c82e71db6099c15d882b1fa1312e05d80a90aca31aa624c0a9002a025a618cc7b08ee044a615c015205d30a60da812a981b159464f49078aa6241a5fac19501e92fc618882be97db0ae41558dc300d23bcc5f5c2371ce924be07a80b700d2007c4248bf4920f15540aa48fd810a07dc35e445b816e) (q (ReplayFast.packedGroup 6 0x32a633e8658994b1ff43ce8f18933307640e889989947148c2734c9f8cda148c40e4c9b824a3622229c55b08a61a1a64cc1d1191532561868c3a9927008445c4c91804222d2646c1d919170c4c61d4c859f3a0c22344c6670d1132060e1832498f7176c6374c79839a0cba63bd00f0d0d30d633783130d5130361a983d290a7209435346358f1e1f0a319c8530c6618d42df87a109d9214e3fb8c0d0f36214a410cc35104131d62f687ea831707040c54c7181c61142637c7b518db1ff43464b8997120f4a0d0c1d9034131ae2b585db237931a63e887e50c39319e2b78c0c98cb19ac2f686a698c717ac2f88ae898bf11648fa4c5d88de196262cc45921b63e6c23d4b7f8a462dfa629cbcb0a362ed2628d0030d0d1eb63cd87ac8d17043c3454c4f871a1682625c31114f931261ae8f8489c313845774c4583b230ee8998f20986b1ffc7ff4c318bda4662615c1b90185249e02e8926981b1a548a94c0183b20b525fac6930f6a2fbe3fe8ffe9133008444c4b2f8cba2cba5f6c1d90aba44ac0cd4beb8cee1ad25b6c1b903cd2cbe34a85d50ada454a3b9c40b0ee525f628a91f6925f072487446e3835e1b8a473c66b11cd24ae06792209223036c90f490d86724862484d1cd1ce5241e0da91008633098c18c4819819e206247ec0e103cd188e333862291ef017c47e48f183623fea1cac40f072923be138919691d706fc8d0443b81a210ea40ac407102920461328810905f081c417447980aa11e21c4c3ff0711238e0ba82de8523071414848d5838a36b2462c0d7017523061398f5291270c4c3f0486d837e41a2431c2771f0113ce0e284f290bf0f3c1e68465068a123242bc1630735214e32284ec90a3109413c80c2909f1084840484d885e1562425c6cd1e4521267978258906f19b435348358e4a0962419c2150bc6216236ec26f0465002e36e8001001643f2417c2cd046120b60fe823090531dac0058390903718948be868c901b195c17648099f9201c23dcc0d901311ea620f82790b8a18522a6c42503961abc2a646eb83ee2cba374c53d07c51b062ef8b6c8c47115c24d46138ce2199c3368be08c2314244be459b8d020e72292c4e115da17a457944e18bda17ac57340d382ce418a021c0d3008511e62ca81ff0435117e03789ae8873119427d4429838a45421d8c5091f6507ce33181f287130ce41eb83b685df2fac74642df81b601f215cc32521aa0c7a148c41d09ea1532114c57b078617220aac08f00ca0b9416f8fbd0cb20d4c01840f58c22030430940ed8c9a194c7de826f045d02ee027809480b317842c240238cca15ac90386868043016401080ed057203d464f8023074a2124031806502aa319a011c0ed00b2327c032806300420ae401180bb18cd05560ca8c348177018c010806517ea212461a402380ca019c1d38155004637e411480ba82ab055403280670f5208a414882371be90a460328dee82ab01943d48e0080b3008415c80f500b205542b2806505221ea46f34291874a01940ca82911092343a148c06518561ea4685415580ca018c0108849186a0194031802100b215945fa8c6680b30194010806300b2370c63640bb846e37ca02cc021057201941d38dc31c09008e0328835074a0e9c7094021857200841d283a700460e240768c0d01ea008415c83a5004602e402c884905dd01663d48e4e8043008c01080f501da01640a7815501750a26155859682ab055462788ee82ab018c47540bb8d22055426c40598046008407682b901ea016405d815582aa043447b40bb88be136202cc02101da0164348885e80b3008415c92390042008c07a80eb057212fc425868d0ffa1e2402c83a3080214a4247855300c6213c2958cd9036a149441540598042008c34688030ece1fec07a84bf1096196c41480eb0572019c031805907620cdc01f847906ba214c14488630cc60a44651855f01750a463498f2503f21b047bb882b21da3e92144c021097e212c1ae8853004614d405dc8d50512165a011c02101da03d41ab80bb0d220a440a7885f1b7e03b4348802101ea0a440a781a701d600d401184d909b6123c23b8113825a1bbc375811280470a4407a80ed0d2200840a7885f0572008c25f8623092a1a1c3fe87bd06ae10a48f2885288530dbc2cd4023852203d407686910042053c42f8357004600541be884b09ae163c0cb82fb0d1a1a0414a87fd0cb21e2422a847a852310a4076869101760d5c01082b901ea008c00a84e110be48e442b848f0cca1a1c3fe8803100a1e243b387b3076210e431188e30522212c1f590eb109e14a6282845908f510e621c885089c3018c0a888331921117e49781228873143c2ae4289855603b20f9cf270d4d02ee01082b901ea008c00a81f3029e241c42880bb11c648e205dc0f503e60654076869107aa008407a81f3029e241c06881a7057210041d380eb00c602ec1b784d7091e04b437b87850872186c46f8528817703d40f9814f004203b4348885f120e214441482b9074e03ac02c8023002a0df431184950d0e201c3a780bb0512099c19640bb80ce018c05d4429989e03b2165c6910b6507ce01088d905720e9c21441558d22136a010c1f300ce018c01080bb9b86326a010c0210046005416584cd06f203d407681f301760554213884907ed0b2e15c80f501da07cc01081550802) (ReplayFast.packedGroup 6 0x512236d29718ba11b28e8c0ab23a14aa62f385caa443184c91052a785d205a417852a582763edc8ac92a384f608ba950c27f0c3108962498224a53f2a3c1868a22a53b196c637529b86220cba94cc5752292173c0ff9272a52f0a54901529587820fca795c3c922913b4679582e6997332e476583a51da120ee41d8c88a5273f3427f52919a1e0f3a947d26d0cb14a3618889b0a5170c3454552898bca0972943c65f24f1367e2868d9ea50b24bc0bd5283849a49cc8a452818622294a93fc2ed24fb041432c527b815a02ac1925279862246aa93bc5d91b2949d65f28243151d31763408c5ca4e7173c3038246a4db0a5c14c803085370a6c936502f809e40ba167c2cf0cb149c625784a30cb149be05680af0c3149b614e8030a4d7105c226526984fa08ba933c1db24cb1434215855c96f714745bd52638d0211bc14e86588d4f1aa43538c35062226ec28d89b89f6f1a047db52618cae0ba24dbc311062626da92fca691e36280a92ec3110605262e1868960931326244c885231315263e4cb8519131d48d67459235195d002e030800aa4b71a0c32c525986260c444e152558282456a07ec0fd01fe19628efc66323bd492e0de8324a47b0bdc174523986223ada7c3c2271f0d48de0fb86e2a4670c44618522f885a48ba918c227178d308e611891ca45f177448e52278cca2e32881c47107990ef61fb9103077a1c42912c35d22cd48863358b8aa43f0d0c1ce52198ada16e2908c4cd05f5482e7808686a40f0c4c19651f78cba31ea8e1c35f238543de2b690f6989f17a462751f58cde0c4c8fa5011a0221fda8a9d15304b947d62f58e76a3bf19b433789f6a3af209c3544fb98cda148c22e8fb90d4d47460578550a39b47342828507160d47365a885111635470e1ae8a9e888b0d7c1ae8a92887b111421e80c2a3771dd41dc436986d212328dcc02f043546b61948586904320843554fb38a2e3eca8d0c1251bd1467e02a8200a3370ecc2735197829a0bea8c4c7250e8d0ca63e08328a2470d7c1ae8a9c9c2b117470a84e887c3448c1f051858cda11742918fb91f4945fe3df9184a2e71da43e142d5885e0b525bcc51b0a3a2de24c4c51b0a3a26228b8c56d0b75459e34a82032401454e39687c4a06f40dc31251459e3a42dc19651339e8a1ed418587e51c9e3e7a2d1c2270b4544ae7cf842517d5449e29f83bf09f9385670a8498a21b10742a45101883e2d9c1e947a1a1b61e842dc50fb805e11d287cd0051f3543de33a8f3c964f176459350e9a1a20e82662c65d1989435e1af8dcca1ab02bc2a750b78d961d2a854c0bf0899423628b8d8088db11b47a15081884a1522838c105028d41a64668f450bce435a832c46d195140e60ed8e66a05b10741e7501588da1962808c79b09d140163cf878b0a513fee217842b155d3fbe28b8f2d86162faa6cfc42b1b3d13ae1da8f2d09d6191428b85b90bce36027f2c66b15750f961d983e49fbb1ed440f86a69f9f1a4c34a8be49f9b10741e64fc986b23e127d9c5e70d613ec60ff8ea48ea71aec3a983629f5b17942ec89e29f3b17942ec8b029f3711643ef4c59876a31627b7c01b005e0de27a9c63d1b293cd6548850d154d2ede34a8bb69e6711648dd46c18bb21b02470c8e108fd3c9e22b8d94908b00844224f198a16120a62cc50518b13c0633186690cca286277fc56f0bd216ea77cc0af0a913bce04391709ddb15e41074ee1818240b276fc6970d2a2ed276bc807224d3b361fc80d908a13a9613682489d4714347f74ea1868a0f3259cc5d90bca2ce2748c519211a3c6259ac5d916693a1602e8fdc9767177c2ec8bb29c8317647204e7d8bb2179459b4e77a4761aa241bc523106d247e291891e9ceb45fc7ff4e7388460e82734c51d03e5328e22e8ca2976f1a4c34b8bb69b731a5c6dc4e678f6a39963a383329c9f179c30f4e418bbe2f8a59ac5df0bca2cd2715c4971c2b1e5c3cf4e1383b23932011c5e300452fb62878bec9c2311742734d2d812607446964e0b94060c4c5de4e098a46146c5c14e058a1e14245cf4e018ffe3ed26fcc42b0ab12cce3318665166537d63838fac9be714542878b209bcf143c28a8b1e9647143c28a8b228fa71f4c3e585a29bb7119402a8051091937661898f449bab17c46b48fcd23312d26284850f1691374e2ea8f33240137463e088329b9f178c3da4dcda402372e8eb87c29b93116422b8b7a994b32943434d679ace0f3a6dac4131b69371e3df87489b8701541be4dbf8be219ac3534db988b236526dbc35f11fd36d622183ce9a6334c43e14db18a3a1a9a6d6c5110fe9369e2b586651e6936962b785f1189d367e0ed82d49b331d2437c81589b2b197c8dc4d918886159a37dc7910df605626c4c1d10665360633b86b09afb179c9054d719ace0f326b7c4270bce18ba6b6c04d01352d9e1a88b669ad71fd43e78d689acf03040578d669ad315bc2f885b8964f178c2f28b269acf0a04687425b9e5e096a3bec093101e0f9e3be83e69ac70de42cb4d5f8042219a6a9c5130a1e145457e4d418a2a2c1a699c1d9204534c63c784829a3b076463b4d0f8826107c3174ce588260f32633c5d718cd33663ec848299af0d2c20d83cc99a727ac1898b52914b00844524cc58d2a15b42ea8cbd8406161a65dc27f0c5d32de34a856d0baa482a658c6270d61))))) (q (q (q (ReplayFast.packedGroup 6 0x89c96f4c7380b601740308c72a42f0ce41dc921706c54db602689149f233e1422b8f90a6cf0c5c1478302a38b11748e2535d8bd616ea68bd36726ba345a3d4c6290f5103fe07d80ff09f54dae2f6866b1f114da622183f2a6cf065468b4d13832a063468952618c9e49829b2c1a901a21b9a9b1c0f50c2a109435a53618ce6089c8d9535f882a0e7a710cf1b061a3ff26c2c82723e134ae32f85130f69346e68d8193031a34aa68dcd1b032a3882693cd2719dd35d66bd818f1b15349e6ba818f1b09345e693818d1a2d4d760c98e1ca6b716dc4585359806e01c29abc233045e0b647de535581e604b29a9d1a5048d4d4620e84f523514d3e20e91a8a69b0d241bd534ba34a3e3a165c5950595378e0d48de2a6930cf42038392a68f00cc03853458cd2199c4e5444f815602fc2275343820a052a750c4131d414d061d984f8a67f0a3c182533d838a060a99dc1c902914ce606f807c84eb037c2288fe70896104c1fc4205840a09d411a52c582024b12618d23b18614cde07691af0b2d4cd62088600a6670f1427f53318a5e13ea997c0f9028d4cb613e8232a657071c0a4532987fe10da8eec50f23b94b9e179829525ce4a928dac65d236a18ec31c8cbca64f198c34991c8a64b194c27d84ff06a63f32163c2c3058e06cc09653238df6120a990c41d07954c7e2f387ea9a1f343c30285c8a63b0c2c10e82e8a6331f344115315879213e2989c5090f692fd632d851517e939d62f58e7498df196c28a8c6e98d331a42dc52a585e64a92796c7b523ba1d1c28b8f2d065d45f68be8ffe9f2b19bc7ca87e09faf06e404580e31fad4c467de8230a61b20bc1d090e9005e0b64118424b880e0cf41c8420d8496091c10685c8a0ff06d483f53098aea172a983c6030b954c1611385a68ec71e243b14499904e4a6a230c0eb08c21262426c50d10994b8607b80eb08f94b7e14782c2a55f19f4034806508d614f425e51ad8bc646b2927c06700ca195432682eca433144c8e45201993a167466151b3851e0c34161517d8ffa45c63c48f84a22f07ec2cb4e758bbe39d2495c40112550c660d7831893ff053c4ff50fd8a2e4aba7e8c5d524313eb62ea91709693144c5a44f938baa4802791c69325bd373e34992e089bf1a5c26f4cd98cba493a50dc05d1fa1284e02e8f9293ff069c95849f5875200e403849ef82a624ac1d38f771002003c00190fc93c719746e749d58cbe33623cfc65d23651876982861d260227fc4ea8a1d1382278c4f784bf0ace27d428b8a130a121e7c22e817f09d1284e333911693c74c1430e930113fe278c4fa85350acd278e4ea8a1d0cce1a2c98449d5a612074426589ef0c3a4c142b3852f13fe4c1c984487780a63e0c08f462183a23e8230ec9d51f5a27d43108f230fce1e5c30e88750a2e14bc4ff845d1f5e284a43ac6770d6209fc5f5461d8c3a278c2218a1b0c4221d443b843d0a762fac18593129e4718744f184432621188630e89e31f5a110c2138a1d13ea18847914fad8c3a278c2218427098a2874346862190061b2c986461d8c3a0f5425f89ef1382197c2888699098a28747d68c6e8c3b187431393188c3b4c542f38a1b0bba27d421389d50c3a287426589ef1f9218843c6461d8c3a45f47915319a61240744fa9319143a157c35b830b1e46201c98dc74f03a20cba98ad3152633157c6c053178e86180298aca1b0bba109c40d8a1ca627109c8a25309928a13449848a1ca623109c9865309a612109c4a284cd098e27bc4ea89f50cce1a1c3fe88030f121b2c7e489e308864c3678e8a1a9f9314447e45309928a4c14984901d13ea159c29784cd09a227fc4f78a1d13aa1174333930ca61f014c1bc5309a612134450e5309a61242f44fa8667099a27bc4ea8457261b445498287890f3a159c28b852f13fe141429484e706ae0d641d983f313c54c2698286af0acd4c16982930922d14c2e0de906ca61314d44fa852f13fe117428b81cd0a120ccc3a3879d09d205fc4e053079f4227028b4c6b10d6a09fc8b453058cc219dc50e81cd18ed448630491209f43142422c810f08fa3e841d8530384e64642980c52f0acd17f60ec85fca5ff146c3f052fd862239da97dc089011e0fe297cc08b011e13fa97bc13f05d9317614d8c5ca5eb04d417652f38c9e19440854db98a0a36e2910c66324414bc622c8480a5df0c4449c52ed83960c9279acf350a16144454a4b7b9c122dec5cf52eb9d2608dc65f52e98af24ad280ac6812029489e3099226a00b49bc3174c5fa00a317a973c1fd1f6d4b2e30392cb0c5d4b961218256a49b14ac1f15247a48e32249268c54a5c70e345cb4307848205f418352e18d321a545454e918a063a4296fc6970d3229aa96ec36d25b7119c2464a438bca176452152d98c7e3e92772c1bd24f607a2771ced91dc61a9477252d792123aa295dc08f25754b561888304a5a7105c2a752d18a161572967c0a701660a02966c26d0495480e2359202a09b413427e52bf81824afa965c26d04e6172a964c26d048d4b1e1218302a15302ac85452c583820512961d27b213d42b607290aca58349bc85852bf815e0a0295ec1c10202050a794c1c31e514aee1a28030a5730d1468783caa56f0f442bb83450b2d4ad600d802f1ac54ace1138b56a56303ac09652af88123c0a956c35107954aae17682e9038e) (ReplayFast.packedGroup 6 0xb2e1c98237066e33b467a82cb19f14fde9868cff1026339c0dd8ceb01a207046748083034612c4677805f038e33dc13381c91a023d6461983a71ea2186c05f80bd0c2e2fac2d84f599026339c0b38f58a7430e8c8514813a61a33fc20084b119de068c4098ceb01a24e842498d010396071467b8ce922da099c15d8083143605340a993f59eb230ca9d0d30d19fe204c675840101a227bc61980ab274233d2409d30d19fe10042588cef02e606e40df81bd186633a46808cf7019e124c40953e3881a33ec20884091a0633f41a59212a7b302f4862530d817a4c329e8c91719f94b6e9e88ceaa27f462c67844b1a27e30cc258892725b6340a986d0c519e544fe05580bd227d12c60d180bd1866468c1178f39046633b496d8cf1056a4f64681808504ca33cc6738cf505a243142588cff19d64f8c06781b922da286a96dd3f719e53d66055807c924f3d644938cea9eb302f40a98ce719ea3d6467782d704653d6605f814d27ea054c6738cf50d224c3467d80cd0346016c0e38cf704d607046748083014a1e9c37287dd1fc63f840e48d010d4a3d6499a85b527f2123c96d53f980de0e5296dcd0119d2068c05f84d909ae154c21c852709c633f41e9834525b54c3625691070742135c1a6848c9eb316747ac8cfa924f4fd405e81bb037206fc0de8ce719d2340467b930d19de4fe4067892719e54fe605f8813091e124c1cf8cfaa7eb103c208840b19f634049b98cfca61b054c675805d00da06f467b826b037e34043528411037233a404181a3017a02943a082331e720ad418c8cf0896302f425882b50465249e8628cfe896330cc0668cf7017e02f46798cf527ee340c13593f519f608bc79c930d19e2123c25880851a02104449353f7815642c29fac1a304d6103c9fa84931a020714674916d0106286a9fac927010a4f1a9f9c1c702954fc60a6812b034e05dc67553ef846a00ac0a353ed87fe0ce41dc53eb803608ba922c2ff030100360d9805d057600247f18ff30e1a00341154009800e002492253e984be09bc1388cef19ee07dc15d8bdb84561bcc5ed527d820649f29f3c0e519fe0ffc2008403080a33f467d8d011a060d2c9f2c4b71ce54f8e1ff8401080633f467d8d0109620e629f0c14d02a6050c6734f5188063d429ead3d519e54f7e03180dd0185098e04282631fc54f760b48cf4a7b743447a353d9846e33d416b8ceea2c340848b053d799ea0b5c67350138202059c80953d5a74633d29e9c3a319f201249e4807aa0a705d482953d1986605ce06d807d02e633d29e7c2d719e94dc620e9370a79b04e417553cb856a33c44768ce8a79305e467a4ea187d63a829e3cf3919e1417e0d193c719d6417c0b08101029233a40d7917719ed4f1e0d28ce902d24af2843d08719d5059606e807d02ca33d29e1c59d066e103c1cb52ef8ac212f23bdc50d0bca1dea6bbc0c32242432420b862e9a2f1a549e14a859a2e35da50cca85061a286294fca11061a29fa4dec313062226f24dfc313137d12d625584a10cb112c625884b51f79262e4c58949a5de252292cd259253d342e6f7824f1a154f1625d8658a7871a5c34c8a64a783345c6d753bf98fa33026ebd3bf1bae0f7467f53bf87be0f5c67e413182a604c295ac02f04124ad41bf53bd884649a401783a0a77703ac50d53b98a7243229dbc3d7265216dc3c0876d07714ca61eb932883d7143c0f553b5801e0e4289ec459227a139a9d9c311062626ea9d8c66b23ad4ebe137828083d306fc0f440df81be3fd2946c31325194eb64f9830d14a94eae52e830d13f13ee60bf8fb8a7531a4c34c8a38a3e706648f953a78a1e145454a4fe58cda3f929d2c47b0f1a1f0402c49bf862226fa9d1c0dd274305e403e539f89a213242a34b018a261454580537586224dd27ccc1d9076135362ec88b0917722ec188887e9a2b196c7a248fb85e6453a16ac50d05a923767908f991e35221e121808f0112023404580931a9a34541da817f110d230e46191c1117f144c28a850f117e472c46e48c38a1e142446191cb11f54bee1b792faa39f009400b811ea09b090c4464e37816a02c4047808b2099364e1278d92996f197465b4e1982fe38da703c5df1e89360e72981531c0d35ce8e78d729a47348c70c81931b05349605a80b12382132c2608548994f143c34c8c9783b2399a42dc1931a49167e42d859e987b329c61e824f192d30062878c00a5af022404692d6a73b023c04685cea73702cc058831ea733023c04584fca72f02cc0588324a72b3f5486683f683f70dbc0fd9154a7271a542eb85150f694e46287851314994e3e0168471271b13fc99e84f8949714242898a4a94bf14242878a5ea717143c5d043bf877e14b427c5389811a023c84b50678a7a419a8ebc31123ae4a6a9c3cf3901da172a9c2c50f0f6941f620f907ca7070ecc7e8538181d606d40964f6789ea3d9a097c0eb025d40ee81d824aa6ff0fc4882537d83664ac29bdc56b2379459e06789f4933f17548b3498f8a8643224c4c989131e267a9bcc66f0d260c5c7f645a38ce6168a9bbc1cb0a914dd634c8f44a6e712941cc537186a213c41e9536f89fe10a427c48ff91fe4452741c04b01350ca610a83291d054c0e216862498bb31740184763884a4c0a2a2c67d0a8a1ad2367c3170cd24b7c3678ffe87570eac3b18528a5bf)) (q (ReplayFast.packedGroup 6 0x340438588130dfa33fc10f818083f3059467d84b919de16740368ce7000207e429384bb0d4b0aec2fdc31f19ed149e0368ce7097233bc26f82bb19ee07e418c44df82ca33ec207806d19ce06b47d4808300ba1b9c3b086e50d8a12e4677859d01d2286c115801103de33cc1c98ced00de01e461941f982ca33ec20784b919de1674036817d19ce06b4041805d1f5203a45fc8bfb056a0a74085845509761b943738a1b1fe61b143b08495045600440f781f907261c4c037823e8977059467d806d19ce03a400f80250002031440980c319fe105c2098d01120e33f225cd05f04de33ca25bc4170683157c2a4431980020c7a15ec2bb20ee33da15bc06d19ce007c0128001056d0596016816502d50ade85280e519ee40cc15d8cee82cb0adc15a806d19ce3ea4074802d003200ac06080af07fa108420d8415046a340467e8cff19de06d40438813057633dc67a81650dc205341ce807522ee30cc0a98cea82cb00b40b242b780da339c7d480e9005a0c641fe8421083610546808cfd19fe06d404388131fe60596247839c81431bcc375406d814201b4681827319e505868c98cfe80db0af40508cf304de33bc02f810119d209c467b826d19e20bfc15b80831f523dec36f834119f616740b28cf5186603340368ceb02c225621a0c0a101820c66016816a857b040467480a119e609c467b826d19e20bfc1378cef03ee0adc0608fa901d200b47f486fd048a06042da85b709ba0f4c67e42b7814203040808ce9003e00940d281af19d633dc4778cf28143028467b8cf520f233ca0ebd0190bf502868b68cef00be040467480831f5203a401581af01420cfc1a086ff056e0ff42118425083e1b9c67d8d0119fa1dd427188f1067a0bfc0eb83ba856f009400f800101860d0437f80a1067e040467481af22da33bc082810301d200b401584b709760adc67e86a504921c4467884dd24890ade01680a109764f9467d833f020233a40418fa9035e45b4677805f02060414012801f0002030c25b86e70eea0d043a086ff01d200ac5fc833d0972092430c8cf10d461ab40fb82ff063219643718181057a0adc2b485d909bd12e602f80010b6a0eec26e84b90cb2170c29344b98d5a12e42a844bb81420cfc0808ce901063ea40d7916d19de017c0168103020a009400f8001018612dc373877506821bfc074802b1a021b0c67e84e311e20bfc67882490b8616d432c83bb067a33ec25d8e728d8733a435284fb07a51a9602f85b50b8a149e91b8cf0896f12dc680840d081233ec67e8e7311824f1225bc00127ca33ec2008cff096e101c67e44b78a4e111c2248fcd241e180c32c84b90a9d0d06050833f020233a40d7916d19de017c0418fa9005a02941a08d010d4a10041ff8cfb19fa12dc1cc46a5805a02840808ce9035e020c7d4916d19de017c19f80a5004a007c00083411a0233fc8208cf28a4f185430b85c10d5a19621a0c40d242633ea19fc01f004a000406288130186106467f40a1820233a40d7916d19de3ea400f802500560004681833f018a204c0618cff082a105c2098cfb1a0233f42ce86a509c602843ed8771266a20540ebc5b5049233c2050c81319fe105c680841319fa138c05087a70a4e154c0eb885719d50cfe681810119d206bc8b68cef00be020c7d48bf917f63dec3728fe30d8a3f8438f848f026e12b467d859d27860e541cb8cf900220d0419f822b057a0adc90d8cf50d8630cc3fd806f0d0e1a444d3471f820233a40418fa9035e45b4677805f1ef61b943ee802d1efe340438f859d073a33ea38fc6a51f524cd42da871e9eff3dec016909519f633d47bf816926753dfe8b68cef0b3a017c0808ce901063ea40d786e50d8a0ad4375822b19e207bc676918b19e51c7e0808ce9035e45b4677805f01063ea4074802d0056092467881f705fe1c7c12285b719fa3dec05286ff030233cc26e92bf07a53dee0818101005a1044202840f1a0233fc67d8f7f1e8d1c7e0418fa901d21c7c7f486ff0dbe0604207840b09ba33ec7bd8cfca2db4f3c0158234a10f0e9c9e98c329f533ea412f905f805608ba7d4ccef04ce33dc1308cf100563e3a7a8c6b10c9a1722460c41f0b82467225ac1b720be0b4c67b42079182081c10484b497b73d5461948c1805e0e72404c1ab1ea112c613484930b3a2f6a131c1b300ba204c0a9880911821b4c36b86ed026204ac24780070962340c9de8cfb0802098c9e348c1902627d467c902100e20e9c67d80ed096a0e72404c037235e33b2258c40504d63f8a165ccf70366339c0d4908683471b14375400180024f54619400180024c3467f82cb19f602fc1d4854b19f100069868cff00020ffc67e84031a020b2c9b98cfa8003000461993c927ea00064608ceb261a33fc40984b119de068c0418001000e33a40e081c319ce33dc0a9880921d93d663c284348347068c493cd0319e633d43148fa883474c3467f8813059633ec2588cef00be068c05f892704d23f8c36b89f500e233e400183430742123c37084ad19cd23069868cff102612c467781a302e606ec0dc81bd1866339c674916d19ee020c13382bb1436249c67988c11a05204e06780d125b50b2e2588cef1026339c0e38cf704ce068c0e08ce901064c3467f81bb19d603440e48d0100be3d6461983a71ea2186c2008fe31fc20b2c2ce93f71a05) (q (ReplayFast.packedGroup 6 0x3149ea8c3300b608dc6768cf505a633dc0d482670ed6021489f41f782c24f9c6794129a79e002e679816127aa30cc0fb81d7001612b467d400b80da1d640b08cf301c233ac0728cff03ae123c06293d5186600241d38401072a092c6818cfd0f5233c4130800b035604a2036c16119e64f54619806d03ef0374677406d8efe4f54619823719da33d40b08cf301c233ac0728cff03ae4f546198009000212b4254869100da33ec6808591074e244c21d41d7801200049ee814482e7058c0a2416199e6081c0b08cef04de05ca0b0c22519fe33cc10380690002098c0b0840507fe340c67e8273011e030a0b0ccf302c242c4681416199e6058410f8cf104c2089467f881327aa30cc02d822b010a3f8c38686eb056a098c67a820700d2002400081d719fa023c061827119ee0aec6bc8ce683af33cc0b0821f19e209841128cff10264f54619805b045602147f1870d0dd61b9439086e70e8607dc0eb85b704e21804122831719ed08ae67a822b19e5098e10f8cf104c24f546198cf5044a33fc4098cf3040e058402d80c107fa108420d84231a0233f468181d7096a06d467341d78b6e0214373874303ad087e10f8cf2844b464c6794207a3264afc67d816127aa30cc0008cff10260e9c200820719fa40a47f0878304c633c4046903319de089430d8437230611e411b8cec84c709041038cfd19f64f546198cff074e4afc000826319de03b403590330ba24d6c681426382c24f546198261103233d4115d09f0595089600088df1fa5081e95f8001011e40cc67793d5186633d411b82ab19d905860b08207043f09b41404207902642c4681820719de167467d8fd519fa4f546198cf1043e33e495f854a843f16dc213840b00720ea46eb8339242e4edc2c09090840f000413792bf241107be7de822e834710041d1906a83031a440bc82fa82e7081c1174165a7c633ec8928d008267054c9eb40dd81ba1b72094c92f1a0103760708ceb01ca33fc67a82b505ae0b4416c82cd19ce098c67b409d85a20c7a03ac5750b2d01b60b481450286128c25782ce80d709f4904401181c6189c20c9054801b003473d8cf2801b00340008cf304e64102006c009004e005c014808f19fa101c90a8cfa801300b40b28cfb030233a4083810900120ff4207840d080e10046818d0119fa33fc27a83d30b821964356855f052100260048d01001a0274008818119d2059467d806d19ce3ea40748019003e00940008cf3208a33fc0358ceb034e27bc61993df01ba107403a8cfd029a021c370406b801a0024680801f19e6009495f9190801b004425c8cef02ca33ec0368ce71f5204a40358d030b3a00340f78cf68253030400884b919de0024680816519f601b467380e9013e204c67f8cf3056e09cc13681331a0633c437a859d034501ae00884b919de01b46738fa901d209fc13c8cf719e206cc15d903c802312e467780091a02059467d8001091e0044409809d19fe33cc060855f056e09cc13685491a0633c42ce86eb1b360af2008c16519f601b4673848f097233bc0048d01030233a4074801f004a00440d381b3025233ac67b81730ac2089461980a11a0633f42ce833d00d640fc67f87f919e61d7c8c88f7707364fc467a406b8ac202b45b6401180d633dc00881ef84e233ca008c011056a01ac18c8cf68023059467d806d19ce01747d480e9002101ae0b28cfb00da339c25c8cef00ba3ea407482bb002312c425d8d03043e1b7c50d8011071e053425c8cef00da339c02e80e90032088435e806b067d00460368ce71f5203a450d814d00ba3f8c3868fe1097233bc0b28cfb045600440f7839319da01bc7fb8c32897712c425c8cef001234040c08ce902ca33ec0368ce700ba3ea4074801f0b3a12ec7f18a1b1fc21c340a6822b19e600440f79045072633b467f83a71efa30ca25dc16519f612e4677859d033d12c667984b919de059467d806d19ce01747d4827304da340c678859d010a3f2c375433f80f630ca15ec18119d2059467d84dd09ea205467e4225884a1abc47540a1883a3d9a04ec01f004a000406288130186105c67f4009801212e4677400980da339c00482bb013a33da004ccf302ca33ec15e8d030b3a02840368ce7036a124c7d480e9097600247f9409d813a33ac679816519f60af4681859d0142145c0c08ce900da339c7d480e90032000415a8cf511da0c9c6788d81010a089406280cd17b508960da8493232e1b8204eccf302ca33ec15e8d030b3a02840368ce7036a124c7d48001044a0274004800d056a17ea112ccf302ca33ec15e8d030b3a02840368ce700020cfc11284ba8143059467d806d19ce03a4136827119e233dc15d80a120fd0cfe0b28cfb19e601b467381b509263ea4074800121ba1b8215eccf300da339c0da816519f6124c7d480e9000209cc19f821f1fe6089615a86a4843f00ac042808727a233c20fcc279122d060667981811a0612e4677806d19ce06b4041816519f63ea4074801f004a0004139833f03f2030c9ef80e101ca30cc6758cff02a610041128a1b1a020ad415e41f98302340c0368ce7035a020c0b28cfb00ba3ea41fe841f084a10643738cfd1a0233fc3b0833d0926421c1c8418199e607e4060816519f612e4677859d00da339c0d680e9000209b41388cf119ee07dc9f482ff057612c4247881109be) (ReplayFast.packedGroup 6 0x7444cd50a1a41e13e284ac46b0a7a1ba433e86b5195242460e190f2a10f493429590e50acd421625490f507c526f64de929ea0ff14f4374867d21ea47fa2a1c60320cd0b262a182c8a0f3040c9f9449788ba148c24b50778cd2198c4fc5075a3be19d45115041862228a2715c45d1c564102112c51908560892836c5df0c3d33ee2f08cfa8263069c0984db18cda36c2835c5052279417e1e0938ea0ab174c9ae50458bb24b92820c507238940fe2ed936aa07b143c88d4839880e20e281bc3d727d940a620093a0859b154c166474385c21d0a0b9c1bb02e540660639346a02309c492550038d4648827e9c6851fa5263e33e898e8d13197c3444ff38cbe4762275c50709d518ce34b86329fd30a7493f4fdf8baa435a76bc65b1dad37362ea8dcc9fa7198c9134f338a0a3cca55acab5159e14745614fcb81aa4412133c4f504cd3ede1f78042942709bc8c84397835a4d52111c4930446089c1cb42238446284a7d9c1c322dd3ea627a8710901b193c4064127824e3ba27bfc27b046518d62b586349ef71a6481148ff8a1a0d7c47f4f67a5363d4e8018ffe9e5f3d4c8e441eb83b207aa78bc5e722153bfe8b98f169cf70c346804e738a3a360a721c675071a15ac11385a49c7b1ed421887af119a3ecc2ac4dfb862e31d26fcc67325bd376e08793229baf178c6dbc2031065366e2f191c89b0b14fc86446358c6a3e126c1c1d9112535e64198dc70665342e0ed92569a0719d41c693049a030a3c7d14cff8cbe44ea413c66d062240244138fa499fb14240bf901099f714446db42cf8cbe0b3a67cc28f210933de32e856b0bc2080c8fe492392464a6a31ac6350b0933d6289810f10a7212c38247998cda115c24b879910a533ce2b585a0912736144494cf188ca376c1004cef8a5e3602676cced17be17c45f14ced8bd617b45ee4ceb97c22f9c2f48be499d3360c65f4ce787820dac1fc4c87a1c613f2619c0930a2a3cbc12e4c2f8cba197c5544bfb8bca4e12473c56b18ca4c644734bf98b9e172413c861697b715947ef4bad85d60bb413d81ee82a739146fb815319392e6e1418e4c972b05fc0e8830d076244a499f4b77a1ea0baa531c17f267d11b614a846c9437142c32f86991e5927d67d382c28d730c2c35c49ef83b240da3f8c699051e1fc24c5c53d129311ac8a3492f880210da493c5690c76474c2e549178256194c999491386221aaa483d123155e0d6c58248f18a1a37e246fc40113dd2306254933a90af11941e2936f091920a62ea9224825315d4095807523f207fc0268128903319c43c987ab185d20560c18189038a13e2409cd0b1bf51f7600d802b023d1f6e05690d88fa7014c84e47a981aa02623d3c04f21391df634c87b4872f103424983968ee341b435a4743838e45d23a0c1db14591c8620983ca8e3f06f48b181e68e27029c05881e68e1b090c0eb40978096025a385d0d107391bfe23984711e851bf6301867d0d651bce2f28b1a8dd700bc123824d04f208a2372c3c521691b8e30183c51ea11b0e2be812a8d4b32bc75f83a91d71180671e8c87046e390a06fc16f01bd17ee0158019043517468a985868b4f1a648e4435386a60f42293c6030d65137e18684bb83a230ea25cc607214101661af805886e30dc424644b5852a0bcc08c82b287370a54179914c859b0e6c16686670cca40745bb44b183a241d223cc63d0c72144c89d4423842a46b21f0c29505e63eda166c2cd0737198c3328bb0872b0fec1fb834507a50cfe0e88a80859f144c16742d7866242dc30f42cd859a19945cd82d717550c660e68a8085af19943338b7714c642f418584bf169a18fc32d85131a510b3e087913a859b199c33286390cb6180c5d68b9b16ee12fc85e8b4d0616144c70342cb811e10748c742bd9c1a37040a88cc6856f14645ca429196ee14745cd426d973a2de45dd4267838a4432131c64f0cae0baa130d2690b95096e1c685a6849335a42b787d2848b02f4117422b8372078a112c5070bae0ed41f091c4843f45249a685c8840f17943be41f78bca024c28a825a83af174c77f41658bce4c220b0c24326cd04ce22b835f0a2211ea095c3c50b9d04a604a80ad01b23e2c12440dd8a26143c5ae409d87e601b67e083f8801b195432682e88017100c0db876a801309fc8ca400792920c4c4c5400581ea185c20f85ce80070fbc8824001800203746778269124d000600081650802103c2068cff1a0600346804001800633bc0368161015a000404e8cf4800701b40048ce702c2031405793d51866016c11b8cf319da03940708cff19d6054c0d380070ed63f8c3698fe113ea002c67c80050006286c3708227091e1fe48838cfa800f0024673816101c233ac0d393d51866054c04280832796001a005c161018a02bc9ea800b186501b60048ce702c2031405793d51866016c67b81b319e603940708cff19d6054c06e8cef057608dc0368cec81bb33cc9ea8c3301ba0582050c561014101b6003876b14361b4c001800b93ea01c467c83a70a9633ea003c16101ca33fc0048ce7018a4f546198085000e33c409584791eee33e436c89f48013058406293d51866016c004800103ae123c67980e501c233fc675806d0eb207dc00593e1026633d467782d3095a33dc67d81a904ce0e9c414400b825233bc00581f700da058467980e119d6)))) (q (q (ReplayFast.packedGroup 6 0x1d0417c84d1145a076460b816d02c60af414a88fb0e3f0bb47e18ef0857b005434c874127520be42688a2d03b2305c33b887f0e3e0af460f47418d32252c425874103ca1a4460b484b8d321a5c51593a90a5e33bc34a8a330c0628d45f5830b0bce211619687b18e961b2c836455d8072033472f447f8d2e3cfa072c0e520650c9e07c8144857749f40a242238ade313a0a9c33706c1048e22b8cfe80d3176c695402188b20b3a00ac0150d2201a401088b501731a34403874f1b1101a60348844816f17a483640a98cae123204fc52b23fd01a600a82f3002a008403482f9116901a60108867004219a434388070e9e21e41964067813e01c2032c5e111fd018e42588ae802b048c033806500c6008464880b9015222b400a811b108a07440a98de908fe219c15d8c3a802b22b40868c91004201a4033806500c6226400a88a50a161ec400f81d90bfa37a472b8e45191211fc2ae840d036a0cdc43380cf0445007e0a684da802b22644568c91003e005408f88ad021a0084263889b0a26214a054c0b701520c9c0f0447f80ce0194173830b15010c9e05b80a903ce0194033832705ce0c2c0e68123192200848ae913511350c9e0e681231922008443e88668173048c05c8327016e02a40f081230172324444f847f1131227e09180b9064e02dc054889e864f3244456832708fe2264266848b114a076472a447fa49e0194033880d0042488c94b867f1136144c8be88b8864f22b4927806500ce2034422832709164a5c26b432780ca018c9df40b9816e02a405c832708fe227e26681e688ff02e40e681231922008443386690d0e1ff43c488990a52227c23f889b115f144c7c2447f8246324401088670cd21a1c403874f255e47c445c432791b202e60328063115a02e444c848b0236330463e8844817322b408681231922008443386690d0e1ff43c480b9016e0194031852908fe3c6444f8457114a226c26392af108a0c9c45c831319d122b6032806302f6491c422487d8042325443e4879861a21f2091c879017202dc09183271abe22b41898c92915b008403388af1159048e33b80b7248613440915243816e02a403280632486132c924884503c2491a921c677016e048e09185170ee145760328067101a01a48ae8535248548de2ab8653228d31ae32e8c6aa3c717242e7827926a50eb62b583aca30f17748f14d8f871a3aea2a2c31d0a8935ce876914e9a2334446b94d2f9a5e064c0c78d8e9a5f00040c68d2e9a4716dc75e4c2b811630aa688cd23032a063468851858e5a41128b7cba70a362f0a876c0471eaa02b48d14e8581063a1283bc4f1083a4ab282dc17f2309406e32e865f16c540563339076a0233c7c2464c5da02a3172778c2952035235601688d49d5f196473fc47308e200c270fc401080a0ffc7834ceda0b603046764e0d8bba45ba3b3c57517f116261ae856b0f1a0eb63e087670f9a16241d682370b4937ae05f83ca9bc711243174ddd85b219626e0c6930d322a3a6c9c38d0b3d35060ec8ad6836735040d681a70366387a6a0cd41034a06bc6f54d419bc6377247bcf391ee20ba2428c08d10a1204605580bf08a11d8e28d851915811b163328dd284e7144c6a0414f9b2600020a1cdc1029e43d471c814304e6453a0a1c14f21ea38e46e0814302060acc139d245032635720a1c14f21ea38e46e0818d0326396c6ae81bb01aa079c0a184c70295053e75f82730112053c7f58e7f0566453c82b86510caa00540278597230e3b7415e821513790af635987630d6909ce0a78dc11aba09cc159829921ca48da139cdc11aba00ec0a78e0d01d63afc8c580e1275e3abc74d82bd20223b7415d90ed0dde1bd447b86c5066a4afc140827302d63bc44088ee8a02306f41389011063e0a5433f82ec857b05347be82bca46f064c71c414f9b82396c0a781951ab9053e91b924505660a64328914f1cb63f9c0bd8dc11c1a053c04c9225031a38e487981c311aa3b7435a8006a48b013404a923781ae3afa676c0e508a133ae6768ceaa44f07448eb45d18bc608542e84d318a220d7c6988058a44b0fdc05d83f2a443178c2f28b28a42b178c2ec8bd4a3b318a498451d3884e4c028e2c56b23f946fe33f8f418a5e1ad2787c5171e8135be3e893828ed30e3433887bb0f861eac3b48cf31ade3c3a4fac9f5065d46b639993609f43074c7d0519d83b2465e0bf8736a32b05fc88d51938cba176c3be50bb861a42ec9b05191861a48749b0518fa236460e8df9360821306240c3818b021200b405f816b097945de32e899e8fbf1ce43ce83050c921f7a8bac1c5030d1cde1868737223545ce33e8343059205aa8b7c42f0c493e6e9468a389beb145c2fe43b19bea0ec23d6cf9b0f5a17f28b6c0db1fb5458e0c48109005a061c05f81c502d649528adc0912079454e2188c00a2531e943d1873f104a44a265dc32504e232ea8a6c6550ca604fc085514b84c609ec406502b80aa40aa837d14b20dd34ce2878d32a27f18fc96a513d862244a696c92d4a247143c53a511b861a4cfa886c50f16bd441e0ec929aa1bb0c449c850d98caa2eb22bfd0f30afe060a86bc1d923b909d613a83fa930725fc2ea8982a16f418c90d933907f542c62cb807526494256235853d20ce1ba484a84f9083e43d48bc915aa14b14f4374867d0d6a070c3b8499b83b2) (ReplayFast.packedGroup 6 0x19dc15e817f0f861eb428b8d810c06189c2f19101226e4dea3e1c8330e7a1eec56a879b0c064234274464b8c962b0c56389cd03b2464239dc22713e9192e649864b15a646744e9464b88b20af42b5817f0c96273c7d0893b09921cec3d6464b851e19cc325911a8a430af45178dd7146111fe00a847f00b2044422291cb0cee4ee422187c30a422b1c2b5873d042a174456480910c0608a4166852707f6360431781cb06fa1f4c477818700aa3442290c4d10a0a1164290862112d914862b58443106614842e84ce98cee2fac9858d90952705fc8c747c3958a1344310896a88ff01642228a2f146215ac22185e30ba202441fd835708fd14863e180910f1e447c1fd42cd8ca2195414b85271f1e4c1a088cc2f02222a945548ab10bc614246744111888a01646af8111169230bc15e82cd158a2b3456185e3270a1ff429042cd985e2a4c2f182cc95270af4568817f0f5a145c28c8ab915ba19f435885e70c0644c456f45219f6a2b1a166c459057a0b3456c817f180236e43fb86a1084e0d5c3cd870909da2a4c81e42cd88b20af46dc87ef06ae1ffc7da82cd084e300456942cd857a1a8438487f70f3605fc27683b307ea456c56941119abe111402c8c2f057a04442f18521159a0b3490c4521857a05fc6be4111958a2b8c0bf850508b20f5415e8d7d0bb22b7c301901d1572199c34387fd0f121e74607852909d213b40888521242d35f628284590fee36543cd835709da0ecc9b44d5f985e28bc5158a370a0a342e2f182bd0fde1ffc7da8a308e7714644e54445888a1cec5578aa90bb62a94617850918cd31f615e8ac513a214141868e068e77111402c8c2f18fa1cec5628acb0bb60af428991930fd21ebc2f38f9f1b020c2c28b8f7b0bfa074456184d112cd1cee15e84591a16357c2f18d7d13ae0a3c0bf911b0e762ba42b58db69afb0bd42828459057a1fd467f87c1021a453c108885915d1357e2ed850508b20af43fa87f70f821e6c7f8817f19fa436c28b83b31b022fac2f3830b119a0c142138647226e1612685c505057a2b842ef913299272b440bf8fa112d613243d68519157131f65178a2b146a176c2828c67857a44ca60bc04f20ad11162228aa5155e14245548c17155a08546624c17857a2aa42ed8c2f0fea1fa42f382150e521f042ed8f150b0e09042b485ca952702441d983f48d3b0af42e9929d15c5111661784450d3a2b2c56688ff8a26229234ec4450bc630bc222869d15262baa456c2bd2539229615e8c7a8d3b1a744528459115a2bd447f867f057a31f435848ff857a14143fa86cb1c9d22b62828c92914b141445289d3057a460457548a58a0a116415e856b114a0a3c3398f3c914b0af445289d88d3b0af45158a35146e141463d444595ba2b145708ae30a0a0af433285df239101662d7844500b2289454b869d15362a6439ec833042a46143e2469d8cee180c2938d8109d71a7413b820d115a4d2a02cc5af088a30bc02c8aa51552141c2f0873d155a2aac5138c1708ba2a8c1da85e10a0e0af4264896511fe14d455381db0fea1fdc63390230f9e1e6c17f84ea992346b43f74c179e1e0ed428388ff9abe360239eca27154a19dc30185271b02072c34e824104ee3ce418f86031b02145c33b852706161cf4146863f05ea0bb409084a91c2a2a8a39ec2bd234d01662d78445185e1cf402c8c1711fe2b2260bc35f0bc2144460b405986be178428886770c06149c6c0830b03961a741208277063e11fc02c87bb0f863fc43c783030c9211ea02cc0590ad232442e4473d958a11642888add0e7a2b7c2b78d0b1e1e3602685c3b50bae0af46be473d95ba28bc56286770c06149c6c0830b0a2e1a741208f391bd218fc338830315721cf4264901d0f6625ac6858ad09bd3180c6c085170cee149c0e5830b145e116415e8e011cbe37a418185690e7a17243d1919a9cbf145c14682f505da04842548ab91c2b05fc70a469da16a1a749834e01861628bc15e89d1063e0a3c13b8de90ad24c1a6f4c7d521961cec1d98303048242d26dbc6730fa9357e2f38cb699d32aac649c2bd1c021fba648c295115a196263ec51719f9313e7fd8aa6982f116415e8d9495270af4282929c8d731ae418248ff86be14444cf48d98bce407245cc02b21f522d667d8c6c915b193c9569077217116ae0e3877088ff28ac5188cdb0f861e3c29444458b5611145498a9d15222a642828a970bbe30bc45a4445857a111444f8c2f0a0e11fc4568aab116b0af46db48ad8a0e227c1af82bd0fb31f64294447f913e30bc5548ae10a0e0af4834842f15a21ed43f2880f0f1e116483685e71b02407428b8ab908fe0f5c7c2460f8c1e091a222cac5154a2b2c56384450a2231aa452c6652391227e2ee85e115c1226e04d91ef0096123244cc09b23de013403a487d878a44bc27e48799562470c5714867802a39fc98a80308b8314bc329864d09f217043d8485390361962425c1d912d1206e00a8f0c8f6314bc35847778f620cca34ec57b26411a6e12081648c73135c33e83e3257a47fa1f2c24104b10af634c82bd146e1a54519869714564ea434e86430c721a6c4298a2d0a5e1a1c3fe87770f12212c0e681d12602252c21384cd144e11f40ca881b146a36443018a2507ca3d42429c1d910971a6415e8a370c7231da3a0c74f1dad0af634c93a90cee)) (q (ReplayFast.packedGroup 6 0x440c27e41338a7e010402c843d0265160e2f08d328267178c2898c2f057a04ca29fc05900ca16bc29f8ad103b2160c56f85d91435160e6178059008216bc29f8ad103b20af4167843d0a2e2a5c2f291dc8a7f144c33b852f098a1ad455c84d10616115c4b581d1142904ce3f787bf0f1620cc099450b8bb2472221ec603078a1b942ab820d0c9a0f6e13b852682672a640998aba859f180c82586b10c9e193433f84fb11da4c1a0cdc8730f610446301852f0f621704825864f0cfe4c1c47693308083066c5578aa90bb60f6c088806500b2137461782bd087a2a9c28787ef0f7e0b3c5568f93198a01042ed90690486243459742cf954e143c55782bd078a2aac63583571f160b3c408853f0c7110f60cd8aaf1552176c08880590cee14bc67786b50bce1344185896503a20b5a167c3c51d9a3e2a0cdc11100ca066c1678ae115ae35043e142cf985e016408883db07aa01940cd85df059e076450d42cf8a260af4350872d0f6a1d1c45188a720d21fa42f384051f3e419c1858ab70662115c0ea81cf227610d40ca877f04b209943b5419b87b6044402c852f19de179c26284d1059e10f44b88abd0a26074408787050f1a1e443e78709033605f427e83b3078a3f44577447f878a13f221ec11100b20b3c61785130bb619dc29786b5061633bc2f382bd119a109c98081cd20450b3e26884c5057a2b8455c896b0bbe0b3a1edc111185e0f6c21e8aaf153a241c44f851108fe2b5c15e8d411e5911fe54e84c5157a04cc3c687c119b62ba221ec43d088b144c28a8a90887b0f6c2ed8059185e0af421e852f0f6a1f9422283db00b210f4297853d0a2e30bc15e85db0fde1e2c3da87af08fe17f454a447f8266213455b444595223834553443d822230bc5f5830b057a381a1edc111185e2aa415e8a970a22227c57087b50fca0f6c7068ad087b72a5c44f82bd098a134455c82cf12d504460328059185e044422283db15ea176c55882bd087a2b6428587b50f5e37d42ed82bd15622b6428587b50e8e11fc4ec867f0d6a0c2c0ec833088ff0af43fb8ff1051e446c78d817d04821ba427d8917157e115487b8af0887b176c55882bd0a5e144c8c987f7087a1d1c7f886610c7e1ad4185830508f20634198443d802a14bc2ed88b7057a1ed43f787f70e8e3fc423f89d90cfe1ec435a830b04fe0c7421e8c79260111fe15e828f22363c6c0be82412662245c22a8af10ada1f52229c66708ae472434387fd0f121fc42c18f8487b711fc557805907b6145c297853d157a199c56b850b1a82114a1edc06508fe2abc02c8445022230bc15e83db15ae142c34e89d70cfe1b1431f8667157a11ac4c586e909f22bbc0be83b30baa32dc3fb85e71fe21ae2362c47f155e30bc02c8065022211141ed8ad70a160af46cd469d861a350461d43db802a22cc1ed87ad13ad0f6e1ed8f210ffa1ce488d8f1b02fa0904998891708aa2bbc2b687f088ff1b1408885db00b20af423f853d0d3a2a9c551866723d111fe3628c2f0222176c23f8aa7114a272433f86b10bce143c2ed82bd0fd1229615e850f230111fe23f8665114a142c56948a58bb622b223fc5db08fd1b1602c8111088a019461786c5114a22d43328aaa916b00548e3852f0d0e1ff440387390e9e1b8c4e487ad8cfe1ec435a830b04fe0c7421e831926011b8e88d830d03220cba362c1110d3b0af428991f68c73438c8934445822230bc2228aaf15222ac428a88a4888b044415e84451e6a18e454e8af5120e227c7974639985e0af42ed869d153e18e456c469d985e3cd44524445857a111454e8af507b6227c28891c8888b044461788ff057a2a7c43c851118d62baa088c059088a2b84554811115a2177c570850b15c60af48e4869d0cce2b7c4c58ab8822301645548c2f0a262b842ef8ae3057a1fd43658110888b30bc02c8aa9152e2b84288889f057a1fd4365844515a218e62178c00888b144444f8ae315c2044615e918113a219fc72787b080cb28bc2228065185e016431c8a25144e1b14516850b022228c2362c0150cee3614297844310ea2fac3718d91098a28cc0de8a292212115c28983fb06ae373231cca270c7228b4288835f0d8a3604301899f14651b1667d87af1be918e62888cef0c0613145198a2908ae3f7a222ca2f146a01945138c2f088a176c15e8a27145a142c3da87af0fd2179c6fa8d80888b176c15e84c509a228a44a582cf88ae0b3a032ca2f00b230bc2228a37144e019451286390d8a28b42858d0a8d8b005433f8d850a5e110c36287b11b221ad41ab860b063a44241fd4639946e289c4d88639145a142c79087fd057a278a31cca3700ca289429786e31b2228cc518863902ee05b42ea8da703ba08443b8864b8ca20aca032ca2706be192c33f86c5145a14441af80650c7618f49d246c58f62180c51886c51465192e51389b10cd2148667d9114888b28bc51a85db146e289c02c8c2f057a111429089b10c9628b42858c7a8c97005433f887f0a5e1ec435a85e704fe0c2c18e82d7087a073498045218bb6289c334847f8d0e1ff415e8d2a888b28bc51b8a27116a289202ccc2f00b22a9455485091556044615e8dd680b311fc5a4811100b2111461785210c961eb45628ac311df07643e1c5e314351eb66178c930f862b4c7d0817f12da1eb4264851915751f0e22c82951692) (q (ReplayFast.packedGroup 6 0x5f41208069153a34ac48b806480d33ffc3fe82bd00d1140639c82bd15522b844e887f326ce34ac0be82410a02245c62148c1857a01a44eb485f80820af457289db15ee2acc33485db243121160208a2f144e28d451c85db0a264c9a3aec7f71fe21fca372c0410a821d742bf80410a8230bc15e86e50ffa1ce43da88450bb6217c51a8a631595217e4eb89b1139a464a422cc2f15522b8463e8a2e8ebb30bc15e8ab115c62bd44ec8a37159a144c2ed8cf88dcb1a1c7ff866913b515fe2898509154915067cd830d251a276a29fc243143514ee8d2824c8a0719748de42d5a1a205aa020c0410b5e19dc28182d508ca150467884cf05ea0a54260914f022e05145d642d58b5e010416a850315462b5426784c10afe178c32e82bd0a7614fc372457f8cee180c8d885271b020c7418d899e8a77197415e8a2d129614ec422450380820b542d786770a06429456a8aa3099e1504678875d0cba15fc21e85e3194e1b922bfc2d50b5e19dc55180410a0615045158ad50bc6133c85281491b0a119432e82bd03ca15fc27f932510be1964151853f118128ae3b886030a4e0c7c056827124d618ba3aec149145a26c44a58a29042a076c0928de50eba37ba281caa315aa140c32e85e3194e2b4c5618a93139d140e32e82bd145a26c451585e3042a140c350871b1e2628c256ac04105aa16bc5178aa315a22b544e884cf12d6076c199874d0f660bd40f28fbb1c9a145c3148d8095ab0c3419687490e662b269b08adc954716bc26580408a8315045f581c308712a062a4877094370ed422e817f190a13b250ac1d90665258e2668972908b178c81c44eb8a4e13ac358433fa6c61aca16ac0410b660b54597833f0cba132c15e88451a822b5c2f18a14908b132c26782bd108a25a40e88b9a908b07642878844918325a455b89cf03a24682422c5db0cba33647f79022867f2b842ef80410b66132c56881d9165e0b5460a850f18ce2b8216bc11b11f50b5616a82f505aa0bcc16b84d9108a2304422865d067e2bd456c85db194d0cfe020868d100e1d3c19f85db1a820cca19fc68d0ffa1f4432e82bd253a4c4c9d3850f158625a44c5853d110a0cfc56a83b3061615b478b85b89183197415e8a35146e14ec63d484595c62b443bbc68d03b2403a16bc2d50082133402084bf0cfe211446085e30cba12fc33f8aa30a12145416b897312c6259c346852f08ca01643d887fd110a25bc2f38d6e85af074416b830b0d6a1acc29785e70eee2b2a16bc1d11502286c56687b10bce0b5a551c2bd253a1ed44b98abf0e8e0744197830b0d6a145c2978acd08ba33f2460c65d057a28d451b894b18f60cfc553830b1e8121165718ab912d6199c34ec1d118ed0b5634882d5057a22b432e869d198a4a7429d88450d1a1ff439c8370915b28bc56889d1061a076455148458a1e273a29dc50f14590dc6186911b03222a0216ac2d50082133459784df0cba178c25f84cd115a3174460852f0a762a9c4e68187061a21142f38e211592090411485cd0b960a7c04786530afa0ab4085837100612b2618682bd1c420cb4121874726262b2262ec4bf0ace109c62e8465110a0fac4554c5d954e2734147830d228a2bd455e8c9b12e1211665b884515e9273628489cc954f142451548ad857a1fbc94e8733146e25cc55f89d918ba340226fca2f15c625ac26f89d085ab010445684cb0982133c553865d0a024e9c15e8c930a2e0b5463c830d146a28947518a2c99272fac1858c79857a3d1216ac2d513ad22b60208c9305f6130c2808c790cba33149a28687115a1ff440387390e9e145451286e3138d331615e8ad918ba34ca65bd3450d0e200c365906d146a25c426f89d6992748440204c79857a2b8c6378a9698d7159c227877098bb28dc18689d8988701942e98ade985702b47ab4b2f80822cbc2d94c018d6e06f415c4b2f899e132c0f2489f815e02fc0f04501913e140454b4aef9e72173a2ffc5ff03cd2b1e6868df1049e37f245ec8bd07ae0f7c6214aad8a761ad216ac93b057a273c16a89c6954f28bc56889d1157225ac18681db243a340216ac1db05a91a762ed8a3515ea1a744eb4aa395c630ec4e84a1b95022bd250ad1dd1fde34ca509c0d7013127d604985d0933f152405792bf10e5005600a901090a300544284965802a30aa486c0151d5d241e00a8e7e91ff005462e48ef802a284a45ac0151f651bfe00a86fe8597005416548a7802a4a3a25cc0150971229600a8fd8914700548b04009802a0022439c0151aed213600a9110901b00547eb47d5802a44823e1c015257511b600a846c8f5b0054936429b802a0a6a3c8c01522111c2600a8f6c8dd300547a140c3802a030a018c01500611b1600a8f1e8d731f443e445838af64192280c5e10bb62a72099c3331e3a07348e940658baa176c57740598a5e451a020c5af0cee010402c8065155204cc235853d098a150c8338beb154e2ab42f386b90a1e32dc1d985008267019455485af0082016461782bd02662ab436285d5154e14fe28781d91e5904ce33b82bd022210f42938aa715220c2c2c1406580b241fc29f8065008201642d781330d8a23bc372cad50e7a2b4a362c0150cee361429786b510ea1ae4998863908e211cc2218d9119d205cc0de91090d220fec40693eb06f91ae60e1818308e615fa31cc52f2662) (ReplayFast.packedGroup 6 0x201c3a7856d14f21b8e186832c8adb0dc437180b90bc61e7c26685130ad91b8e3348687100e1d3c1b886e3142a2efa371c6690d0e201c3a787fd0e72178c3cf86e30a1e29c23cfc6690d0e1ff410a879e8adb19a434388070e9e357a1b8c56d0172130c263866906e123767f38c9c8d3b15bc2f885a28adb1a742b685130cd21a1c40187cd0ffa1ce446e8c67149237d45134a5f992a1c121b8c6870ffa1ce434e837127211a76334869c8bab195414c82970b2e0dac1b980308adb02e426680b9023615b42ea8aad25f60dbc10b87f1843200522eac5d90d2a46043348687100e1d3c3fe87390cb637949c986e3147d15b605c811b0ada176434a918111ba33ea2b6c6690d0e1ff434a865b0baa15b46e9918106ae45942468a5f08aa1fc2645c4cd01711a762ec869c86d30dbc5568369191612326ebc6951bad25161b587ac9287119494984388d3b1a548e440b992861a7405c89448d3b250c3348687100e1d3c34e832d061a256a6afc32d061a294264cc36b2529250e32d86951abe02e434687fd100e1c943a785d906660ca494e894319324e4c0cc893d04ba08445564d5f9abe383634285b09c03143c4aa4d5f8cd21a1c403874f0ffa1ce434a865b1c024e4c34e85d9066623e48c08d5f039a25342848d910a5e254a700c6690d0e1ff432d87390d2a1a742ec88f9270a255234ec6690d3937f6158848c9bf70db43d64df58ade37c6113838d0b4937be32786b49bd3089c7224c95992a446a6f2c50f2539319e47c8a4e8a231794288835918cd375e2ec9384955b455497d8aad03f532560c68c949b9b0b248bc4db78cce41d26d3d173243d125e33684969afb07f46be48df819a237a63ec65118f9336e2ed8cda9b37110c1fd42c98cfa0b22572c04115c9361632d901a85bb0b7483c436988ce0da2124c5f10491081e28a820698d3174c6344d7d80364ad26bbc2952549088e33882229337266c2ea89989adf0e641f94a6394560f3405f915114c531f632b8c7d26610dfe810805306fd122632c902109124c3a6b5c5e31379357e199832d03a2001a6a0c3571f25349e2878b5894d714245354d138a124e2a1fac45107e93436289850913d5342e1969207251534066958b7099fb142428a8b1688f3196c23c921899f7143c5364c7b8a2a31ea67cc5130a2a2bee2848afa99df144c2878b569607144c28a8b02960b144c5824a078a1e281a674c51513c12dfe289850f16b52c1628a8b049433303c3828b7c937f26fc50c485b9a4e344c42d8e1a953b144c54e42918522146c5bf4cd99a562daa662c9e7061a291a65bc50f0a2a277a64dc5130a2a2c2264cc513127d324e289850f13d931660bf8c5893bb144c28a89dc991b143c2898b54989f19346274c8b88d21ba250dc28f14352a6e2ec85e51535321628a8509163131f629790910d6931ee2848b1298f311bc3744c758d321a545434c679e5e3176321847a938f0a3c29f48dd848623722c9c593138d313e329852f21421ec2622c31d2799310e07e811e98770c6c30591189867241c27c4acb9ad2145c9a04aad8aee2ab2142c0ab05090aee32686550ca62eb407c8145017a071c565413d85b604f415d4b2f913e159a573c5310acd2b862ec8ae695ab15d493142619e720982302c60523512b2e2bc822f00192b0e0ec926495671ba42bb846c955b15e43ae4aa9815e02fc0f34aa78cfe0c745564aa58bae0ed46b54aa3805e007410d4a9d8a2a2bfa548c4630979298e21c841d145528ce10685cc945711949b749cd815643524e4c4890cb1271e24286589363119432c499fa2e2207a4b1c17702c60bb23aec11d0eb91e9e1f987a707ed11e60878478918303ec0c448ad8d32278a42fc1df001121162f28c328ebb045c01845a7853a4bd226fc0f905d912ee7f492aa88a7313c548406580ca2b8c2f1804115f228dc32e89d9057a137c2298acd0eba2ac2229c5130cba0c5c7a240658082150403284530976169c7ff88ad0ffa1fec40387390dca1d3c99f817f220e2b0a2d3c453008215042d38fff0ffa1ce499f87fb0dca322c0e8817f099a259a2d3c4cd108912ee020885f099a12ea229c04113b626c47b381d103b224ec26689ce80cb01042a080650b4e114c449885e915b3234516485f988a2b6a229c5a70082150442f845311271b247ff44538cb6010415e8a3915ca2acc2898453098e2b0242fc54109763ffc403874f2012211664c894a897712ec4ba45a7808215044ed89d11362272433182bf0a263d9c28b85a7039a07642f089cf1b22271a034cab50a36148c55b406580820af4032806915f22b8c57a89d9146e19742ed84df159a1d76372875d0fed1cc6092828f062e1cc47d1475d93b2143c56c852103a2258a372c3171e4a3fc437287e08e631cc47ca87390dcb145c280933e8a43224c39b85170a0305f421c44df82fe14243ae40698082150403486690a02019434387fd100e1d3c26f92070e724cfc57b9193032230ea26fc4df099a22b2034c0410a82275c03489da8a0301940208a2f146a176c51c89b1057a15048c087eb057e145455385eb0a2e28942329147146501a663a89d280cb30bc020806515f22ac45718af513b228dc2ed851326f217b457540658dca211442f8fff0ffa140403289c9155e37ec55540659ffe1ff439c8663057a148446087f326ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8443e862f0c9a4b24983443f8c06110c21f8df1260e193429393770d6137c67c08f8f017a1524825472190fa1c846f84f3b9036183c32c802f1ed51eae3d587f68c1f206c0188b670b92183c2e748a38cfe1b1400a88a3026a3cec175831d030d33368da8ccd25393d5e2128bf89df73bec6f24f518a2644327a1cb4908fa2d345278f9916ad1b0628986c09e8346fc553852f02660c6c8878c869e7f446c48b8f1a94d74544873844f260113ae301867d0a8613aa43ec60309d50166297805910fa37ba011c0b9264e2fd40118e1b14d60d5c42b4e3ba76638ea48bc24102fa245a79ad26f1bc53c362f28b2a89632ca44d18bd91e1a1a4c2584f119e222cf459086931a653cbe57885f115d53cb6287899c9e3f2bc454f83b515992d062ba820f16810c8e94d91d70e8e179c39c832326113c762f392369e332dbc52988f913e1018e6fa89b700c64962693cd2719353b5e2458ed69e2f3f5483985c8846b030411a4f1193ca0c4c59e4f0f884a1542786ca0f06262f62409c81302a230f277dc02b271929ae2848ef714d60c345024ef78626405a77ac9a316c62e9c3108a7c97eb2fd44d94eef972e26bc0928a229467381c4d6457b9faa28cc017857a9daf29644504dfb86ea37ea03bc07700a63a841a2856706f205bc1de852b09ad3b3694285669d9307444a649b386260c444d94eb5848629f26bdcd7b091925161b9894498e32aa46384d938a8226dc6c989be9cff39fc5224d239912348c72a4eaf81ce030a751ceb51d02093c6b04e7f93ca23e459b4e5f96de2da42f88b7497af2dbc1218a5293ab1fd44ea8d950f8247ea375c6eb17ad38ee53b830d1419389e05680af0c2d15ee2bd8d0a936f26dc9d54bc18d263f72148c29117812a5e2f18e268793178c2f28a9686ab0f241aa4dd396e617ac5ba4d8d9b1a374c5b14e278bca2bfa70dc5131be93856289850916a137d69d68311062626d26f8c64d1a15302e34986991816024c5234de58b9e2bec2e44dd386b20d745944d8d86b60d74583442f9e2210ba6c5c0750f86478a4bfc65d0cbe25fa6bdc653273a1b126afc1d91339349e18989dc9a470e9472b4d11948a27945ca8b1a999f1eb43758cce997b197465e4a3382d6484c7ea80c1146528265048c889a1749cc2e4421f8f8649cc10f4cfb889a049a668c60d0d6d29ee34b869914d1268653d89a0999f19545eb87ac999b1a5c34c8a60998f2f2c28e8b90996706d471d46118a2618425ebc3c30b9d00864d38b6900422eba5c6c69914fd0a461488bb10a322e325e0c29117912e965b98bb9151a26b47d08bcc96c3177c2f18bd69343177c2f189a094f7177c2f18bc114f62d847d08ba4849319bc113824887eb022404780a7016a0fd2654c5950b5d259e4b389750a3625a2645c4a70cb121de24588769907024c944485b90b621a263bc673044e31da53cc05514f131e6654906518f12e066418b81074a0ea477d4c839dee33341d38ef498ef0ed41244c678b3e21a41d28d1b0002319c0c78d7a822703ac0894c7587520e9c7644c679b160e946c64c63805a0df2217caf5153e10bc56c47f1842e16543f84bcf8af2165a42dcd11046e216a5c7c51513c52e0666783a319a12de6102932d26112d967dc8acc961b2c3464e44e1931a265429189ae856f0adc2704b4180ea1f0c84b4b2da61216ba586ce97074e3a6a002c0050b952bee13c82469163014c62148a180a60df244bc8b1112e21fc44388a09413282472d4af38b2a29e255ac2371c4e063c69a4a8b9d4e348c7614a879d763ae41d28cae94f346e41be4a59805a007408f4763a1a23dd4874406980d22ad43b18ada806700d40198000943f32cc1d18cb4856f149452c4127824e287c6418cc684db0adc1364a65a22646346c04a5fa6564cec35a4a5998c62bda51ec42b167509b65c08bcf0a4609b215bcb79056e09b250fd25107463302504c3a91ca920a632e8828940f48b477745858cbe1fd43e0835d0b0a19146ca44e189c22bca4f4c84d053648124e0d36907a61c4444f8d908eef4e4c57d46c18a122d4a288c5150a1228f21b8c51514810ca6553867f0a5e1ec4643841f079a18e40168182826719fc3d840b9817204cc194861d143e3ffc403874f20122702194c13301721ddc50440b981720ca426383710a2204cc289869f13d226d43338687048631dc3fe819910691446645832986520dc4288813301720da4649456d8a1227ea194c13306e20ca45034511826632dc1b8c6950bb24a72054c0a9056504ce05c83710ada04cc28886690d0e201c3a783690a26357a288c13314f20dc405c84cd160504ce1b886690d0e201c3a78d0b01720dc42b68a790a2229641b486690d0e201c3a788030d961ffc32d84c70d821fbc0998c748d8319a434387fd0f121ce42ef86c1150e297c5c74a59817215b428883690cd21a1c403874f0ffa1e743c48a7906e2110c26392071abe0cb4199830d039a29646c884570e0a145c5459301031a13a453241338266345a288c6690d0e201c3a78511065a0c3452145118cd21a1c3ff865b0fde190405c837114f21334334868710061f343fe8789098e0af45a08511161a37c45964b41968237c45b24bbf8a26349a53cc3710cd21a1c403874f14f21b8c5384a798cd234723cfc74f14290da697d811b06d115b61b886690d0e) (ReplayFast.packedGroup 6 0x31fa388cd3d156a30fa0ebc14b0e42045408d81190e22075c62782b11aea29ac24441d7817209cc7c98e7d1f66197c29c81d7138e359c62c41d783ae1fd2390c14b0e420ac455684d68e4310fc0a5810d1d061c4439087f10a5e135c07f811d056221dc6ba47f1817232e46b38b9511a21b7496687f104862f523f8cd490fe23ab2468cebd1a9e1fc61da82888e433a0c08688d1050602e47c98e7d1972271c6a78c1d0512141c4a34711829615d42d88111059e4c1c6f5904b269e0ac403a443f855a052a147c1d917850a260498b1a83af1b2c0eb861f048617a4541422581ba2e0c77a41d78e521f3c12c81d71f41052e2d7814b09a616c414482b30432085c0a587f106d20a3c7dc80b9110e089400a428fa362165400a414b8b5e0a2415987f1042e08642d8814b08860a3c4a1843f0e424c0221fc43f0e21250e221802d068a366c7f390571d990a3e2ca93688297052c8e3852f0dfe044427d84f9225a35c401690e5030605ec0558fda82971334416814b0172359c70a828e8e4341642ca83fa887f15d421f414b899a085c30185750e424c240168863181a412c05680bd25963f6c0a5856302f50a2614485ae82f305e442d42fd94261ee431742cf8c0642d42e4864d07b50a263f8828914360bf43f88289143616c466884d31436459496e817702f247bc15582cf128605f46b887b79a22076444285170bfa40d43db4d1194162f1c8c78a74859f180c167914904ce2de442d4cd18172180c984820522922264167817702f20aac133885a981b3e0497482469707197c05c8f931c82399c0ec8f8f1e89286e2d88111143616bc2218c4f0a5e0aac2cb86271d42066a50dc17726010f1e05e8246851316bc2d887f105120f1c05c8a1b06d229ee68b8fb30cbe14e42ec8a7b194e2a4e5cf8a0b15262f1a53dca6914b629d428c90d68a7314e45444a1b85121fc42d883c70172381473e8d670c3a0aac97482311f662f5432f8539194e090c5cf8a0b1706286c590461d844a445c108882d01722f5429c904504861c8c3cd8ff11cfe3c6c92f8a0b23aa27da112c0b906ae089405c861c844b29a45228a5b151229d41128a368c3b14e41218e21141627644f289f7044a280a29ccd1114390f1e30183c700ea4c248a4834519a20bf61b484d2851316c43f88fd105120da422182ab05fa05dc6c88539077a30341ab8373012a035c2c7862f0d5a196422a8e1514f63ecc93b861c981b165c60693688c3b18746888a8885fb110c3018575259601d48a4862f04663e5c1f790f10e1e3eea144c7f10b623f4414484cd1c2a0bf262cc8f9105a0a3a47cd2e9256e14fe118828f9f662f5462c828f1a2223e48c1853e98b327644f28a03143a0d6462c4d11976a2a4c5ee4bd59506270c5348a451512089c1da80931d1e284c6a242fd94f639f47d9865f1b921fd4350880f1e8a1ca439f878f1a222f5473f8df10ade31ac0498f3d146e0bf412c4fd18172180c2ba9309040a0a2422182ab259618bc03a8f970e1e23148788fbb830e216a144c60322924c242ba8deb20964d3c1444d119a222a227d9cb5113e22da45498a5299a337ac66847f19f661fc27dcc59522c93ece0458089014e02c40f082fb15093e8e7ce85e50bb214a458b4fa181262cc26f8c63f0a7e19c433989f6878f180c10b857526123e841e38df08fe3135c3f885ae9f431c8421fc43f260e4b2c7c047f185f61fc41594e59876a3962688c61d232a2ed25caca890c3a26ac5ca8bb4997334444bc4c758bbe1fa250fccb918ea287a7cdc6970d32254a7b8c51316dd3bd652989f117ae3882622d2e315f1300633f8c448e231c441e98d91018218246004ba5850e165a5b0c115023214bc8e3816d109a159c2cb83eb22724dba010cd8516c229ec70a8ba51dea00848bf87ee965f0f4c3888b2e9b7f19543d683730b2d18865448bb516de18844d543db9ee20f6c293460ba03a42f429a860b063e06f46c849479cce251c7034acb959636fa7ccc8750c293dae28a8b309b1b4dbc1e68fcd017e454427d4b45968a2da41c68ab090f3363443c4eb58cba4122625cc4b17b135d6858859701162132535c64f0c9a165c9b78f6f0f8514fe29f8a828a4f180c7b5852691a314bc53584fb0c9e23425eaca83175e465450b448189022da2319cb2716522f5453e8ba71a3605fc1da86329a373ad45ea4c6b9e323f245c889f711f2296a29fcb8b175e14fc59840e381c62db2531c3550061240e5318b67145523462978c6a910f24b444688d1110e240a635cf9518d5341e0498b068003346c6ba80009873024c0008c3902a2341a7cac56122d1271e5f18b3b14422e4c6428bb9138e2a327c9c6990d2a2a22658ccb10acd3dc62728f710d650cfe18f833e9f1f29d41868a0a928f07444a34f7b8cb2483c9c64f6d830e070c0e286b49bd73e3c13b831f005e37aa4a3c95f061a251a306c5e50bbe2cea1e3c3c70c1a17227b5d0a70d612c063bb866516011dde32d91c90d0e2c0c28987770ff90a1e81082869e87195c32891e3068a31f41e5934f017e1dc2668c3cb269e33423eacaa70fa9367e04a80d71e6926a632d93272392199459989a915da367c5e44c87883e321a31ec65b101e4724383878f0c7a19947a1400da72e00321aac90706a93c362f18f0c8dd7206c375803090fb05b42b347218c06)) (q (ReplayFast.packedGroup 6 0x1a0c96e911706ea00c424291a4841316bc010868304120d4e67c8ba502764ba41a980b90a7d0c0609d92e90499082690882b2827715d45d240218042052c18085b1131e04ec1f082f3098630ec14a8c010cfe35dc9738f3924122eb410488fb08d64c1c5c484eb0a4e111c3d345278296008417985b10602130c1f0898f1aee4b9c61d82951802482409d867f175a23ec79c8209260e11ac26384eb021a11545938d851692345c293863319fe1fd46e88b688a4f2d2468b863c89d711ac09d848f25d22f3c223854b072a3f9c7fc90c11d76393475f8dff11be32ba1a0c16d1b210c062d7814b004216c461d84eb23460d04180814b0cfe0a5417982ed02ba134c2c9916486030d040a582950b6213ac10b82190cfe00841798c3b2346169c3b1814b0cfe16c414a802105e6300461d89c7219208642d3821706020bb40ae816709a60bcc14a8217043219fc1b488a30b26029c67d8896868313ac158814b00420bcc14a867f0b624ee46008c3b09d6468c2d381830432085c1808963068214bc1edcd910c710d06010814b0cfe0a5417985b1187613ac8d189630b4e30040c183411fd62a121a0c67f052a0bcc4b193b905d23004658834107b513ae0a5802111f6046c2698021029623ec08d85b11876149c11784eb16c24ba2293c14b00420bcc14a88fb0cfe057417644eb91f6046c33f84eb0e861acc93488b91f7913ae17982951de22eb445c92a2863b082442680b3045d0c66426890c86034e2430742d18432165a010c301029619fc18c831d05a208440fe91a31f8649a405980bd187642f4885853d030e008414a8ab308da04fc813914c85a3052c18e8319060216c461d822f0fba453c16890bd09b50c7618c8301029619fc14a9205041249a4305431986320ac418e83190b62136c180901d055a423c3149234863b16bc0a58301063a41fc68b8319023a045c14a92050b622ab442688c9110d0c760a583010b620c6433f82950b0646c418e8a1b0b5d0cae2f188c0863b0a54902857d0eb90c662d78ab509b60c040a5909506320c042d8901d0c06052c55a831d1a2e472c45f8526863316bc180814b20fe16c44c78c3b0a8a2ad418c84db203a14d422186031b221e441ca4319956a136c0a5830120fe16c42758ab50a8a453c33f901d217a14d42f3830b05a62e0c2248567039a268494b859708aa0d5c18c82730c422e543a3832a972b1e243e8847b160e2d445eb8f36970714d40f08cb0863342f4185853508920c642b349a18ca637349774021934200845a48ccc863b0a54559846d0cfe453409f8187063a0bc255ac3010296118c14a9205091a163c2d74a97948a0ed45344a7b8abe18ba180c30109ad286e2ba88b100e919f69c486e900e90c0626c8301022e052c5538145090e19fc14a82ad17590f6e357862e86030c041ed84d7029619fc14a84690b5e16c410b8c3b045e19f2461cd17110f230c94e888686030f6c18085ae879b4c949c68183017e0f324e3c6750a920a0405a88728dfb026c04c8019228519f615592aa8ceb02ac77c43db87b616ba305d2a30d65149e44388c9253910fe1c68e2a87b7052c14a867f0cb2163c2c8911709ad0c063298597090a135a177c2ef1969095e12b918906590a2608a8119006109de026828a8297052c33e82770a7a1ad43b881c307c509de13b814b0512130c26380b91f6619d47028d17087e176432f8c968513052c83f89c70b62052c33e827701723ecc144860b03ca19d429380b91c2a0bec7b683db0601149e17d895f152e076408782310fba361a144c2770172345c17d85b1029619f47b6898f079e0a240f2867514f60f6c73e8a1a851309dc0a585b1131e0f3c05c82fb0cfa407485e853520de4cb4055852701723db41ed8099087e090c7568e2d1a923ac427182888a4f291454189c314d22a2411383b51d3109de2d8814b0cfa149c37e860304ee2cb24e3c14b20fe271a549cd3314e9271e0a584630cfa4c442d88f6d097e0bec0f283db152602e44e38675152e0c060f281d91c3a392c60a817f05fe0c046948bb4952f2a0c4e181d91bd12a4e3018b2c94f729145348a8903b2396250dc1e503b238747258c1505fe34ca4e3d07f1c09251e5e18a0f233a2e9a4a1c5150a122c6a468c6530dfe165a460c21519791cde17d92348ceb2a4c53a42cd83b21cda112c22513ee19c450b42258ce619d45c5414b8b5e052c11282a505320a5c32a86510cae165c1b9836b0f861eb47ba85b1011602c48e584ff150108960a582a51182052c14c86550cae0b3446882250b2e14e49c688f9868a35c2112c8d101720892468c0b90caa165c6fd91c1110d0b3616685b091832304152814a9183052c63e8655118202e444385971bf6473447c48c18caa3d0c03a47f1a71237ec03a472181262c3a388ca970d0e1ff43c487050bc6179458541d7842a29f20a5c14b03ad1ab643b859683af075c2694539817229ea21fc0b90a710b3e1588aac8297052c0eb811b09b1075e2d7814b0e42046408d811503ae0ac45b082cf0b62110c8e5887d109a0ef45d290c10d5a18ba167c14b087e075c39082b116c2230408a811b023204349c48f3b00ea19841ab8b790b622d042218603059e0904317887d07660fbc87885170e2238547d9848320d61e1c7f8925e8e231a1c403874f06661c440c78e29156a) (q (ReplayFast.packedGroup 6 0x20c43f585170bce10e41839308879b17941c5cec906650dee188851086034524151862f257e46a204dc06305ae026c556830100c60b5c55686850042026c59c8dcf097e2c8c4d443018d0a00846e78fd316721a1c403874f06024a721afcb392539026e0318aad0aea0a54902809a860b3ce491a409b8d0a00847e98687100e1d3c04d83018a2a0b1c199409b8d0a00847e98687100e1d3c18086850042196c403874f0ffa1df404d430186661794163c1d112f50a8e3138f4922910a7e0e6833280c71a1408c8023017201d41ab8aad0042018c14f8fff100e1d3c15187fb1e4a1ff43c480b90aea14a416387eb0bce155c80489b8858f14a405c8e1b08f611548ab9016854740244da429f80c6075e7ff88070e9e481a031c6850232008c55680b900ea0d5c031802103ae27cc34687fd100e1e243a78529066628140ec84ef1419075e342811900462ab405c807506ae018c2da86690d0e1ff440187fb100e1e243e6872f0e9e008455681d7091e144c23d84830c8a1924078810f0b62186c19689bf0a82089c2d185a5058e09ac1c5907b0de9075e6fa832c80c71a1401090150d0e201c3a786850042018c1964119a71202e2011c0230232075a147cfff0ff6198c349830123920a7c15185e513c1075e010828f1ffe075c364430198f60dc454e86e519d10a8e36785e516490a7e2f28a40851f0a3c59184bf19350a3e14786991e1a472431d866913ce27d4508428f9e1a29fc4e28a4713ea19a432091c882330464011828f0172075c3f582bf0bce145c984807525d230340bc8f83017a11ac29e428f81722de403a80210642008c26182fb243603d40ebc9b30bca2fd208cc0210232326c32d80b9113201d41ab8b7903ae1a6414789e70126081c2f283b30d42425c39683e4851f19a434388070e9e1b8a0ebc9c5148e1794049918117fe300c603823721e22fa20a3c1831509046601184c301721fc403a887706f5026e6c489608047026c08c828f0046051c139802124b248846e08d8523be3fb42f3881d0a2e0c841398d85244200846e086a10e7e0a341bb887906023b8c1518dc503ae0c140c9818d1ac21ea4730428f8232051c04d8023051a00841478df3099a0a7a147c02124b248848ef8dc1053e13341af865d141e29f44a3828f0a410d7e350881d15261cfc28b8b7b0a020c1214fd2590642488417d8c271cf20854258424da592476208cc09b06be09340a391df00460a6414b86550ca2195c08c80210642496432a82730b2e47bc1e682970462477c6e086a1101e3fb439f878f053e39fc6358f2e853f19542cb8299052e194432b8d8b00920a7c07a43cd8cbe341c6044119804249641908e7d0b2e362c5bc811900920f346d18c57046e365a1e6ce7d0bca27945988a45079a06348c7435f89ae093601186551bf6165a0a3c0210136008c14c8b3d012609345ec8209028e2dd41af832124b234dc8f78e80828f00845ec865d167a17946e0814724b213346998bd0828f051c2758e830dfa47bc8b28446849b026c0108023052e195459e809314460c8492c859704622f848f782271a7d026e2d780230136008414c82970cae02e403a8357049a0d5c05c80630fd60afc2f38517261205e460680bd0a7b060c27d424da02a1a1c3fe87fb0e721e243978c9b049a120c4578a5d192a27e2126cb6b14aa4d844f940f5a5d639e204dc7f10171008e01080230056006404d80f50a7e09348239259064221e475192c90a7909360108023003214fc07a82731b820c8492c8545005a00ac6b186530aea09346b88e7d00424964190827301360de42a58b3d16ea2be41ac8ea28a97089492c854b09f2145c7d2881d103e197c39c8f188a9749646e08fb30cbe3d122a2c2830c1a30847a2453f8b5e008c05c80f51f0601d21bdc2fb056503d60118019013600b4010811708d20acc24682fb099a05a41bd810b02fa14fc07a86830cb215d46b887b70c3914fe01080b90aea496a29ec37710f23b1229cc65b0d0e1ff43c487b50d32190c23e8a5489d72cf4777820909d5149e847923489ef0a0c91a44eb81263422223ca8f177a3bbc104817f1bbd0dfe10a8e7886030ddc43c8e80841308545ec4179a612452412380c1235103d692c8321050618346108d5101263c42011c0f500421a0c104817906020dfc011802124b20c8415688791db1008e010901506423a0c086802318160ab473c84472392085454e44478d3e1c421a9ce891cde08dc656431999362c1473a8b0286030084341820901ea05e418092e90632007402988d11b190c06010868301ea15d4244807482f304744d8881b120503d607a85ae804726f46b589bf1bea05e4011835f198905e64de8d6b137e26dc6fa8d270c6903d610482b306020084190868306a602e473e827324b203d497483190462093400e8d71271a1154468835723de02e492c8dcf06420bec0bc81830e1e3aa46ca8bd682f305dc0bc40f5850603d46758ec686a700841598683113215d432c85b125d2342c38584f706a50f3659e89e5064629121a9c32105f605dc6c98d1886030084341916513621194810938d079a3dec2e38b2c841316bc10480210d060d4c08e884d1392165a104c5af041200843418301027614e2180c2090b620c0496e911706ea00c477686dd16f24ae430e43018b5e008434183010042) (ReplayFast.packedGroup 6 0x372c2c5442f885e2f3451e8af48b8f451c2ab812b266627340e288508b7f31145f045b9961e0e3459845a5998e2f922d1c11f229d160e1e28f8b23f2379400d8fc08afb179c679456da4d246bc317455d9f860bb2192c0bd017e1862131c32504c5152e7ab85c88a8b0f0c018447988f232cc6f04479835a06c4707442382fe3cca1c5c5810d0a16ba1b8c51b0bf90b1e2f1850f1181052e287856c813f14242878b9c80471a14006814b058e008c58f81d900422cac7b38a40804700340a582c70d0a008459580231ffe201c3a7809f153a0b5c4bb81d125360dc204fc2c7001a052c34280211656008c7ff88070e9e027c57f82d71b1225da04fc2c7001a052c34280211656008c7ff87fd0f12027c585870519ea043447d8976813f008c163800d02961a140108b2b0cc6131c04f89770d162c4a163c515001a052c34280210bca0e2c9938b870cce0b1c8e4438b829600342f28423071612fc6f344238296003454e838b8d0a008499387410716131c6c489a480471a140108321001a052c4de8023259e4b5a1c5d3270e8228545e242c78d262e32147c6032039052e147814b05ae1a14010854b07160b1c21183330c7631421c5c5e3051e052c16b854b1ffe201c3a787fd0e4a4c9c1c591f31ecd0a3e1478d530bc61512147c54b0bc61a14010828f1612326c52386990d1211e458884c712f50a3e7ff9327100e144c3a790091475052e2a5828f0afa19a434388070e9e1a140a592070ab915f6342814b13ce32dc4ee8fff099a201c4d9931b12790a3e34280210a960a3c2aec8d30d0a008a147d327001a0a3a2a5c5150bc2151610a91b48a7f090492e453d9a82459229cc48f1b6d1446268802089d71a54552413d80b6157209ac135027912c6068880888f74e64433445b835a3a12223c0c10ecd10a62f69186851f178c14743cd8f8630ca1bdc13f17590d7e2f28b18857f4e2403a8ad5057d0d062ba85cf0c0a4c22031c78900c5027e3409085013d0c76060873486330e3417743018ca6436215fc37506da27a2116c49f0acd077e90284d883233efc0c84005845a00120d9c603261105564db8541071a26fa04dc1dd03be12e203bc3c50aae2fe471384192449018e62e87b480af121425f925a801b1a14010806300ae00342cb85b111f6045425a809b06020afc03b8fff100e1d3c0aa839b06160cb20aac68506ae16c408681550a2e0d042694191a1e2401487741559ffe1ff43c489251ffe200c3e6866317e229445248a271b4a293a03bc68500420afc031805705e623ec25a8115001a165c2d8830106ae043404d8295063a0d5c0868fd306be3f4c90f8dcf06d60f5430d8357021a1a142a98d9f2396110c43e83f7006210a41de852d0a620ecc03b937119761a1c3fe87890fa20c6434f8d0119b215bc2dc85bf0bce0214120862f041e23bc8198155018a31cc0d98687100e1d3c3fe87d10f12373c18c869f1a02336422d83330ade16e413585f30d8e064471c43198a72120c2ec8b70857f018c02b88fb096a04543428021001a165c2d88301057e4b2c18c837b079a0f841cd8f3906164c7c98443cd8d0a026c269437b85e61a14010887d0a2e4bb40ae81f305ce179c79c93088633018c02b8685004200342d8859711f612d408a8301057e4b2c1ab810d01360c6418ec4c7252e115434688e1100e1d3c18e435f8d0e1ff440387890e9e249418eca1516bd0c6634280211fa60434179815d09a621f428b842925da0b9c1318f392666425c36083b3222a1e243ce8a19168e38445a9430186ae018c04d82950d0a00847b78489043e19845358dcf06023ffc366847a8603373c180429fa57e18ba02bc685053e015c2d880750b2e15dc04d8021063a136c6cd84431382367c00c908680af0dec031809b053e01d4342859706be0c647ff87fd0f12198c2bb80211b9e136c6b890eb0eee3e8c4648a9b1f3a0d6417e8057021a303c2ec8b1680af165c03a8021229e458c8a6884d00ae4ce49d1900500f90bf604c926f05f90a7e031809b053e111c3318e0d06f63ffc3fe878909620dac3428021052a0f32258c6850042373c1ab8f8311f211ec235938c88f73e8c3bb43198d0a008418c8b35264d111e031809b053e38343428021052a0c74340902106be0f3626d83730886367c2c783f724062cba1afc6850042373c64d835e863b1a1426b430199362ce48e4429f863a15d434285b10136018c14a8301057e0dec03192971ffe201c3a7809b0d0a136c24f829f0acd0dee342809b09ad0c062d8857506010c762ba806301360a543428021063a135c9018f230d824a7218ec68500c61a7c2ba83570136008434687fd100e1e243a784d7252e115423d8d89130d0c067b78d0b049a4ae490184d6801b15e42bb82f311f612d408a8289063a003215fc3eb0c4e452204dc09b222e047408b8075155a1a142cb884d1192470446185b08137383404d8fff100e1d3c180806306da0b5c5568447264e0dec6b888850a2e0afc7ff88070e9e1a4c18883cc888f026c1808aad07cb290c183cfff100e1d3c804430180c6026c16b8aad1ffe201c3a78301264e0dec7ff88070e9e1fec79287fd0e721a4c18383cd866631bc764437b86f60cb2180cfff100e1d3c34285b1079a0f9418887eb0bce0c021f2cfff100e1d3c3fd8f250ffa1ce41e683078622)))) (q (q (ReplayFast.packedGroup 6 0x744491489d89a222cc02082f5098a258a367cf55096a01f21bfc927124a22741bf83211452249c55c865d0d9e24ba1bfca2906fe249c55c865d0d9e16bc497c24509a22adc2f18ca686ff249c55c86cf113a2b0455d89cb044e0c4c749882d06fd249e493889d15822aec618832d157a1d242d487ff125d249e44e904115811b3e36782f5157e249c4bbc2ab0019249e44e8ac11fca1b3c17a8abf0d0e1ff43de8abb10662ae2367c89d15822aec4e58927157e1b3c514489d804222744a3c2f5124d22760208021157616a444e89cb10a2089c1418e8a913b010444e894712c700842c982950cee137c0364947804201042d48283113a14440368ab7127b05b4709492f9f6a2afa30fc5e30c3d249e17c905c924b2afc55c804115823ffc3fe87bd10662aea481c5d71ad123e62ba826126ae119497448e78d0e3ffc47348ef95f20c4451b48e78cca2bb2470c0eb185100ce0198070919b2afc464cad915f228dc42bc51d104d206637f88a68f8f01e42cb8fbf21e218ba03cd06100f218ba3ccc5a900411da65758af90be22bc2305c061010e101c7f1458da1e62a12281c2f5229d071e0e3832682f307e40bc43bf975e089c50142038cc6472203bc243208a1f1c7d6405980b2282c1018a21087a288c1df83c5142e140c4f8858d141e155c84b81f911c200ac03b85f28b1b080c510843d14461a4c1df8a170ad6178c10a8eb506ba2762281c203144210f45118693077e285c42b835706de283c2b585e30a05080e30d820302520dbc4f8865f00422764511869300b2282c2ef9152840728844668a0f00b2282c1df8693119201dc101858d06ae336c50b42038bb619741df82028b1b451c28b81291f16283c2138a17207e233203bc46508d627c44fb851d1b62182c41283570f6634147c5405980b2285c2c680770ca615d48a38a0f142e163451085db0cba016451188c909de477c1df85171781163627789f700b2288c1e2844326d20fdc912804f20ae035c2b38de30a2e27642f3838d0f3220644f887bb1f1a20cc50743bf8d3e144c287850913e2282c50189d9078a016423284ef077e451c4fb8517142e0e344738a2108864da47c683f7244a0d5c50780d7042a1da42c648e7942e288c30d88e717f215d450747a98c8e14fc4934447a12e111c7c0450798221ea460244eb8a0e13aa470c5e70be2155c50e48d38cbe36b2468c39926be487c1f947e98ba61fa2466c021144523262f68a169187090c4af48c1874e3b6a002cf39000a098245fc5e518dd22e61ff83d7102d22be387915091470e8c49748978ea20e22206c6ed0eb2124c20693b51055223601c807122ce033472441bd837a06fc5f54285a2d609c414248878ac2439427d487d9f82319a23ad0e927b611d2434c6770ee11b7636e932d0c5d219e387862922d63e7a42cc01918c5214e05690aa90a33dfc9968f9e8f4f21a43d383a70b3d20c66ad8c3f074a356240ecc7f1c720e9c71a481b9ab630fc1d38d5c901f016c0308cc2901336f462a83a51b751fc6889918d0d611fae5038cc88d833adc75382ff23b5188632786208d173a5c2068e9c8c67042c429437ba59e023449b888d06f60c44754437ba09a24b208ec6330d020a542319205023a3ef41bd463d8c66014410b837b08d918ce14a82b3042e08641bd88fe88eb10842b34351968a2f5c6838d4a866337041988b9715f21ddc59e43319b82197c3fa872904ba1a843a78845161e29140918311032a0cc214fd35f073e463414f406d8b52164c33d82950566085c10c85950b221e4448686590c66169c4b18f6d08ea0d44268806d07e635b4542406d80da112a2c9c4cf099618f433d82950566085c10c8593002919365ec8c4b20b629f2122c2950cf61b0412282950d150c0632683008f8715bc63447b79f323602000c0010b3e0e8c3d3cd2f1c4a34bc68f8d7e8f234a8c9348f9e86f7194c2bb868105360dec0184263a296098a14ec68105391dde1ac8f268ecf0dbc26a47639ade287a3aec70f257e15423a1d3371afa08ba10fc57525d2358c2cb802d043d10fe4d3899512f210fc4d546b9a2260e641ce834d09f117ce1e2938c8b771ae42dd45c38aea17ca272cb971716296c93c8b9083f313942e181f925051cd66128c228c0b10c4302472f8bce155e2ba85568b7b15642de8c648c7317b47c4413b8aea18e433d92ab0d123ce4130813b00ea04ac7b741fd83fa098231cc67b005609847f444bb8c7212ea38fcae50a362b12388c22f117207ba278d26109e22bba2b6c1fd0ad91c16188851b084605fc89446fd8982009c14a80b3004a19ec11792aa8deb19ec0ae86e3852a1c7a366c43d0b591b265a48d530d3e33bc33588590f76437479291991f4a179c2f88517246e2efa360c29509be1a2e15985fb0d134aac7e191a305d602f40a246458bf60aca321c569255118f614a867b09aa09161228117090e3ef495544df8fba091612292a309be4aaa122c2eb05d2091419345e18cba0d742f0463b80fa4ce4802414f829e36aa31cd27105d9128e2519098853b0a7497b43d196ce0f422bec35d0af918d634c869512b518ce33d86218ca6195c25d461d86b63bfc8e2460f86b645da305c99f1b6115f61c686711f0a3e443c685170f9a15f435846058d2617b446645fd87663a422f9c3c523c517864ea86410c86) (ReplayFast.packedGroup 6 0xd941ea847d08961e3c74d88051e4210ba07ec06d1d2a19244c391ed1e9a3a6a036c15b025a1924269806d051a03f42d48f5a81fb07d4146836b00da0fac096815b0c92134c07e80530b521a3c2c7845110223dd414b828722a213f2146c12d02b6134c450868f054e4082036c1f507aa04b40ad84d502da39140ae8df7034e1f8464e80cd09a60d0c74b8e9b161a100446f84931d3a01b44508041068e0d241a2939f1d32137427f85c7107207143a8854f0efe109421b85251d3d01b674b8e9b0802033426989170b5201b42ca868f1cda4d6436986d70eb21d441468e991196099c3218d3c851b0cf4305934910720ee412f85ef09ba16d474f854d26c507d63f08c9d025a056c26a816d1c8a03340ae8df709a60d0c74b806100a60d5c06e810d122e306c9878377066a0d1474c8087080e19e474d8b0d11be124c24a84910b52114c24187870f3624943478e6d219e00dc9ac828d0da61b547f987590ea207d43fc86bd0ade03cc27483ba8cf316a4225415b86863a5c24787e1193a056c33c816d02ba39146fb88df1d36214c39746798fc221dc0adc0fd025a32740ad8e9b0cf20d847af8e4486c30fc41b08d3c8cf3014c264811e86c3014c0c78af31c5222bc91a415b891e0d0c74b8917074e056c72284ab11be3a746fb855502ba25a20adc91706863a5c247892b1eee014c09689170c922db4714839702b637da07ec0f91bee03ec7148361091e04b47c1885906863a5c07e84db1ebe05bc7228c9d11be3a6c1f8818f1a7903f633c80fc86c304b442c84d30d1e03f62c780fc868704b40a9c05306860de43248fc7272904b64428e9b025a0f544b3412d910a3a6c2458e95130e11dc48b812d098605bc64e803922ce1b543aa815306c20d9e74b83390d9104b64428e9b09163a544c38477122e19244b48ff5193a00e48b386d30daa1bb43aa815306c20d9c74b800f0672160474c804107324dcc4ba848f095a3a7428f812d1bed261e32483a9216632724b3c48b1d2a192449ec3df012e34f2442c9170c9224f424589872112112c226926b1d2e106474e888501be47b44b3837f00d2124c6c08df702ba13624b3c4c3131e259a4c3c93d0c92104c226493d87aa11dc245811b03ca24f24bdd0191ff234f249ece9501be3274722893d23da10549af8971854e0b5249ec0cd0072245c03886d30daa1bb43aa815306c23a5c19a800f082a0e8424784ad100237da48bce8b029a07448698e44921305cc6fb48f7a0c634f2456c64900f91cbe32482b1050248d2366c48b1161192636688ad1b421cbc3248e44915b1cbc3f1c1951c891f860b7908e8fbf06a40d38e9305ba37da3d4c18d1c5112ae25284ab1d2d19ce33983628957123c25488df1bed0b5625582d48e5f038474546cd9a7a035c74546c987323a62359ce29202637da351c1671bed19ce2c080408c9302ac0c791511c51190e0c78e28864f0574193461f895237da2e6c1951b41170e33b8d81214e1aca129c3c5062e094c2f392370b9a145c12087e1200e4d9a2c5c30d1ffa3cfa2c3c67b052a0bd447b8ea689e3371c41944818ce60c4c2f68e76860719ec91e42538cde0c5c354881f0e724d9c48b87f284a31ba400640dd99de037464990bb272103766a98b4919de4e4406e82f50cf6094c5bf85ad04a21f943f187ed0fa23c943a7870d24660cb45df8f510616170c2ba84f117d5094e9c880dd19de354c5a485a9191a085439e86c9177e1b347a842519aa62d2405b906d0e5e2efa06ec0dd00420c1c7a8410b913e1f6c4b29043021504ae541893d20121d1479287470e4a09447b58b3102560c4410a85e501262f4c3be82590c62090412186a902ca2f72128c12b04220c4434c9009042a1d1c3a28bd30e723c945568b691a5609442ec914106062f740bf863f175e1cbc354412b8622161c80487470e8a1c9439c8f25208a2f743d48c831662187c5e3858b0bc62f4c2ba825304aa0904984812b0bce2ebc73b817f227d094e2c390090e8e1d14792873906221c948228bdd0f52187c5e3858b0bc62f4c34f8c8316621e2404882531b364504181835706de064c32484808b171c946418b310f7a1a64695825d16d202446cd835706de162c5e9461fa0121d1c3928c83166241145ee87451e4a0c44287861f122622b45d78b8b12c62f4a30fc51b02fe1f7a2c3d0090e8e1c948228bdd0e8a3c9418886a312522f7c1418f150bbe090412e80910b0e15d498490970bce41f473b8c351212400c2368a168b0f40243a3872517be3c5412085df208a2f743a586cb0f7a2f4c30f86430b0d258e2ba83c508d63bea49ec02117c1095e1888256925f1a4c6ec49258b2a0dda491c95f23ae26ba460c65b11ce2a6c800427d84fa468a459cb5116360d64566489d89ea4c820a7c813029d1aae4608edc85ef01b457a802115ee3ffc403874f113901b60368af705ee0c4451a42f785ee25c4264806d15ee0bdc4b884d115ae0dfc91d86aa913b402451a42f785ee01b4190828300da2bdc17b89d706261a4475b42f7829a1a440368af7050628d444e8ad703b63934772923880db28d403682f713ad01b6036892312e10bde85d8ae880db227456b804111660bdc264806d050624f2491c89d15ae074c0a682f503ca2e6a24cc4991225227644e84cb155d227644e8af709a225c4262837f23ce)) (q (ReplayFast.packedGroup 6 0x154c2af8e9b01a20f5c21a40918eaa1db401c8da1007e000c74c864901423a6c20b844d07aa02441db40a18eaa1db41eb838901230d8c26e85810082151a019d1251d2e000c74c80391b42123c254824b014237da001c0331c8a000c0968d3c800709ac1f68e9b00063a5448b80e901221b4c8b388dc81d30a1c0198e45007236843d481f504d60fb474d80031d2a0e8c20080331c8a03441ea80391b423a742aa8435031a1e0c07e8e291fc2327407d902881433de44ff403b81f222b2019c0331a7a00ec20983ed17b500ee74d803b050e245c0018e95051232748b386db0f0a1b4c3ac86d7019e016c01d80331a7a19240d180a11bee05cc0b182710376052400c8e29010603a40d881af1d3a3a4c20e82cb063623aa074c40100063a5404786491fc6097c061841f1d3e17bc4518e8b01470f5414540a1880200ec050891700063a541448c9d22ce1b4c37686d7019e016c324882b1d3a158413382cb1c52097c04181ad1fc5028601c8da101d203ac484403b80063a5448b80910da6459c64e81750075024624780031d2a1d6437690291d2e12940a98e9c807723dc019c2890076123c04880810072368448b8649193a031c0c98e290066106c1a584a5095a259474e8df704be03ac0da86e10822484c74f4033993a123c0018e950072368448b8e9723da00cc36987590dda428c051868b2562187a01dc0391b42003c04080391b42245c1388df701d6028474e81b50076203412f83991d2e1a2c24986e1018e3274144ce8b02ea438201dc2711bee028474e80391b4203ac0018e95122e3a6c01d828787323a5a01dc3a30802002e41584930dee1d8485140038072368448b80031a7a002c1cc8e9700763a6c0658195032639147148f61193a2c3401986d304e237dc20680a11d3909c6080817284d7192404c422b87da1ee20fac4f522e907a681d80708383192487741538072368448b848f095a4e046fb40038c92000a005cfd500163a6c01dc41307d6054c5ed8e448017002c64e81f50986486a005c0391b4204b4722800b001f064c714400b891e3a5c0f480cb122e00e46d0803b00e2100436987590722003c1158df7038212a474e80610102023c324816304d6107c061800904be002c749426b9d2e245c01c8da10076032c03886d300c2020474f82711d2609ac0054271a1be3a2a115c91712563ddc01c8da10c92237c9be882b1c8a3a4c74e82cb04e23a2a0fac8cb1a7a00e46d08f610fc507a621380391b422c347db8f610fc634f20e3c0810072368448b864901d606d4370825f12ca1f8a0adc9ff1bed054e01c8da1032a1ee469e414580721ea46d0413d832a34f2096c0390b9903ee247849301f24b146fb40f989261a8a07bc195012f3f9c69e406da2ce407c45c4039807201b474a848b02a501b6324806d216632740968d3d018e020402d8039012e3a6c2b2855f082a391474e81ab01ee3a64204833907ba063c714808b01f61dd407c86e681f703ec74c83b709ba062207cc25f01864f6474540f7812e3a6c01c84150701025e01c86492166327407b840307fe3a749b98e988073192403690b3193a154c48b8e9700723a6c5868401019e03dc74a848b01f20f5421a87830dae025a07cc0f71d2a033c0368553122e1924882930f1a7a0d1480c8e990db60f647ac40398c9201b485985650abe391401c8e9500a640bc2458d3d06c24c3c7c18f6f00520f340c48642807301b42b28e450abe3a740d5864921663274066868b1d2e018448b83a5007201c436986d70eb210348518df7091e03e40ae932f028a071c4238aa71d263f8c18a897481ef01b42a9891701ed04c68178d3c825b19247e340fd81a2245c3c186d720324d6469e8e6d1fd63a2a07bd1670db61e1440b864907aa24f204bd0191f8e34f2036c12d122e19240368e952166327404b8e4502da135424780f71d36459c36987590dda40a474b84ad1bee0e5c1158e2881ef03dc09680971c8a05b426a848f00da3a5432490b3193a03f474b81310da61d6485181e90d1504c648b897a81fb1354859841508a218b416a82a9246903de09680971c8a05b426a8649216601b474a898723da3a6c20a8970812f192485980f700da3a5409680970262261c8f68e9b219a4d7c2648a58812f01b474a864907aa025c69e83df01fa3a6a098c917109605746fb80f709920dfc32490b3193a03340368e95027a04c40ec8a94827b245c33b80410b02494c3f883371d2d04c60368e95091e04c419b83668263123c48b8649216632740368e950072033403886d30ea204c474b83991d3204f40348409054104f674b91251d3904c609684d5122e19248598c9d00da3a5401c80cd00e21b4c3a880f7081a3a749cf84dd107238dc74c8267078238a4144808301e607b409e40fd8c920f541ee90a910a6229474c40f780da3a54096891709a6136c7af848f02de05747228c9d1bee033401c80f70c36056c03881310da61b6c3768785072e03f4086838b17da2b620adc0f700da3a544c392291d3504c601c80cd091e245c32480710da61b5436d87590dda1d543c28801001e0d8c1ea80fd1d3642249358e970d16428a07ec4ab08763a7207bc06d1d2a04b426d816f193a00e47af8e45019a05746fb84d3091e0374086891701fa01c436986d50dda1d540988801001e03dc2d9858124a6) (q (ReplayFast.packedGroup 6 0x1a6406e8d1516b901c602e89ed149a0c3434c80dd0b522d6c703832d0c621d2439992b3236501b62f185df16aa2d6c03685a916b901b62ef8b5b0bca2bf42ec8b590bc62d5402e89ed0cd227b4526830d1c420cb42c582410e8a06cc9848f2516be179c35340618d363cc202eca4d00ba235c46d80dd0d3201845ad85df00da2d7432d91c90e824c9c68a8c75123a1994199830f080a4c5c9b2406d80c22d6c2ef869901ba0bd41418c1d1c0e1ed418583110fca2d7c727911880c31a6403080dd0b522d545ab80678ad60caa030cb5d00420c1c5af405d81ba1a542ec806100ba29342d48b550e7a2d5a02eca4d01ba019c02e8b5c80cf090c2ec86950cb61fdc35091c90e823fc4396863f066609640c7830880c32d74101802116bd017612185b50506161a01ec3110bd619b473b403b862639da01cc4b3268500d629787b104fe1ad2019c02107c20c8408c837a8023071444e84b92291003e4d5810f16dd000e01e8e9d0006003c74a8011193a002c0198e45122e19240a98f770db2459c74d84150aca48aa001c00b073e003c74a8011193a002c0018e99122e10542108e9b1d3a0ea48b3806d06fe1b4c28c8896801f002c007848f243d003e01c8da10022327400580031d32245c324800f1d3600d442784ad1d3a37dc07581b51de6097c1408e8a806b487c005400f8016003c8618df6801f1924005937f1a7a10540018e9920e63a7c205800f00ce3a72007c011193a031c01c8da1038e003a008c03305123912005c01100163a5c0198e4500063a6401c8da1122e017474d803b1ec632745868035019e07a201dc0331c8a002c2a9803b02be22b201dc05d1d36000c74c8e97080e3274586803a80bb00cc72285650066391400581bb0c92058c0f1403b806639140018e990072368448b8035019e01b40388e950db61e1421a83d507b23f2c69e4011891e00cc722800b007219240b98163004a0414081810a80173a5c0198e450c9237dc00580110926414c74e40118076000c74c8e9700221bbc3b6883909ba00f474e84e31c5200cc72281b9030d00f60198e45037e19242b081e68023000c74c8e971bee00ec19e8407001600e46d080eb00c2021c48b8649025e20ac1cb937d056a3a747148e931fb639b401e801107721dbc35f81f111da3a1a008c64901161c2400188ed23d5002e6fb8e9700063a6401c8da1122e327401a800b002201741254011801600e46d08c9d006a00ec6fb80eb00063a6474b833d080e01840198e45010e245c586801100ce3a740da882b21161bbc0f6876d077216d48f58ea51d15019e01980911c89002e0058c9d007637dc74b80331c8a123c2498e9d00ce2c34048d2291eb9019e0198e450ac206fc01c8da1006a000c74c8e97067a101c48b80671d36033c03886d30db61d643a88785269220e41dc8097086d019e74b80331c8a000c74c89171ed2024426e83f1107234f43b786d72031002e01c8da1193a00d401d8df701d6000c74c8e97067a101c0198e45122e3a548f6800b00ce3a7424781bf0ac2028474d8f6925a6137441c876f0eae19ca050c0331c8a06fc0018e99080e245c8b380cf0da61b6c87f87510f0a40dc1c49329012f17a426e90811d3d02460198e450c920242033c03f214601763af87611eee1b6c03392b0807700ec74d83d500b902462b1926a80bb00cc72285652452112a01dc3d500063a640198e4507b20f5c69e8fcb1d2900ce0968d3d00663a540278649012900ce01d812d1a7a00cc74d855500063a6448b806d11b900ee01c8da1027a051404b8091006606ac0018e990072368402e8e970142182c01d86f1018647b202ec145012e000c74c8033081206ac04380c9095a054c6fb8f7700ba028c052403b812e00e46d080911d2a00fc01981ab00063a6448b80a10c163f8436b8071049600ec64e40c99e8e00b41a688148187034c07d815a8147033446e403b807600ca04bc25f218a3a2a048c0391b42065409840339d3a44940198091025a025c586409180663a7489280391b42024407b91ec81233a7420b855f0c92113401c80a31b4100ce74e80391b4219240488033082e157c22680a387e204f2019c9170072368474e80c9193a00d406680710db61e143698091224a3a5c74d812d1a7a013c0198df7034e068c05140339d3a02440968d3d009e022474d803306fe449474b80031d32101c19e8917007236840648c9d006a033403886d30eb20e4c33886db0f0a018404386491832306c0e480a3034a1f7c0d48e291d260404896870905c63a7c8108599006207b435d80ef01e240c423040a38112000c74c8407067a1d641c98061010e19243b5825f01863a2c2128e9f0bde028c21b40c98382024604880a18192033446e8d3c8123028420b80031d32449474b8407067a00cc74a80e901221b5401c8da1007e018404389170c9201c464e80fd0dbe097c07c80890186068e0e287a881f319240508417000603a41fc844c8143000c74c91251d2e101c19e80331d2a03a404887810daa02841c98061039a021c48b8e9b111a03441eb9329193a03e436f80fd834a069c35940f98c3600e46d0803f00063a6412f85ef1d3e109430a86170b6a01042c0921681d33a540018e990072368448b85530abe3a6c03680f71939028601980031d32449474b833d080e1d6c7f087830122) (ReplayFast.packedGroup 6 0x1668698058813702cc05a861880b301642b2862e80b30084016c0111e6a0c940f040118022110c02c862f005a032460b83f70b8a16542ba836b06e60dbc9c4809b0b52179c9658d0f122246dc0e684d70aea4e243d6800d24e204ac06b86811162053c4d7866b1245035e5bc8736819300b400885750b2e01c682c8d9a80b300b4008857508864b2c7cb402d80b215d4008802d1fd6035c2cb8373012900b602c8011088615d496582810022110c1fb83c51b22366c016879923a100b6008836b0aea110c9c4802c80b300446c884430aea4b2c9c48d0f00b201c42638537216e3aba038c011088618bc038805907ee0f142ba859722aa16a48db85e71b22449468791d10aa243bc0e280c3124e15fc0068af916ca28da061c7a7055a028641d881b031e207202cc0110aea01c42cb836b22aa16a422191b70c5e179c6c8912525964e247f383ef0b9e489479c80ab0142474426b8afb0056082c2f9864f04a244749538059044a0bbc01d85be814700ec57c40a1845a129c9a940718022110c8db8d910aea4e242ca8f8b1b364da4026809507864744016c0a3020500460168219005a16a409680fd0aea4e242cb837500e218bc008809b09ad00460968575005a006c1308597009201c40278053003a4e24073885b0022159a038c02d0aea165c02780530092006c13080190c4e4c242b2804390b60f1c0c1402d825a00b403d8f551e96133410f859500e215d402180fd1a1e0e7c94c80db0186045400080a10acd030e06d80ab030605bc0004071805a04b403d84cd0b52010c03880a50422087a038c5a9025a00b47a591b701fa249c2ba87c70bce160430d800d042216543098070805b16a409680fd0aea343c1cf802d00422264061862726123ce4064800d0422239c403874f0cb609040838aa120122892083c2bd03ed03260958a9f012635546ab859d1a75030e09685a9005a008407e89270c26226415e862f0bce030c0068057153e2be41858515012617946028fec81871654108812d0c5e179c2d480fd005a249c01086131132160430d80a500e3239c403874f10061f3438c87ff0cb60af406188911542225454c832d066607cc038823f1b120c540ea84b124a63b2a061c5150bca1fba052c2bd153e024c602884480af003454f809311de3542016c02d0abe029409680fd0aea343c1cf8056814b04b4016855f0c5e15842ba93890b2e029444c80e7097214c41828340814b0294266821e814b16a409685750b2e00b42af91b70ac203f49c484d710ee0bec1b68485053615d42cb85a905f6003409580fd018500b62d4812d01fa15d4687839f271200b430186070c4e159c04d84d700ae00342cb812b1f9621dc1b68485014a13ec27c82710b8a041c47c82fb05362d0477680c8820f206c4748813025d02962ba859706823ce491a85750b2e0db4006860327120bec14d80a503f1015e2ca82ab024d00b609680fd0aea343c1cf91490c5e24542b2805705460f2c2cb802d0562062463340578aea04b468793092292378c09a904b1e7216a407e839f27123cac02b859503fe298c48382ab103213ec341810105cd015e07e85751e56358c2668439258a4c242cb848b08ca16a4096800d0256343c8a48de3026a412c79c813d08f6041c02b80c905cd04f626685750b2e122c006812b26123ce41058057014a0b9a09ac8b510c6165c95c834508720de2098cce108123372097c09312f104b6096801b049904b631493090b5200849c3812d01fa15d49c4918b001a165c09583450f5a0de438792c925861334245805700560294768412d8c524522085c52b0acd040e2b3822d191503f607e857503fa4e24236821704320a3c2bd8595049a01b619084c700f6417475b8541000e26fc093806f0c4e01b207ec4c5051e15d4006859702060c8492c8b79098e486c07e41038aea165c14a9203240a0d04974817881fb0bec07a40fb918a0fda07cc4430b2a0fec0268d9e81ef03dc6e183f281ef370c84183f881e30fdc91280ef81ae4012075c1d917a1034e2ba86570ca20a646c540a385321ba46df40a191aa227204bc2270005024605080210122025c050812b0146008414a82ad25ba445c1ba80a50d8a00c4064c4d9243e486c8f780c3039a227c3ed90d317b6091c9ab82ef0b1e16c42df81350c5e400c2f3814f1245030e064921f243603ac06180d305de0a0c31685670a2e07444af8827135d03ae71f8c8f0b1e08dc32c82d91c8d03a654f8d2d12e5032690d91ef0192034e16c858f0cb1032606385bf10b643d430082830c5a159c28b80c9157e033e4138a3681930e342dc8c391319029690f921b25ba00ac2bc85b1090a136432c866105b2083c05285650c5a180417780c781860e340e88972818707444c640a5a43647bc0528887271a159c9a8885a814b062442d889f0fb6434c82783cb041a179c05280c3188a0bba061c0c30a464bf452d40c3a5fa29a2052c0a51c62064c69c8c47046e351a052cd9d1b5208dc63040a3a29e0aec3564097812e028617a86fd0b25025e1588595012d02469c48090812f008410b8219002a35ec048d39706f500fe0108be6802700fc19d86bd00261d4c2b986ef071a238424d4071871e15c42d0406da402332a02ec09100ba27b4526830d01ba1a640388b550cba01b47a2409180da01744f68a4d061a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e005802d0ace16a402b812b013605340198025001601640168011084e36d4316805f0146016c7678ed31daa021c78f80cb01663ce4746822704d23aec7f181690de205c470188e11b6502ce76a8eab0b6e02ca051c02d004a18b40088db5084e015c01985a900b2323c6718cdd1e3e02cc2db8cab1e72028c17740b3966e2ed45b783590755017e0678cb480af002c016805f0166015c313862d018602d4067c0cd1ca1030e061840908223c1a061cf0508163c2a05ac0b500b200340598057019e00b4005809b0c4e18b400880c3019639ac0d481a71dd63bf470b82d30171033e040808726da3592061c0c304d23b52065c02d035606c40db81b51c46398c6f681011e51030e0a68ebb02e205a405c8db31c060ad49dd40b58136003402b862d1d1a20b41798eba816701640088d6680bf01640088d67005a0094647800b19c206ac02c800d0b2a3354008861b0aa633740988087016618b43148fb104ee46bc66f8ce31956310445e8ca10196099402f40b3804a32d2051d36d188206541588c5a8137002c01685670b5200cc26b809b0d020bec3168eba8137002c01985a909ae026c61b8059005a12f4329846f00ae1ee405181090b3d028e24482d1023d026e051800b005a159c316809a814700cc2d484d7095e002c02c802d002232c417e818b0b3d00ce012800b005a12fc2b3935f0c5a02cc0198ebb055a041c2ca82ee8067002c0168567097e4d7c059862d0066026e1568eba806716a4016800b019e00942b384bf0166133431680590022026c019800d0b2a20b4078848c80674b749af84cd0256030c06b8033222e02d42c78375090a491c05182e501a1026e2d4802d0016159c25f935f0166133402c80c3222e163c242809a818716548d1936d091a02f40c2859e816702cc06180ef020f0aac88b40ef855a030e06180b3099a12fc077800d105a37f4078c64f0cae11a434440ef8b5200b400580c3019e00442b380b3099a12fc01280590256035c05a80ef248e445c962936d150903be24380d105760ac42cb40d18d064c42067c5670c4e32c435b867f1efd030e059800b005a13342b3862d0c4e00446da84bf0b52009406182fb246a033c09580d1090e03bc35b886300062a2c1138a1c81df16a42c886831ec90346016800b097e16a411284cd05f6009402c8011091a193c8388cb1248e02d2067c0c3002202e2061c0b3001600b42b3862d004a030c2cb8653115648d2061c2190166133425f80c3056212341558620818702cc005802d0ace18b425f85a900662f3c2cb884d022e0052059c00b005a13342b3862d097e16a40128595001a04ac05980c70c0102d64b984e1087e2632059c375001600b42b384bf0b5216543168033090a0db42c784cd0136028c24585950c95028e32c829b2621026e17d882f1bb901c66ca8350804b002c016802520c2159a012c02500ae189c7a587c7008a195425a81810565015e005802d0acd009600885a921c2008431d400b8b520084008800b0eba157c31783251e1d002e02c8011004a14d4262800b005a157c25f805701f24b04067812b128601c411684a70a76026c75982ab06a5026e0088059098a39f425f85350a2e49d45eb866b0cbe2f02038c4c721c1015e00885351e6a015c263807c80af157c317853500b2004429992a1005a131417e807122ea015c89280c280e314d42998059002200942af862f098a0bf429b85910b2a084495080a30172496405284a51701009600880250a6a4b3c04d8a7a804b02d405887990aa1002e2d4800b016a02c401280ee806702cc013822f005202d41d080a7002e3d54006892911ea0c6445b4025801602cc0588025004e00442628535045e01c40068033054a0aac9cb8ed1023101c649489370be224b2005c05900e203c4083812d00161b74137811d0e85002e0388059025a033c2d4810701e204ac008902d005a186c2a984a50bce002c2ce8ee91cae3b9c70f80d0825b16a4010812c81a3021c0688a131ab60f6459b88cf0bea073c363412d8eba01c2083c071019e16a40788059005a00440108769020e444c9d182ad142645d43d34107897e14dc010805901f2131c17d82950d0212a465d82f081f309bc3a140f18c5a01c2077c0210aa1033e00680110d0a4afc05c870f0b22028e010846d0aa101c62f38a7a80b31e642d48059005a36448928443002201c407780951fce03c47e3801d06e610740fd83d302162b9c26b800d096a32ec112925917021da405189d880e301646cd836f005a110c6c88011077a042c26b83f70b1e06441b983451f524dc4892851723960034453868305e602840674059802203e2016c0590b2a01c401640e18486095a016c5650b52008402c85a920b20384317802d002208442668dcf020e18bc016805922da1654155812d024d041e08380a4825b131c8c640e180b216542d4821100223ec40708629266e09dc38790af257e158435b90d30bfe05dc0b184c705ce0e7c05c8e7d04e60cc41a84107888a230202fc05f0d8d03f6081812a80b316a407e800d0256008402c81dd039a00440ba856502ee131c0818cbb197e0a7c35540dba19a3d3c06d41038ed22be49d88a3681fb0034010805924b20bcc0b6914e81cf15bc2eb85bb0b41036e1a7859681af19ac3388b96819f249c0678af88193339475085770b2d) (ReplayFast.packedGroup 6 0x374516888100be163c3478a711e2e0a0c60f8ebb245e0e3451f8a570baa132445882b280d700b4537807514e2017e34a804300ba197c06e802d0b5229cc2f487e880b300340164043808629d45168a6f0cca1a1c4018719005a0034010821114ee1a4c11f806f12aa0da445f8a3e8087010c2d4802c808729cc51684cf0982255452b806f008628fc21685dd0c4a1f9c3b283af071a29ba021ca2d099e2554037802d06de0a0c019906304e900ce3488cae805b29b40168a75004229dc5378fff00661ff2016ca6d005a28b417a8043099e25540f281d100de015c644404385ea28b4536805d06ba010c4aa806f009e330402bcff7211e140a027c2f50cf60a543e988c70565010e5168a6d00ba0d7406e84c914ae00d67c2878d0f824792016ca2d042a26ec537802d00671ef4419402d844e1c543e487fd0476390c7da806f14ae29d42648954804b00844dd8a7503ae29da008c31117cd00268e3852f00124c040168011004219dc5f58875006618ac224887303860092019c02109960024297930117d600b43db8033098a16b426886770ee21a4414a813a8067070c23f844e805b14bc209841903350096297811107b500260048c7d0a5e009407f8aa70cfe00b48a88565210e10e415684de805b46fc099852f154e471c643885e804b0084004867f006a134426280250b8231f432c84730d224aac8d182b2804b00247a091c7098a134426581330cfe002c3ea8c7d065203546cd8691213a2164955801b0f2100462978010801314bc00484fd09f206e43278770801314bc00480119b020082004c52f083e004400480ab10d20082004d1c70a5e25940048def2661004629788750041003e04985150bba10b41ad897d07d219043bc87bf23f9002e2d48021008616a4019805701a2003c02c80250016013c07c400b801600b42b3852d15ce010c0088f3500d618ba012c0590022002c17e80430b5200cc02b800f0d7200b4316805f0192009202fc2110b2a43b415582b1014a348c41881951011015e021800b00664be402c802d0022042c87580c90b2211b44164043801600cc97c8059005a0044021810b21d618b466b8ea10192164410c846d00d9010e2d4800f00b2010c1398057168a197c008800f0b5204ac02f8c4509ca0e3447791aa80bf2bc41c68b9080af16a402c800f04e60044005812b01ae1ae47e780571cfa0bf4038809100be2dbc3bb8b90812349d40498d4b259a355202fc56f01ae3f3c2f8805f0b422f5c3e4865f0f6901c659b8b07167a4a1c52240578b520164007827300223f3c0958af1153e2ac43b4856f0bae197c3d585a08087004402c800b001e16a435c802d0086133402b82fd01d1015e008800f0b5204ac26680c70205010e008800f0b5204ac06b8043071a31145c885f1099a26349138a5a8087004400785a90086016459e800b02561ae417e80931a86089c0278a228087004402c800b001e16a409586b900862cdc17e80931a86089c50e800f00b2013e26680908087003c2d4812b01ae15bc2f885a10f9a208c3e487d1001600cc02c80111cfa2b2a019c00b08d6003c2d48657005a193c23a80570ca611c423280590066358c2cb804f0022064423992e900a6010c73e835704e611547e78070806701641588d6d0016003c2d4809b0b2a11c40198657005a11ac32784750146022c37f40a389fa157c000409b916e1bfa02bc00b00b211942d4846b09ae194c238805725d2358c11888fb00a6165a02bc0590016119407c80a30c5e157c9cc86fe804b157c27c400f80b2009434a8011001602e4194800f00ae31bc5994057801a084434387fd100e1c943a7869523920ccc0cc825c801f002c02c801101720ca4007403380b200b40088fcd19ca159a012c00b004a119400685951bf9009600580590022009419480b8804b01640088b031b9e4a74007c01100b20092005c0590022003c0058cfd0f322edc94e802587ca2ce2005c7990d2a0164007800d0b2a002c1c18033004a00b400882fd0166230402b809b098e022c8e78c6681671a7c580409b8022003c006859101720a5410b821911fe015e00786950f323f4c285400f8b52015c0198059239a04ac0088edf0166003c04d8bb515e22dbc1ac865f0fb216a400880591cf9026e2eb809b16a231dc4f8409b8bae473404d88b306b20ed412489d8813702d404d8a02816b175c2f8856f076a240c3d080b50fae064c1f3400f816616a402b800b0066009402c8011001d02d61da92f122f6240a007d1cd025602d45788b6f071a0d645c884c71356003c02dc06f00b502d68e6812b1dbe0a5405a8b5115622d141da84eb0d02131c1e8898500de2fda05ac5d70be219ac32f88d31fda1f3c1888a97120502ce2d4800b0066016458d8a9f160e16e42638979021e01bc0e886fb181d026e2f8869d263230d202bc5a900b2015c0108b3c80af015c01980590b52473400587990b7e2dd41ac84c7135e117c087805b83a24c8a02bc5a900422be2005c00b005a015c02d862d0acd017e33585f101cd016e02d862f08824d7c06d82a505a9016e005802d0c4e159a02bc00b00b2004402b83fd079e030c3138f0321fa0ffc78440578b52015c019802500b2004402d86290c4e017c78f809b143d028e13e92e924d1026e2ca8f6f24d20bba02fc05b0c52016400892911d9d)) (q (ReplayFast.packedGroup 6 0x1ac28186e314f201e487a80cf009a319a067c50314f221f2064c021016a132405986271f3e16a406780c902ba4fcc16e8644819f008405986271f3e02d46c081cb10da05bc8308fe70b1a0aca064c0b5004202cc3138d8110da05ec428862d018f0ac491a40b5816600843138d810c5a16a433b9339016a21440649235018e29e205ac295016a127c2548bac819302cc01093390c4e3604892862d150e01aa063c0210c4e36047cf81cb0b5219dc2608cf1096d02ce010806b0166031c89281430fc2049a063c0211b0218a475f40b3804216a433b814309160a9c3e9407386ee43bc039867520be0df203ac1e51911004e4a386a5098a4d7c543400f92b2031c007895700ea25742d480b2801f032400789610cd6004c012865d019e254428e85e31781033e00789610d2602cc260802d129e032e2f185848193004c70040c78026009428780c701921ebc3de80b312b201d44ae85a91066255a064c94d0bce003c4b089590be2256c064807512ba00b400980250ab2156c21384330c5e032c1e280fb1f15032e4ac807512ba02cc2f3894d001e25842f8895b0c5e438434880c90b52255c114802d0bf217dc0098025108220fc4a980cb129e13041ce85470fd5032e335835d0a52317c87c878d034a0eb43738387237503260098025001e258428b851b246e254a063c0b3002600940078961005a14344ac807512ba1a4c67b85a912ad01d60098025001e258405980750a3a2544260802d129e037432f80c7129a177430240c780260094007896100ea14744a8802d0862146c4a9846b0a2e17b48a384f912b60ecc3e14075801e25840098025005a19ac21886390d3e16f2009c01312ae02cc10a85e3005a003c4b086930996253c1ae85131ee5004e009800f12c21a4c005895d00ea253c2898c750bda2562009c0c70165003e059800f004a004c063c65f0191004e00780250166004c4ae80c70193132c4a740c7801e00940598677005a002c4ab800912a61414414895b051e25642be89508027177c016800f004a00244a98f9b018e253c28287ef0fea1e2c3cb87cb0d96004c4a68fc9230e23644a84013801e0094004895308b214147cd80b30cee210441f83d5098a25446248f8502462564111838d1f5e19c424d851725c21ac42f3825b0b42340c1108012818f003c0128075899602ca007c0c712ba003c4ad85d30191003e065894d018e2574059800f12ae00b42188553019e3e6c4a980d100ea035426089510bfa248206ac0c712ba143c0598677129e197c2ef8e3c81a3154c0078957019625340678953018e25741ab836f129e177c6dc40cf93161d9c09440cb818e25742ee80c9805a10c44f7400f818e25742ed865d0a1e02cc33b802d001e253471e802d01663e6c4c5895111a225641c686911859003e01680c712ba197400740c78a1e02cc063894d019216a4016895912ae33dc30e8f9b0a862542064c95b018e253428780b30b52255c307802c818f02cc4ac80c712b615bc31a850f0b520cac4ab40c78166256421e8f9b0b52255c2b582c68167034406588030d9602cc4ae80c712b600844b085eb20d9031e01680c70166257406588030d96253401080cf12c1031e06588030d9602cc4ae80c712a6155c2f3906c818f257c064895101961fec79287fd0f3a00844b08523123e179c8a483b30a123842059c0c912a200844b0895f019620143d980d10016009428e80c71cd2256c2f39149076602cc4a98557129a23c401640d192ae0e2c4af40cf88522562065c02112c23ffc4af40c98196256c064895712be00844b080c7004a002c73a895c819703244ab857512be210c006846d127225640fe822705f6000a064c02112c2257c7ff87fd0d2603244a7851313c503264af802112c2198c34985e323d212fc01240c797de196c6eb40c389e20cb2016c0c3005a0bdc06385a900b1031e10a82bd0bc625b42b58d79197a06642e8402d8186252c016893b217625b2016c94b0c360a0c2ef82f5183a16b4016896f052a0bd46538969098a132c09d402d818e25b401682f720da1f943e8870d1295031e01682f70bd225b203bc5d901c100b601680c7008225d42f8896c805b031c016805900ee252a063c5a9018725cc01089751ffe201c3a79009129502de26780b585ea091201dc66f007502ce3338ca4814b14148634039839200e2031c65f00c5028e0178354813719bc19140918bbe096202ac05515e501c694d8fa71cf501b62ea82b280d716a402040618e7214fa02cca2f15ca0c4402c889315c501665728311057a40243a487450e663c9456489d105ea01841228add12d61314260866b2332074456880dd03ca30bc0278fa50be2408c38f8e531c9a2b7c1e48059213d018657284d109922b44489837e80bf48c4505405b8d0e1ff440187250d963c5434d906c80b33e2c06c91f880870cb441a8746805b08544b5402580b2010c2698059004a016453a8a6f0cca1a1c403874f005a00349738d8912a9016601685a900b200b45168a7314de016c4aa806f047e1c5438d87250fda3c5405b906d04820594538405b94de29cc2ef80590086017432f80dd005a0a0c17c805f183e31d40308a7080b3084402c8a750086037402e8a2d00d60d5c03682f912aa043c02d406d80b229d401685a914e600b402c8a7514de01ac021805d0cbe) (q (ReplayFast.packedGroup 6 0x21ac1898904815f000449a404b997615b41744039852a000433d804b048a02dc26880d50072015455186e30dea0e740b390f5027202cc09392d30c4e02bc42982b923460c0a057c39d015e03da059c0dd15ba0af45188c2f15da178c1888f44815f049c1f68a84807319ec12284d1052a000447d84b502ba05bc84e870b05da3bc41808bad061649ec961827b04c61c4405f80b30b06373c01c80dd15c202ba059c0dd089a049c15e83c9015f30bc7a2404b8cf6132426284c101a2013c05986530ad20c0402584ad21ea02d48a7810d015e049c8568a8681670a5494b926300ae128c059914b05da4fac2d1404b899219ec260804f098a037406880010ca615a4180813f095a421487a8f23016a168c8a7804b07f618b4543832b15b902d60f282b10402013454240b3852a015c251855c815f2b745558d311531028e1c28772811f36bc6ff8151195d01e60ec8b2080db023c2a2406b83a2357a02bd27122b101268ef8539172d011e2ca88c680830e741cf802f046900ce5c2864d174d008678f8a371c322b32009c00b05ed000601080010a22004c17a905c8027000428880210cee132c2628013052a00cc26f850280670004288801300d602cc2d64013802600cc02880010a22008433b84cb00d6310c2c885ac806700042888013211e033c03584f680270004067851100d6004c15985ad0caa035c27b40138042000433b8f950a22131452f84cb00d63fdc923802d050601540094001804219dc06482f9006605bc02b806b00020acc05a85ad052e43bc02480ad0156034c19f40018042032417c8677006605bc02b8fe700da073426484cf1fb641840238055014e02b405580af0b861dc42a4918d014601042fd81830001015e6b98056806701ac01985ac80e7420c5424039950e4f6c35240338066008406482f90cee00e401587910b4d00e6064803300420be403582830cee01b401c86e302ba43d46d7818d1c5d00e601080c905f201ac0198283099219dc3f8829518020ad4267814d0a06060c0ae8ef105da0c0413d87911e72165c3888f6f0d86449c30a9209018a37fc7538ec304ca3aec717840f08b500ce03681cd0042032417c867700e601e40198299022a05ec1598039212500ce0108033018202fc18f912a8067032401082f9099219dc03c87f100e6033c036814d00d600cc2ca84f6806716041419235018e049c75c8ebb00663afc19b80cd24a60f541ef8d6d1a9d031e22588111eb603641fa854919ce1ba2039c0c900e6008417c8beb019e01ac14280c680e700845f5806d039a032417c86770b5605ea036c02101920be4035806d008201cc2ca80df09ee238c06d40df8042032417c806b0cee214406a8b9a80e7008406482f900da010403584c90cee0a0c72681bd02da2aa43898c2b01aa02d403982190147008426485c3231a01ac33b85911032028c19f40b580420be403582b30caa165c2d6406d8042032433b806b00da037c05a8175037a058c0b6880b0e2630ac07080e701aa1dc2073c02101920be433b84cf00d61abc77880cf01ce015415989450b59039e492923481c30084064867701aa170a06fd073109e360205ac06d0042032403582f9016a20ec06dd0f11c9902d66768e4c80db008406482f9099201ac33b85ad0fe2037c72a8d231cae05bc05a83a300ae396c06d844b20c2478403640df82ea31c409340db8042032417c806b1f3e0a1472640d585f2058c0b686e30a050326064905d01a901d60e9807481ab01e4064802110a201ac06a865501ae0a9427b40d7a4363fdc2cb40d580420324428806b0506035426a80d700d6008433b8595042e08642c8865908ce11a43628f750cfa34943db40d580d60a0c064802110a2035406bc5270565035601086770b22196463c849f27362faa064c06b00420bd403c80b30506453c06480d19fee423c8a740cf90a20082064d235004219dc3c88fbd090e1f72059c02105ea0a5433b82170b221e4425d40798b5a01ae010869100d501ce33b8a8080d7008433b806b0b5201e421380b311c63f9c05a805700e63fdc0238fdb099e13240b780ab019229943b8820109e60002039c021016619dc05a80571fce238c03c84270b5201ac43391b7019e133c264851102de29941598657053218bc30480d101aa01cc1bb84fb072903567f384270001034699e909117d5033e03c8427004202cc7f388e300d6486c847807b00fa0acc00e80ab015e43cc0b5800080af0a54176816700ad02d6010879110a243b400d914f02de01ea059c0210b5219dc05980cf016a214406840b5816e02d2068c0210cee16a4059886701a212148cf923481a302cc0649234819f008433b85a90166130406740b380f2109c010806b024e02cc01085a90cee1fc46e69125059212b40b584a1098a130426492971b02296483f80dd03ca180c68b92471306003c4bf8981192224fa059c079084e00842d4806b0cee02cc3f88da71b9a449425084c509924a5c6c0887503de219c30192350422079423b80dd141226644cd85e0816711dc01085a90cee02cc067c0b510ce03244289234819300842d48a78816b0a543e988c70a0502ce0108079084e049c0354079804216a40358677016618b43138d81224a02d426780c9052a01e406f87d3150d01e601080b30c4e360405a8677019221b426791250b52) (ReplayFast.packedGroup 6 0x167424e40058cf60a5400080050e1e005c8a792c305d60ba419380ed00ad005e141862d0e1e0a54000804a800b00740028059042a009c33d82951ce21574002801d00b208547388aa30002009c93d831d002e0b8485f800304fe3b0c2d6816b0072167475d4027800a19ec14a82eb05d2009c38e804d00a243d4018404f9c5e3a9c17f8eb6806338bc6a781931b5d009e00e800500b2085473840178002022c013808d002e02249cb887f259e086c3604005803a00042d48283000a4e5c45d8eb6800b00742d48283000a1314264802d03ca074472640058b520a0c00e8c1d05ee19ec15e82950002164c018914f09be05bc0ae84d1246a0c0406e8005056e31d2018c5930cf6007414a80010432085c2c8890d0cb200c4268854700d23b02018c01d052a00b426f8ff70d120414047402f842a00a657c8af100ee28da00fc01d000228c48048aec803b007417a8037003a0bd4179801f09b2136c23188aa803b00bc1588029003e00740188127005e2024841883120a206546914029803e00740188127005e013c0148809210620c40c9819500a6038c69140539c6a38cc1d28c7e809f007c00e8031024e00bc2b2802902f643d403940378b5e002c2d84031800202040178ff721da49ec0b382e6805f453c014c7e1003e007409380290c5a2a1a014c01f003a0a0c543401f803e00a40178029006229e426785ae8063007c0148595005f057447d4029805216b401485b10b2a163c33d86cd0a0500a600f8029005e16a40059024805300a4017c5af05ea013c26082448053007c14a85950b52163c00582b305b600dc32c401f852a00a401782f5006216bc2d8800d0b1e002c00781df003d00de24284da80630aac017c029052a00c417591590cf632a401782b2806300a414a80310b5e16c4654800b12160aca018c301052a19ec17692a31f86006c159848b188500be24584d6805300a433d86810b5e16c4654800b05ae134a014cef105e60a54176827b00024e5c00e927b063a320492592ed010211e40bd811b00a61f4c08a90210dd200c49618f39017607b401484d10b521144050402980fe0bcc006801d101e053409585b10016134c2478ea71d76020c5638c3d23b60e1c69a803701e6422a00ec0b3069e007414a8029005e23fc868829f015d02ce00080b3063a0a5416a83a081670e742cd8295095a1284178816b018207ba057c67b0b6102760008320812f0004506409183a207644c84085959e02445d4808507162ef2048c097042202145de80910d1a200c38c8f131761025e042800d177902465d88a05010a2ef434688070e9e1fec3c988030e321ff4392800d04220cb411f8239061601bc10e899707c20bcc5be82e7071a04846418623163a0da45a94085976202145d4809100de265c26884c916fa133c1c6867116a603742c48c48812302145d48bb1042a20cc3e2871b047d02162d4800105062eec0428ba101220be460f8c1d0bbe07649c28e64812300041418bbb010a2e842ef899703b6344c0f28c11182640e2042c4d1128e00042628bb100022df404282950cf61c2c6c78ace810b00045be8997140a049404b8dff029202f49f740839d4e093c738406d804621e2021c41505aa4d7a007c00f000226bc188869320121d1c39c87d100da261432f80831346010c4d585d911864b1c7a286471e5a415400589ac8087020c4d1806d130a197c021800f000226bc1888693010a0244519800b12c62674382899481230004021808500da2614796850509de2652041c00f000226bc188808280db003c00089af062201b44d18083818604aa036c043001e00044d78861155a0dbc1088219042e005403b809d022e01b44d54043801e00044d790090e8e0c444bc85e50106268c09785150efa010c3188241118639dc0b289aa810f197c84d4085935e2634336800f0622209c73b85171e3a1382041c215000226bc4bc865d0d262112040cfdb0d9d01fe03f8c6d01020004063808281031c9403f8081010a0034108825481071c94040808504a901fe0418081010a01fc04382590d3e0674383874d066501fe04880af010a07640e880b300fe3884012407f815e024403f81d903a202cc10a8081010a02d442a80010016219442e83130bbe010a05ac4d1015d02ce43784d1107901fe040808504aa021c0e8807e810f1ca43a5833280ff020404282550e561c1c690809100fe021c00087290e961c8c7f880851e36481c4474087810221bc43d800b017e21c203fc0010102021412a87290e960244057832d00fe0be44328313107901fe30d82830002024403f8083010e02040428c1d183e353c75e8e2f1d4e39c405a8d6d04563eac2848197016636bc27a8c9901fe1ba2048c0af01060204042867b016e186c04882830e521d2c196830b05ea0a545bb8e2e816f03140578001016e16a4063c083010a085448d8883018e450205bc933111202dc063c6d120110316057867b05ea0a54040808504aa1c9c39487170e9608e498e832c817f067c2b585d0816f020c0429141111102be05b89310102021404880af0e4502de05b890f1a421c04057cff1015d02de05b8901001224d40058919010a222c10a85e304ad02de05b87a50e7e02be057888a816f1424041808721b613b4472845d097e23ca057c083010a450405740b5810202142ef88488167)))) (q (q (ReplayFast.packedGroup 6 0x481c01e800b003d0136000803d002e20143d9802d0016013402c80971586279a02cc03d0002005c403874f0016037402693270bca0162026c03d006204640008f010d0e1ff43fd88050f121e7479287b31c1a002c02d801f00ba01341b8801280b700f408c8031001a086466782170d0a002c65481290026303c08689210dd60ecc86d84db09a605f409b846f25e618ca02cca1513bd013600686ff22ad007e000803d001a084400f403d871600040268a111ffe201c3a7803c80a717b40954051885a00b2025c35d0059004e0098051000200b40028053174e382c025800f00de074419787490e2e085411f404b80a2014c0098ba700020014705804b16a201642668e0480b3000402d80848097000404286930a26012a029c053000a004c00080591696334c0618b4c80b3144c01680590002021434980ca80b30164009806503b213445cc40658002021400289fd062647c43a4873314c237e45d1405980a6001401680130002021402c8053000a0004042869300ca18444a0831300950196016805300de00140328d0d13d607441ae8dda80cb0744000808506260cbc3a486f9005a014c037815902ae043c0928b3f00ca131406e406580020214189805b8d26012a02cc9fd13262d2c18981d1021e01bc6cc832e80a7251c26784c10072132c016800103ca151c0488e5d247e262201ccff7211e486c0544013802600e402c80531909016601c80050026014c1418001010a1a4c500835f06263d141908c2080af1ee460240538002021401c8005005a3bdc1968c310e961b2c2ef9303162900e6028801300720a0c002802d0002014c5dc8e0b1c0a38548a2836906de12fc21390b70ec5014e009803900a6027c265920c80a700e40028001010a014c2658d0d149647d401d84811c421a6c5d5405381ba052c24084c10522490201cc013050600140288001010a1a4c02b803900a62d4460e836905f500e6141800500b20004042803914022d3c92084c1099609b201cc001010a1a4c01c8e0680b300140008ef70109015e0008085000a3bdc00080850d26004c002865f1e8a0cb47038bb30e8e280439c803b0bce4c24120936714cd014e5dc8e0b1c0d004e0288001010a1a4c2d4800b173e381401680051406382c337803b2482481c73981d90822147c5bd87470e921d343a787170e661ecc029805716a24b44219812b077e3e1c2fc82c1047a0a4c037801280af0b3c5f940538e4a1c0c58d86f301262fec04392671906068431b821302260b12028c0050716014402689fc80a3014430d805680a30e2c018800500a200040428663000a014c4fe800d0422016a02bc00500a2002c00080851ffe201c3a78053142a27ea029c00103ae0212028c001010a075c500404f821e2d8a026c669056a0e2c34388070e9e000401ec9bd065900de6e98b6e805f05bc0ba8fe7150900b6017803d09a200f401784c506fe00b40028001006e2bb451889d303a201c201ec005000200dc57689d315a600f402c83130cba0af42f18d32809719742f18f44807b000401b8aed15a600f41bf851d1b06274a01ec02f0982000401b8aed13a60c4c01785a905ee0af406e8aab0cbe381a01cc691183900de01b8001000a276c85d8a38806f00dc17b8005251a30c201bc02f0b5201640618005251900c600280b8805f001401780b9006200bc00682110002001401b82f70016239c403874f065a007c199831303b2273a01bc037001a0844000800513b619a402d4037801a0844331805a80630014032402f8002001457c89d90076481c2f387470e7228dc0328e2102c209049848af0805302947088b42804f020c6a740238d2e4c4a010c0010411007e78080211f6a007c403879f1419008668e8bc8803f3c4c8058fb4802706d4009401d8a36009200bc0052415004e03f86e0800b00740028013071625dc02c4013800a0bd400e801715e2000457c801f06fe00bc51b88cd00b200f4009401f802e007400282f3005a0bd400085af03a203f4006801d000a0bd401b82f3005a16bc00b82bd052a0004108859100524814236865b01ba353481c88a8802f0014155800505ea0074000801f002e0dfa00fc00505e60bd42d78037057e136a00bc5af006e00344644005802e453c00f80050042046c01b84d88043007c002803709a5005e00b8211003a007c1bf821d000a000401b88c9201a239a00fc01700423f0c00b802104f60b8400e801f0d02001414a800124f60c74640924b25da02041f180230986131c2d7800d15f22b345588ad90e0a28da011c02d05aa12f454886531162136c2d88597277e36440364021803a009c00f8681002e001414a91590736050409f802d03063ce401c803105064afc86080ed01ca18a490185cb072a2e24011802080730144559871c8063005c79c8005003a000475b804f11de28e47a98d88804f0004045808d272e21fc967804e803f000400f93970736009a00fc295056618f42fd801e804f022c04480a701624b3c0f093c0803f0a541598005004d005e00282950002005c340829d05d24e5c00f82b3004f2acc2d7401f852a005c34082e907c2423c00082b1258648d200bc005006e00741bf8005000223243338687100e1d3c00b8a1515b5005e3338687100e1d3c3fd8793002e402401240178cce000c73488210a3a0c2c1738121003e) (ReplayFast.packedGroup 6 0x1ed43a3801d003e1a4c06e8066803b00dc19940138012004c349801d003e019c072401d80260044005802101d6017400e81d90a0e284c38788fd17f9008600980110016197c00ec693001200563da874720120ccc0ec802480270004044807f0cbe00440678087194e020c0058021108900462f280110002022405d80cb01b2002c00280b100f2026c03940118022178c00f40118052002c0008011000a005400980e5019200740738081232e021a00ec32d0e8e00743ce808d011e108c036401da48242ec00e40138aea004a014c0110bbe000401f8029017d00fe038817f007e01c480487470e721fcc03540298aea027c2a5804c8023004400ac5d9002d00462ef869f0aea017c02c80b308ae134c00a80d10b2e000405b85230022179c41b881f0f3a139c1d9805a8023177c02f80590166134c00a8001016e148c2ba869f0b920ecc01485df00be016405984d3002a000405b85230cda1e8c4128fa50bbe0042068c5df00be016405984d3002a1a7c1ab8f850f0e1e6c06883b3194600fa068c69f0bbe017c059835700b23e143c38f2509a600548a485e7106e00fa00ac69f002a027c06680b722920d5c33685e71f0a1e1c79286a90023004403840cd813e45242ba85cf04f23e042cb405f8016134a009c05f002500e634a8c071132005a007c0010982001406483210986003c17d803900de32fa062c0e7066502e60678066816f177c045408581260222019c1d917f900ae05c80830a320212009c09f1bca004c019802b267902d60278032805b0e9401640a9874e00b2051c3a9005901be037802c814313740c3401389fe004a04fc3c50025025e239801280bf11ac009405ba532111a006c0050191002604f80970a2a02bc02d80e1001a00242668005001e02c4398805e813f003402d84cd000200140648321005a003c85b905d00de32fa04bc00d097e016a035c00500c9002602d80e100121454044405f8a2a01ca006c05b00d6007c00580cd001a017c2898091800a00ec047406b8b0216ba02fc05b01aa0024289807e801b016c06a80090bce155c289800c80b7016c05b80b501ba0dbc094801708ca457c02f869f01b628ac07283b30622375202dc01f00be02d406e80b701b6001402d852104a61b9403580170f76046c29e405f8002143c041405b8a1e023201bc00503b20004073869300d602343378313240e1d1c3a48d2b0e6601741b480b50f6a18dc02f82c2806310ac0164017806e016c04b84cd00620004002828305f6005c03bc3211d6d016e0168031014210c40f540318062027c04b800100b6360c06280a301c500c601b80010186002c26684bf003e003c04881d1006202a45c78e648063002c00f865d005a034430d80370002016c06183d50062004c03b8521013d00c633685090046148c3fb8c9f0f2a2f043cd8315006100de0768013006e02fc03b80d10016025c000805b03b21264048809f0147000402d8d830a2e0f8c03b817d059900de051865f01be00da076c00100b6137407680c50002016c920809f800a027a076c0ed01a2002c05f40ed8146141432f80378002016c06187b50e8e402403b400d801a00da00fc00d003d005e006801680a700340294021801a0082075c00d1a0d003e006800e809300340244079801a01e2008c00d0021017e006805e81d30034390406b801a01aa01fc00d007d039e00680ea81cb003409540e3801a1692070c00d1285037e0068f7081b7003489140d9801a183206bc00d1ba503560068e1481a7003472f40d1801a4852067c00d1b81033600682728197003491040c9801a4962063c00d250103160068c52818700347e740bf801a390205dc00d1cf902e60068e08816f003470240b5801a37ca059c00d172502c600689e4815f003458740a9801a2cda053c00d167502960068b20814700345b740a1801a2f8a04fc00d1439025e0068bca812300345c8408f801a27c2046c00d1415022e0068be68113003459e4087801a2a3a042c00d172d020e0068bd081030034511407f801a2dd203bc00d151101ce0068a4480e30034546406d801a270a034c00d14a501960068a2080b700345f24059801a2dca027c465002501364a48012807b4594009403389f2004a018c45d092e3ebc0518e10803f00045ec80311786007c53e4031807a000401880130a12131c019403d800200c4009800f03a2013453e8c4b007a013c1d8404d800200c45ec8bc322de360c026403d800200c40098509097e00ca018cbd914fa312c01e8b850cda1a4c8048747104e39dc28b85e7006211945b18d2b244248dc90a4031a0121d1c39c84fb02fa00c201eca7d17b2007c5e1924d02fa40243a3873900631fcc026401f8622154c19688570e8e1d145c287391e4a007c5948031194e0c44196801f16521d1479287470e72215c5c29215007a004c97f804d800a283a01ec46b2666451c0be8517227900c618886310c6e36147d2925d08c6145c8b791471a35007e3a28f250e8e1ce43a783110d26154c2f2850d010e1ed45b186310c6e3e9496a85170a0245ba00bca1d15120c5c5f240158012004a006c005007a003410b821900620464342802d002e1654706800b0af60054313862d1e964c2400f82fb150d007e1b48853048d005610c8217002a00b4157811b211e049a00bce0d0002005c403874f009a)) (q (ReplayFast.packedGroup 5 0x4c102882d046608c4056801b012a009a009c009246a13242ca81551d723aec051935f1d7d001e0058001000e01bc008c009002a003600480010022133c003806f0016003403a8e3a802300044de8df5009600444db800d01ba00d2008c0090002004403784c9000d00460048001137a003c6fa804b001a002c66084c9000e38ec76b81e503a6043c626400d8012004c00280110002002c006800700de132c6fa8017137a012c02a8cc0802f0024009800500020034003806f001600562d48283195d004e00484d1000a0004190800900223adc7be84cb054a00243478cbf008e3b6401680a31db6010c76e40118012132c004800d001600142628001002237d40aa800700de330c90f8041073e330491a804b1dc216a44de401180160014000832100220acc32b8651262203d2008c00d0016001400083210fba08c407a400d89a20022005c00b128e0022005cfe70016423c03d807d05be0064055814680173f9c0058fdb1eaa006c02282b3005e43cc05e870f048e009a005c00901561a3c0b7800b056600bc0508183012e424c2fd400ba1e600ba004c5af000200240058015001a0224041803103d5003600b80110026046c00a85af0012002c000800f0d26003428b802b016a013c01e83b311360d5c0bb801d014a024c10385e5006e2ff200ec0170026004408d800f0b5e00240058001001a00ac0bb803d06ae0054027889b0d26147405780e9006200cc3bd400d800200340008011001e0014024923b1f49005e000800d000a0c8475b85af000a0004190800d002a0024005870f11fa394c01b85e500f1004e2d780090016004a00ac5af0012002c008800f06d21362004c001002216bc002828300120da417d800d00ed002600e8005001202c40538053007500260498015003a03641418001001200140328313125e30846028fc50131005600a80d9050600240288016803b005406c828300120004044808b00a2024c00bc73500ae247200ac283000216bc34980850071004e008800f09b10046009800900220054000807f00d202449ba90090bce18dc6c2874700c24c2200ac0010022033c00a40138002004400980170d2a005632f8009001a3d12009c013002e01fc06b80908027004c0058d85002200040028009019e03247a240138002004c061801d01ba004400a865f003e0014047401f8002034c01d401d81ba004403f865f0f6a1d1c06240138002008406e801301ca007405c801e803b000403f865f01ba004400e874700c6008c1ab80cc804303740088021004a18c431b8d85000a00dc04780e506261cea012c6930022031c7a2402181ca1a4c06e80110cbe) (q (ReplayFast.packedGroup 2 0xc11980108027000c04e8001001632fc054800d801a3b72003d21f26be001c76c4011a05603d2006d0c51d6d000e04e8001001a000c1378eb6801b002c000821d1d6e03d414180090002002c65f80c10b5218b45518edd02d602a476d400781463b72000c005001200342d482830002001c006800b0022) (ReplayFast.packedGroup 1 0x12251c002809d0002002c65f8003000e3b64051800c800f000404e800b197e004c76d8007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35237 : (runProg 6 (evenMask 217) (s35237,get4 s35237 0) p35237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h32 h52 h64 h84 h90 h94 h100 h108 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have good : Claims4 f s35237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5485,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z6049,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2851,(R Z7240 u24 24),Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5578 u93 93) u115 115),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2161,Z6771,Z2161,Z2161⟩,⟨(R u121 Z3060 121),Z7531,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R Z5712 u115 115),Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7809,Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4863 u115 115),Z625,Z625⟩,⟨(R Z1764 u100 100),Z5799,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z7065,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z921 20),Z5506,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2021 71),(R Z6497 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2902 u24 24) u64 64),Z7299,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4484 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1316 90),(R Z5662 u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2217 108),Z6811,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7605,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4699 u115 115),Z493,Z493⟩,⟨(R (R Z1601 u93 93) u96 96),Z5736,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2412,Z6929,Z2412,Z2412⟩,Z3524⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4891,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1817 u115 115),Z5822,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2634 u52 52),(R Z7097 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3995 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5536 u93 93),Z1023,Z1023⟩,⟨Z2064,Z6724,Z2064,Z2064⟩,⟨(R u57 Z2942 57),Z7406,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4518,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R Z5679 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2271 108),(R Z6840 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3323,(R (R Z7694 u24 24) u28 28),Z3323,Z3323⟩⟩,⟨⟨Z538,Z4805,Z538,Z538⟩,⟨(R u1 Z1675 1),Z5757,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2443,Z6963,Z2443,Z2443⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R Z5427 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,Z5840,Z1902,Z1902⟩,⟨Z2757,(R Z7132 u28 28),Z2757,Z2757⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5560 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z6745,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z7453,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),(R Z4570 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R Z5695 u100 100),Z1384,Z1384⟩,⟨Z2306,Z6866,Z2306,Z2306⟩,⟨Z3385,(R Z7743 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z578,(R Z4825 u93 93),Z578,Z578⟩,⟨Z1734,Z5776,Z1734,Z1734⟩,⟨(R u108 Z2487 108),Z7001,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5458,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1945,(R Z5868 u115 115),Z1945,Z1945⟩,⟨(R u62 Z2789 62),(R Z7178 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5490,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z6065,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,(R Z7249 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5582 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2171,(R Z6783 u28 28),Z2171,Z2171⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7577,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4654 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5716,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6903,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3458,Z7824,Z3458,Z3458⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4868,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1770,(R Z5808 u115 115),Z1770,Z1770⟩,⟨(R Z2584 u52 52),Z7073,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z5523 u93 93) u100 100),Z932,Z932⟩,⟨Z2035,(R Z6537 u28 28),Z2035,Z2035⟩,⟨(R u116 Z2911 116),(R Z7322 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4488 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),(R Z5666 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2222 108),(R Z6819 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3233 u64 64),(R Z7634 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z512,(R Z4704 u115 115),Z512,Z512⟩,⟨(R Z1605 u93 93),Z5741,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2426,Z6937,Z2426,Z2426⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z4897 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,Z5827,Z1831,Z1831⟩,⟨(R u116 Z2703 116),Z7104,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),(R Z5542 u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,Z6731,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7418,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4532,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R Z5683 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2278 108),(R Z6845 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3333,(R Z7705 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z544,Z4812,Z544,Z544⟩,⟨(R u65 Z1695 65),Z5761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R Z6972 u28 28),Z2449,Z2449⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R Z5444 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z5846 u115 115),Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z7145,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4334,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5564 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7465,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨Z1389,(R (R Z5699 u100 100) u115 115),Z1389,Z1389⟩,⟨Z2318,Z6885,Z2318,Z2318⟩,⟨Z3412,(R Z7749 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z582 108),(R Z4842 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1743,(R Z5781 u115 115),Z1743,Z1743⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3658⟩,⟨⟨(R Z809 u96 96),Z5464,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1950,Z5955,Z1950,Z1950⟩,⟨Z2826,(R Z7192 u28 28),Z2826,Z2826⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5498,Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6305 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u115 115),Z7265,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z247,(R Z4469 u100 100),Z247,Z247⟩,⟨(R u57 Z1250 57),(R Z5653 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7583 u24 24),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u14 Z458 14),Z4670,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u32 Z1557 32),Z5724,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u62 Z2365 62),Z6918,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨(R u14 Z656 14),Z4876,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1787,Z5812,Z1787,Z1787⟩,⟨(R u116 Z2590 116),Z7079,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3935,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R Z5527 u93 93) u100 100) u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2047,Z6619,Z2047,Z2047⟩,⟨(R u57 Z2933 57),(R Z7350 u24 24),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5670 u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2226,(R Z6830 u24 24),Z2226,Z2226⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7649 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z518,Z4723,Z518,Z518⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5745 u115 115),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨Z2431,Z6946,Z2431,Z2431⟩,Z3574⟩,⟨⟨(R u7 Z720 7),(R (R Z5419 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5831 u115 115),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R Z7120 u24 24),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2717 u84 84) u100 100) u115 115) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1083 22),(R Z5547 u93 93),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2081 u100 100),Z6735,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7437 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5687 u100 100),Z1372,Z1372⟩,⟨(R u108 Z2287 108),Z6851,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3341,(R Z7713 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4817 u93 93),Z548,Z548⟩,⟨(R u65 Z1703 65),Z5766,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2453,(R Z6983 u24 24),Z2453,Z2453⟩,Z3620⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5448 u100 100),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1922,Z5852,Z1922,Z1922⟩,⟨(R Z2771 u125 125),Z7153,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨Z163,Z4347,Z163,Z163⟩,⟨(R u71 Z1163 71),(R Z5568 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R (R Z7512 u24 24) u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4614,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z5703 u100 100),Z1393,Z1393⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,⟨Z3425,(R Z7762 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z588 108),(R Z4846 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1756,Z5785,Z1756,Z1756⟩,⟨(R u57 Z2521 57),Z7050,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3666⟩,⟨⟨(R u1 Z817 1),Z5471,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R Z5991 u28 28),Z1963,Z1963⟩,⟨Z2836,(R Z7205 u28 28),Z2836,Z2836⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R Z5502 u115 115),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2013 71),(R Z6409 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u115 115),Z7293,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4474 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5658 u100 100) u115 115),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2212 u44 44),(R Z6796 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),Z4687,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1579,Z5729,Z1579,Z1579⟩,⟨Z2402,Z6923,Z2402,Z2402⟩,Z3512⟩,⟨⟨(R u14 Z667 14),Z4883,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1813 u100 100),Z5817,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2625,Z7088,Z2625,Z2625⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3955 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z5531 u93 93) u100 100),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R u57 Z2938 57),(R Z7357 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4510 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5674 u100 100),Z1355,Z1355⟩,⟨Z2234,(R Z6834 u24 24),Z2234,Z2234⟩,⟨(R Z3263 u125 125),(R (R Z7689 u24 24) u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z525,(R Z4799 u93 93),Z525,Z525⟩,⟨(R u1 Z1666 1),Z5749,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,Z6956,Z2435,Z2435⟩,Z3591⟩,⟨⟨(R u71 Z733 71),(R Z5423 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨Z2740,(R Z7127 u24 24),Z2740,Z2740⟩,Z3773⟩⟩,⟨⟨⟨Z88,(R Z4031 u115 115),Z88,Z88⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5555 u93 93),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u57 Z2089 57),Z6740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7447 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4562,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,(R Z5691 u100 100),Z1376,Z1376⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6860,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3355,(R Z7733 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4821 u93 93) u115 115),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1723,Z5770,Z1723,Z1723⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6993 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3642⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z5452 u100 100),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1928,Z5862,Z1928,Z1928⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7164,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4358,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5573 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z6763,Z2145,Z2145⟩,⟨(R u121 Z3047 121),(R Z7522 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4622,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1436 90),(R Z5707 u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6893,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3434,Z7773,Z3434,Z3434⟩⟩,⟨⟨(R u108 Z592 108),Z4857,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1760 u100 100),Z5793,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2542 121),Z7059,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674⟩,⟨⟨(R u1 Z825 1),Z5480,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6029,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2843,Z7222,Z2843,Z2843⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5486,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z6051,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2853,(R Z7241 u24 24),Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5579 u93 93) u115 115),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2162 u44 44),Z6772,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3069 u115 115),Z7539,(R Z3069 u115 115),(R Z3069 u115 115)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z5713,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z6900,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,Z7818,Z3452,Z3452⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4864,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨Z2566,Z7068,Z2566,Z2566⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z5508,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2022 71),(R Z6513 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z7300,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4485 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),(R Z5663 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2219 108),Z6813,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3211,Z7609,Z3211,Z3211⟩⟩,⟨⟨Z499,(R Z4700 u115 115),Z499,Z499⟩,⟨(R (R Z1602 u93 93) u96 96),Z5737,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2413,Z6932,Z2413,Z2413⟩,Z3527⟩,⟨⟨Z705,Z4892,Z705,Z705⟩,⟨Z1819,(R Z5823 u115 115),Z1819,Z1819⟩,⟨(R Z2635 u52 52),Z7098,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1032 22),(R Z5538 u93 93),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2070,Z6725,Z2070,Z2070⟩,⟨(R u57 Z2943 57),(R Z7412 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4524,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5680 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2272 108),(R Z6841 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3325,(R (R Z7696 u24 24) u28 28),Z3325,Z3325⟩⟩,⟨⟨Z540,Z4807,Z540,Z540⟩,⟨(R u65 Z1689 65),Z5758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z6964,Z2444,Z2444⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5429 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z5841,Z1903,Z1903⟩,⟨Z2758,(R Z7136 u28 28),Z2758,Z2758⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5561 u93 93) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z6747,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z7454,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4571 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z5696 u100 100),Z1386,Z1386⟩,⟨Z2310,Z6868,Z2310,Z2310⟩,⟨Z3386,(R Z7745 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z579 108),(R Z4838 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨Z2489,Z7011,Z2489,Z2489⟩,Z3653⟩,⟨⟨(R Z806 u78 78),Z5460,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1946,Z5869,Z1946,Z1946⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7179,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5492,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6067,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,(R Z7250 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5583 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2177 108),Z6784,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7578 u24 24) u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z436,(R Z4655 u115 115),Z436,Z436⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,⟨(R u62 Z2360 62),(R Z6906 u24 24),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,Z7831,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u93 93),Z4869,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1771,(R Z5809 u115 115),Z1771,Z1771⟩,⟨Z2585,Z7074,Z2585,Z2585⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5524 u93 93) u100 100),Z943,Z943⟩,⟨Z2041,(R Z6539 u28 28),Z2041,Z2041⟩,⟨Z2914,Z7325,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z320 71),(R Z4490 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5667 u100 100) u115 115),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2223 108),Z6822,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3234 u64 64),(R Z7636 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z514,(R Z4707 u115 115),Z514,Z514⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),Z5742,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32)⟩,⟨Z2428,Z6938,Z2428,Z2428⟩,Z3533⟩,⟨⟨(R u7 Z714 7),Z4899,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5828 u115 115),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2713 u100 100) u115 115) 116),(R Z7107 u24 24),(R u116 (R (R Z2713 u100 100) u115 115) 116),(R u116 (R (R Z2713 u100 100) u115 115) 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5543 u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),Z6732,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2948 57),(R Z7424 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4535 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R Z5684 u100 100),Z1368,Z1368⟩,⟨(R u108 Z2280 108),(R Z6847 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3335,(R Z7707 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z545,(R (R Z4814 u93 93) u100 100),Z545,Z545⟩,⟨(R u65 Z1698 65),Z5762,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,Z6975,Z2450,Z2450⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R Z5445 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,Z5848,Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),Z7147,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4339,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1149 7),(R Z5565 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z6751,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7471,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5700 u100 100) u115 115),Z1390,Z1390⟩,⟨Z2319,Z6886,Z2319,Z2319⟩,⟨Z3413,(R Z7751 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z583,(R Z4843 u100 100),Z583,Z583⟩,⟨Z1744,(R Z5782 u115 115),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z7045,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5465,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1951,Z5957,Z1951,Z1951⟩,⟨Z2827,Z7193,Z2827,Z2827⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z5499 u115 115),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R u71 Z2007 71),(R Z6307 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2873 u115 115),Z7267,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4470 u100 100),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u57 Z1251 57),(R Z5655 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4674 u115 115),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u32 Z1560 32),Z5726,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6919,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3508⟩,⟨⟨(R u14 Z657 14),Z4877,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,Z5814,Z1788,Z1788⟩,⟨Z2596,(R Z7084 u24 24),Z2596,Z2596⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5528 u93 93) u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2048,Z6713,Z2048,Z2048⟩,⟨(R u57 Z2935 57),(R Z7354 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4504 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5671 u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2228,(R Z6831 u24 24),Z2228,Z2228⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7651 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,Z4727,Z519,Z519⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R Z5746 u115 115),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2432,(R Z6948 u24 24),Z2432,Z2432⟩,Z3575⟩,⟨⟨(R u7 Z722 7),(R Z5420 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7121 u24 24),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),(R Z5549 u93 93),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2082 u100 100),(R Z6737 u24 24),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7444 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4552,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R (R Z5688 u100 100) u115 115),Z1373,Z1373⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6853,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3351,(R Z7715 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4818 u93 93),Z551,Z551⟩,⟨(R u65 Z1704 65),Z5767,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6984 u24 24),Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u14 Z771 14),(R (R Z5449 u100 100) u115 115),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1923,(R Z5855 u115 115),Z1923,Z1923⟩,⟨(R u62 Z2774 62),Z7155,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3805⟩⟩,⟨⟨⟨Z178,(R Z4351 u115 115),Z178,Z178⟩,⟨(R u71 Z1165 71),(R Z5569 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7513 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4615,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1423 90),(R Z5704 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2334,(R Z6890 u24 24),Z2334,Z2334⟩,⟨Z3427,(R Z7767 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z589,(R Z4847 u100 100),Z589,Z589⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨Z2530,Z7054,Z2530,Z2530⟩,Z3668⟩,⟨⟨(R u1 Z819 1),Z5472,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6001,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2837,Z7210,Z2837,Z2837⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z5503,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2016 71),(R Z6411 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z7294,Z2878,Z2878⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4478 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R Z5659 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),(R Z6807 u24 24),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3181 62),(R Z7592 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u90 Z482 90),Z4691,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1597,Z5730,Z1597,Z1597⟩,⟨Z2404,Z6924,Z2404,Z2404⟩,Z3515⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4885,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5818 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2629,Z7090,Z2629,Z2629⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5532 u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2055,Z6719,Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z7359 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4512 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5675 u100 100) u115 115),Z1358,Z1358⟩,⟨Z2235,(R Z6836 u24 24),Z2235,Z2235⟩,⟨Z3317,(R (R Z7690 u24 24) u28 28),Z3317,Z3317⟩⟩,⟨⟨Z529,(R Z4801 u100 100),Z529,Z529⟩,⟨(R u1 Z1669 1),Z5750,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2437,(R Z6960 u24 24),Z2437,Z2437⟩,Z3593⟩,⟨⟨(R u71 Z736 71),(R Z5424 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1897,Z5836,Z1897,Z1897⟩,⟨Z2741,(R Z7129 u28 28),Z2741,Z2741⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z5557 u93 93),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u57 Z2093 57),Z6741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4563,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1377,(R Z5692 u100 100),Z1377,Z1377⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6862,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3359,(R Z7734 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z573,(R Z4822 u93 93),Z573,Z573⟩,⟨Z1724,Z5771,Z1724,Z1724⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6994 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R u32 Z777 32),(R Z5453 u100 100),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1930,(R Z5863 u115 115),Z1930,Z1930⟩,⟨(R u62 Z2783 62),Z7166,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4359,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5574 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u44 44),Z6764,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3048 121),(R Z7523 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5709,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6894,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩,⟨⟨Z593,Z4858,Z593,Z593⟩,⟨(R Z1761 u100 100),Z5794,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2550 121),Z7060,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩,⟨⟨(R u1 Z827 1),Z5481,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6031,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2848,(R Z7227 u24 24),Z2848,Z2848⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5487,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R Z6057 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,(R Z7243 u24 24),Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4403 u93 93) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5580 u93 93) u115 115),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u108 Z2164 108),Z6780,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z7547,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4647,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z5714,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),Z6901,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,Z7820,Z3454,Z3454⟩⟩,⟨⟨(R Z647 u78 78),Z4866,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1767,Z5805,Z1767,Z1767⟩,⟨(R Z2581 u52 52),Z7069,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),(R (R Z5521 u93 93) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2023 71),(R Z6515 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2904 u24 24) u52 52) u64 64),Z7302,(R (R (R Z2904 u24 24) u52 52) u64 64),(R (R (R Z2904 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4486 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5664 u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2220 108),Z6815,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3231,Z7613,Z3231,Z3231⟩⟩,⟨⟨Z503,(R Z4702 u115 115),Z503,Z503⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5738 u115 115),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2423,Z6933,Z2423,Z2423⟩,Z3528⟩,⟨⟨(R u7 Z707 7),Z4893,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z5825,Z1822,Z1822⟩,⟨(R Z2637 u52 52),Z7100,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5540 u93 93),Z1049,Z1049⟩,⟨Z2071,Z6726,Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7413 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4526,Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5681 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),(R Z6842 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3326,(R Z7697 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z541,Z4809,Z541,Z541⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2446,Z6965,Z2446,Z2446⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R Z5430 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z5842,Z1905,Z1905⟩,⟨Z2761,Z7137,Z2761,Z2761⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5562 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z7461,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4583,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R Z5697 u100 100),Z1387,Z1387⟩,⟨Z2313,Z6869,Z2313,Z2313⟩,⟨Z3388,(R Z7747 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z580,(R Z4839 u100 100),Z580,Z580⟩,⟨Z1736,(R Z5779 u115 115),Z1736,Z1736⟩,⟨(R u108 Z2498 108),Z7016,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3654⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5462,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1948,Z5871,Z1948,Z1948⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7188,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5493,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6149,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,(R Z7252 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5584 u93 93),Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),Z6785,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7581 u24 24),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R u32 Z1554 32),Z5721,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2362 62),(R Z6907 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,Z7834,Z3501,Z3501⟩⟩,⟨⟨(R u14 Z653 14),Z4874,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1773,(R Z5810 u115 115),Z1773,Z1773⟩,⟨(R Z2586 u52 52),Z7075,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3927 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z5525 u93 93) u100 100),Z954,Z954⟩,⟨Z2042,(R Z6543 u28 28),Z2042,Z2042⟩,⟨(R u116 Z2923 116),(R Z7333 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4494 u100 100) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5668 u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2224 108),Z6828,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3254,(R Z7646 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z515,Z4716,Z515,Z515⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z5743 u115 115),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2429,Z6939,Z2429,Z2429⟩,Z3534⟩,⟨⟨(R u7 Z716 7),Z4901,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5829 u115 115),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116),(R Z7108 u28 28),(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u115 115) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5544 u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z6733,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),(R (R Z7434 u24 24) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4540,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R Z5685 u100 100),Z1369,Z1369⟩,⟨(R u108 Z2281 108),Z6848,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3337,(R Z7709 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z546,(R Z4815 u93 93),Z546,Z546⟩,⟨(R u65 Z1700 65),(R Z5763 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6976,Z2451,Z2451⟩,Z3618⟩,⟨⟨Z758,(R Z5446 u100 100),Z758,Z758⟩,⟨Z1920,Z5850,Z1920,Z1920⟩,⟨(R (R Z2769 u118 118) u125 125),Z7149,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4342,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1158 71),(R Z5566 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z6753 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7491 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5701 u100 100) u115 115),Z1391,Z1391⟩,⟨Z2320,Z6887,Z2320,Z2320⟩,⟨Z3422,(R Z7753 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4844 u100 100) u115 115),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1746,Z5783,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z7046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨Z811,Z5466,Z811,Z811⟩,⟨Z1954,Z5959,Z1954,Z1954⟩,⟨Z2830,Z7195,Z2830,Z2830⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5500 u115 115),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2010 71),(R Z6309 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2874 u115 115),Z7269,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4471 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5656 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2209,Z6792,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4675 u115 115),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u32 Z1562 32),(R Z5727 u115 115),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6920,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3509⟩,⟨⟨(R u14 Z663 14),Z4881,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1790,Z5815,Z1790,Z1790⟩,⟨(R u116 Z2602 116),(R Z7085 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u115 115),(R (R Z5529 u93 93) u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2052,Z6714,Z2052,Z2052⟩,⟨(R u57 Z2936 57),(R Z7355 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4506 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5672 u100 100),Z1341,Z1341⟩,⟨Z2232,(R Z6832 u24 24),Z2232,Z2232⟩,⟨(R (R Z3260 u125 125) u128 128),Z7652,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z522,Z4731,Z522,Z522⟩,⟨Z1659,Z5747,Z1659,Z1659⟩,⟨Z2433,(R Z6949 u28 28),Z2433,Z2433⟩,Z3579⟩,⟨⟨(R u7 Z723 7),(R Z5421 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,Z5833,Z1879,Z1879⟩,⟨Z2719,(R Z7122 u24 24),Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5550 u93 93),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7445 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4554,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,(R Z5689 u100 100),Z1374,Z1374⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6856,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3352,(R Z7717 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z557,(R Z4819 u93 93),Z557,Z557⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨Z2463,(R Z6985 u24 24),Z2463,Z2463⟩,Z3633⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z5450 u100 100),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z7157,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4354,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5570 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z6759,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z7515 u24 24),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4616,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1424 90),(R Z5705 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2336,(R Z6891 u28 28),Z2336,Z2336⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨(R u108 Z590 108),(R Z4848 u100 100),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1758,Z5788,Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z7055,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R u1 Z821 1),Z5477,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1973 u118 118),Z6003,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2838,(R Z7216 u24 24),Z2838,Z2838⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5504,Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z6493 u24 24) u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7297 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4480 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R Z5660 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u44 44),(R Z6808 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u62 Z3182 62),(R Z7594 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4695 u115 115),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1598,Z5731,Z1598,Z1598⟩,⟨Z2407,Z6925,Z2407,Z2407⟩,Z3519⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4887,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5820,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2632,Z7092,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5534 u93 93),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z2058,(R Z6720 u24 24),Z2058,Z2058⟩,⟨(R u57 Z2940 57),(R Z7400 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4514,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5677 u100 100),Z1359,Z1359⟩,⟨Z2241,(R Z6838 u24 24),Z2241,Z2241⟩,⟨Z3319,(R (R Z7691 u24 24) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z531,Z4802,Z531,Z531⟩,⟨(R u1 Z1672 1),Z5752,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,(R Z6961 u28 28),Z2439,Z2439⟩,Z3595⟩,⟨⟨(R u71 Z739 71),(R Z5425 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1898,Z5837,Z1898,Z1898⟩,⟨Z2743,(R Z7130 u28 28),Z2743,Z2743⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5558 u93 93),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u57 Z2095 57),Z6742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4564,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R (R Z5693 u100 100) u115 115),Z1379,Z1379⟩,⟨Z2295,Z6863,Z2295,Z2295⟩,⟨Z3382,(R Z7736 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z576 108),(R Z4823 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6996 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z791,Z5454,Z791,Z791⟩,⟨Z1931,(R Z5864 u115 115),Z1931,Z1931⟩,⟨(R u62 Z2786 62),Z7173,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4374 u93 93) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5575 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u44 44),Z6766,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3056 121),(R Z7524 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4630 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5710,Z1458,Z1458⟩,⟨(R (R Z2345 u110 110) u125 125),Z6895,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3443,Z7779,Z3443,Z3443⟩⟩,⟨⟨Z599,Z4860,Z599,Z599⟩,⟨(R Z1762 u100 100),Z5795,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z7061,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),Z5482,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6041,Z1977,Z1977⟩,⟨Z2849,(R Z7228 u28 28),Z2849,Z2849⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z5488,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z6059 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R Z7248 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5581 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u108 Z2166 108),(R Z6782 u24 24),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7568 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4650,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5715,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),Z6902,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,Z7822,Z3456,Z3456⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4867,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1768,Z5806,Z1768,Z1768⟩,⟨(R Z2582 u52 52),(R Z7072 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R (R Z5522 u93 93) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2030,(R Z6533 u28 28),Z2030,Z2030⟩,⟨(R u116 Z2910 116),(R Z7310 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4487 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5665 u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2221 108),(R Z6818 u24 24),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z3232 u64 64),(R (R Z7633 u24 24) u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z509,(R Z4703 u115 115),Z509,Z509⟩,⟨(R Z1604 u96 96),Z5739,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2425,(R Z6936 u28 28),Z2425,Z2425⟩,Z3530⟩,⟨⟨(R u7 Z710 7),(R Z4896 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R Z2638 u52 52),Z7102,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4003 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5541 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,Z6728,Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z7416,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4530,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5682 u100 100) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2275 108),(R Z6843 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3328,(R Z7704 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z543,Z4811,Z543,Z543⟩,⟨(R u65 Z1694 65),Z5760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2448,Z6968,Z2448,Z2448⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R Z5443 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1909,(R Z5845 u115 115),Z1909,Z1909⟩,⟨Z2764,Z7140,Z2764,Z2764⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5563 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z7463,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z386,Z4590,Z386,Z386⟩,⟨Z1388,(R (R Z5698 u100 100) u115 115),Z1388,Z1388⟩,⟨Z2316,Z6884,Z2316,Z2316⟩,⟨Z3390,(R Z7748 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z581 108),(R Z4841 u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1738,(R Z5780 u115 115),Z1738,Z1738⟩,⟨(R (R Z2504 u110 110) u128 128),Z7019,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3656⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5463,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1949,Z5872,Z1949,Z1949⟩,⟨Z2825,(R Z7191 u24 24),Z2825,Z2825⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5497,Z859,Z859⟩,⟨(R u7 Z1996 7),Z6151,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R Z7254 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4419 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5586 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6786,Z2189,Z2189⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7582 u24 24),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u14 Z453 14),Z4667,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u32 Z1555 32),Z5723,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6909,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3503⟩,⟨⟨(R u14 Z654 14),Z4875,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1779,Z5811,Z1779,Z1779⟩,⟨(R u116 Z2589 116),Z7077,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5526 u93 93) u100 100),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2044,Z6617,Z2044,Z2044⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7343 u24 24) u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4495 u100 100) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R Z5669 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2225 108),(R (R Z6829 u24 24) u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3257,(R Z7647 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z517,Z4722,Z517,Z517⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z5744 u115 115),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2430,Z6941,Z2430,Z2430⟩,Z3572⟩,⟨⟨(R u7 Z719 7),Z4903,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5830 u115 115),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116),(R (R Z7118 u24 24) u28 28),(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u115 115) 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1082 22),(R (R Z5546 u93 93) u115 115),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2079 u100 100),Z6734,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7436 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4545,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R Z5686 u100 100),Z1370,Z1370⟩,⟨(R u108 Z2284 108),Z6849,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3339,(R Z7712 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4816 u93 93),Z547,Z547⟩,⟨(R u65 Z1701 65),Z5765,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,(R (R Z6982 u24 24) u28 28),Z2452,Z2452⟩,Z3619⟩,⟨⟨(R u32 (R u14 Z761 14) 32),(R Z5447 u100 100),(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1921,Z5851,Z1921,Z1921⟩,⟨(R (R Z2770 u118 118) u125 125),Z7152,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4343,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1161 71),(R (R Z5567 u93 93) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z6754 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7511,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4610,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1392,(R Z5702 u100 100),Z1392,Z1392⟩,⟨Z2321,Z6888,Z2321,Z2321⟩,⟨Z3424,(R Z7760 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z587 108),(R Z4845 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1755,Z5784,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z7048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u1 Z814 1),Z5469,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z5989 u28 28),Z1957,Z1957⟩,⟨Z2832,(R Z7204 u24 24),Z2832,Z2832⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z899 90),(R Z5501 u115 115),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),(R Z6311 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u115 115),Z7275,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4472 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5657 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2210 u44 44),(R Z6795 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4686,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1566,Z5728,Z1566,Z1566⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,Z3510⟩,⟨⟨(R u14 Z665 14),Z4882,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1791,Z5816,Z1791,Z1791⟩,⟨(R (R Z2611 u118 118) u122 122),Z7086,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R (R Z5530 u93 93) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2053,Z6715,Z2053,Z2053⟩,⟨(R u57 Z2937 57),(R Z7356 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4508 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R Z5673 u100 100),Z1352,Z1352⟩,⟨Z2233,(R Z6833 u24 24),Z2233,Z2233⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7688 u24 24) u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z523,Z4732,Z523,Z523⟩,⟨(R u1 Z1663 1),Z5748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6950,Z2434,Z2434⟩,Z3589⟩,⟨⟨(R u7 Z725 7),(R Z5422 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,Z5834,Z1893,Z1893⟩,⟨Z2735,(R Z7123 u24 24),Z2735,Z2735⟩,Z3764⟩⟩,⟨⟨⟨Z87,(R Z4030 u115 115),Z87,Z87⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5552 u93 93),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u57 Z2086 57),Z6739,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z7446 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4561,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z5690 u100 100),Z1375,Z1375⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6857,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3353,(R Z7718 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4820 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1712,(R Z5769 u115 115),Z1712,Z1712⟩,⟨Z2469,(R Z6991 u24 24),Z2469,Z2469⟩,Z3635⟩,⟨⟨(R u14 Z773 14),(R Z5451 u100 100),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z7158,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4356,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1169 71),(R Z5571 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6761,Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R Z7517 u24 24),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4618,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1430,(R Z5706 u100 100),Z1430,Z1430⟩,⟨Z2339,Z6892,Z2339,Z2339⟩,⟨Z3430,Z7771,Z3430,Z3430⟩⟩,⟨⟨(R u108 Z591 108),Z4853,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1759 u100 100),(R Z5791 u115 115),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2541 121),(R Z7058 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R u1 Z823 1),Z5479,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6005,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2842,(R Z7217 u28 28),Z2842,Z2842⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z919 20),Z5505,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2019 71),(R (R Z6495 u24 24) u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u24 24) u52 52) u64 64),Z7298,(R (R (R Z2900 u24 24) u52 52) u64 64),(R (R (R Z2900 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5661 u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2216 108),Z6810,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u62 Z3191 62),(R Z7596 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4698 u115 115),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5732,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2411,Z6927,Z2411,Z2411⟩,Z3522⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4888,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5821,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2633,(R Z7096 u24 24),Z2633,Z2633⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3993 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5535 u93 93),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2059,(R Z6721 u28 28),Z2059,Z2059⟩,⟨(R u57 Z2941 57),Z7404,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4516,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5678 u100 100),Z1361,Z1361⟩,⟨(R u108 Z2269 108),(R Z6839 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3321,(R (R Z7692 u24 24) u28 28),Z3321,Z3321⟩⟩,⟨⟨Z535,Z4803,Z535,Z535⟩,⟨(R u1 Z1674 1),Z5753,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2441,Z6962,Z2441,Z2441⟩,Z3596⟩,⟨⟨(R u71 Z740 71),(R (R Z5426 u93 93) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,Z5839,Z1899,Z1899⟩,⟨Z2744,(R Z7131 u28 28),Z2744,Z2744⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5559 u93 93),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6743,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4566,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z5694 u100 100),Z1381,Z1381⟩,⟨Z2304,Z6864,Z2304,Z2304⟩,⟨Z3384,(R Z7741 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4824 u93 93),Z577,Z577⟩,⟨Z1729,Z5773,Z1729,Z1729⟩,⟨(R u108 Z2485 108),(R Z6998 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨Z802,Z5457,Z802,Z802⟩,⟨Z1937,(R Z5866 u115 115),Z1937,Z1937⟩,⟨(R u62 (R u22 Z2787 22) 62),Z7174,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R (R Z4376 u93 93) u100 100),Z194,Z194⟩,⟨(R u71 Z1175 71),(R Z5576 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u44 44),(R Z6769 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z3057 121),(R Z7526 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4631 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5711,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6896,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7800,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z609 14),Z4862,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1763,(R Z5797 u115 115),Z1763,Z1763⟩,⟨(R Z2556 u115 115),Z7063,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3689⟩,⟨⟨(R u65 Z843 65),Z5484,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z6047,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,(R (R Z7238 u24 24) u28 28),Z2850,Z2850⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35237 ok35237)
