import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s16245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1044917586854330388) (lf 90117) (lf 90117)) (lf 11879702695) (lf 131957033582820) (lf 125353386082390)) (node (node (lf 79174300680324) (lf 891813892027105312) (lf 79174300680324) (lf 79174300680324)) (lf 96114251527134608588390430) (lf 8121147495) (lf 704584)) (node (lf 47832447000599) (lf 614469) (lf 3244321) (lf 131948912230464)) (node (lf 55528894275589) (lf 17114587355) (lf 3391851) (lf 6272631650169745866760))) (node (node (node (lf 1204359) (lf 7305793440084505690132) (lf 1204359) (lf 1204359)) (lf 11216124835161333678096) (lf 69826572574767) (lf 983064)) (node (node (lf 1433759) (lf 936849888703545382) (lf 1433759) (lf 1433759)) (lf 97322144410151951708749891) (lf 3080313) (lf 15436824678)) (node (lf 1270031589404983306) (lf 7449862223) (lf 3178801) (lf 1035953266674679908)) (node (lf 8486322024707295297670) (lf 7181459523) (lf 3449251) (lf 1071957875511640072))) (node (node (node (lf 10000375941) (lf 7231844335302459260950) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 9372026984762366017742) (lf 16107044908)) (node (node (lf 14026940557) (lf 127556101013566) (lf 14026940557) (lf 14026940557)) (lf 56629748359235) (lf 3227907) (lf 139653681234026)) (node (lf 10805829783) (lf 16174948559) (lf 3490115) (lf 6493920521460625080328)) (node (lf 15637881009) (lf 125909316706469) (lf 9060401176) (lf 828743704692031500))) (node (node (node (lf 9739988966106397196292) (lf 936849887629803542) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 9076653869361651925142) (lf 132506722107568) (lf 14631223350)) (node (lf 10403094675) (lf 1477224663142154308) (lf 3244303) (lf 14630322228)) (node (lf 2617548835) (lf 12618104422856248672326) (lf 3211615) (lf 828744803935240200)) (node (lf 24741897609229) (lf 131407277777063) (lf 16107044871) (lf 7674566187574735667212)))) (node (node (node (node (lf 155659) (lf 8191075026037589147668) (lf 155659) (lf 155659)) (lf 12819226795) (lf 1630361895557480490) (lf 139647037456470)) (node (node (lf 385055) (lf 7305793446681575456800) (lf 385055) (lf 385055)) (lf 17114325151) (lf 8523800663) (lf 15704342600)) (node (lf 100615985488019) (lf 663565) (lf 3227943) (lf 131948912230472)) (node (lf 1368103) (lf 1144036915530023070) (lf 3285391) (lf 828753600028393480))) (node (node (node (lf 1597587) (lf 1044943975133790228) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 110620845065368920025317422) (lf 8053653528)) (node (node (lf 1187857) (lf 8191237165519779430438) (lf 1187857) (lf 1187857)) (lf 14161600707) (lf 1720444884563640382) (lf 17047437438)) (node (lf 1302559) (lf 16040730831) (lf 3391797) (lf 5682227753418909384712)) (node (lf 12416589991) (lf 15369789603) (lf 3187075) (lf 1044946173351772168))) (node (node (node (lf 13221798021) (lf 1044923084546768918) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578646) (lf 9372022478413690945710) (lf 524340)) (node (node (lf 11879587985) (lf 936857586492899398) (lf 11879587985) (lf 11879587985)) (lf 98530627489893313900199942) (lf 3514795) (lf 4832264236)) (node (lf 12819095707) (lf 5839151171) (lf 3260743) (lf 7305577260705321746440)) (node (lf 1044931881714614408) (lf 1044961022799544484) (lf 131950455947288) (lf 7453151215494289850380))) (node (node (node (lf 79174032212100) (lf 7674728322658879438870) (lf 79174032212100) (lf 79174032212100)) (lf 1564843) (lf 811059) (lf 131953610063926)) (node (lf 12013723795) (lf 7181262915) (lf 3195157) (lf 119858981945398)) (node (lf 6644097059) (lf 122610245001371) (lf 3514795) (lf 1044917586049024008)) (node (lf 1351104630041640972) (lf 135805726941383) (lf 1138808) (lf 828759097855049740)))) (node (node (node (node (lf 548883) (lf 7305649324896429572116) (lf 548883) (lf 548883)) (lf 16040583343) (lf 129207851638955) (lf 360472)) (node (node (lf 1187975) (lf 8781532972581023940640) (lf 1187975) (lf 1187975)) (lf 35738356162593) (lf 7986667575) (lf 1785942)) (node (lf 819742003734659206) (lf 5436465223) (lf 3162411) (lf 1080992560946430024)) (node (lf 10846928735012479320070) (lf 1712289) (lf 3457393) (lf 6494019600652427411464))) (node (node (node (lf 2483101701) (lf 1044957169273520148) (lf 2483101701) (lf 2483101701)) (lf 1499315) (lf 132507192090831) (lf 12214255660)) (node (node (lf 5435957261) (lf 127555698245674) (lf 5435957261) (lf 5435957261)) (lf 8338874188302428700867) (lf 140203773386943) (lf 15301804132)) (node (lf 6375612447) (lf 14966972615) (lf 3522871) (lf 6493884492663606050824)) (node (lf 15637733513) (lf 15772442787) (lf 3383707) (lf 1071984263790706696))) (node (node (node (lf 319495) (lf 7231871356900223533078) (lf 319495) (lf 319495)) (lf 105015777091735) (lf 202317723713584) (lf 15435874356)) (node (node (lf 1204243) (lf 127557308973136) (lf 1204243) (lf 1204243)) (lf 1035941177349128326) (lf 3211529) (lf 126450682888236)) (node (lf 14966841503) (lf 14698569923) (lf 3457353) (lf 1044916486537379848)) (node (lf 1400875) (lf 56631493189671) (lf 524295) (lf 8781316788803793485836))) (node (node (node (lf 614411) (lf 1044949472826228758) (lf 614411) (lf 614411)) (lf 12819259547) (lf 2023635) (lf 704576)) (node (lf 1220629) (lf 981897982089117834) (lf 3277079) (lf 100063611895862)) (node (lf 15235063971) (lf 120410617757850) (lf 3457381) (lf 6493974564656153624584)) (node (lf 3288719399) (lf 8781695141208057757862) (lf 4832198663) (lf 1071957875780075532)))) (node (node (node (node (lf 1138821) (lf 7305703368091958116372) (lf 1138821) (lf 1138821)) (lf 62125695672337) (lf 1957999) (lf 15301640216)) (node (node (lf 1302667) (lf 127555698196516) (lf 1302667) (lf 1302667)) (lf 4765294659) (lf 139654554501302) (lf 16107044950)) (node (lf 18143619751945) (lf 6375989323) (lf 3309867) (lf 128657491050582)) (node (lf 12282290339) (lf 7181475939) (lf 3252619) (lf 891813890416492552))) (node (node (node (lf 2483200005) (lf 6125039690877872898070) (lf 2483200005) (lf 2483200005)) (lf 1466515) (lf 140203907735727) (lf 1785900)) (node (node (lf 3288604689) (lf 7674728336952530599984) (lf 3288604689) (lf 3288604689)) (lf 15369543813) (lf 140203706269886) (lf 15436021862)) (node (lf 4228112407) (lf 7583965263) (lf 3375425) (lf 5682263782215928414216)) (node (lf 12416491657) (lf 1603336999258325028) (lf 9060401163) (lf 6051198665889813790732))) (node (node (node (lf 1368199) (lf 7305703369191469744150) (lf 1368199) (lf 1368199)) (lf 105015642841255) (lf 132506789224625) (lf 17046683700)) (node (node (lf 1812127763) (lf 1044957172494745668) (lf 1812127763) (lf 1812127763)) (lf 44535120453701) (lf 3326217) (lf 1144040757645852716)) (node (lf 1297054836638023696) (lf 14094467220) (lf 3342667) (lf 6051207670890045292552)) (node (lf 15771984035) (lf 13208400242012121219110) (lf 15301640199) (lf 6493929530858903093260))) (node (node (node (lf 1663115) (lf 7674593220167616217120) (lf 1663115) (lf 1663115)) (lf 69823350956087) (lf 1728691) (lf 15704342592)) (node (lf 10000416900) (lf 8634058124478159274122) (lf 3195163) (lf 5771952192)) (node (lf 1351717) (lf 1576312102153994270) (lf 3408231) (lf 7305631303900850290696)) (node (lf 4228243499) (lf 132506789404901) (lf 125351036813323) (lf 828744804740546580))))) (node (node (node (node (node (lf 155653) (lf 828750302298767380) (lf 155653) (lf 155653)) (lf 12819243183) (lf 1925227) (lf 126452897726550)) (node (node (lf 9463480452) (lf 936849888300892192) (lf 9463480452) (lf 9463480452)) (lf 12819292335) (lf 8121147479) (lf 1785928)) (node (lf 84022336846697872777953286) (lf 614413) (lf 3277089) (lf 139646433148992)) (node (lf 15369281699) (lf 14967070879) (lf 3441003) (lf 6493992579054663139336))) (node (node (node (lf 1597575) (lf 8191237155624174780436) (lf 1597575) (lf 1597575)) (lf 16174686383) (lf 69826438324327) (lf 4832198680)) (node (node (lf 1695903) (lf 999900283486847014) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 2089087) (lf 15705260138)) (node (lf 14698143899) (lf 14027448523) (lf 3211569) (lf 1144040757646000230)) (node (lf 11879637157) (lf 15504023779) (lf 3473785) (lf 7305793433487435923464))) (node (node (node (lf 11074117765) (lf 7305631311597431685142) (lf 11074117765) (lf 11074117765)) (lf 30239992635415) (lf 9372026984762366017710) (lf 983084)) (node (node (lf 10805715081) (lf 891820490707484740) (lf 10805715081) (lf 10805715081)) (lf 47834058006599) (lf 3318163) (lf 16107110512)) (node (lf 12819112095) (lf 16174948497) (lf 3162439) (lf 828743704423596040)) (node (lf 15637880969) (lf 128108474179749) (lf 14630838296) (lf 7010429357724455305228))) (node (node (node (lf 79791760533807327459983364) (lf 999900282413105174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9076626847213796245654) (lf 974947) (lf 125356540198966)) (node (lf 12013707411) (lf 1477220814650114056) (lf 3260687) (lf 126450682888244)) (node (lf 2885984291) (lf 12618104422856248672278) (lf 3277151) (lf 7305586267904576503816)) (node (lf 26941055082509) (lf 135805324288199) (lf 16107044875) (lf 1044926382410612748)))) (node (node (node (node (lf 286731) (lf 1044923084412551188) (lf 286731) (lf 286731)) (lf 16040452267) (lf 131407411962059) (lf 125358956437604)) (node (node (lf 647199) (lf 7674728328156437577760) (lf 647199) (lf 647199)) (lf 140200551833775) (lf 8523800631) (lf 16107044936)) (node (lf 86871553228934) (lf 565261) (lf 3260711) (lf 1053968763756265544)) (node (lf 30239724199971) (lf 1827025) (lf 3342703) (lf 7231871349203642138632))) (node (node (node (lf 1597603) (lf 8191291198819703324692) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 110621361574202983892762670) (lf 8053768216)) (node (node (lf 1140957193) (lf 8191291208715307974694) (lf 1140957193) (lf 1140957193)) (lf 15235342531) (lf 1720444884563509310) (lf 126459138850916)) (node (lf 2214846491) (lf 13893198023) (lf 3424565) (lf 5903588682303826657288)) (node (lf 15637815463) (lf 15772475619) (lf 3219847) (lf 8191291192222633558024))) (node (node (node (lf 1105927) (lf 6272631657866327261206) (lf 1105927) (lf 1105927)) (lf 11437512780695877238806) (lf 1974385) (lf 589876)) (node (node (lf 14027071633) (lf 127556637884486) (lf 14027071633) (lf 14027071633)) (lf 98531217785703672605851654) (lf 3547567) (lf 139646432870444)) (node (lf 14966579355) (lf 1794259) (lf 3293511) (lf 7453151213295266594824)) (node (lf 1044936279761125512) (lf 125909249589412) (lf 9060679704) (lf 7674512144379207122956))) (node (node (node (lf 106507) (lf 1044942875756363798) (lf 106507) (lf 106507)) (lf 1564827) (lf 679987) (lf 12214796342)) (node (lf 14161207443) (lf 12175328513094792527882) (lf 3162391) (lf 1026920777310191670)) (node (lf 11208532131) (lf 122060489244874) (lf 3375461) (lf 5903651732698609958920)) (node (lf 1351106279510409228) (lf 131407143297191) (lf 17046757502) (lf 891813890684928012)))) (node (node (node (node (lf 548899) (lf 7305658332095684329492) (lf 548899) (lf 548899)) (lf 1450033) (lf 130857656139978) (lf 524312)) (node (node (lf 1302673) (lf 1044943975939096608) (lf 1302673) (lf 1302673)) (lf 175926223028272) (lf 17114783975) (lf 15301640278)) (node (lf 18143619768341) (lf 6376005711) (lf 3195179) (lf 1144042956669141064)) (node (lf 10847144907794593103878) (lf 14899871904) (lf 3482023) (lf 1044928581165465608))) (node (node (node (lf 4630585349) (lf 5903651740395191353366) (lf 4630585349) (lf 4630585349)) (lf 12282388643) (lf 132507192090799) (lf 524332)) (node (node (lf 2214731785) (lf 882806693846089776) (lf 2214731785) (lf 2214731785)) (lf 1613893) (lf 140204243271902) (lf 139653278580836)) (node (lf 2080595991) (lf 16040714439) (lf 3277119) (lf 828739306377019400)) (node (lf 12416589989) (lf 1876069) (lf 3441023) (lf 5534689831825006821388))) (node (node (node (lf 581639) (lf 7305658333195195957270) (lf 581639) (lf 581639)) (lf 101717107859607) (lf 202317723467824) (lf 15704342580)) (node (node (lf 1543675923) (lf 130857454469230) (lf 1543675923) (lf 1543675923)) (lf 126457193447558) (lf 3227913) (lf 128649974579244)) (node (lf 8191210140627843104918) (lf 14698569875) (lf 3490121) (lf 8781316786604770230280)) (node (lf 10994466657705893576714) (lf 61029808136231) (lf 524299) (lf 5903633720499123699724))) (node (node (node (lf 1155211) (lf 7674584212968361459744) (lf 1155211) (lf 1155211)) (lf 12819194011) (lf 2023603) (lf 1785920)) (node (lf 29138736029715) (lf 1053955576127045770) (lf 3293463) (lf 9371981917422762115126)) (node (lf 11476983971) (lf 1826911) (lf 3506533) (lf 828750301493461000)) (node (lf 4228259887) (lf 9076843046387410583718) (lf 4832198667) (lf 1044943974596919308)))) (node (node (node (node (lf 1204357) (lf 891813891221798932) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 62129856929895) (lf 15435874328)) (node (node (lf 1302663) (lf 7674728330355460833316) (lf 1302663) (lf 1302663)) (lf 5033746499) (lf 25233924214) (lf 983126)) (node (lf 1261025489527685128) (lf 7449731147) (lf 3391789) (lf 131956025983062)) (node (lf 12282355879) (lf 6778806307) (lf 3375481) (lf 936849886690279432))) (node (node (node (lf 10000343173) (lf 6493974572352735019030) (lf 10000343173) (lf 10000343173)) (lf 169328347856932) (lf 140203773485287) (lf 15301640236)) (node (node (lf 5436088337) (lf 8191237171017337569328) (lf 5436088337) (lf 5436088337)) (lf 125357547602052) (lf 3162371) (lf 139653412798566)) (node (lf 6375596055) (lf 7583965257) (lf 3440961) (lf 5903624711100845686792)) (node (lf 15637880997) (lf 1603336999258325028) (lf 1105944) (lf 6124985642184786214924))) (node (node (node (lf 1630343) (lf 7674638250666331865110) (lf 1630343) (lf 1630343)) (lf 105015642742935) (lf 132507124957392) (lf 12214337590)) (node (node (lf 3422740499) (lf 1071984267817238596) (lf 3422740499) (lf 3422740499)) (lf 40136939708425) (lf 3195149) (lf 100061329932340)) (node (lf 1297071879269629968) (lf 47834326425623) (lf 3178833) (lf 6124994647185017716744)) (node (lf 1053937981793255562) (lf 13208400238163494748198) (lf 15301640203) (lf 7231799293808627335180))) (node (node (node (lf 1155085) (lf 7231916398394055458848) (lf 1155085) (lf 1155085)) (lf 69823350956079) (lf 135255098540210) (lf 16107044928)) (node (lf 1237015) (lf 5436432453) (lf 3277083) (lf 8053653568)) (node (lf 29140078338083) (lf 1576329145188204574) (lf 3424615) (lf 7674566185375712411656)) (node (lf 4228243495) (lf 15638257893) (lf 9060679724) (lf 7305586274501646270484))))) (node (node (node (node (node (lf 286725) (lf 7305631310497920057364) (lf 286725) (lf 286725)) (lf 16040468655) (lf 61030076604459) (lf 131950455947350)) (node (node (lf 253969) (lf 999900283084193824) (lf 253969) (lf 253969)) (lf 12819292319) (lf 8121147447) (lf 15301640264)) (node (lf 84023517438318590189256710) (lf 663621) (lf 3162407) (lf 1144040757645852736)) (node (lf 15369281669) (lf 17114587295) (lf 3539307) (lf 828752500516749320))) (node (node (node (lf 1204363) (lf 7674737328758622568468) (lf 1204363) (lf 1204363)) (lf 16174686353) (lf 61030076833871) (lf 8053424152)) (node (node (lf 1695919) (lf 127555698212902) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 69826438225983) (lf 16107913328)) (node (lf 14698111123) (lf 14027448519) (lf 3260721) (lf 5460866824533992112136)) (node (lf 12416508069) (lf 15772459235) (lf 3506553) (lf 8191237149027105013768))) (node (node (node (lf 13221601413) (lf 7674566193072293806102) (lf 13221601413) (lf 13221601413)) (lf 34638307581975) (lf 8855513644349823500462) (lf 17046683692)) (node (node (lf 11879456905) (lf 936856486981271620) (lf 11879456905) (lf 11879456905)) (lf 56630687899719) (lf 3449251) (lf 139654083887216)) (node (lf 14966595743) (lf 131955422773392) (lf 3211591) (lf 7010429355525432049672)) (node (lf 828759099600830600) (lf 127558718603460) (lf 125353386082328) (lf 7231790286609372577804))) (node (node (node (lf 9740205138888510980100) (lf 127555698081814) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653868811560468630) (lf 974899) (lf 126456051843126)) (node (lf 14161191059) (lf 1477224663142137864) (lf 3293455) (lf 139646433034292)) (node (lf 2886000675) (lf 12618104419007622332438) (lf 3318163) (lf 7674521149379438624776)) (node (lf 1351106279510458404) (lf 128108608413863) (lf 1106040) (lf 828755799320117260)))) (node (node (node (node (lf 548875) (lf 6272631656766815633428) (lf 548875) (lf 548875)) (lf 12819226791) (lf 131407411962027) (lf 125353386246244)) (node (node (lf 81605370723245044590002182) (lf 8191237162221244547104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 140200551833759) (lf 7986798679) (lf 983112)) (node (lf 100065692762246) (lf 1695823) (lf 3309863) (lf 1080990361923141704)) (node (lf 56628540137507) (lf 1826977) (lf 3375473) (lf 7674593206973476683784))) (node (node (node (lf 7158066364012550996100) (lf 1044949472692011028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3557187619) (lf 132507192090855) (lf 131949449314328)) (node (node (lf 2214731789) (lf 1071984265803972646) (lf 2214731789) (lf 2214731789)) (lf 14161633475) (lf 140204310388959) (lf 128658162139236)) (node (lf 2214846487) (lf 14966972619) (lf 3522869) (lf 6051162634893771505672)) (node (lf 12416508041) (lf 15504007363) (lf 3416479) (lf 1044949471886704648))) (node (node (node (lf 73735) (lf 6493992586751244533782) (lf 73735) (lf 73735)) (lf 105015777091763) (lf 62129856716849) (lf 1785908)) (node (node (lf 14027202705) (lf 127556906319946) (lf 14027202705) (lf 14027202705)) (lf 98531217821735768159698950) (lf 3383707) (lf 4832362540)) (node (lf 12819095703) (lf 1728707) (lf 3342663) (lf 7674512142180183867400)) (node (lf 1044936280432230536) (lf 127558718357668) (lf 139647037456408) (lf 8191020978444014092300))) (node (node (node (lf 221195) (lf 8781532967083465801750) (lf 221195) (lf 221195)) (lf 1466539) (lf 1666396739890462770) (lf 139650191573046)) (node (lf 12013756563) (lf 129207314800843) (lf 3211543) (lf 1035927976699150390)) (node (lf 11476967587) (lf 122060489244826) (lf 3391845) (lf 6051252706886319079432)) (node (lf 1433647) (lf 9076870068535266394310) (lf 3490021387) (lf 936849886958714892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674593213570546450452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62125695688749) (lf 130857656139946) (lf 589848)) (node (node (lf 1433745) (lf 1044949473497317408) (lf 1433745) (lf 1433745)) (lf 175926223028256) (lf 17114783927) (lf 15435874390)) (node (lf 13745439023113) (lf 7449747535) (lf 3244331) (lf 1144046255204073544)) (node (lf 10847144912193109417990) (lf 1859683) (lf 3359091) (lf 828759097586614280))) (node (node (node (lf 1409392645) (lf 8191048005539336503318) (lf 1409392645) (lf 1409392645)) (lf 12282388627) (lf 140203907735783) (lf 589868)) (node (node (lf 3288473609) (lf 891813893100847152) (lf 3288473609) (lf 3288473609)) (lf 6778593349) (lf 140204243271870) (lf 128658296356966)) (node (lf 4228112411) (lf 16040845519) (lf 3309887) (lf 7305541231908302716936)) (node (lf 11879620745) (lf 195719848542276) (lf 9059893259) (lf 5682263784414951669772))) (node (node (node (lf 1122439) (lf 7674593214670058078230) (lf 1122439) (lf 1122439)) (lf 135802102669479) (lf 132507192074449) (lf 16107044916)) (node (node (lf 3422724115) (lf 8191291225207982391364) (lf 3422724115) (lf 3422724115)) (lf 126457663250566) (lf 3260681) (lf 8053653548)) (node (lf 1318945) (lf 1728709) (lf 3195211) (lf 5682272789415183171592)) (node (lf 90068884478223274941366282) (lf 65427854647335) (lf 1105992) (lf 6051207673089068548108))) (node (node (node (lf 1269899) (lf 7231871362397781671968) (lf 1269899) (lf 1269899)) (lf 104465551409306) (lf 1859795) (lf 15301640256)) (node (lf 29138736029701) (lf 1053962173398212746) (lf 3490073) (lf 1080963974181027894)) (node (lf 15235113123) (lf 69825364418639) (lf 3539301) (lf 7010483398720960593928)) (node (lf 7449485359) (lf 9076870068535266164902) (lf 9060401196) (lf 1044946173620207628)))) (node (node (node (node (lf 1335429) (lf 936849887495585812) (lf 1335429) (lf 1335429)) (lf 11215908654132681342992) (lf 69826572574827) (lf 15704342552)) (node (node (lf 1433735) (lf 8191291207615796346916) (lf 1433735) (lf 1433735)) (lf 5570617411) (lf 25233924214) (lf 17046683734)) (node (lf 1261025489527668744) (lf 6375989319) (lf 3440941) (lf 139652607492182)) (node (lf 15503581351) (lf 7181492323) (lf 3408249) (lf 999900281473581064))) (node (node (node (lf 11074084997) (lf 828750302432985110) (lf 11074084997) (lf 11074084997)) (lf 169328347856916) (lf 140203773485263) (lf 15435874348)) (node (node (lf 5436219409) (lf 8191291214212866113584) (lf 5436219409) (lf 5436219409)) (lf 1630279) (lf 3187075) (lf 131957099724906)) (node (lf 6375858207) (lf 7583965201) (lf 3522881) (lf 6051198663690790535176)) (node (lf 15637717129) (lf 195719848296484) (lf 9060057112) (lf 6272559594774731063308))) (node (node (node (lf 40133852209157) (lf 882806692101259286) (lf 40133852209157) (lf 40133852209157)) (lf 135802505322647) (lf 132507124957360) (lf 12214403126)) (node (lf 5570224147) (lf 44535120453641) (lf 3162383) (lf 4832362548)) (node (lf 10625612834976808763408) (lf 52232641372183) (lf 3342673) (lf 6272568599774962565128)) (node (lf 26941055131685) (lf 128108608643271) (lf 15435874315) (lf 7305586270103599759372))) (node (node (node (lf 9887652990688889487364) (lf 7305703374689027883040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 69823216672815) (lf 2023543) (lf 983104)) (node (lf 30238247673875) (lf 663627) (lf 3178785) (lf 139646433034304)) (node (lf 29140078338053) (lf 12913288357382309134366) (lf 3457383) (lf 8191075019440519381000)) (node (lf 7449468967) (lf 16175145191) (lf 9060401204) (lf 7674521155976508391444))))) (node (node (node (node (node (lf 548869) (lf 7674566191972782178324) (lf 548869) (lf 548869)) (lf 11745452199) (lf 1630363545429098570) (lf 9060679766)) (node (node (lf 647185) (lf 127555698163744) (lf 647185) (lf 647185)) (lf 17114325175) (lf 8523800679) (lf 15435874376)) (node (lf 84023517546408279781031942) (lf 5436383245) (lf 3211559) (lf 126450683002952)) (node (lf 125355399856260) (lf 140202699612319) (lf 3260783) (lf 1044925282630533128))) (node (node (node (lf 1335443) (lf 8191246162823429537812) (lf 1335443) (lf 1335443)) (lf 131953275027600) (lf 69826438291503) (lf 8053587992)) (node (node (lf 7600842271574581133446) (lf 7674728331454972461094) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 13624729795) (lf 1720444884563640414) (lf 1785976)) (node (lf 981871590588432522) (lf 14966989007) (lf 3309873) (lf 5534653800828964536328)) (node (lf 15637733541) (lf 15369789635) (lf 3539321) (lf 7674737322161552801800))) (node (node (node (lf 11074183301) (lf 8191075027137100775446) (lf 11074183301) (lf 11074183301)) (lf 65424633159703) (lf 9372026984762097385646) (lf 12214255668)) (node (node (lf 14026940553) (lf 1071964475802632260) (lf 14026940553) (lf 14026940553)) (lf 56630687883331) (lf 3482023) (lf 17046683768)) (node (lf 10671579287) (lf 1728595) (lf 3227975) (lf 7231790284410349322248)) (node (lf 1044936280432230564) (lf 127558718603428) (lf 126452897726488) (lf 7305577262904345001996))) (node (node (node (lf 9740205143287027277830) (lf 8191210135125922136086) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1515702) (lf 811091) (lf 128655075131446)) (node (lf 10403111059) (lf 1663051) (lf 3326223) (lf 1144040757645852724)) (node (lf 3422871587) (lf 12618104422856248573974) (lf 3342687) (lf 8191029983444245594120)) (node (lf 1351106279510458380) (lf 131407143526599) (lf 983051) (lf 1044928581433901068)))) (node (node (node (node (lf 286739) (lf 6493992585651732906004) (lf 286739) (lf 286739)) (lf 16040452263) (lf 131407411765419) (lf 1080990363466727526)) (node (node (lf 1187979) (lf 1044942876427452448) (lf 1187979) (lf 1187979)) (lf 1144019320927797406) (lf 7986798647) (lf 17046683720)) (node (lf 100066162565254) (lf 5436465227) (lf 3326247) (lf 1144040757645852744)) (node (lf 56628540203047) (lf 14966988961) (lf 3441009) (lf 1044926382142177288))) (node (node (node (lf 1409359877) (lf 8781587009179482718228) (lf 1409359877) (lf 1409359877)) (lf 3557187603) (lf 140203907735787) (lf 426028)) (node (node (lf 3288473613) (lf 828759099868315690) (lf 3288473613) (lf 3288473613)) (lf 15235375299) (lf 140204310388927) (lf 131956697071716)) (node (lf 4228128799) (lf 16040714443) (lf 3359031) (lf 6272523563778688778248)) (node (lf 15637880999) (lf 15772442819) (lf 3359103) (lf 1044957168468213768))) (node (node (node (lf 188423) (lf 7674584207470803320854) (lf 188423) (lf 188423)) (lf 105015777091751) (lf 202317723713616) (lf 15301640244)) (node (node (lf 7674638256168252833928) (lf 999913478834339920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 113263053914246) (lf 3178761) (lf 5771952172)) (node (lf 14966579351) (lf 1728659) (lf 3424585) (lf 8191020976244990836744)) (node (lf 1044936280432214152) (lf 1892455) (lf 360459) (lf 1044916486805815308))) (node (node (node (lf 352267) (lf 1044943975268007958) (lf 352267) (lf 352267)) (lf 1400987) (lf 2023651) (lf 589888)) (node (lf 7748434236364146507923) (lf 129207314768067) (lf 3227927) (lf 1080963973643943990)) (node (lf 12013838499) (lf 122060489179290) (lf 3424613) (lf 6125039683181291503624)) (node (lf 3288719403) (lf 9076870068535266394278) (lf 100059182366731) (lf 127555697999884)))) (node (node (node (node (lf 1106053) (lf 6494019607249497178132) (lf 1106053) (lf 1106053)) (lf 62126769446957) (lf 129207784521898) (lf 1785880)) (node (node (lf 1695889) (lf 828755800930730020) (lf 1695889) (lf 1695889)) (lf 175926222913568) (lf 16577781943) (lf 15704342614)) (node (lf 18143619768329) (lf 5302214727) (lf 3260715) (lf 126458467762262)) (node (lf 88859811120685952352403462) (lf 6913040483) (lf 3391859) (lf 882806691161735176))) (node (node (node (lf 2483134469) (lf 6051252714582900473878) (lf 2483134469) (lf 2483134469)) (lf 1466531) (lf 140203907735759) (lf 704556)) (node (node (lf 5435957257) (lf 936849889374634032) (lf 5435957257) (lf 5435957257)) (lf 15369543875) (lf 140204243140798) (lf 131956831289446)) (node (lf 6375596059) (lf 1712209) (lf 3350935) (lf 5534689829625983565832)) (node (lf 15637815461) (lf 195719848542244) (lf 9060286475) (lf 5903624713299868942348))) (node (node (node (lf 1237127) (lf 6494019608349008805910) (lf 1237127) (lf 1237127)) (lf 135802102669463) (lf 132507192074417) (lf 983092)) (node (node (lf 5570207763) (lf 1044949475913236548) (lf 5570207763) (lf 5570207763)) (lf 1035941177349128326) (lf 3293449) (lf 139646433034284)) (node (lf 35736342700049) (lf 1613973) (lf 3260747) (lf 5903633718300100444168)) (node (lf 10994736874783047434250) (lf 13208400242012121219142) (lf 1785995) (lf 6272568601973985820684))) (node (node (node (lf 1400971) (lf 7305658338692754096160) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 1859763) (lf 15435874368)) (node (lf 1243006692703223812) (lf 1053962173196812426) (lf 3522841) (lf 9372026953419035902006)) (node (lf 8338730055520019054755) (lf 69825364418591) (lf 3359079) (lf 7231844327605877866504)) (node (lf 3154468903) (lf 9076870067985174806694) (lf 14630092811) (lf 1071984264059142156)))) (node (node (node (node (lf 1597573) (lf 7674701299961603538964) (lf 1597573) (lf 1597573)) (lf 11216124826914795126800) (lf 69826572574823) (lf 16107044888)) (node (node (lf 1695879) (lf 882806693175001126) (lf 1695879) (lf 1695879)) (lf 6644359235) (lf 25233924214) (lf 15302606948)) (node (lf 1270031589404983306) (lf 7449731143) (lf 3522861) (lf 1144040757645852758)) (node (lf 15503646887) (lf 6913024067) (lf 3424633) (lf 127555697967112))) (node (node (node (lf 13221568645) (lf 7010483406417541988374) (lf 13221568645) (lf 13221568645)) (lf 169328347742228) (lf 140203773485231) (lf 15704342572)) (node (node (lf 10805715085) (lf 1071984266475061296) (lf 10805715085) (lf 10805715085)) (lf 47833655337027) (lf 3195139) (lf 15704457322)) (node (lf 10805829787) (lf 12396716465226540187664) (lf 3547567) (lf 6124985639985762959368)) (node (lf 12416589961) (lf 128108474425509) (lf 9060286488) (lf 6493920523659648335884))) (node (node (node (lf 40133852274697) (lf 891813891356016662) (lf 40133852274697) (lf 40133852274697)) (lf 135801968320663) (lf 132507124760752) (lf 12214517814)) (node (lf 10134659219) (lf 44535120437257) (lf 3211535) (lf 139646432968756)) (node (lf 10805821584) (lf 65426780905495) (lf 3359063) (lf 6493929528659879837704)) (node (lf 26941055131661) (lf 131407277777095) (lf 15704342539) (lf 7305631306099873546252))) (node (node (node (lf 79174300680324) (lf 882806692772347936) (lf 79174300680324) (lf 79174300680324)) (lf 11732417495893667069982) (lf 8523817079) (lf 17046683712)) (node (lf 30238650343447) (lf 5436432397) (lf 3211553) (lf 126450683002944)) (node (lf 55528894341157) (lf 14967070927) (lf 3359083) (lf 1044923083607244808)) (node (lf 11879702699) (lf 16175145189) (lf 14630838358) (lf 8191029990041315360788))))))
set_option maxRecDepth 524288 in
private def p16245 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25740324977828a032c4b049758756104a4b9c1f30522139429a827e87d3257403141038272091408143b1854624321d7c3b1075d0f9e1f383e908f525c61a5837092df080c11341f980de07e408f49139226064a4b6c1611282259e489819092cb0a8c178495980ae053405345398a720a4a4a8c017124524662758918929b0e941e24947840605444b148f982a223e24a2c3ab082d250e21880a6927300a416745ab866a16aa47cc21111f124c619882d4924b0e9420b491792720562486c331059d16ae25885aa8b6300ac15d45ad8a7e24622d5c211088d146628c81d689d30ccc168421d924e00bc274407f89620844147403783e202bc01b81e304390106020807e8a2709040b2890b0a0e144c0eb421d80d608722d4c0511219030602880c0897b014c25e45a1825a24922ccc071128916560fd89508b270c64498458b825a259a2c4c05b12c915fe09689468afb04b448b457b86222532032c04d00c90186026806080c70134031419180a206420eac06f03a9048603681208597014c165407d80d601f2164c05305910b3602982cc832f01440cb419580a20652083c04f020d041602781048207013c08141d780de075a175c07105d515be2d0857a8a9f16842a745698b4215ba28dc5ad0a3500562cc80148a7f16a44a144bb8b5212ea29ec53f0a7914b629f852c8a3f14fc28f44f78a7e13da150c5690541154e2b485528aef164c2be45518b2615422b8c5930ae111b62d8846c8acf16c42bf45638b6215da29bc5370b15157629b85668a8314dc2ae45038b12158a260c5890a0512fe2d584be88db165423642a18a820a8200ac4c1002912fe25f8014897712ec00a490b80a2242a490c0d9009e248247ec32512b123c603b88fc8b1b01dc2c640e3808e038a178c05b11e1020e03c82f080e701cc04142f380f20bca17bc07905ed068602c81a083b701dc0ed410f80ae043a088c0570221043602b810c8217015c085412780ea049a169c05b05a50b5602d82d491f70a9c47d48f7807e23da274c4d10b5613a407b43af875e00b2493c0b5124d25ae074827480ff01cc05f807e92d30f0c15d42d780b60b5a2b2c42f097114d62b285348ab314dc2ac496781a6044c08148f580ea052c4b144e3807e23d20c9c05103250236271808c92cb033419280a692c703344b0c327014d088e11180a692bf01bc499495d8a86133a4adc3fd0689151627c854492b301641f282d492af112c1a2494585362512060c0c10119242e0fb890a92a715142aac5ab0aa91376026808d09ba16a42678065000a2432496c08d125a04122a3c38b08c1138604684dd09c216a42cc84cf0a8e254c16442f980f20be24aac0590402029a4a8c13500da25424a9c00700c91436122850c92a303644a7c2451265252e187804d0536252a4a6c04d12970b7416544e789ce02324a4c08d09ba16a42678064928f013408b8104928b1014175494389ba0232486c90d0325165e2d6859708d92506026894080cf013403349418062018248bc117016607c42864523809a1642286c04d0a4615942868191001e001448b4523809a135c2798522818303040ca45338b1214ca48dc015011a246c25f45198aca146249fc2050891247602b814f0215153629b854c89bf137c046411f811a247408f455b811a0cfc2ad84dc927b081422d41d380de074a29dc53b0b3f16842cf44e589ca0232483c905047516be2d885af120d24ee19480a68a2316a428845098b32142249cc50109a71664269492780a2249a499c04f011a24b4083492b920a1272493c02f00c1136e2d584da810301cc04045138b56144a060c92b0a11020606080808a0b014449942f580f20bd2261c41d0d7512f6282850d097a130c267854b124d24de270808c924f249c03249358b32151a499c165032524c614d835d0599148e03080030205087603e821d09b616ac291492f80f20c8c053492992520232277c59909dd24b6277892b8b321382494c4e307ba040a293c4c30a4d249e00382ca89d716a42754925809e00c405981170b2301840468591099d13ee2c484fa924701cc03f491392261412490c1330205247e2d4850489f316ac27c45438b52150a48ec4f9123716ac26f491989fa0562278c4f10b12142a48bc10300c2245627589138b52133a27fc4ff122316ac274490f898614322c0c5ad0b012436286808d09861392485c165032116462d484dc898f131c2c848eb88fe23aa298c4350969132e2658530899b13342d749098902126a483c47f095508f624f823d120b1674294c5ad0a5113162cf84c50a760a4a266c4cd0b36127a1b0c48d058a0d82481c0f10479240623f849e8a7314e4297c5b10a5d23fe115823c89eb040412444c9899213d22afc5b10abd14ae2d0852a91fb05d410581da82af086c0ab82968b1b081c0ed4521894e113c2d785b10b19038e07180f887c714142d48520859f016c16743dd8b1213c20b8c3dd07c611ea0b7c16f02e211ea47dc05b06560b3a47cc335014d23de061806980aa01a22adc5a90ab523ce03c82a511e50b4602d82a305a123d602a80c700d123ce19182f091e30c9416748ef893a0edc476c59d0adb16b42b648eb893a12a42cd88e98b6216ba473c483093d2396242849e91c70d341a7802c88cb127c232823a91c3085c22948df842e079246ec2c505c1) (q (ReplayFast.packedGroup 6 0x11541c888750486224227bc2dd05b6047402d8057141e217427b8117072221fa27bc24705ba0b6c08e80db013e024402d805900ae283c42e889f068a1ffc22c88b281fb03f416089e8848f0b7416d80db023a015c46b886b06ba0e44404888e823b036c02b824706ae047427b82dd100220b41ae83910b82045c40544f780aa0d5c3a8411d8046005c1ab82bb01b6091c18e809f0122016402b804b023a0b741ff83450ffa205409d835d0b72181c2e086050942017c2d1824312a5047602a8357048e036c1b980570e6e0d7427b8603023a0e4a27bc09f012201541a2860506761d320c6c05700aa04c409d875681fb07c405a804b0ea624dc02e893501fa0b34007818d126504760aa85c10c0e047427b85a70941091e3fc80db00b616ec1ab882500b601543a488291032015c3fd813b062602dc025881b126e139c284855d06f2016c41480570ff601644098023002e091c4b48101102220760b081909037024402d801700d6248c3e3481980b2016c40981f103822062403c41f07ad16ee1ab805b00aa0e4402b87490ff6201408b85ba9007284c17047f9900e036c02d805706ae206c3fc835d103a0e44401481d80ae1fe402a87431013045c2e0480780b601541ab874310360b7440e47ff863a012c09d835d0b721d4e05a81f10a7e24b4267800300c1180e02a80590e7e016c3a48023002e115415d875307f20f4c301474f82ca16a2282c1f70a0916be2d789008e97005c040473b890a1ce649588fe8c1b090403580c08c13090413340db81b60f56010801701f10d6e44482dd11150a7e46a8391111903760e088ba81b7036c02d80550e920374412882700ae1fec1c68805022e091e02d88290e8e008c00b82bb06760ffc2e440dd80b6036c1c5882681b7036c16e80dd105a0e2c41840dd81b60b6c16e8057053e0e2c1c68807016627bc02c881500ae1ff42e085b50b960b141ad835f0586126c2cd80dd048e07f40fd882f103e23ac508429f80ae20ac3ff88230722202414ec09f0122008c00b834505760fe42df4169922a15fa06dc0550e9e015402c873f00ae1cdc3a1809f071a1cec096838b0e9a1d1c4ff831105b202ec06d82c506b60d7c0b4829d048e01c4036874b0e720da44ef429d80aa016439f81f103821d020b4c05500b21cfc0b0816901ba1cf42b5859b07860ee424d860c848f04b42d440dd82d2059c23640db80aa016439f80570e6e012c2dc86070486091c0fd8245126e24cc49a801101b6037416683d507a21d12123c0550c121d4a121c3d303fa24dc49a82cd00220a7c14e8933048e090c3a2c49b08da166a304c74511d612c43044a1589420b94509c5530b4903f60f8804b09be13944f484bf121e0f541e880db01ba064423680fd0b36126c2e5450d83f61432508c4b10b990fd6294823e87e30fd423783f0941f2324462c2db118925460488950941b016c02b8843022a2012505c16113d1171e24985c6937304cc4dc4a09813a026c1474a078a5208ea502c1fd03e21e8422b87949407230c3cc4a0180aa1e7a4ffc0550ea10b2e0098005059527f602b80550ed127ee02a877e8e8f016c3a382dd05be20823a3c05b00aa1d2416c874693ef015c02a89f681fb03fc07e891a91870b7416f88c28f5f0b743d7418f9282133c0c7853e93ef27d44fb874300ae01544fcc1130ec127de02b89f500aa1dca4fac9f5022e04643fc49f59006045441e49f3832e13c40834809822a045c40449f180ae01543b3877d02261d3a4f7c11702321ff22e3c05b00b210d41fa45bf8b8e16fc16285c093db016c02c89eb87460fca2a4c4d50a920b74164800700c527a60f885a8897b12f40c949e7828e042a4f2c16113c707f40c949e186660b5a4efc2a50105277624a84b481b304cc06c810693b707dc0cb49d98572011c1e5471b865e102c15782f28ddf120c242847d0dde1c6c1c08287096d275e2ce856d0769275621a84930965274e1cc83b493a30ad41da49cf88360e742034045808a01ca4a2c07900ee25124e6c5690b1d14b629685749227244c03249cb8abe0d8a298c4930a61272613b84b48fcb078c3f249c78676113a4e2c07900ea0dba4e1c9710bad2706216845c937f0e641db44f580f201d41c0836e8923124427a497180f201d44b84953898e113a265c48512a50926265824892a7092424f84cb8996169a175c31705360b344a982ea937b01440b084ba93770c6c14d83d3059926e606c892c936f01c418c853e936b02bc05c872a9367121c25449b18286029a4d7c0c9028a029a4d6c33305a926ae06c8133009e137c49b8933097e1424163819688cb167c23249a9807a01a22d7c5af0b3523b6476849c934f0e641dd49a585fe0bec3e249a388a2268626385a29303260447243e987d20b224cfc0cb017e1f2a0e9c1dd03a5267603b8209014d266e06980d90f69266625f84d0925b013c4964997875a075624b847a82c707bc0b181dd03a926560a380e702212646195899093270dfc1794991854e0b5a296c52d0475263e1a58358931b08ac13c824893170e9420949898b3a127a4c3c3a9074e00b24c2c34b06d5260e238836a930314ec14a41e7842e079a4bfc51f03d11026038806f0811160e2cf858292fb0c9c1a180a688130e64204497b80a2152c49a890f12f324dc005819292bb0a8c16742cb8596) (ReplayFast.packedGroup 6 0xd7c24d859d0ada01841fd84cf0b8a12ec1cd83b48113005400b8041010200dc12180af0566022427b82e4811301040408015006e005c12180af053a0222121c015002e00dc0408041072206ec12181150b6a00bc0698059071a170415f835d115622744de84cf124e070445e4243872200dc159808100aa0b942a885a3071a1eac1ae84a10c0d02be06980f100aa04543bd874b03821cac3b889b500aa01643b781f100d6012c1c589f102760c741ae80af12661574120824506fa1dd42518a08802f00dc0208243002e045414b42c386da0be214bc0550f5a0e443bf42438082044c00bc08100b601640118017057617042df85cb06ba0d7c1f889ed0832124c2e68105899a129a01bc015010201040118017006e044c15d85bf067617241fc89ed092e099a058c11303e2041201bc0370102026c16e809100aa005c491872a806f020401b8023002e0aec05883ff07f60cec30282c50c1d02c616e805505fe1ea201bc081016201ac18882dd013e016402a804b004600dc4fd878f071a1ebc09d835d0c0e090c3d882f3081e0de43c9850303ee023201bc09b0102008c04f82dd00aa005c15d808307861db404082dd00aa01643b781610162010401a806b06220cdc00a839303820dcc1b483810ee21dac0f885e50bd600dc4d582790b5d041605d812d01a6012c0828158843b04b405c892c831701b4035806f00aa1d2c394826f0e5d041628084fd09de14fc161810480bf016402a805f0f15037609680d312320c1c06e88d8823b04b405980d3124e07c426784d309d6247c2bf82c5058625e2044c2dd005e034c02c804b10f222544a887e100d602ac0dd887302c202244a082bf133102260b0806b0156250426784eb123e26f408282c10112064a00ac015008203c404d89f6802b015410e804100ae1d8406982970f36020416c8797002a13b44888a010046005c15d83c30f0a00e407b4015802a087402a80810082015c3b080d3060e0e343ce4015843a015414b879b14020204188804100ae1d84069804b0ee616d409680bb023a13bc2c58105057e16b42da805500ae1d8406980590f12012c0f8818b0f2a005401c81b70f09047602a80570ec204b408e429780aa015c10e8761010217041ae838b0f39087604082dd043a02cc14b88d10722221a14bc21d016a02ac04082dd052e22dc3a587e8852f027c048829708b20d1214bc08105ba087405589510fd90876020802f00c2133c275808105ba010402b821d052e2184069838d060e233a14bc391043b0a5c02080570b6a133c27584d101020b7401780590096220c43088a10b1604b40698105057e0b0c10e84be852f1354260805707160a5c41e88630262056214bc0410b6a133c275808101a60a5c442830782760d7408242978082034c26784eb09a200bc0408059009615fc2c5812d057e0d7416184bf114608760c5853e80fb078c03e4081813602020aac217052d020602d81551102020443e81c11125020602081550102016c02b884301a603c45068059043a21da0aac041010200bc02d805900ae04640aa8307011204b4097885310b2249c26784d1123e244407b800f01aa064426585ca860f020402082e3823202cc017860282ab02040598041005e016c02b82e302aa217a171c081008202cc017815500b6015c0e0886e82ab04b4306408180b601540208057002e1d8c069815501361de4089812d020a13bc28082e30f4e0c1c05680810e690c1e02a805b00ae1d8c096811302b10b8e02a805b00ae1d8c09680d3022604142778501017605620aac05500b6010402b876302aa044c3bc809b813602440af4155808203c42e5848301b6170c159898e823b14040ac40db8936284c171409d80b601543bb877b05b21de202fc2d90f19010602f811d01b6016c02a809d02aa0f543d187790e920e443d38041060e1cd21eac05507aa0e443bf85b903821dc22dcc05500ae0f541c8875706ba1dfc0dd89510e790f561ea8600815f01ac0f880af09cd055604e805f023a016c02a87990f2e1dcc16c83910f3502762dc805f023a036c02d8055026205543cc8797063a1e7c16c82990f3602742fe89510e6517f604f809100aa012c03580ad09ce28141a2409d80aa016c3cc80570ec20d7418e809f013a15342ae82cd06fa0f3c1e984a30bfa1e820aac05f00b601540aa83d50e91055606d811d00be0552300c0550e8e1d322fec455088d055602b805502aa0f5439b415580aa05540dd83d50ea105561ae837302aa0e4c00b85fd01021cfa2fec0550f0e0f342fa85fd02fe180239fc73d038201541ea87408e7b17d402a83d50e7a078c39245b980be016402a8021002e03e439f405f8b7200cc02f80db0ff20e443fe81310166016c02b83d50c1a1fea3fec05b0042005c07c88048ff316e416f805f00b60f5441247db848a15f2306c1170c07245c03045bb898205622dcc05f023a016c1ea882089ef15442e582478b46128207ec1c11171017e16e82db023a036c04f809100ae091c02f85c10b7e0d744ad886880bf036c08e82db05ba091c27b831d013e024402c805700be03f44348851068a11541c8874b10da21043ed81fd07a604c4306826681fb017c12384f705ba0b6c06d831d023a016409d835d022e16e430381bb038216ec453889b1172058407e45bb813e024402c804b068a))) (q (q (ReplayFast.packedGroup 6 0x1d403c83708ea709840d282648e9b11c423980ee8bab125c0cf8332874f0e9c15b83c487530ae42ea42338752060c0cc823302ed1c2e06381cc815f02bc385474b91321fbc0f088b08e8727d43b989f90e851d2615b834d06b11d1e21684148e8b22bc3f288968e6b01e439a474191f60fc239fc0f102d51cf60ff820508291cde02483c487f30fe44e04735854a00b2301c0930c051cce10884488917122c4c6472b86ba26e2124c47f04922402394c4970e4211ea131c2630e4f03ac23d472184661c82391c095012e1122390c23500591c7e02887528e230cec46e470d893211ea385c4810e3d1c0e1a882f28def107413c88ea8de711fc24286f68db70e644e8460f93260dc20e4c4010391183615182d28c0f0e6420343d182fe091e1e88469048d181613c829286c7106c1b14603812e0e22123c247076d15a64e5859a8a5b14b44d343bb8ad214ac11f823b01e211a41dd83588ae310d44ea845d128e116a123c571048d1666242859883cb07440f246018aa615ca1ddc2b3077517fe20e84088bfb085c22845fb865a0bca2fac3f3134224222f5c16d02b117960bc83c987460f222efc41d089d07561d181d48bab0ffc0c283cc8b9f085c26245cd87a627a22e5c47f090a120437945c98752060c1e544ff890a120c36d4237846e08e4016415983fe076a07bc0f709fe05622e2c2a505e50d1e24b819f07460fec1f742f7868e11ac17b45c38b460cec4a94409934624021f9c41f089d0cce1f983ef06660b3a17bc90306b10ab615783c4813f05fc23f809e82d7102411f409f920223bc2ce8469140d008e011809f05ee00ac014801f055a05aa2e0c39d0e4116fe1d48183078d16f61d183f9078916e624b819f04c9008e1a5836d024612f42dc82f30056008c00f816a8b73025c191815f072516d61a58049008e0d62262c4c5093916be11882748b5b23b44e9459f8846121c253459984561d122c9c2c50b250a2609182890b2f0db423884b68b07160c2034593893e168c2bb83d68b1b0e5c24088ee891f08ac247846c8b170e7421183628b0b24f4230455d87fe11822a4c93f08c114060bf844188822392111c225044513de19b841908bd13ae021807289b708ac11d44d187fe116a266c32f014d132e241870289930e8c1fc83c6897b0d4c092836c89770c8c1794459850e125425b44438462265a220c22b120d0de61bc849e88132414250416b80f200b407c816a87ef038407c409f8046027c17c43f589260fda1f6c2af054a0f120bac17502da0f1a1afc39b06be16ca1eac41f11d5049e0a380e7024d0f4648384a08737121c20f84a686fb1074211870c86f30fd42ce4363858a0f5a055c0ab0e210d7e2cf890086b7107c4d942ff827e029a17ac3ff078d005600a85d485cb082c22e42e3809225a20fcc13503f10b6e2438806859702dc2a442c1826e048214fc3170b310a760298592852f0504085424381ce279a03fc15100fd063620688f0820b01ac03785df0b9e04142ed418b85ea05ce179834b02d70a941ac411d87a6035208dc0f1047d0416204817f12fe161207ec47707e503761d283c680c7245403140d7865e082c207844481ab0b2c25e40b182ca276a057c48d0906122439140ad81561c3c20d87128157107c20e870a813b125c1d183ec813705840fd819081130d2c1b6408188fe041203ec8b512ca22da02fc3df13c1012e0b9858c808305ac0d04037888202942214035807e01a2017c481072e275c24e401787a6278a00ac017002a02040208037006a0e2c1c88057005e012c095812f026220d413588668097015c4238137027a20cc135883e805f00bc1c5839100ae016402582e310722124423874b03820c743e9883b00d602ac0f884df09b606ec03e8836806b00dc02b8055002e1d2c0c5872700ae015400b8037010200541c8838b0ece063418e8757008200d4056876900aa015c02c875b009607043af81f109be136c03e81bb0eb100de00b80370102015c02a8765002a27f402081c10ebe01643ad81bb0eb205840448039017a0c4402589510e4e078c2fd85bd00be17d2044c05700aa01bc036875d04de1d5202fc1f1058a0afc24189e90326126c283859b0b4a12fc2af84c901ae046c0988362806f020400b8057008203c416e809b108a27bc05980170102015c16e8871002a172c01b81c110b500de2da801700ae020416e805910aa21c4020802f002a012c0f88927099e06ec48f884f02c225b40c9848505820f4424d84bb0b3a035c06a8596802f020402d8017006e0b6c16e805f013a0d6c1c68089053d027600a8081006e0b6c16e801700be235c02c88a700820454025811d01f9017e1c88041006e04542da808105b6005c00a805900960e2c02f80b3011222a408e80dc8113010401b811501020d742e0405f80b2012c4468875111e04ec18e835d03821d4c43d40378082020400b8037022603c402a83590696022404e838d015e0b6402f87a4815f0e3402a805f0f55022602a839107161df402fc35d0bfd00de2e585b5002e020402080f100b6016402a85c10b7e0d741af8359093611c423a85a30b360fdc26388e90832129c2e684350b92113c228833705b2017c3d280b1071a1dda00bc041056600dc04481130b96285404480b3008200bc00b81130b9616d415980d30102012c2e085bf057e) (ReplayFast.packedGroup 6 0x1e0c3dd812909ba07ec3e1814d029220fc3d987b500ce16ec26a414f816a1f2c05b81450f061eec094833f027e050c39287b50f8601b40fd84dc816f02dc41d4145879e02ec3e380a305a902ee3c187bb028a1ecc0a687c303f602d43e581410f6e02ec0db872505ba0c4406a83d30fa202d43e581450f6605043db80bb0622051c3da806d02521e0c3dd8051029a1f0c0fd814f0f9a06dc39282dd0ab6112c0468503014602841e7844709460dea0dbc7830f76014405a87cb028a1ecc0a087b701760c440a387b500da04a40a687c303f624dc28481b7048204320a2c0b50f960c443c187bb00a204a40a287b701760aa41ae87cd02a2052c3e187b5133607ec122806d126e0b2c28481170e4a06de3c187bb012626a40db43078f9e070c3ce42a9816a1f2c0a287b7062202ec001883a828b02d43e583110f061eec19f813f028a050c39287b50f9a1f0c05b835d0b2902d605a87ce82b70c740ad87c6836f026c3dc40b5816a078439240b58f061eec02881290f9e02d43e181430292054441f87b70f6a1f34059806d036e1f1c0ad87c1038225943df87c503e200cc2c8415b86420c643e8815b0f9106de05a87c302921ed403681430f6e02cc0a887cd029a1ecc4cd883f0f9e1e0c3dd8129063a0d74183871f07ba1efc26a8941036d056e153805e816b02d43d981410f6e02cc0a387b500da053c3e687830f7607ec3e780510252028c3e082a90f8e0c7404684c103821efc148815a816b02d408b8840816b1e0c3dd824503f61f3c05a88370f6e02cc3ed896d108906de0db87b8816b13cc48787830f7609143e781290a1a026c05a88458f7206dc3df4843816621061c887b6907f050c0a687b7022e1eca41ec0b510770cfc392483992ba1f1a41bc141027e1ecc49087b49047208c3e142a992ba0aa416747fb863e0c6c3fd87c6906b045c1f1c3e30e491e0e3c187ce906707d4278483183521f02417c95d0f891ffe01887fe89e31f3c0d587be87c706b43e0419783821f02007c139009e09141f1893712661424007819687c7002400589f2817b113405e81ed041a08243dd87bd101e1ee428283e303b903660cb84f101b120b60f7815c8e4f03a439341ef822e04420e9c1ef03a520261ae811087c30f843e7455b8626156a3ffc7c1034a1ee23f0c8090f711f561e7844708ae1f3a02ac055018a029a3d7c2dd0eb70e2c3e5454381ae1ebc22a80ce8a830c4418783150f8e1f243e887ff13210cfe0f087ce8533025c19787c9006a269212dc82500a61efc05e803100ca133c48f825b0f7607c40b0881903221f441208335065e1f343e489b7027604dc14c87b284b720943df80bd0062019426c8541099e150c186833f079e1f543e88335065e1f343e480710ed60d743d987e10486096c3da87c3026a1d6a19fc30d017a252c3e4832f0fa2113419f482b8186267c39288250062209a088c1110f651db618e876d0f9920a61c687cc904f02dc032482585ba0b6439288f70f89087e105832f081e0bcc01581da83bb077410f425384a61f02411c24f0f811d3e037874e904304c440fc38b0f99203e40c880e9037004c00b4819817a07f416e811c8edb0c5c18887c90f9601e43b6481580de01b43de881384e61ed22d4c1f10b520594408c2690f79203e392880983721f02403c7cb079e07c440184dd0622201647d87c69007000400589128fff0f7c3e747fd80e20c3c26e47fb91f61f223eac7bf03ea02f416e811d0f761f543ecc1a50f811f563df82dd089a0c4405e87b90062019426c8541067d1e0e0d787c08eff04a40874299932a1ed20f0c1c30f81073e1e98299063e0b32020c041039d077e0ef81e103ba1f620efc7d503be2132154c2a906b11d6e0f987708b7704cc2dd473d885a1dfa398c0c70eb5026639e843308b9023e04c808f02bd1cbe0f081df101d0066047801900d11cb639787830e5a0774398478383be07843c1479186aa11ea07ec27508e603f23c0c07700ea0a1c2d7454580f201dc20b429d853a1514160472f8e5e1e040f187908ff301dc03c89248fdb030c4d4416782c2059c11d47e988d208ea3f2c32306891f86088802703411f4e4528865048a23023c2c41b0f0a273a149c2930eb310644e445b1803a16c207bc3350eb1034e069812d01ed1d1e1d587468f5f115c06b40e581c203941b647ad885a25d208ec31f02391eae01b8445066a12da3d4c32505a91e9e1ff80dc8ebb11ac1b244538eba114a090c0d102411e9604980a30689171619185c48f43006c3d047a3829e043a3c4c049005a0adc3c447a180520aea3cec1130f810436087810d0126006c034400d801a1e6600985a88f2b0c240f5442b864210aa3c9c04f00a2092a3c7c38106d91e360a6810e8f17083c02047898092061a157c47506da0dc415785fa8f0f0cec15a844f139a0ed23c2c2fb089d1dfe1d583ee8efb0cec1f9477b9006126a3bcc3ff08b91dde177836a8eeb012439a477387a6232a3b8c04d12911dbe1f282d08edb031c02a815112c11dae18b829b05911d9e1d284148ecb10bc22e4763885e10523b0c0b500c91d7e20782f28ad315a4473475d934212721f4c11502261dfa0c7c051031d0b2e0278928802304bc4b94003822e0b2c16e83dd0afe004400183e88eb700ec0344759840a26ba3abc381072515262a4845a8eab)) (q (ReplayFast.packedGroup 6 0xb2c3e68241048a01fc3e141ed80261f4400d87b3026601b409087c7009e04a4186832f066a0ca427387c90f9a1f2c2a6829b06ba051c16441e180361ecc00987d10f7e078412087830f7609143e1807f0f9a20f4099812900da013c0f684df09f2034416041ed80361ecc3c187bb03c209143e182410f7e067400987d102421f1c031831d0f9a12c414741e18f7e06743c187bb02421f1c00d87b30042009403181710f86078418683110eda029c4cf87250afa1eda0f0c7bf02e21f0c41e80130fa2006c3d9813300da04843e3812901a20084012893306ba1f3447c85ab07160e3406781e108c105c60ce883d0f061eec0b881210f8e006c3d98021004a018c1868311014e1f2c063899f0e4a1f6c3db419d907a004c3e887830f76006c3d981210f8e08443e1824502e2036618e8311011b1d6c3e640138f061eec00d87b3026604843e3812907a60c7c009808d0f7e20f40f68245033a1f0a046c01302421f1c3c187bb00361ecc0ff82030f7a1f0c0b2824501b207b43e68017816e1d6a009c1210f8e1e0c3dd83d300361ecc0688021004a018c00980a9016e029c3e5832706461f3414e87c8802704843e3831f0f061eec1e9801b0f6604cc036804f02521394273890f0a9a07b40fc87bf011a005c3928013000a0b34080859083f3006c3d987830f761f0409087c7063e04cc094806d009e139448783d3036627943dc41ed82421f1c18f801b0f6604cc094806d0f061eec1e980c082e304843e3801b0f6601b409980d1025224cc1ae87cd009e0044095c38d0f6d048609581210f760f943e7412180361ecc0148121027624343e64121804a006c3d98121048a1f0c094812b079e05c40ce806303da1efc2c487cb016e1d3c40841ed825220f40b8812b079e1d3c3de801b0f66048412287c30b5201b4409419d840608243df87bd107a1d3a0b8c029061a0b3a0a7c7c3133a1ef20a6c01b0f6600840128063128e03343e18955048a1eea09ac2730f7904ae01482d2824300a4169893906621f3400d87b3061a04ec19287cb016e04a419587c900e2013c272890f079e1f3c1f281950f7504763b787ce81cf039c03240e98ec2039e002819080a309140c8401b803601443e8820b0422039c4b54051803601443df80e7040607fc4b5405181d21f1c02887bb00360294014819d05ad03a602887bb067e1c9402680e70f6a006c10687c3040e1ef441e80d1063e07e2046c83d07a6282c3f04051805207b441e805101ce1ed40368129003602940148063059e1f1c1e980c10482043a028c01b014a025407387b501d603a40948029004200940428137026a1f343e188f9067e08343e887250f7601443e387af023901463e7817105ad006e014801b00a20b3c3e340878f920f3c4c8405180a21f44012802100c6006c05380a9010e1f0c0a787bb01ce1ed409483d3063e04843db812b01190486054833f133e0356412811d0e49014603180870f86053c3dd80eb01d204a402880d50806048423d840d051e144c3de412180c6021c09087c281ab014400d80870f8603ac07480290e660f3c1f387c701aa0bcc3e440d5804a0084031801b014e02a404387c3029e1eec07387b502520c5c046812b0f6e0cfc4cf882501aa1c92046c06d018209043c64051804a0084031801b014e02a404387c3029e1eec02880e70f6a01b407580e90252034401484af096211ec3e68137029a1f2418c808d09f60b020a6c40b05850486257825d051d006e00d80b70f960cfc42187248037021c3e1801b0f8209443bf401b861a053c3dd805101ce1ed4036812900360234272893709f6243c49a81210fa207f419583230f8e1f2c1e9881b012e15ec0a641fd81ce1ed40368129061a053c3dd8051011a13ec09087d1126e24d404b80d100361f2416087cd06620c9c3e387cb07a6252c0a6c0690e49048606883350299021e07387b5026a021c27d8120810f021c0db80e70f6a04d40a787bb00a201b407580e9025202340fe8311061e1f1c3e483e7132107f601480e901d6021c07387b5026a01b4094814f0f7601440db808d004a0084031830d014e094c3e685250a16009c3e5899f12c61edc3df82910442112c0fe87c7062e1f2415483cf0a0a1ef420781da85531114223840b095a11ea129c31d0f8e07f61f389e0836f00840128063015202dc05383290f95021e07387b5026a053c3dd81290042009401380630fa206dc05480b7014e1f2c192832706461f1c3e687c907a6129404385870aae10ac14f840303b61ef2043c0b70f960c9c3e680870a060dea0fbc799059906de3e8814f0f7601440738029036e07b618a831f0f960bc43e341b78f6a04d40368129011a13ec09a8120829f094c031810e825307b40a787d1004e04a40db83e10341070e1c688350f6d06de09488310f7e07cc411414f906604a20a6c2c10f99051e16e883a828b012c13a41298f7607dc3de81fb04d21f0a06cc1fd06ba0f4c06c4103862a0c7c18d87cb0f8e1f2403c85888177070c3e740b5840a24ea058c90f0161018e0818063016a1f2c05d87c701460b7c4174063816a1f2c031830f0f9202ec402406380c6040e39280bb0f8e028c04982cf003e01a2031c14f0f6e02d43e580b70f061eec094806d000200243da814702921ecc3e1811700c6040a094c14f0f6e02d43e580b7028a) (ReplayFast.packedGroup 6 0x644058c24500a9023600180630272015200dc01b0f7d021616e882680db07bc3db405f83ea24da029c7c70f76014c3dc805f0fa2206441d405383e2014c05b830d0006018c40787d1065e0cd43e487cd00e20a6c0a3806509ca14fc49b890f099e24d43e782c91012090407381ac80cb04ec00b87b280bf07c4109832f0f920cd43e6814700e202dc18680a500c60a64392803104b61dc409887b6809f0cdc0f8883d079e1ff440387c880430e941e540098f9e006c3df87c1004206bc3dd81bb018e1c943dc803103e202541c887b7107a1154194800300c6013c02f87c700da00241e78065088a133c20185110216058c3d987bd0b42150c03887c880bf0f7c168805f08020aac1e5400983e220f4001806300da0b1408587b3022e16844a0800902d101b60b081f1107a000c0318193123e133c4a0811700ab042c3d9404f82b6207a010c7cf08aa0ca41a2401b832e1f3a00bc00300c6042a009c0cd0169003e28687ba801b13044164007841e08443dd87db0f85000e01481210f8e004c3da8003061a0c7418b80850f99000e00987b500361ecc09480d10042009403180550f9a005c007800d0fa201b419a80a700061f2c4cf88f5018e1edc3df8725022e0872001c00f00aa1f3400687d100da05c400b81210f8e006c3d9812901a2001c3db812d000624b41838724800f003c00687d100da01543e68171002e001c3dd81210f8e006c3d9804f02520084012833f01ee209439287bf09c202342a5854d121e136407480ff00cd023609087c7104a00343e880550f9a005c19a80130f6a00a43b58085833a1f22006c00f00aa1f3401080130f6a02143df88f50f9604843e380070f760f4c0b8801700361ecc094800d025a1edc19f80d4810b04843e380070f760f4c02a87cd001e05c400b801b0f6604a40108025001a04b43db833f12ee1c9440c87ca801f005c00387bb02421f1c00d87b30252023404280bb0fa20f4c00787c3040608243df87bd017a14143e5850f0a9a26ec0e787c911e61f12042c0a5002e001c3dd80550f9a04843e3801b0f66034404280b7107a1f2c3df814d040a07fc08387d10f7a13cc1e980b08177005c00387bb00361ecc09480d10422082c3e187bd027209144af408d802e001c3dd80550f9a004c3da801b0f6604a406883690f9201c404680bb0fa208443e18139129d02ee04680130f6a01543e683690f92005c00387bb02421f1c00d87b302520f4c00782eb0f86101410487bc811b029400b80550f9a006c3d980d1010a02dc41e87cb0f7e053410281ff020e1f443de84ed0aaa06da00bc0550f9a005c00d87b300aa1f3409580070f7604843e381c30f860234101820904221efc3de87d100de05942e6408d811a01b40ae87d0811b006c3d9808d0202070c3e181210f8e013c094893709a602ec00387bb00261ed4094874f026902ee1628067107502360e187c300361ecc02a87cd025203440108025011a06543e8806d066a0e2c1c684b111f20b2c0df87b70faa1e7405d80ce838704843e3801b0f66001c3dd804f025209140ca87d100da24dc2698509037e0b143e7809b01ce06b43dc41bf8252001c06087ba835b06f43924195811a001c3dd81210f8e04a41e980c102bb04843e380070f760f4c20c80550f9a004c3da802900420094031806f00e217743de87c9065a0da417c80a70c0610441fa408d800e1eec02a87cd00261ed409087c70052018c052808d00de01c43de87c904160da417c87d1071210441e983f50bb9023600387bb00361ecc0278129126e142404687d10416242c3de408d82421f1c09483d30329001e02a87cd000e081c3de820f0fa201bc09482010f7e20f400d87b3009e08343e1813909ce15640db853f09fa139429a893709de02940688063011a1edc148815d125a15fc3ce81ad0e49057609c8389094605740808280836f004c3da81210f8e0da414f87c8811b0154414400780aa1f3400d87b303860f8c09087c700361ecc04680550f9a05c409480d1004e06dc003812b825a04aa0dbc0550f9a004c3da802900e21f24196819d86d2020a003c04f0596139c29182410a9a001c0d083cf0af5023602a808c82e300840128063015202dc05383270f95015602a80b38f061eea02ac1b70f6e01543df81210f8e06743e883d300361ecc09487c1037e02cc0b841bf82760d7400641b780aa1efc064806302bd067602a87bf00c601b40ce87b70192057a036c0130f6a00a4036419d80aa1efc10281b700361ecc09d81210f8e0d7409480d1125a045c3ce8171837e1c9208fc3d30019015641e801b0f6604ec09087c706ba004c3da8129005200341e987d100aa01b603780710f7a1f24197840f024a0be202ac01b0f6604a409d87c102421f1c1ae80d10c1224ca006c97b001a0b32009c1210f8e006c3d9804f025201b409987830f7601543df81e1107a0f3c00987cd06ba0c74273854d03ed004e0b887c3004a01543df819d0042018c41e81ed014e004c3e887830f76006c09087c70f6612c408f83110eda267c39287b70afa0904147411f80aa1efc41e801b0f6604cc036804f0252034408f417180aa1efc3c187bb00361ecc122817080ab004c3e887830f76006c3d9813300da04843e3812901a200840128063040a06dc0f680a700aa032406687250f6e1f2c08b83110e56)))) (q (q (ReplayFast.packedGroup 6 0x9cc3c7411f857227641ac404380e601140218020823b00540608777005904461c0847508de0dac2058102820f11ec00a83ae82070e04259400d83a2003207fc5c309350336066895481ef1c9c08540e9873a0d8a073c41b0bf903661b9836681ab01d417f40d191c60d62067c47b01830d4c1a8802c817b0d0c22f40bb865e1d7a05bc12506a603ba05ac023130902ce4698773114902c63978000815f00440c540a9892a0e0425b405b858a12342b585730ac6154c02d84f711b9026e1fe89c081230cbc041408d852a14ec480408b90160fa442440878e360daa042c60105c101de03b853080ff08d4131407b8906164a03bc5c70ae101b623f80ae80cf0e1c144406580820732031ca031191018620c834680bf15b41ca83b480bb0e5c4e8405b872e0f5a02cc4170826082c223404f809e077c3eb405783b205da02ac17f0ada14a43f483b680a70b9c4c24051875e105a027c07b03be212c0f18856809b10bc25a401b8866250a00bc01b002e120c24286e908fa0a1c25a4017802e006e23f84830e39005e00d8017086a1bbc24187190832118c250859d0b461604263840700630bf4227401b8902120c38b40178906120421d8716802300a400f80f8801f01e402c820f0999003620c8766801704041244007842226c2002c0b900bd000e01b8447065e105a000c0b30f8200040f887bf03821f3a000c0070002000c2a0899e8007000419f8003000e033c00287c901b22012002c319103d000e00280010116005c3d980070152025419f872500c6033406481030f961edc3e883130006045c3e687bb00fe14343e140058002090400287bb0a82005c3d98007067e1c943e5899f019a1edc2be87be800b03643e380030f9623f43e7400381b21f1c18983150f9a1f441f589308003000c3dd80010f82093c1334003867e1c9400287b902c2001c05480010016133c48f8191001a144400187bf03a61ef40c980170f662054139818f02661ed2006c0050f72058400584cf123e0644000800701520cfc392804d00aa205429f400b800a1ee419f87250062005c3d980070152025c03081170f6e267c027808510721f12002c7c103761f3a001c001102a005c3d9800701921edc09680cd0f9602a404b833f0e4a013429f8591099e00cc03387c505ba20e2000c0170f66001c054833f0e4a1f0c09c80010f7e03243db8117001e13c4000c00701520cfc392804d002e1ecc3e18139000224dc284853f099e001404b800b0f8a000c3dd82450a1a03040748011079e017404282d10f8d000e19f87250ffe001400b87b30f8604e419f8725009a001c05480010a7e133c00587c50006018c2c881ef0f6e1f040d2801b0f71002e19f87250066014a000c0050f86005c3d980070122000c03780710002002c3de87c9001a1ee40b687750f8a014c267891f00a21f643dd4053800e02a419f87250006018c0278061133e01b2006c0710f92001400b87b30f86001c00687b70f061eec122809b123e133c4158804801b0cfc39280170f6604e400380a90006018c08b82911282003426a4005800a02ca00dc007012e006a008c00701520cfc392804d0f96267c06687b700221efa00dc82b023a1f1a002c0170f661f0c09c800701520cfc392850d0482005c3d987c30272001c0548097067e1c9408b87b7133e03243df801b0f8a25743e382dd000a000400589670ec1006e019804f05be1dc4267800b0013247c0c8400780a61f1c0038009066201943e6400980a61f1c00d87830f76001c00b87b302721f0c03181330f6a01d402d813b0f9a23e43e887cf00121f2c226899d0f7a07c441e805709ae149c0ee87c103761ee202bc0090f96014c3e3833f0e4a013c417400780121f2c00380530f8e006c3c187bb03e20cfc392883d00ae1f1401982df0ee2200c038808680af014c3e382a300a61f1c167800700a61f1c00d87830f7620f419587c900e20b4c1e780770b521f0a027c03305be209a004c00900a61f1c046804f0f921f4402987c7064a018c02d80b100ae26743de84050f061eec003801b03e21414287853712ae10a2058c04f0f9201c402987c7064a001c02d801b0f061eec0f8883d00c602c43a78077029d02c602987c7011b0f3c3d44077800e006c3c187bb03e220f400180630162030202bc7c3027a04bc3e6838f0f6d013e0298804800f005c3d980530f8e016c00d833f0e4a018c3fd87d1009e1f3418983190f961f2449780071081013e02987c707621f143ad833f0e4a022c02987c700361e0c3dd830f05be1f24027899080ab0904001806301fe0442029c0530f960154001806310421edc08587b302760e3c3e640558006018c08580530f96015400487d080ab006c3c187bb0f66014c3e581f1107a0c7c08f835d103d014e15e801b0f061eec0f8833f0e4a20f4031881900a60b7418887d100aa1ef403b820b014e015c3d9808d0b6e0016026853f126e1dc427084cf0a12001403381010321023609c80b50f8501563c187bb067e1c9400d88190fa20af40298003011a1f0c1088055016a1ecc4ac80750f6a04dc48e87cc816b04cc13587b480ab1e0c3dd816500de0c4419f872505ba006c0f8883d009a000c031853f126e1384267850900ce06440808054811b1e0c3dd816500de0c4419f8725003607c441e804d0006018c04689370a12) (q (ReplayFast.packedGroup 6 0xe23d81c303fe01640ec80a50005020e01183a501ba008402282b9056e1fe41aa835704ce05041288083023a015c0d881ab04b219043a280b1009e187a12cc0230ece106425085a3098e094e4e386350bfa19ba128c1d904de03bc016424f86aa1c32125c4830ad1092621d8766848b10fc21e80a6818b0d2c04380c4841325bc25c4117822e05a20c7c209005905063d1810f0282063a121c0b11019089611280bc841303041044227844e1512028c02d05de014211bc41f0bf9089e23a8754823b0e0425e811c817b1c8c05e4223932213a420941fd866a0e22027c04f022a1cb2045c08b03fa1d420dac9a9036a0d0c2304221932a1e8c044421d83fe0d62105c205044d082617782b083ff11d42a2813483f3181c2e08406822f10040fc408b8116046408b880080b3277c02c41fd87d21da2056c8fb135a262a055c0ad0155000e001841483ef23ec1ef898a832725740fc40ad815a07da031c063032623143cd41f98f3e234416e88ca83ef0df438a41af8836130a0c9c8c305b21e5a055c0ab0e25062634180170d521a442c586a082fb1254081416192e2182a082c34b00720a941b8410182d21b92079c495033e275421a83fd021503660bc8246818b124c057c10508f500fe20e89c680730d2c30780888063106c01889ce804700fc0ff849b0b4615dc133802303fe18c4323865f0cca199c32e818907a20b141ce866307b60f5c1ff8773074e0b4a011c03f03fe126c2cd855f0a5e064c01c839d004619bc32486330ce2174c30985d108821cec115848f02fa05ec1628593069204040798491097e0d9c21184250ac204f41bd4023807e07fc24d859b032600e429785a3098e008c31a864b0d021854080848b0d061a3c0ce80e70d1501ce17b848e8073177401c86508047031401f81ff0936166c13381930b46167405783a907fe01cc1d38022815f131c29480d1073a058430f86990caa1a9408082c5091e02bc17b89950c1a217a068c1af0c79031601f81ff0936166c0c980c501b2034434240d98936166c2af859d0ada1b6c30c86930d3e040416280d90169064e0c98688835f012c35b41938abe14bc33c861d0d6a1a5c08082c506ce0d940d7837308ce09dc13c807b0d82106425c41898cd2197c074866482c3131c2bb841b01d217f431b40c58ca20314355403988821cec34a80390c35041623981f681d312340744039807214bc115879302c100fe133810507f600fc1d485bd00e60adc011c7ef00460c0c466403f832604140fc82670942168c263803f0cd2197432d863100970cec470403f8942166c297859d0a520fec242822b09b61cec0fe817901e20d64022803f0312012c125874b0c22040431b410583260f3c082819309fe126c2ce856d0c9e1b6c3254105820a198c1e88630820b12842ce85290b36121439d84db018a00e4297822b0f261864349810502c10316250859d0a5215b41cc80c513a507e632384a103f2124c317864903f619520fcc6490caa1bdc32c41938ca6064c250821d0b3a132429481790411064e32986890c3a064c249820b0ccd064e32984a1043a0fec2d3853d032607e210ec63f07a21ab2105c4850936166c297822b0d2e1af4248875901fd082626d8666840f0fec1e441f788f207dc3c741fb8b4e14f42d184c7042e0a4c2fe41af82021d7424841938cce18fc33c81af0d810586079852f02021244125816103f6064c28384bf07420d2423642038906121437541ff890207fa05bc239016d08061c1816483ff120c24286ec810f11bc04341fd86aa179422041f7870207da0fcc66903f219541e7822b0e76110424f803902f2178c35e86410bc2187c362859b0b4a0f240bd80f30a5e1a641598491020209f412581930a0e12fc1d082bf06920ba415041f98dde1bca0fbc271096d02be1a5808906e20dfc05741f588fe12a20f7c23108f507b6143875283c30f043c8408788ea0e04043810281071d9c492843d0105066e1d189eb05460cca0c8c287092a09940cd819083bf0a2c21c89dc835b0adc0d641dd869a0d3c0e741d381820daa0e7c185030600b20e5c257021203da0d6c3a30572056a0a2c1450b5d037e06f80e10359008e2fd8022838f12541468385096d070e1a5847a82b704d40ad414585060a140534131846204c40a241c1814e0d0c1c9410b87de0fc41d6890c80a70dcc029402784620a1c22c8265070a090c0858275004e076a0dfc38108b106de17d8606822719bc32e81b70d1624042d3853d0c0a085c31a40d38226034a0dbc1690d1d06be10b8604815f02bc2fd41ad828a09920cec129070202d20cbc10110c906463d584b482d31a140c88168832b004425d419188b20e04341418f8f4a0e4a04bc0970146057a0bbc2590389031615982f70b3101a612185b8807f072c0e3803f018a01a20b8c58d0dc505a634680d18c9619742808634802b005406840d5802a0352067c015019d030600a80c082cb00541114051802a014200dc0150035058e00a892e82bb00543ba4013802a004a003c015000d056e00a8728829f00544c3414d802a1e220a3c0150e6904ee00a87208273005411b4137802a25f2053c015014d00b600a802c826b005447141338b0215e2098c24304c104b61c0878f0e060dba090c42f024104ae4c18102825310bc1c08121820604442b284710ec6) (ReplayFast.packedGroup 6 0xd602480c90992006c01a8457078e063423b8205019210dc06a827480931de403684c90092057c1c28143096e11bc17a4049803602f401ac05102bd006e06e83ff009211743fc8461074a0f141fc804d082e05d4134826d04de07fc23d80df0686006c3b284990722054c01a825f04ae073206fc54700930ffc026804881bb0e941ff873701b901263fc898b086205943d6898b074a115c20b842f01ba0e941e2804902ea1fe41d3835506ae053409c826f01de042412740db82da03660ed815905c9034e09e827e819f107c3c340c18d360b1434640b988ea0f041ac402b858e0e7c1eb401f8056007c0c3404f8702040c10884b6807700ec07c4001809e000412140b183ba11ea057c441014305e4001409f849a099a046c49d120212043874083897a073a03cc13904e90136041807908c2116c2c2832f0e360f141e389df009202341b4804d07250236100836d03060302041c08d01ba060c046894d01ba0c8c4ef8083011204940ae409988f605bc076815c811b12ec2e282ac810701e41d28083013204da041c323129a0e0c4ef407b819e277a03bc1bd079501b61a1855c8003000405881e3102d01a613d891a80af125c0cf805680b311fc265405787fa1cf2028c0a101461122026c0c901a9011609a810680731f8c1e987f2804f009c017c0d90009009e0138659000a05e42c68651018a1932013c00502f224042ce856d077a0ad4123864a800b00bc001800b000a1a7c0df86930d5a1acc24189010b3623a401383730169009e118869f0696167c25586ab04ee110c0348038800b002c01780030d3e00140df86b2800b0134001802f0c9e1a4c241849d0b4e14f42d184c70b3a146c2ec85db080618ec00286af042e23842fe8155098a0c2419e8339084204bc0f581e709ca05ec28c4005805e000c026864f00161a4c241849d0b4615442ec85db004e03c4008823d06f211a42358003005e09043428059090612742cd855f0b4615dc162807b06c20f6c190842706ee129440e808d098a14240024027800600bc0b0869f0c321a4c013898f12ba1a143d085b105660114028801f00ae016635583ab07fa175202bc48311ba0b1418480db0002045408c87dd052e1f7a005c003005e013401182030c9e198c349869f00161acc02c81290d561abc24e80570b4603c42a8898f0226017e15987108017000c017822b04f2002c30c4057805e000c39d8662809b000c33a802f80da00bc143804d092a01cc00b89dd0d4602bc24e841907320c042c1404d80da0a1c24a804d00e6005c02b849c805f01b4118807707a2020c017809f00be02be35180170b59017e017805f0b5a120c23f869c80bf1b0435a8901092e167402f81c2813f08c431c863d092e0eac0e1408387a20ad431a40778cb21934480859d0ada01dc01783b50ca20e5424b81c280ef0ad432540738696021c057406d80da01cc03b847f090a027a03bc07707a2000c24e859d0ada03ec1da8469047a020c31c80c50c89027e33680c50cc1020e123818107a2000c089849d0b3614bc31886410676114c319848b04f2086c069898080ef193432486550c8e0314242865904f2173c317407380e6000c0898401056a00bc35d86650d420e04044869504ce186c4ca819680e711fc480859b0b4e14bc29e80730ca219dc332824704f2260439c848b0c0a060405c80d280e724042d184c70b3a14a42cd8397005e0acc18283f30caa01cc334406d804601b404187ad085a0ff44a28741013601dc0d48659113205fc322408380da008c0018083025219341e886388107172c041406d8046037c04f82270f5a10b41fe874101360bb422d806d0199027e480859d0ada03fc04f81050c69020e0418988820b24042ce856d013e017431e40ff8ca2017432540fb856a044a06fc9010b3a18e402a864c80eb01d40e040d18472037a041c56d01a2015404140d18dce017408040838db2017436b406d86960e0c091836c80b3031434f400380b2000c24b83fb033e066c10340578ce618e40fd86a48097051c0e9403181f6092a013c37f05da2612001c00300b200c40df8027002e020a013c059000600c40e381df092a1e04143802708b204c409b81a90ab900c602c8003092a1fe401083a505720adc09d8790800701b4001804b094216742c085a3098e00c436080ff0d761e14362403180da000c02584a10b3a16042d184c70aee154402b8031060a17d4227841d0d69015e35e868b0d32162c35b404b80060bd44e1804b055e04941d4814e809701b424d85a30aee06243514043824a0412001c02105661e9c001806d01fd000e0108059074a1fe415b82b9027601b43d3811d0096010c111800300ae0344016411d893a168c263868b04a6107c34340d1893a168c26385510566047406882b3058a237438883090d4a1fac09281cb06ae1d3208ec49d0b46154433d87110ced012e036849d0b46131c02586cf0e121c1c11b86f8809701b424e85a3098e047431b804b0d310476380877d0dfd015e0cc80568107020c35240ff8d761b14347869d06760b143bd40a580961b92018c0a50d1200c434340a581fe0cec0d782e10d6a0b1434b40838d0603fc350841b0d45016601180dd07f6008c06e83ff00b101460288147018209bc1b8405980b2008c01087f9056e0ae409c405980460e940108083049d))) (q (q (ReplayFast.packedGroup 6 0xc4c012827e803b12842ce8529003a000c0bc811b07461d241fd85d4803b006c32a8041000605e425085a3098e0124025801d008e1b7200ec47f042e00742ff86528097029436f40498036195425085a3098e1b24023c061138d00fe365803f0d91011647085df0dbd010625085a3098e03cc1a38655083200044e386e08053001c00140258a6a0092003c007008e05b424a83a50ff2061401481cf027611ec07581ec805312543fc802904620112003c179008214742c7800d000e07440f4830902f201042c7844f08320d1c020858f0cee0fcc33f400782f2010428e858f0ece10642278007061207a2003c179008214742c7800d07a224943b38419089e0cdc0038451042a0122003c241054e0fb415281bb037a018c0034049830a060c1d287f9080605e402085b30482016424e859d0b4614a42bb823b08d208b40eb85150a2e1424299890b07b201240fa80d3010101260ad8704808f05e4020858f0ece10642278337124a092424a832f074a1fe40c18185008e0f144c881bb034e06f403f8063031e1a0a023c15d046a01ea020c52b08c9009601284e4806b028400e402d800a00b40bc8035048e1b2201ac3d102e100b60bc8057006a15b401689bf00aa1b4a01dc21303c900e636186bf083a1b1a01bc60700a6129a012c5e7004a00d62ce84a0804b009428d85e700d601bc2f6803503d10096294851b00d601bc012803702f208fc078898f03d217da01bc0050bcd00962f38005056614a428d81790476136c1148041007600dc27583c3056e01c403580390fea1fbc47d809d004a09540f04037806e17ba020c529047611a42b683b8807700dc2fc403980e201ac03787f501761f9a01bc06b00de07a2012c5dd006e01ac03787e7043e009201bc07100d61fd2019c4150122105a016c9bf0ca500ae09c82508043271402540098cba1a1401080070d1a000c0c281830d06010c15b89710059001e342865d0042001c1ff83fb006e02ac3468003037613ac463830b0fe1001e1e2801b000e0e8c010803701560efc00488d3036622fa004c03701561a2c46981b9034a00ac04688db0f6222b42ce80330ec207c429484cf02ce0022015c6fb042e1b52010c68d00361a2c001817903061a0424180210072000c0bc87f90d02120c24e859d0a5208ec117822d047e169c29e859b11d2168c2bb801b0d1606b401d85f10be61b3436886230736107c1ad80f502ae04f41ba802b00d100ee0018179003a19ba01cc483093a167429483a50b920f2c0bc8185047e03c410e40218dfa1b5c00ec49d0b3a168c28d84c7001b237c00685fc80271cfc4c7400f883e1022000c0c5007200043ab801d001e13d41c08021038e12540548013009e021c05380c7069602244c2898f0386026404f8176804300e400780010eae13d41c08267007600841078047131e004c2718040804300ec01c820f0f16099c0008757003a003c19b8455035606c420084450006008411086b90e86189c315862d0c521894162821700f900ee1338039001e00043ab84f5070200ec22a8401008e1d244c7801309c60b8c0e2403b80021d5c00783810076011e0498089130a263c0a485c50aca1f9201dc267007200043ab801d09ea004c01d870b014d00ee01c800f00021d5c1c0804f087e11c41b585c506b100e61c084b902fa040c238878f04e611bc01c826706d6264427a80010eae00740a4803b01661ae420a8022807703341068163018e019201cc0390702040c238836b00021d5c00e800f080204a40c54039870212e408184710f1e09cc1b580010eae0074007876702e5009601c87f6803b0e0419183290255003e1a5803b001e0e04000875709ea019c009843f037e0484088873101ca0d5c07c8025003a047c0d081c880770e040078111020612e4238878f04e61052007c0010eae00ec0818329001e04b201dc757070211c40ca836a801f00041c084b7009e040c0a48075088900061c0807308e20dac4c88001037e039401d839104ce0d5c0ce802500c6045c003c0030d1900060df819d0002001c0238381097212dc238878f027e13d4122802306d6003c4ca82e7083205a4200804904ce1f4a024c6b90cce1bd437880e9026607e2023c007070212dc238836b1322000406580c304ce045a003c001000e014404a80c304ce10040324007819201440648381096e12e4238820506d60cbc00340018702006c00080c904160822000c381130a0e0400084b9020611c43c782730ece025c0b9400180360cbc06b8047088a0bbc00380c3017e000400184f50702020a000c381097a088427a81cf0c420004321400789ea0e0406a80070b2d011e197843f031500d60bc8004804b0d2c1b6898f0b6a0fda00dc3ff00360d2c026836b06fe0e0c3aa81650716157200dc3ff0d4e006c024802508b2008a012c0030036036c0248035004601b402380e301f200941a780e1072607541128341028901b600d80230006036c0368049006a0e4c1a083430c2e022c09385d7028901b61ff8049006a06d41e684e3072501261c5801b00920ffc230845b066a0e140b2801b0f02008c2f4404987fe16fc23080d908b60cd40fe85490296054426485bd03460ec407e403587fe0e442308035030a006c2f5808f0192116c2c2809701aa001c1d38078806b0e442688049019200d4028c14302bd) (ReplayFast.packedGroup 5 0x7c0028397019e0072002c0050d6100960028038804700143104021800a030200fc0050d71007600286c2803300143214015800a19f2009c0050d8d003e0028656801b001434d400b800a19aa003c6bf000b001400d801e800b007c0058231000a060c0c280070f020a1c24a813508f60e940a780d10171001e00f8005030a060c0bc84a10b3a14a40018971000e195411f823b002603c4235814d004202dc1b980310d31001e00f800b0462128400a80030696075400285a3098e001c00786bb0d82039c33f400782f2005400f800b0942168c263859d0a36001c0068648802b007c00c800b074a00543fc8049026a07bc24a801d001212842d184c70c7a19043be86448033007c0028179030618e44b880190026010c0a640198002006200fc027000a05e400f869f0c9e16d415d8012803312842d184c700121954329833b008a00fa007c0190cee174400740199202168c2638237042e17fc35a401583b208ca007c4a10b46131c120800f07a9004629c84908017002c00a803d005200640088183026a008c1d28025005e0004019810d06ae00aa017c0150052002c4d487ed00460e9401280c7002200640e7839306ae1e8c05b8602802b00a4008800b02f200542da8040802b00a400580230ff20e9401a8267005e00540198221016e073a00ac7f9074a00541e1816d026a012c087802a8097002405187a50325005600a898f02da00ca01ac00b02f203e41ab8035071612f402040358052008c4a6800b001200d40dd8062806b07dc056402f803600a601380290cc500b615a8008802f1e1c00440038012000c353864d005a0074017869e80071a4435386a1002e127c2d185770b3a15b4001805d0d3d000e016864d00361a9407486a30006001c31c402d8c9a00b40578660805b009c34f4029804e00140bc84410c9d0026346802900121a1401180350202194c250859d0ada168c2638581009600b434540358d1a002401a404b93a610740db85de806b00bc34240098d1a00a400d864b0012008c24a81c70942000c00e859d02f205ac294823b01e208a405c80f703210026346864b076602bc00440298052012c34640298d1a00d4026802900361a2a014c4a10b46131c2ce851b0052000c0bc800d0db9013601a8241074a1fe41d986c900121a34250859d0a5212540018179047608a4058403580361a34345804d0cba121401a868d0cba000c0bc84410d910136346804d0b3a14a432e800302f2136c36e404d8d1a239432e404b804e1a12024c1850005011e15a808500b9010632684410cc100460088748804b01dc4a64021897a0082007c35f027a003c1f981f30432)) (q (ReplayFast.packedGroup 3 0x8c40f781d5072a0eac0028025002d003600780150456001c00e800d002609e40118011042e0062003c0030696002400c800f003e002c115801b000a05fc1dd851d005a14b400387470076026a00fc0030032006c002800f02fe00241fe8013001a122424b819f00ae001c01689a70ad6007c20c810b0169007e4748567006d0026013801b003a000c004801f0026107c243800d06761df4290858f06e6153c2b7802101d20e54003805f130a0bbc4b8898f079603940e74021803e008416d4027804e007c0028009056a017400c800d0042003c2ba817f0a3e011c02d82130f29009e01380138006000400940278012) (ReplayFast.packedGroup 0 0xe0074001800106960024006800b092e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16245 : (runProg 6 (evenMask 217) (s16245,get4 s16245 0) p16245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s16245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7051 u52 52),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1161 71),(R (R Z2713 u100 100) u124 124),(R Z4598 u107 107)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z7446 u28 28),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1578,(R u57 Z3020 57),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107)⟩,⟨Z503,(R u46 (R u38 Z1929 38) 46),Z3471,(R (R Z5622 u96 96) u107 107)⟩,⟨Z884,(R u112 Z2430 112),Z3803,Z6794⟩⟩,⟨⟨⟨(R u65 Z25 65),Z7145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1207 u20 20),Z2834,(R (R (R (R Z4749 u14 14) u76 76) u78 78) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z7592 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1680,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z5031 u14 14) u45 45) u78 78)⟩,⟨(R (R Z625 u29 29) u45 45),(R u7 Z1997 7),Z3545,(R Z5855 u124 124)⟩,⟨Z969,(R u57 Z2524 57),Z3861,(R Z6847 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7194,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1341,Z2872,(R (R (R Z4934 u14 14) u78 78) u86 86)⟩,⟨⟨(R u71 Z364 71),(R (R Z7739 u28 28) u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1768,Z3321,(R (R Z5053 u14 14) u78 78)⟩,⟨(R u71 Z736 71),(R u112 Z2064 112),Z3629,Z6737⟩,⟨(R u84 Z1014 84),Z2596,(R (R Z4014 u76 76) u107 107),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7252 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1390,(R (R Z2930 u118 118) u128 128),(R (R (R Z4958 u14 14) u45 45) u78 78)⟩,⟨(R u65 Z418 65),(R (R Z1839 u44 44) u52 52),Z3385,(R (R (R Z5355 u45 45) u90 90) u100 100)⟩,⟨(R u1 Z814 1),(R Z2210 u44 44),Z3752,(R Z6754 u28 28)⟩,⟨Z1082,Z2646,(R (R Z4109 u14 14) u78 78),Z6941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7079,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1169 71),(R (R Z2744 u54 54) u61 61),(R Z4618 u107 107)⟩,⟨⟨(R u7 Z314 7),Z7461,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1595 93),(R u57 Z3030 57),(R (R (R Z4998 u14 14) u78 78) u100 100)⟩,⟨Z531,(R u46 (R u38 Z1939 38) 46),Z3501,(R (R Z5677 u100 100) u107 107)⟩,⟨Z917,(R Z2453 u107 107),Z3823,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7156 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2848,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨Z334,Z7609,Z334,Z334⟩,(R u65 Z1700 65),(R (R Z3233 u61 61) u64 64),(R (R (R Z5035 u14 14) u45 45) u78 78)⟩,⟨Z705,(R u71 Z2013 71),Z3564,Z6715⟩,⟨(R u84 Z1001 84),(R u121 Z2542 121),Z3866,(R Z6872 u52 52)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7200 u52 52),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1364 u28 28),Z2877,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96)⟩,⟨⟨(R u71 Z368 71),(R Z7749 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1787,Z3337,(R (R (R Z5196 u86 86) u90 90) u100 100)⟩,⟨(R u71 Z745 71),(R u57 Z2097 57),Z3647,Z6741⟩,⟨(R u84 Z1019 84),(R Z2610 u122 122),(R Z4038 u76 76),Z6895⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7267,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u94 (R u93 Z1475 93) 94),(R u57 Z2946 57),(R (R Z4963 u14 14) u78 78)⟩,⟨(R u65 Z427 65),(R u38 Z1877 38),Z3413,(R (R Z5473 u45 45) u107 107)⟩,⟨(R u1 Z827 1),Z2336,Z3763,(R Z6762 u52 52)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2656,(R (R (R Z4116 u14 14) u78 78) u124 124),(R Z6982 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7088,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1175 71),Z2764,(R (R (R (R Z4734 u14 14) u76 76) u78 78) u86 86)⟩,⟨⟨(R u71 Z319 71),Z7467,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1614,(R u57 Z3034 57),(R (R (R (R Z5021 u14 14) u45 45) u78 78) u107 107)⟩,⟨(R Z545 u107 107),(R u7 Z1984 7),Z3517,(R Z5702 u100 100)⟩,⟨(R Z938 u20 20),(R u112 (R u108 Z2498 108) 112),Z3829,Z6818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7170 u52 52),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u93 Z1274 93) 121),Z2854,(R (R (R Z4922 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z338 7),(R (R Z7650 u28 28) u52 52),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1706,Z3257,(R (R (R Z5045 u14 14) u78 78) u124 124)⟩,⟨(R u7 Z714 7),(R u71 Z2021 71),Z3579,Z6720⟩,⟨(R u84 Z1006 84),(R u121 Z2551 121),Z3881,(R Z6883 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7219,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1373,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4947 u14 14) u78 78) u90 90)⟩,⟨⟨Z387,(R (R Z7761 u28 28) u52 52),Z387,Z387⟩,(R Z1814 u100 100),Z3352,(R (R Z5253 u86 86) u100 100)⟩,⟨(R u71 Z751 71),(R u121 Z2126 121),Z3656,(R Z6746 u52 52)⟩,⟨Z1023,Z2629,(R (R (R Z4069 u14 14) u78 78) u96 96),Z6900⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7285 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1485 93),(R u121 Z2956 121),(R (R (R (R Z4982 u14 14) u78 78) u96 96) u107 107)⟩,⟨Z440,(R Z1919 u102 102),Z3427,(R (R Z5479 u107 107) u124 124)⟩,⟨(R u65 Z847 65),(R (R Z2346 u110 110) u125 125),Z3780,Z6782⟩,⟨(R u7 Z1135 7),Z2662,(R (R Z4205 u86 86) u100 100),(R Z7000 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7121,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1198,Z2825,(R (R (R Z4745 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z324 71),(R (R Z7529 u28 28) u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u1 Z1663 1),(R (R Z3069 u107 107) u124 124),(R (R (R Z5026 u14 14) u78 78) u107 107)⟩,⟨Z557,(R u7 Z1992 7),Z3524,(R (R Z5792 u45 45) u107 107)⟩,⟨(R u84 Z945 84),(R u57 Z2512 57),Z3854,(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7189,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u93 Z1280 93) 121),Z2860,(R (R (R (R Z4929 u14 14) u45 45) u78 78) u86 86)⟩,⟨⟨(R u7 Z342 7),Z7707,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u106 Z1758 106),(R (R Z3261 u125 125) u128 128),(R (R (R Z5049 u14 14) u78 78) u124 124)⟩,⟨(R u7 Z722 7),(R u38 Z2033 38),Z3614,Z6732⟩,⟨(R u84 Z1010 84),(R (R Z2584 u52 52) u58 58),(R Z3939 u107 107),Z6887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7241,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1378,Z2923,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7815 u52 52),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1819,Z3359,(R Z5306 u86 86)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R (R u106 Z2187 106) u110 110) u122 122),Z3670,Z6750⟩,⟨(R u93 Z1067 93),(R Z2635 u52 52),(R (R Z4097 u14 14) u78 78),Z6906⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7418,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1560,(R u121 Z2963 121),(R (R (R Z4987 u14 14) u78 78) u96 96)⟩,⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z1923,Z3443,(R (R (R Z5589 u96 96) u100 100) u107 107)⟩,⟨Z864,(R (R Z2423 u45 45) u48 48),Z3786,Z6786⟩,⟨(R u7 Z1143 7),Z2693,(R Z4231 u86 86),(R Z7043 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7072 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1163 71),Z2719,(R Z4602 u107 107)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z7448 u28 28),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R u93 Z1590 93),(R u57 Z3021 57),(R (R (R (R Z4994 u14 14) u45 45) u78 78) u100 100)⟩,⟨Z514,(R u46 (R u38 Z1933 38) 46),Z3472,(R (R Z5624 u96 96) u107 107)⟩,⟨(R u84 Z894 84),(R u112 Z2431 112),Z3805,Z6795⟩⟩,⟨⟨⟨(R u65 Z27 65),Z7149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1215 84),Z2836,(R (R (R Z4772 u76 76) u86 86) u100 100)⟩,⟨⟨(R u71 Z331 71),(R Z7594 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),Z3211,(R (R (R Z5032 u14 14) u45 45) u78 78)⟩,⟨(R u93 Z641 93),(R u71 Z2007 71),Z3546,(R Z5868 u124 124)⟩,⟨(R u84 Z997 84),(R u121 Z2535 121),Z3862,Z6856⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7195,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1355,Z2873,(R (R (R (R Z4935 u14 14) u78 78) u86 86) u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z7741 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1770,Z3326,(R (R (R Z5054 u14 14) u78 78) u124 124)⟩,⟨(R u71 Z739 71),(R u112 Z2076 112),Z3642,(R Z6738 u28 28)⟩,⟨(R u84 Z1016 84),Z2602,(R (R Z4018 u45 45) u76 76),Z6892⟩⟩,⟨⟨⟨Z163,(R Z7254 u28 28),Z163,Z163⟩,Z1391,(R u57 Z2939 57),(R (R Z4960 u14 14) u78 78)⟩,⟨(R u65 Z421 65),(R (R Z1842 u44 44) u52 52),Z3386,(R (R Z5358 u90 90) u100 100)⟩,⟨(R u1 Z817 1),(R Z2212 u44 44),Z3754,Z6757⟩,⟨Z1088,Z2647,(R (R Z4111 u14 14) u78 78),(R Z6969 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7080 u52 52),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1171 71),Z2757,(R Z4628 u45 45)⟩,⟨⟨(R u7 Z315 7),Z7463,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1597,(R u57 Z3031 57),(R (R (R Z4999 u14 14) u78 78) u100 100)⟩,⟨(R (R Z541 u76 76) u107 107),(R u46 (R u38 Z1942 38) 46),Z3503,(R Z5698 u100 100)⟩,⟨Z928,(R u112 (R u108 Z2485 108) 112),Z3825,Z6810⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7164,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1239 57),Z2851,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨(R u7 Z335 7),Z7624,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1701 65),(R (R Z3234 u61 61) u64 64),(R (R Z5042 u14 14) u78 78)⟩,⟨(R u7 Z707 7),(R u71 Z2016 71),Z3566,Z6716⟩,⟨(R u84 Z1003 84),(R u121 Z2544 121),Z3868,Z6875⟩⟩,⟨⟨⟨Z88,Z7203,Z88,Z88⟩,(R Z1365 u28 28),Z2878,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩,⟨⟨(R u71 Z369 71),(R (R Z7752 u28 28) u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1788,Z3339,(R (R Z5207 u86 86) u90 90)⟩,⟨(R u71 Z746 71),(R u121 (R u106 Z2115 106) 121),Z3649,Z6742⟩,⟨(R u84 Z1020 84),(R (R Z2611 u118 118) u122 122),(R (R Z4042 u76 76) u124 124),Z6896⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7270 u52 52),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u94 (R u93 Z1476 93) 94),(R u57 Z2947 57),(R (R (R Z4964 u14 14) u78 78) u124 124)⟩,⟨(R u65 Z428 65),(R Z1897 u45 45),Z3422,(R Z5475 u107 107)⟩,⟨(R u65 Z840 65),(R (R Z2342 u110 110) u125 125),Z3775,Z6764⟩,⟨(R (R Z1102 u30 30) u54 54),Z2658,(R (R Z4118 u14 14) u78 78),(R Z6994 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7100,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1182,(R (R Z2766 u118 118) u125 125),(R (R (R (R Z4738 u14 14) u76 76) u78 78) u96 96)⟩,⟨⟨(R u71 Z320 71),(R Z7472 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3055 121),(R (R (R Z5023 u14 14) u78 78) u107 107)⟩,⟨Z547,(R u7 Z1986 7),Z3519,(R Z5704 u100 100)⟩,⟨(R Z940 u20 20),(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3830,(R Z6827 u52 52)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7173,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1276 121),Z2855,(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96)⟩,⟨⟨(R u7 Z339 7),(R Z7689 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1712,(R (R Z3258 u125 125) u128 128),(R (R Z5046 u14 14) u78 78)⟩,⟨(R u7 Z716 7),(R u71 Z2022 71),Z3610,(R Z6721 u28 28)⟩,⟨(R u84 Z1007 84),Z2560,Z3883,Z6884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7220,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1375,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4948 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z389 1),(R (R Z7768 u28 28) u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1815 u100 100) u107 107),Z3353,(R (R Z5254 u86 86) u100 100)⟩,⟨Z754,(R u121 Z2128 121),Z3658,Z6747⟩,⟨(R Z1044 u29 29),Z2632,(R (R (R Z4071 u14 14) u78 78) u96 96),Z6902⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7406,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u93 Z1487 93),(R u121 Z2957 121),(R (R (R (R Z4983 u14 14) u45 45) u78 78) u96 96)⟩,⟨Z443,(R Z1920 u102 102),Z3428,Z5502⟩,⟨(R u65 Z849 65),Z2401,Z3782,(R Z6783 u28 28)⟩,⟨(R u7 Z1137 7),Z2663,(R (R Z4207 u86 86) u100 100),(R Z7020 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7130 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,Z2826,(R (R (R Z4746 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z327 71),Z7541,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1672 1),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z5027 u14 14) u78 78) u107 107) u124 124)⟩,⟨(R (R Z571 u28 28) u44 44),(R u7 Z1993 7),Z3528,(R (R Z5793 u45 45) u107 107)⟩,⟨(R u84 Z948 84),(R u57 Z2516 57),Z3858,(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7191,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2862,(R (R (R Z4931 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z343 7),Z7709,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1761 u100 100) u102 102),Z3317,(R (R Z5050 u14 14) u78 78)⟩,⟨(R u7 Z723 7),(R u38 Z2042 38),Z3616,Z6733⟩,⟨(R u84 Z1011 84),(R (R Z2585 u54 54) u58 58),(R (R (R Z3974 u14 14) u76 76) u78 78),Z6888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7243,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1384,(R (R Z2925 u118 118) u128 128),(R (R (R Z4953 u14 14) u78 78) u96 96)⟩,⟨⟨(R u1 Z401 1),(R Z7817 u52 52),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1822,Z3373,(R (R Z5318 u90 90) u107 107)⟩,⟨(R (R Z782 u14 14) u48 48),Z2204,Z3689,Z6751⟩,⟨(R Z1072 u86 86),(R Z2637 u52 52),(R (R Z4099 u14 14) u78 78),Z6909⟩⟩,⟨⟨⟨Z247,Z7436,Z247,Z247⟩,Z1562,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4988 u14 14) u78 78) u96 96)⟩,⟨Z493,(R u38 Z1925 38),Z3446,(R (R (R Z5596 u96 96) u100 100) u124 124)⟩,⟨Z869,(R (R Z2425 u45 45) u48 48),Z3787,Z6788⟩,⟨(R u7 Z1146 7),(R u84 Z2696 84),(R (R Z4246 u86 86) u124 124),Z7046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7075,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1165 71),Z2735,(R Z4610 u107 107)⟩,⟨⟨(R u7 Z304 7),(R Z7450 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1591 93),(R u57 Z3022 57),(R (R (R Z4996 u14 14) u78 78) u100 100)⟩,⟨Z515,(R u46 (R u38 Z1935 38) 46),Z3498,(R Z5646 u96 96)⟩,⟨(R u84 Z906 84),(R u112 Z2437 112),Z3809,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z7153,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1227 84),Z2837,(R (R (R Z4782 u76 76) u86 86) u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R Z7595 u28 28) u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),Z3231,(R (R (R Z5033 u14 14) u45 45) u78 78)⟩,⟨(R u93 Z644 93),(R u71 Z2010 71),Z3548,Z6713⟩,⟨(R u84 Z998 84),(R u121 Z2538 121),Z3863,Z6860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7197,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1358,Z2874,(R (R (R Z4936 u14 14) u78 78) u86 86)⟩,⟨⟨(R u71 Z366 71),(R Z7743 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1773,Z3333,(R (R Z5055 u14 14) u78 78)⟩,⟨(R u71 Z740 71),(R (R Z2079 u100 100) u102 102),Z3644,Z6739⟩,⟨(R u84 Z1017 84),(R (R Z2607 u118 118) u122 122),(R Z4026 u76 76),Z6893⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z7255 u28 28) u52 52),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1393,(R u57 Z2941 57),(R (R Z4961 u14 14) u78 78)⟩,⟨(R u65 Z422 65),(R (R Z1844 u44 44) u52 52),Z3388,(R (R Z5362 u90 90) u100 100)⟩,⟨(R u1 Z823 1),(R Z2213 u44 44),Z3756,Z6759⟩,⟨(R (R Z1098 u30 30) u54 54),Z2649,(R (R (R Z4114 u14 14) u78 78) u124 124),(R Z6972 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7083,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1172 71),Z2758,(R Z4686 u124 124)⟩,⟨⟨(R u7 Z317 7),Z7465,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1598,(R u57 Z3032 57),(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124)⟩,⟨(R (R Z543 u76 76) u107 107),Z1977,Z3505,(R Z5699 u100 100)⟩,⟨Z932,(R u112 (R u108 Z2487 108) 112),Z3826,Z6813⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7165 u52 52),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1244 57),Z2852,(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z7632 u52 52),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1703 65),Z3254,(R (R Z5043 u14 14) u78 78)⟩,⟨(R u7 Z710 7),(R u71 Z2018 71),Z3570,Z6717⟩,⟨(R u84 Z1004 84),(R u121 Z2547 121),Z3875,(R Z6876 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1368,Z2888,(R (R (R (R Z4944 u14 14) u45 45) u78 78) u90 90)⟩,⟨⟨(R u71 Z370 71),(R (R Z7757 u28 28) u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1791,Z3341,(R (R (R Z5235 u86 86) u96 96) u100 100)⟩,⟨(R u71 Z748 71),(R u121 (R u106 Z2117 106) 121),Z3651,Z6743⟩,⟨(R u84 Z1021 84),(R (R Z2612 u118 118) u122 122),(R Z4046 u76 76),Z6898⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7271,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u94 (R u93 Z1478 93) 94),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4965 u14 14) u78 78)⟩,⟨(R u65 Z430 65),Z1911,Z3424,(R Z5476 u107 107)⟩,⟨(R u65 Z843 65),(R (R Z2344 u110 110) u125 125),Z3776,Z6779⟩,⟨Z1129,Z2660,(R (R Z4191 u86 86) u90 90),(R Z6996 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7102,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1186,(R (R Z2767 u118 118) u125 125),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100)⟩,⟨⟨(R u71 Z321 71),(R Z7481 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3057 121),(R (R (R Z5024 u14 14) u78 78) u107 107)⟩,⟨Z548,(R u7 Z1987 7),Z3521,(R Z5706 u100 100)⟩,⟨(R Z942 u20 20),Z2507,Z3833,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7185,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1277 121),Z2856,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z7690 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u38 Z1724 38),(R (R Z3259 u125 125) u128 128),(R (R Z5047 u14 14) u78 78)⟩,⟨(R u7 Z719 7),(R u71 Z2023 71),Z3611,Z6724⟩,⟨(R u84 Z1008 84),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z3895 u76 76),Z6885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7222,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1376,Z2910,(R (R (R Z4949 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z395 1),Z7809,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1816 u100 100) u107 107),Z3355,(R (R (R Z5256 u86 86) u100 100) u124 124)⟩,⟨Z758,(R u108 (R u106 Z2164 106) 108),Z3663,Z6748⟩,⟨Z1046,Z2633,(R (R (R Z4074 u14 14) u78 78) u100 100),Z6903⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7415,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R u93 Z1499 93) u125 125),(R u121 Z2961 121),(R (R (R Z4985 u14 14) u78 78) u96 96)⟩,⟨Z454,(R Z1921 u102 102),Z3437,(R Z5506 u124 124)⟩,⟨(R u65 Z856 65),Z2418,Z3783,Z6784⟩,⟨(R u7 Z1139 7),Z2664,(R (R Z4218 u86 86) u107 107),(R Z7025 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7132 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1203 u20 20),Z2827,(R (R (R Z4747 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z328 71),Z7558,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u1 Z1674 1),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5028 u14 14) u78 78) u107 107)⟩,⟨(R (R Z572 u28 28) u44 44),(R u7 Z1995 7),Z3530,(R (R Z5795 u45 45) u107 107)⟩,⟨(R u84 Z950 84),(R u57 Z2518 57),Z3859,(R Z6845 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7192 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2865,(R (R (R Z4932 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z344 7),Z7724,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1765,Z3318,(R (R Z5051 u14 14) u78 78)⟩,⟨(R u7 Z725 7),(R u38 Z2046 38),Z3619,Z6734⟩,⟨(R u84 Z1012 84),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z3982 u76 76) u86 86),Z6889⟩⟩,⟨⟨⟨Z156,(R Z7249 u28 28),Z156,Z156⟩,Z1386,(R (R Z2926 u118 118) u128 128),(R (R (R Z4954 u14 14) u78 78) u100 100)⟩,⟨(R u1 Z402 1),Z1825,Z3382,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩,⟨(R Z783 u48 48),Z2207,Z3696,Z6752⟩,⟨Z1077,Z2642,(R (R Z4103 u14 14) u78 78),Z6910⟩⟩,⟨⟨⟨(R Z268 u14 14),Z7437,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1571,Z3018,(R (R (R (R Z4989 u14 14) u78 78) u96 96) u124 124)⟩,⟨Z496,(R u46 (R u38 Z1926 38) 46),Z3469,(R (R Z5597 u96 96) u100 100)⟩,⟨Z881,(R Z2426 u48 48),Z3789,Z6790⟩,⟨(R u7 Z1148 7),(R u84 Z2699 84),(R (R Z4278 u90 90) u107 107),Z7048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7077,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1167 71),(R (R Z2740 u54 54) u61 61),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z306 7),(R (R Z7451 u28 28) u52 52),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1592 93),(R u57 Z3029 57),(R (R (R Z4997 u14 14) u78 78) u100 100)⟩,⟨Z519,(R u38 Z1937 38),Z3500,(R (R Z5675 u100 100) u107 107)⟩,⟨(R (R Z915 u86 86) u90 90),Z2443,Z3822,(R Z6804 u52 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1232 u86 86) u96 96),Z2843,(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨(R u71 Z333 71),Z7607,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1698 65),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5034 u14 14) u45 45) u78 78) u124 124)⟩,⟨(R Z647 u78 78),(R u71 Z2012 71),Z3550,Z6714⟩,⟨(R u84 Z1000 84),(R u121 Z2541 121),Z3864,Z6864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7199,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1361,Z2876,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z367 71),(R Z7747 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1779,Z3335,(R (R (R Z5056 u14 14) u78 78) u124 124)⟩,⟨(R u71 Z742 71),Z2083,Z3645,Z6740⟩,⟨(R u84 Z1018 84),(R (R Z2608 u118 118) u122 122),(R Z4030 u76 76),Z6894⟩⟩,⟨⟨⟨(R Z166 u20 20),Z7262,(R Z166 u20 20),(R Z166 u20 20)⟩,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R u57 Z2945 57),(R (R Z4962 u14 14) u78 78)⟩,⟨(R u65 Z424 65),Z1871,Z3390,(R Z5411 u90 90)⟩,⟨(R u1 Z825 1),(R Z2214 u44 44),Z3757,Z6761⟩,⟨(R (R Z1100 u30 30) u54 54),Z2651,(R (R (R Z4115 u14 14) u78 78) u124 124),(R Z6980 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7084,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1174 71),Z2761,Z4698⟩,⟨⟨(R u71 Z318 71),(R Z7466 u52 52),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1604 u96 96),(R u57 Z3033 57),(R (R (R Z5001 u14 14) u78 78) u100 100)⟩,⟨(R (R Z544 u76 76) u107 107),(R u7 Z1981 7),Z3506,(R Z5701 u100 100)⟩,⟨Z935,(R u112 Z2489 112),Z3828,(R Z6816 u52 52)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7166,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1245 57),Z2853,(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90)⟩,⟨⟨(R u7 Z337 7),(R Z7633 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1704 65),Z3255,(R (R Z5044 u14 14) u78 78)⟩,⟨(R u7 Z713 7),(R u71 Z2019 71),Z3572,Z6719⟩,⟨(R u84 Z1005 84),(R u121 Z2550 121),Z3880,(R Z6881 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7210,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1372,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨Z386,(R Z7760 u28 28),Z386,Z386⟩,(R (R Z1813 u100 100) u107 107),Z3351,(R (R (R Z5249 u86 86) u100 100) u107 107)⟩,⟨(R u71 Z749 71),(R u121 (R u106 Z2119 106) 121),Z3654,Z6745⟩,⟨(R u84 Z1022 84),Z2613,(R (R (R Z4055 u14 14) u78 78) u86 86),(R Z6899 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7276 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u94 (R u93 Z1481 93) 94),(R u121 Z2955 121),(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100)⟩,⟨Z436,Z1914,Z3425,(R Z5478 u107 107)⟩,⟨(R u65 Z845 65),(R (R Z2345 u110 110) u125 125),Z3778,Z6780⟩,⟨(R u7 Z1132 7),Z2661,(R Z4195 u86 86),(R (R Z6999 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7107,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1197,(R (R Z2770 u118 118) u125 125),(R (R (R (R Z4743 u14 14) u45 45) u76 76) u78 78)⟩,⟨⟨(R u71 Z322 71),(R Z7502 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3059 121),(R (R (R Z5025 u14 14) u78 78) u107 107)⟩,⟨Z551,(R u7 Z1990 7),Z3522,(R (R Z5791 u45 45) u107 107)⟩,⟨Z943,(R u57 Z2509 57),Z3835,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7188,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 (R u93 Z1279 93) 121),Z2859,(R (R (R (R Z4928 u14 14) u78 78) u86 86) u107 107)⟩,⟨⟨(R u7 Z341 7),(R Z7692 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u106 Z1746 106),(R (R Z3260 u125 125) u128 128),(R (R Z5048 u14 14) u78 78)⟩,⟨(R u7 Z720 7),Z2030,Z3613,Z6731⟩,⟨(R u84 Z1009 84),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z3927 u100 100),Z6886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7227,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1377,Z2911,(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩,⟨⟨(R u1 Z396 1),(R Z7810 u52 52),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1817 u107 107),Z3357,(R (R Z5257 u86 86) u100 100)⟩,⟨Z775,(R u108 (R u106 Z2177 106) 108),Z3666,Z6749⟩,⟨(R Z1049 u29 29),(R Z2634 u52 52),(R (R (R Z4092 u14 14) u45 45) u78 78),Z6905⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7416,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,(R u121 Z2962 121),(R (R (R Z4986 u14 14) u78 78) u96 96)⟩,⟨(R (R Z462 u14 14) u42 42),(R Z1922 u102 102),Z3439,Z5507⟩,⟨Z859,Z2420,Z3784,Z6785⟩,⟨(R u7 Z1141 7),Z2665,(R (R Z4223 u45 45) u86 86),(R Z7036 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7140,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1205 u20 20),Z2830,(R (R (R Z4748 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z329 71),(R Z7589 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1675 1),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5030 u14 14) u45 45) u78 78)⟩,⟨(R (R Z620 u14 14) u29 29),(R u7 Z1996 7),Z3534,(R Z5810 u107 107)⟩,⟨(R u84 Z952 84),(R u57 Z2521 57),Z3860,(R (R Z6846 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7193,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2866,(R (R (R Z4933 u14 14) u78 78) u86 86)⟩,⟨⟨(R u71 Z362 71),(R Z7732 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1767,Z3319,(R (R (R Z5052 u14 14) u78 78) u124 124)⟩,⟨(R u71 Z733 71),(R Z2055 u48 48),Z3620,Z6735⟩,⟨(R u84 Z1013 84),Z2590,(R (R Z4002 u76 76) u100 100),Z6890⟩⟩,⟨⟨⟨Z159,(R Z7250 u28 28),Z159,Z159⟩,Z1387,(R (R Z2928 u118 118) u128 128),(R (R (R Z4957 u14 14) u78 78) u107 107)⟩,⟨(R u65 Z415 65),Z1831,Z3384,(R (R Z5351 u90 90) u96 96)⟩,⟨(R (R (R Z805 u76 76) u78 78) u96 96),Z2209,Z3716,Z6753⟩,⟨Z1079,Z2645,(R (R Z4107 u14 14) u78 78),Z6939⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z7445 u28 28),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R Z1574 u29 29),(R u57 Z3019 57),(R (R (R Z4990 u14 14) u78 78) u96 96)⟩,⟨Z499,(R u38 Z1928 38),Z3470,(R (R Z5620 u96 96) u107 107)⟩,⟨Z882,(R u112 Z2429 112),Z3801,(R Z6791 u52 52)⟩,⟨(R u71 Z1158 71),(R u84 Z2705 84),(R (R Z4590 u45 45) u107 107),Z7050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16245 ok16245)
