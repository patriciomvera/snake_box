import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 136347495645224) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 134701181263908) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 8560181047596826542106) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 106507) (lf 125351036878859) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 13690830900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 1103503966308384816) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1138778) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 12885606464) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 7305676339897124077576) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 837755303000948874) (lf 8412670146501176623132) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691389105) (lf 126457528238156) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 7674737324360576057356) (lf 15101321437) (lf 15101321437)) (lf 3506497))) (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 102266124582956) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 666609718516678668) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288167125515646877738) (lf 891813892295540772) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552868493) (lf 12483387450) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 136347495645236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1103496271471706186) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007707) (lf 936857586492899398) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 136348770959466) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 8265096218100487585864) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 7674737322161552801800) (lf 14564368585) (lf 14564368585)) (lf 3277079)) (node (node (lf 10537312397) (lf 123155772080156) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (node (lf 15369789603) (lf 7674593213570546450452) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 954857686116761644) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 1103472078725873686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648378493627121710) (lf 909828290939273254) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 109963645616186) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 7305577260705321746440) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153055660864929980) (lf 8560181067388035842110) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1302679) (lf 774704903586414620) (lf 1302679) (lf 1302679)) (node (lf 855787295844221082) (lf 1026930673317609544) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (lf 3260711)) (node (node (lf 12819095707) (lf 136347495333928) (lf 12819095707) (lf 12819095707)) (node (lf 15369674953) (lf 1035953265466703958) (lf 15369674953) (lf 15369674953)) (node (lf 1892455) (lf 7969732112650693017622) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 126455380754476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480331) (lf 101166210785318) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 7305703380186586021930) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 14228217940) (lf 1187857) (lf 1187857)) (node (lf 105564995961004) (lf 102261695660090) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308438262509879316) (lf 7969687068957837836296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227907) (lf 8560262142076933308496) (lf 3227907) (lf 3227907))) (node (node (lf 1777801) (lf 102265050841116) (lf 1777801) (lf 1777801)) (node (lf 1432179320012783646) (lf 112157300277324) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1008927826794610844) (lf 8560027917512914272268) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3473717)) (node (node (lf 1843393) (lf 112157300195368) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 15435874394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 8560181045397803286550) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)))) (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 15301640232) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852041) (lf 1103466580228128776) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899593) (lf 7305658340891777351716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155211) (lf 1138740) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 1008922871206674484) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 134704134553680) (lf 7449862223) (lf 7449862223)) (node (lf 13872496543863466164312) (lf 7969885249331675054128) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 12819308695) (lf 125357211287616) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348809) (lf 7969786148149640167432) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 85767947468828) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 1008922871206690900) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 8781559983183671934988) (lf 17248821471) (lf 17248821471)) (lf 3211591))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8412616112101741101100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 1103478675124649996) (lf 15638143177) (lf 15638143177)) (node (lf 7315742797) (lf 7674737337554715590692) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 15301640244) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1103509466014089296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 1071965575314260038) (lf 893021) (lf 893021))) (node (node (lf 14295408787) (lf 837755296490520604) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 109957203279944) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 8781541966586139164680) (lf 16711885001) (lf 16711885001)) (lf 3244315)) (node (node (lf 1302559) (lf 10469851164) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777378) (lf 7674737328758622568468) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 112159246352424) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 1026915279752052780) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263389532298) (lf 1103473179177041956) (lf 113263389532298) (lf 113263389532298)) (node (lf 131407076245678) (lf 1044936279760633894) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 13691347020) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 112162668904506) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 8781316786604770230280) (lf 1728595) (lf 1728595)) (node (lf 17181819070) (lf 8560199086184591867974) (lf 17181819070) (lf 17181819070))) (node (node (lf 1237129) (lf 94568469331996) (lf 1237129) (lf 1237129)) (node (lf 12953559227) (lf 13422641224) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 7453151215494289850380) (lf 6510321749) (lf 6510321749)) (lf 3195179)) (node (node (lf 14966841503) (lf 102261695397928) (lf 14966841503) (lf 14966841503)) (node (lf 14295867525) (lf 126450951569494) (lf 14295867525) (lf 14295867525)) (node (lf 65428391780423) (lf 7969759134248457289750) (lf 65428391780423) (lf 65428391780423)) (lf 3539291))) (node (node (node (lf 1368199) (lf 11543863340) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 12482723892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906513101) (lf 1103492970520854566) (lf 15906513101) (lf 15906513101)) (node (lf 2007219) (lf 891813892698193962) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 123154362794070) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 125356808634426) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916693) (lf 7305649318299359805448) (lf 14295916693) (lf 14295916693)) (lf 3318163)) (node (node (lf 1269787) (lf 900805694495195164) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 1026932871938129996) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 828755799320117260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803)) (node (node (lf 2617548835) (lf 116554273030184) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1026943867457142880) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071984270166769830) (lf 8560262110191096102934) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 16643981352) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 134702523547656) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425608) (lf 828755800930730020) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 123151745466420) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1103490773108179006) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185305) (lf 7969930285327948841008) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 7822338331533634011208) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769429) (lf 909828288926007304) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 1279072873654419468) (lf 85769021210652) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197695665) (lf 1117009263874195540) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821457) (lf 7969669061156398088212) (lf 17248821457) (lf 17248821457)) (lf 3342663))) (node (node (node (lf 1335443) (lf 85765396856843) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 7822338316140471222316) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311039013001) (lf 1103492968776024076) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 8781695104366632828964) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 109960223211592) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 136347495776308) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1103512766159634536) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 972891881070067792) (lf 2105565) (lf 2105565))) (node (node (lf 954848892909928580) (lf 85767947091996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 1008916274136957000) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 8191327221019652587528) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 4228112407) (lf 1008900880973791272) (lf 4228112407) (lf 4228112407)) (node (lf 14295834819) (lf 7114276950) (lf 14295834819) (lf 14295834819)) (node (lf 13134604257418583777316) (lf 7969930269934786052116) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1116987273641672748) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162635) (lf 1103486373316771876) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 8560181054193896308774) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 116557561380948) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 954865382698156090) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151171) (lf 828744803935240200) (lf 5839151171) (lf 5839151171)) (node (lf 2105569) (lf 8191327255104513048646) (lf 2105569) (lf 2105569))) (node (node (lf 14563860617) (lf 85767678754844) (lf 14563860617) (lf 14563860617)) (node (lf 12953559197) (lf 8486457149184428113996) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 8559955859918876213260) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 1843359) (lf 954873077803057192) (lf 1843359) (lf 1843359)) (node (lf 954875284611940484) (lf 16643981398) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 128108608643271) (lf 8560081966206000955414) (lf 128108608643271) (lf 128108608643271)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 102263909990452) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 109956934729780) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 1103490771766001706) (lf 15906480269) (lf 15906480269)) (node (lf 134155586912434) (lf 8560181056392919564330) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1187981) (lf 1106006) (lf 1187981) (lf 1187981)) (node (lf 3557187603) (lf 8265042170506912530496) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 918820091930968092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 1117004865827717196) (lf 12819325087) (lf 12819325087)) (node (lf 123160269275294) (lf 7305703363693911605260) (lf 123160269275294) (lf 123160269275294)) (lf 3522875)) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 15033253984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 828753601236353050) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 11543150636) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 1103500665089097736) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 136347495612468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 1103500669249847366) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180837560) (lf 936853188446388286) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 101167016493206) (lf 8412634141893413404744) (lf 101167016493206) (lf 101167016493206)) (node (lf 12691900407449987498056) (lf 1044936277747367944) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326229)) (node (node (lf 86322065875085) (lf 1035913683048022044) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1117009263874228308) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7305649324896429572116) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 918828889097732140) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 13422878792) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 864793388808405050) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 7969624018563054534664) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 999917876880851032) (lf 2007229) (lf 2007229))) (node (node (lf 1252047976952643590) (lf 1116978477548240924) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911276699) (lf 1008916274808094792) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 5682263784414951669772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309861)) (node (node (lf 1302679) (lf 5771788328) (lf 1302679) (lf 1302679)) (node (lf 15369674947) (lf 1035951066443415638) (lf 15369674947) (lf 15369674947)) (node (lf 15906709733) (lf 8560262109091584475156) (lf 15906709733) (lf 15906709733)) (lf 3227993))) (node (node (node (lf 1351813) (lf 1105960) (lf 1351813) (lf 1351813)) (node (lf 96218878664867) (lf 9150593961442522431532) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124504285601153036) (lf 1103500666968145956) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007699) (lf 8191327237512327004198) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 1035930175722405946) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 116562394103954) (lf 8191029983444245594120) (lf 116562394103954) (lf 116562394103954)) (node (lf 17248821441) (lf 8560226109981379395658) (lf 17248821441) (lf 17248821441))) (node (node (lf 1777813) (lf 7527109337371195686940) (lf 1777813) (lf 1777813)) (node (lf 35738356244527) (lf 112156226535500) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 8559964867118130970636) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 12953297041) (lf 13422362664) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276964864132) (lf 15033172058) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608413863) (lf 1044936278686892054) (lf 128108608413863) (lf 128108608413863)) (lf 3375461))) (node (node (node (lf 9740205152083120300038) (lf 9060401204) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 112155958018100) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 1103490772168654896) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 891813893100847152) (lf 958517) (lf 958517))) (node (node (lf 11879456905) (lf 123154631229530) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 954868679890862144) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254343) (lf 8560036922513145774088) (lf 65426915254343) (lf 65426915254343)) (lf 3260681)) (node (node (lf 102814874558611) (lf 112160655638556) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 123158993305676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 972878683977744396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)) (node (node (lf 11476983971) (lf 704552) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 136354743648356) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 7305703371390492999706) (lf 66527500738633) (lf 66527500738633)) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1026943867054456872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1103458883646619656) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 8560262112390119358490) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221195) (lf 425991) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103509463866605616) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 136348502523994) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 1116998268757917760) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287348821) (lf 7969759126551875895304) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 837756402512576650) (lf 954848890023739420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575609) (lf 13691076684) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 7969885229540465754124) (lf 123710025179345) (lf 123710025179345)) (lf 3522881))) (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 9150422824656682041388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 1103463281961631756) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176132714901618730) (lf 936849888569327652) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 95118293049477) (lf 1116994971229945914) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1026943867054456884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1103500669518282826) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 972886383511928902) (lf 1007675) (lf 1007675))) (node (node (lf 10182836931262867980292) (lf 16644104312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2039993) (lf 8412670170690432434248) (lf 2039993) (lf 2039993)) (node (lf 16711885013) (lf 7969885227341442498568) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 12684861581) (lf 125354795368476) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 1026937270387376212) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 891813891221798932) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1103478675795738646) (lf 113813212455107) (lf 113813212455107)) (node (lf 1648378493358686254) (lf 936849888703545382) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187979) (lf 1008918476045942860) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 918836584336949306) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 7674512142180183867400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248936127) (lf 8560199081786545356862) (lf 17248936127) (lf 17248936127))) (node (node (lf 1237141) (lf 774704903854850076) (lf 1237141) (lf 1237141)) (node (lf 855787295844155546) (lf 125357748158536) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 828743704692031500) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 14966579355) (lf 864793387331960872) (lf 14966579355) (lf 14966579355)) (node (lf 14295834757) (lf 125351439925334) (lf 14295834757) (lf 14295834757)) (node (lf 61029942616135) (lf 828753600967917590) (lf 61029942616135) (lf 61029942616135)) (lf 3440987))) (node (node (node (lf 581639) (lf 94567328825388) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 11543593004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980237) (lf 134702523793446) (lf 13758980237) (lf 13758980237)) (node (lf 111830139851395718072385586) (lf 7453277332776530870314) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 12482986042) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262711230484) (lf 6125057697579801018376) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3252619) (lf 8781695128555888640080) (lf 3252619) (lf 3252619))) (node (node (lf 1777849) (lf 7527172387765978988572) (lf 1777849) (lf 1777849)) (node (lf 12953575611) (lf 13690912844) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 15101075601) (lf 13690830888) (lf 15101075601) (lf 15101075601)) (node (lf 98531217821732469624815622) (lf 868442) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999238) (lf 8560199059796312801302) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539301)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 1117018059967332392) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 1103472077786349576) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 7969741127546529169444) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269899) (lf 136348502523956) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 1026937269984591924) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 134704671424600) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 8191246178216592326704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 126456722931776) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 8560081958509419560968) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 1279072873654468628) (lf 1008892084881113116) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559225) (lf 1026937269984608340) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 8191327223218675843084) (lf 15101305041) (lf 15101305041)) (lf 3227975))) (node (node (node (lf 1204363) (lf 9060401163) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 900814490588217388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270217) (lf 792710508485935116) (lf 14564270217) (lf 14564270217)) (node (lf 7315742765) (lf 7969885242734605287460) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 1116998269764829248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1117018059967332404) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103509466550960216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1711434936395595868) (lf 936859785516154954) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 117108525670547) (lf 918820090991149084) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909034) (lf 109958277021768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867454554312) (lf 7969903241739952013320) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375389)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 14227947604) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280612) (lf 7969885233938512265236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 116557292929064) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 11543429164) (lf 57727649128457) (lf 57727649128457)) (node (lf 112163810721930) (lf 1103478676735262756) (lf 112163810721930) (lf 112163810721930)) (node (lf 958563) (lf 1071957877524906022) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 954865381355978810) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (node (lf 17181687998) (lf 7969930297422576746566) (lf 17181687998) (lf 17181687998))) (node (node (lf 1515671) (lf 9150359765465805717532) (lf 1515671) (lf 1515671)) (node (lf 12685107373) (lf 136352864600136) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 7674512144379207122956) (lf 6510321741) (lf 6510321741)) (lf 3309867)) (node (node (lf 1302685) (lf 12482723880) (lf 1302685) (lf 1302685)) (node (lf 15369609349) (lf 15435874390) (lf 15369609349) (lf 15369609349)) (node (lf 61029808136231) (lf 8560054944608236683286) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1116994970222805044) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 1103496269055787046) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 936849888971980842) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 123154631229526) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 12483117114) (lf 1466419) (lf 1466419)) (node (lf 14832836821) (lf 7969732104954111623176) (lf 14832836821) (lf 14832836821)) (lf 3350935)) (node (node (lf 50029859676187) (lf 109961632350236) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 1035940071327088716) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 7453250294686092181516) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440955)) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 125359358771296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 8560289131788860375062) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 918828887084269612) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1103486371437723656) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093896) (lf 7305676355290286866468) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 954865384912748602) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 125351037157428) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1103509464806129726) (lf 13893198023) (lf 13893198023)) (node (lf 136904835801273) (lf 8191327243009885143088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 15301640203) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 918844280918343752) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 936849886690279432) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 10537361557) (lf 10469687324) (lf 10537361557) (lf 10537361557)) (node (lf 17248559289) (lf 1008922871206723668) (lf 17248559289) (lf 17248559289)) (node (lf 9445746397716005191888) (lf 8559964871516177481748) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408201))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 918828888023990316) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 1103500665357533196) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 828755801064947750) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 109957203165195) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 16643981364) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 5460866824533992112136) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 999913478834339920) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 1008892084880736284) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 109958277054536) (lf 105016045559979) (lf 105016045559979)) (node (lf 50033349713947) (lf 8560262102494514708488) (lf 50033349713947) (lf 50033349713947)) (lf 3522845)) (node (node (lf 6375596055) (lf 94565113888808) (lf 6375596055) (lf 6375596055)) (node (lf 15369576643) (lf 737366) (lf 15369576643) (lf 15369576643)) (node (lf 15638241507) (lf 8191291198819703324692) (lf 15638241507) (lf 15638241507)) (lf 3359063))) (node (node (node (lf 1155205) (lf 126453166161960) (lf 1155205) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 8412724198492798189612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103490771363348516) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7969930279830390702118) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 116554273030155) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 7305586267904576503816) (lf 5839151123) (lf 5839151123)) (node (lf 2105537) (lf 8560262136579375169606) (lf 2105537) (lf 2105537))) (node (node (lf 14564139159) (lf 85767947190300) (lf 14564139159) (lf 14564139159)) (node (lf 12684992669) (lf 954875278302806092) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 8781316788803793485836) (lf 6241755165) (lf 6241755165)) (lf 3522861)) (node (node (lf 1286289) (lf 109956934729768) (lf 1286289) (lf 1286289)) (node (lf 1026932878649868420) (lf 1026943867054456922) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 128108608643239) (lf 891813891356016662) (lf 128108608643239) (lf 128108608643239)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 109955995041803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 1008916274136809524) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 1103509463463952426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991349) (lf 7969903260431649685546) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 1138774) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 109964048269376) (lf 1532083) (lf 1532083)) (node (lf 48934106587207) (lf 828753600028393480) (lf 48934106587207) (lf 48934106587207)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 8265060165114212745244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564847) (lf 8412724216084984234060) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 8560081960708442816524) (lf 1843297) (lf 1843297)) (lf 3244351)) (node (node (lf 11476967587) (lf 123151745466408) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 136354475212896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 828755800259641370) (lf 57731273498665) (lf 57731273498665)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 1116987273641361452) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 1103503963624030216) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261609034) (lf 7305703376888051138596) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017453136196747268) (lf 102261695397899) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 123151745499188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 1103503967784779846) (lf 16040714439) (lf 16040714439)) (node (lf 1121530463204868280) (lf 972881985465417790) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7748434236364146507923) (lf 1106026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954029718) (lf 112163608428616) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691900407449987481672) (lf 1071957875511640072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162391)) (node (node (lf 103914386186389) (lf 85769021243420) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 8412724220483030745172) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7674584206371291693076) (lf 6913024035) (lf 6913024035)) (lf 3457357))) (node (node (node (lf 872488965) (lf 85767946993675) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 112161729380396) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1103478675661520916) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 8560081975002093977638) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385031) (lf 13422911560) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 7822320309438543102010) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 8781280757807751200776) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941725) (lf 1044953873154637912) (lf 1941725) (lf 1941725))) (node (node (lf 1252047977422446598) (lf 6862963500321660567580) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 6051198665889813790732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162407)) (node (node (lf 1564831) (lf 6040223784) (lf 1564831) (lf 1564831)) (node (lf 14295867593) (lf 123152416637014) (lf 14295867593) (lf 14295867593)) (node (lf 15638241445) (lf 8560289130689348747284) (lf 15638241445) (lf 15638241445)) (lf 3277145))) (node (node (node (lf 1105927) (lf 327691) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 1026915280154820652) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432139) (lf 1103509463061299236) (lf 14027432139) (lf 14027432139)) (node (lf 1007667) (lf 8560262118987189125158) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 102261695627322) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8559964864919107715080) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 8191327257303536304202) (lf 3162371) (lf 3162371))) (node (node (lf 14563844233) (lf 837755298638151708) (lf 14563844233) (lf 14563844233)) (node (lf 35738356244511) (lf 1008918473160179788) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 15100780689) (lf 954875276826345512) (lf 15100780689) (lf 15100780689)) (node (lf 1630279) (lf 1117015860944044122) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8560145016600784257046) (lf 131407143526599) (lf 131407143526599)) (lf 3391845))) (node (node (node (lf 13490069641) (lf 5771788299) (lf 13490069641) (lf 13490069641)) (node (lf 11068262641749675245580) (lf 112156226453556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 1103492971191943216) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 909828291610361904) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 125351037190155) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 8781397851398063046664) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 6862900449933387776138) (lf 9150503880653881835548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369022) (lf 9150593979034708475980) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 1044936278015803404) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425)) (node (node (lf 12013854883) (lf 123151745499176) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 15435907174) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738601) (lf 891813891624452122) (lf 66527500738601) (lf 66527500738601)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 15033172008) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1103463281693196296) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 6494001601647080685604) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 352267) (lf 1105972) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 116554004594740) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103512762401538096) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7305766433879904206896) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1026943869403299936) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 12885639232) (lf 12416606375) (lf 12416606375)) (node (lf 48934106603593) (lf 828759097586614280) (lf 48934106603593) (lf 48934106603593)) (lf 3326221)) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 136353133035596) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 8191246158425383026700) (lf 15101321433) (lf 15101321433)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 7822320301741961707564) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 666609718919331852) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1044936279626416164) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 1008911878707740736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 15033172020) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1103509465611436106) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007725) (lf 999907981276201030) (lf 1007725) (lf 1007725))) (node (node (lf 10182981046450943836164) (lf 16643981323) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 116561655005256) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 8191246156226359771144) (lf 15101272265) (lf 15101272265)) (lf 3326231)) (node (node (lf 14832345229) (lf 9150611967044938924060) (lf 14832345229) (lf 14832345229)) (node (lf 1859779) (lf 125358553464916) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 936849887495585812) (lf 15504007331) (lf 15504007331)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 1116978478555529244) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 9150539918246993887276) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 134702523662358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 972878685722574886) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187975) (lf 13691314252) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 918836584605384762) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 7969660047360073564168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040845503) (lf 8560262132181328658494) (lf 16040845503) (lf 16040845503))) (node (node (lf 10134659209) (lf 8486276978811053899804) (lf 10134659209) (lf 10134659209)) (node (lf 846779546229620890) (lf 9150611991234194735176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869901) (lf 7010429357724455305228) (lf 6241869901) (lf 6241869901)) (lf 3326247)) (node (node (lf 12819095703) (lf 102260353220648) (lf 12819095703) (lf 12819095703)) (node (lf 15369576581) (lf 15301640278) (lf 15369576581) (lf 15369576581)) (node (lf 61029942616103) (lf 7305658333195195957270) (lf 61029942616103) (lf 61029942616103)) (lf 3473755))) (node (node (node (lf 1122439) (lf 94567060553772) (lf 1122439) (lf 1122439)) (node (lf 837765199746654346) (lf 136350985551916) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871693) (lf 101166210834470) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 7969786166841337839658) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 9060434006) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 123157785346106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368595) (lf 6493992579054663139336) (lf 14564368595) (lf 14564368595)) (node (lf 3260675) (lf 8560289168072744091736) (lf 3260675) (lf 3260675))) (node (node (lf 14564139145) (lf 900805693421453340) (lf 14564139145) (lf 14564139145)) (node (lf 12953575611) (lf 1117004865827684428) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 7305658327697637818380) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 1008911880251736208) (lf 1117004865827602472) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821735768226848774) (lf 136347495776346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999206) (lf 7969930271034297679894) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 15435874344) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 1103473177297993736) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093924) (lf 8560036937906308562980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1400971) (lf 900822184887795723) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 14227767348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 118759604838488) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 8560181059691454447664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 15033171979) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 12885770304) (lf 12819259559) (lf 12819259559)) (node (lf 66526426882121) (lf 855785093397463048) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 1279072873654468620) (lf 1026906483659030556) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559217) (lf 1035944469373567060) (lf 12953559217) (lf 12953559217)) (node (lf 15101272273) (lf 8560262104693537964044) (lf 15101272273) (lf 15101272273)) (lf 3260743))) (node (node (node (lf 1335435) (lf 123154362793995) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 109962706092076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012041) (lf 134702523580428) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 7969930278730879074340) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 918844284475113544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 15435874356) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1044953869060997208) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105589) (lf 972888582535184458) (lf 2105589) (lf 2105589))) (node (node (lf 14295474325) (lf 954848888546983964) (lf 14295474325) (lf 14295474325)) (node (lf 11585104751532957909018) (lf 13422477384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398212635) (lf 7969930263337716285448) (lf 51133398212635) (lf 51133398212635)) (lf 3391773)) (node (node (lf 4228112411) (lf 837764092583575592) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 136353669906516) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 8191246162823429537812) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473749))) (node (node (node (lf 1122437) (lf 9060401192) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 1008900880974168108) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 792723702625468452) (lf 113263322349706) (lf 113263322349706)) (node (lf 958547) (lf 7674737338654227218470) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 954865381624414266) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 15973728446) (lf 8560226107782356140102) (lf 15973728446) (lf 15973728446))) (node (node (lf 1777815) (lf 918820090991247388) (lf 1777815) (lf 1777815)) (node (lf 12685107357) (lf 954875277229064268) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 7969660049559096819724) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 15100797085) (lf 1116994970222805032) (lf 15100797085) (lf 15100797085)) (node (lf 15369674885) (lf 868438) (lf 15369674885) (lf 15369674885)) (node (lf 108203214782563847118798886) (lf 7305703369191469744150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342687))) (node (node (node (lf 1122313) (lf 102263641554996) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 12885426228) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1103509463195516966) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 972878685991010346) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 125351037157387) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 14564368533) (lf 8560027915313891016712) (lf 14564368533) (lf 14564368533)) (lf 3449251)) (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 112157300310092) (lf 1564859) (lf 1564859)) (node (lf 15101321423) (lf 8560054939110678544396) (lf 15101321423) (lf 15101321423)) (lf 3473723)) (node (node (lf 3422855203) (lf 116555346772008) (lf 3422855203) (lf 3422855203)) (node (lf 127007486173379) (lf 9150612004428334268512) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 8781695096670051434518) (lf 1908841) (lf 1908841)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1008900880973856812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 1103490769484300296) (lf 15638012103) (lf 15638012103)) (node (lf 136355080077512) (lf 7969759141945038684196) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 80999653353768227677749252) (lf 102263641784378) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 126450683002932) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103492972668338246) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180968664) (lf 8560262124484747264048) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14161207443) (lf 15301959780) (lf 14161207443) (lf 14161207443)) (node (lf 104465954128038) (lf 918844281186779208) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769417) (lf 972878683709308936) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 10537361549) (lf 1008892084881145884) (lf 10537361549) (lf 10537361549)) (node (lf 17248559281) (lf 116555346821204) (lf 17248559281) (lf 17248559281)) (node (lf 1859683) (lf 8559982885914686996500) (lf 1859683) (lf 1859683)) (lf 3457353))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 8265060173910305767468) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906121) (lf 1103509461450686476) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 828759099599880230) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 109960491647048) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 7527136375461634375738) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 828739306377019400) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 1044949475108126800) (lf 2007277) (lf 2007277))) (node (node (lf 1252017190627065862) (lf 85769020833820) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105016045559963) (lf 13422510152) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961290) (lf 8781695088973470040072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195173)) (node (node (lf 6375858207) (lf 11543085096) (lf 6375858207) (lf 6375858207)) (node (lf 14295867587) (lf 136347495645270) (lf 14295867587) (lf 14295867587)) (node (lf 15906676963) (lf 8560226080294565445652) (lf 15906676963) (lf 15906676963)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 9329000488) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1008900881645305900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 1103492970386636836) (lf 59928551710733) (lf 59928551710733)) (node (lf 974899) (lf 8560226090190170095654) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 116557561413716) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 1008908577555529786) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 8560289158177139441734) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220745) (lf 10469408796) (lf 1220745) (lf 1220745)) (node (lf 864795044787617948) (lf 116561923440716) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305045) (lf 7305586270103599759372) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 1581213) (lf 1008916274136809512) (lf 1581213) (lf 1581213)) (node (lf 1026937276696379524) (lf 1035951066443415642) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407277777095) (lf 936849887629803542) (lf 131407277777095) (lf 131407277777095)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 116557292929076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 13422362676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 8560199070791429079082) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 136348502523990) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9150485886046581620800) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 7305658325498614562824) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 8412634117704157593628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564831) (lf 8486511192379956658252) (lf 1564831) (lf 1564831)) (node (lf 53332690018385) (lf 891813890684928012) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)) (node (node (lf 12013838499) (lf 125351037157416) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 126459138850916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 7453250302382673575962) (lf 66527500755017) (lf 66527500755017)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 125355869642914) (lf 7084387488397454164012) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 1103509461182251016) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261609002) (lf 7969786163542802956324) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293082253) (lf 102263910383674) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 7114276916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1103509465343000646) (lf 16040845519) (lf 16040845519)) (node (lf 9445854496202495295672) (lf 1044939579503476798) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220629) (lf 868363) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 954873077937373256) (lf 104465551376534) (lf 104465551376534)) (node (lf 136904298930389) (lf 7305766411889671651336) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 103914386186381) (lf 10469720092) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 8486511196778003169364) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 954857684774584364) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 134702523645972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 855785095410728998) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 954875280517398604) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 900822185827434554) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 5534689829625983565832) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 1071984267011932264) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 9150593976835685220424) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 6124985642184786214924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211559)) (node (node (lf 1826975) (lf 123151745187880) (lf 1826975) (lf 1826975)) (node (lf 15369609417) (lf 15033172054) (lf 15369609417) (lf 15369609417)) (node (lf 15906676901) (lf 8559982887014198624278) (lf 15906676901) (lf 15906676901)) (lf 3342681))) (node (node (node (lf 73735) (lf 1138728) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 125355869110316) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1103512761596231716) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 8781695105466144456742) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 12482953274) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262711230546) (lf 828747002958528520) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3187075) (lf 8560262138778398425162) (lf 3187075) (lf 3187075))) (node (node (lf 14564139157) (lf 8264979100320919928860) (lf 14564139157) (lf 14564139157)) (node (lf 11732417495893935505438) (lf 1026932871938097228) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 7453178237092054122508) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 1581201) (lf 112156226453544) (lf 1581201) (lf 1581201)) (node (lf 56630687899719) (lf 125351439925338) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 7674737329858134196246) (lf 131407143526567) (lf 131407143526567)) (lf 3424613))) (node (node (node (lf 900799099506311300) (lf 9060433972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 1008918473160097844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 1103496269726875696) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 936849889374634032) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 9329000538) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703204) (lf 9150539929242110165056) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641372183) (lf 6494019600652427411464) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 711654513434574986) (lf 954848888681562140) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 1026932872340865100) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 7453340366678639755276) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193)) (node (node (lf 15235080355) (lf 7114276904) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 136354877866086) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 936849887898239002) (lf 57731139051561) (lf 57731139051561)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 1117015860944044072) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333810761) (lf 1103464381204840456) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 828753601907441700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 614411) (lf 425995) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 116554273030196) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 134703463465030) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7674737344151785357360) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 9150593972437638709312) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882133) (lf 7305703361494888349704) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559295) (lf 116554273046612) (lf 17248559295) (lf 17248559295)) (node (lf 15101321425) (lf 8560181039900245147660) (lf 15101321425) (lf 15101321425)) (lf 3162439))) (node (node (node (lf 1335431) (lf 9060024331) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 8265042159511796252716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399305) (lf 1103472078054785036) (lf 14027399305) (lf 14027399305)) (node (lf 7315742821) (lf 7305766427282834440228) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 12886007872) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1117015860944044084) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1103512764146368586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007709) (lf 1044943977549987910) (lf 1007709) (lf 1007709))) (node (node (lf 10537312403) (lf 16644137080) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 9150539933640156676168) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8560181037701221892104) (lf 16711950553) (lf 16711950553)) (lf 3195163)) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 9150611997831264501844) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1044936278552674324) (lf 1876069) (lf 1876069)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 94567328481320) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1008900880974135340) (lf 57727649128485) (lf 57727649128485)) (node (lf 927853687049044106) (lf 134702523695130) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8265060181606887161914) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 8191020976244990836744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17181819102) (lf 7969903275824812474438) (lf 17181819102) (lf 17181819102))) (node (node (lf 14563860629) (lf 774704904928591900) (lf 14563860629) (lf 14563860629)) (node (lf 855786745484361882) (lf 126457259802696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (lf 3162411)) (node (node (lf 14966579351) (lf 1008908577555300392) (lf 14966579351) (lf 14966579351)) (node (lf 15369674957) (lf 1117018059967332438) (lf 15369674957) (lf 15369674957)) (node (lf 57731273252903) (lf 7969741119849947774998) (lf 57731273252903) (lf 57731273252903)) (lf 3490139))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 102261695397940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14832771277) (lf 1103490771497566246) (lf 14832771277) (lf 14832771277)) (node (lf 2007251) (lf 8560081977201117233194) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 6040502283) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 1026922976736215098) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832804051) (lf 828752500516749320) (lf 14832804051) (lf 14832804051)) (lf 3285391)) (node (node (lf 972878684649324680) (lf 8265042150715703230492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581247) (lf 1008918473160212556) (lf 1581247) (lf 1581247)) (node (lf 53332690001951) (lf 7453232280287582666764) (lf 53332690001951) (lf 53332690001951)) (lf 3359035)) (node (node (lf 1335331) (lf 116554004594728) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 16643981402) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044962122311188646) (lf 8560226081394077073430) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 29139809902597) (lf 868392) (lf 29139809902597) (lf 29139809902597)) (node (lf 12101532535098593321030) (lf 1103478674856214536) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108541542600) (lf 8781397866791225835556) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1663115) (lf 900822189384204346) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 1117009263874179124) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 134705745166440) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988130267224) (lf 8560199074089963962416) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 136352327729216) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332425) (lf 891813890416492552) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 10478164980977407000588) (lf 1035913683047989276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526449) (lf 14227783764) (lf 12953526449) (lf 12953526449)) (node (lf 17248821465) (lf 7305586274501646270484) (lf 17248821465) (lf 17248821465)) (lf 3293511))) (node (node (node (lf 1597579) (lf 85770967089180) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 9150485875051465343020) (lf 11745419427) (lf 11745419427)) (node (lf 128107668971721) (lf 1103490769752735756) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693613) (lf 8191327236412815376420) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980775231620) (lf 109960223178824) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 868404) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1103509466953613406) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 1044946176573243466) (lf 2105581) (lf 2105581))) (node (node (lf 14295408773) (lf 85767678656540) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 1117002666804428872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909905947) (lf 8560226073697495678984) (lf 52232909905947) (lf 52232909905947)) (lf 3440925)) (node (node (lf 6375596059) (lf 94563771711528) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 125351037190230) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426148) (lf 8560181044298291658772) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 9328836648) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 11543461932) (lf 58826892337187) (lf 58826892337187)) (node (lf 1679437) (lf 134702523777060) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 7969885243834116915238) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 116554004594699) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6493929528659879837704) (lf 6107619411) (lf 6107619411)) (node (lf 2105593) (lf 8781587036667273412678) (lf 2105593) (lf 2105593))) (node (node (lf 12416376969) (lf 954848888547082268) (lf 12416376969) (lf 12416376969)) (node (lf 12953559213) (lf 8265096220299510841420) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 8191020978444014092300) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 1581215) (lf 12885426216) (lf 1581215) (lf 1581215)) (node (lf 1026937276964864194) (lf 136347495776342) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 108203214755541699262988326) (lf 7969786155846221561878) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 102258474123275) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 954873077803057204) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 1103512761730449446) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 1044936280029069354) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 125353654517846) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 900825484362317888) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 8781388844198808289288) (lf 14832803989) (lf 14832803989)) (lf 3514795)) (node (node (lf 50031738740763) (lf 918820091662532636) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 13690945612) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 828759097855049740) (lf 15101321375) (lf 15101321375)) (lf 3506491)) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 126458870415456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 7305649328194964455450) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 94565113954348) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 1103492968507588616) (lf 13490512009) (lf 13490512009)) (node (lf 61030211084363) (lf 8560054952304818077732) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000833945388945089052676) (lf 102260621656075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 704564) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1103496271203270726) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180968632) (lf 891817192172601406) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128022) (lf 8265060189303468556360) (lf 104465954128022) (lf 104465954128022)) (node (lf 12691792317210438565960) (lf 999900281473581064) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3227925)) (node (node (lf 12684861595) (lf 1026906483659063324) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545776) (lf 14227816532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 828752501322055700) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8412634126500250615852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769480) (lf 1103472078591655956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906480301) (lf 7305703377987562766374) (lf 15906480301) (lf 15906480301))) (node (node (lf 253963) (lf 109960491778120) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 7305541231908302716936) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 1071971072872398928) (lf 2007261) (lf 2007261))) (node (node (lf 10256777031044682629126) (lf 10469310492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 8412724213885960978504) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 5534689831825006821388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227941)) (node (node (lf 1302683) (lf 1116987273641295912) (lf 1302683) (lf 1302683)) (node (lf 15369609411) (lf 1026943867054456918) (lf 15369609411) (lf 15369609411)) (node (lf 15369789605) (lf 8191327227616722354196) (lf 15369789605) (lf 15369789605)) (lf 3178841))) (node (node (node (lf 1220741) (lf 327687) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 123156845821996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162573) (lf 1103496268921569316) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007715) (lf 8781587019075087368230) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 1008922873824018516) (lf 1695879) (lf 1695879)) (node (lf 35737416572945) (lf 1026922976333447226) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 8781695123058330501190) (lf 17249018049) (lf 17249018049))) (node (node (lf 1515669) (lf 1116978477548339228) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 7453160222693544607756) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 1843357) (lf 109958276907048) (lf 1843357) (lf 1843357)) (node (lf 1026937276964814980) (lf 123152416637018) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777063) (lf 972878684648833046) (lf 131407277777063) (lf 131407277777063)) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 116553870114827) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 1117002666804314164) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465227) (lf 1103486374122078256) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 8560262121186212380714) (lf 958549) (lf 958549))) (node (node (lf 1187977) (lf 123151745499147) (lf 1187977) (lf 1187977)) (node (lf 1466515) (lf 112163071557696) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 102815008792731) (lf 918820093004709916) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 1008918473831350348) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 936849886958714892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309887)) (node (node (lf 15235063971) (lf 126450683002920) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 15301689444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 7969759136447480545306) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 837764095804915756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 1103512759717183496) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 8560081973902582349860) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479126669) (lf 12482723851) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 737332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1103512763877933126) (lf 1712209) (lf 1712209)) (node (lf 1007723) (lf 909835988728627270) (lf 1007723) (lf 1007723))) (node (node (lf 29139004465171) (lf 1138794) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581241) (lf 954873078205808712) (lf 1581241) (lf 1581241)) (node (lf 15101272277) (lf 7453376393276635529224) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 121506572230797) (lf 8412724189696705167388) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 15369789635) (lf 7305658332095684329492) (lf 15369789635) (lf 15369789635)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1103490770289606676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 891813892429758502) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 112156226453515) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 8265042167208377647162) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 828743704423596040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 7969885257028256448574) (lf 1810621) (lf 1810621))) (node (node (lf 1237139) (lf 7822194192156302082076) (lf 1237139) (lf 1237139)) (node (lf 855787295844221098) (lf 8486529204579442917448) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 10671579287) (lf 426024) (lf 10671579287) (lf 10671579287)) (node (lf 13758963845) (lf 1117015860944044118) (lf 13758963845) (lf 13758963845)) (node (lf 9003074085041039229092) (lf 7305649325995941199894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359067))) (node (node (node (lf 188423) (lf 136348502523944) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 9150611975841031946284) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832738507) (lf 1103478676869480486) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 828759099868315690) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 14227767307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 1008908577555562554) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 7305604282303086018568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 8191327260602071187536) (lf 3195139) (lf 3195139))) (node (node (lf 1515657) (lf 837755299711893532) (lf 1515657) (lf 1515657)) (node (lf 1432179870104141854) (lf 1035940071327055948) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832738461) (lf 828752500785184780) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 1843345) (lf 1008918473160097832) (lf 1843345) (lf 1843345)) (node (lf 98530627489893313900199942) (lf 15301640282) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 7969885235038023893014) (lf 127008828350631) (lf 127008828350631)) (lf 3457381))) (node (node (node (lf 1138699) (lf 6040223755) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 112157300195380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 1103500667773452336) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 972878686393663536) (lf 2007253) (lf 2007253))) (node (node (lf 1712273) (lf 737291) (lf 1712273) (lf 1712273)) (node (lf 1387172460461703188) (lf 1008911876090413120) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151174) (lf 828755799051681800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 837756402579759242) (lf 954848888949997596) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 21475369008) (lf 125358016593996) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401323098192) (lf 7453376395475658784780) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440961)) (node (node (lf 12013887651) (lf 737320) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 16643981418) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 1044936278955327514) (lf 66527500509225) (lf 66527500509225)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p29029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc438146eb8dd6026280ec2c105cd1b9e02e80c100ba1b9a80dc26b05b13d9e042813c8e0f03047b38706a03303f406f4fe982063fa280bc7870de51ba602e80870dd23fe280ac14b06391c3e060870f20271f2c3fc86428e1303043cc870888830e6c2204f75855e3dd2808c1012019403e22784c28f3320543cc500d811a0aec06f4449811e1122805c05d01821c1c40986f300ea001c7f14ff380ba3fca804c05d00e600241ef444d811e1132803c069057a037a7cbc08f1f2d401606580dd05c5400e01d8098a0030c747ffc14b06293ff606582e69fd703a423f8fea9ff311dc02e839b1ff13fee02e8ff987fe0f82385c70b01813fde04682c704d200d424b844c8e171c2c37b80749feb16342624ff3801201ca388c71101813fc640186e09fdf031c06c82e2888318642204fed8dee1e8a7f5c24b080a1e2e02e878a9fd313f409e4fe78e0e03027f2c32906c13f8e7bb82289003206c40086629fc3017411d803f00e11c8639080789f2f0e842264f7f8352031c06c835f06ee0b9a3a1c05d1f2e1f2c3a182270026001c7bf4f9780ba1bec3918f969fbf1fdc3ba4fdd84d60b7a7edc71f0e513e0e00c80c11f061b7a3a5c7cb0e953f6606e84c49faf1e7c2564fd583e60a7a3c8c7790f213f4e1c082e68dd71bac0604fd180a20a1c7e7c1f304353f367dc837e9f970174071809500e63f2637b870284a70ca41294fc78a82133c2b285369f8703647e14fc585a60dfa3b4c81b0ed13f0e06382e69f6f03cc7db4fc181fa0b9a7dfc7a50ef21c121f7c06b091a0e7c1f74fbd81fa3eee15e82e69e1b17647864f9d811203cc1468f9c9f7320243bf4fb7851a0b8a7dac68b1f671aac403881b10311bbe37787ae8f83131c2bc476790361f023afc75f0ecd202640588089f631c3c06047a990361ea27d7c67905da0bfa378c6f10ecd3eb617682fc9f57042409e4fa98922037a7d3c5bb043d1d1e40987469f4707bc2e5822c8e7f200c39f46f790061bda7c7c061047e3e8a09ac05f026904f602f80c11f1e04f27d2c8250ecd1d5e33c82fd1ed21a2a3a4c7490eae0b627d1c03d00e11c0640a87009ee73dcc16c4eff8cc61aac77f87fe9f3b014405446e381821c2c371873f04553e3640a87488e7701847ce46eb8e0e204c37f46e98f22030437587108dbb1cec3a186dd0dd21bcc3c78f8c9f431c2c060478b81821c1c38586dd0dc61bcc3c58f8d9f1a01d27cfc8030f153e760f782289f370e6c27e83e69f33283c12889ca9f2f01c400281349e3b012c78e4757902a1d5a7cac08f1f27122c06f4f918dce030238fc8030e3d3e3e38f88030e151b9e373870c8eb31ba43ac4f8d80120f8238dc8130e353e2e1088a189ee301c4390c0c11ee21bca373c6e70e4204d27c4c06101821c2c371873f044d3dee7bd873a9f0f06ac09a4f8590261cea393c8150e4d1e1e40987869f072054384417f811605fa7c0c7210fee1d027bfc13500e23df638d8f7b90261bca38ac8150e29089604682249e5b023c7964f798dd21d0a3f6c81b0fd93dde3a180c10dd21c3a112c2c504c9087610e802104493dd60f782269ee703043aa8f7190261c1a7b7c06b073e0fca7b6c023006a086a785c04d1e15205e40b86aa8307022c0c141fd83f607f433846ef8dde203a7b5c16d03153da6403875d90361d727b3c6dd0f3e12a27b2c68507ba13fa34cc67b0dae0c8434c477b8f020dea378c6f10ef51d7e378877b06f51bb63af837b0dda1dfa7b1c2ff03ef1aac0fb875e8d1b19cc34647ab90161eaa3dfc7bf104a1caa7b0c7c70faa1dba7afc8250f7d3d763df882510091ece41287b29eb70d041a182f904c53d663978f5790161d7a7aac201058e098a7a9c2c504c13d4616182628fa315dc263c80910161f4225ec4bd0196131a7a7c6cf0d2d3d3633b8505099613727a5c01f00660f427a4c341068a02340f982c504c511161d384449e8f3d1c69683fd1a451a7636a869c9e8f101c69784011a413d161a583449e87031c06585709e83126479fc1c70ae13cf63698d27869e1b02203c40707f6349a79dc06b07dd00060048005000211e41fd84fb07be04dc79cc78d1e6f1fdc39045d18ba219c279ac0d101ae00da799c6750b623cc635587dd03ef202c40e41f583ea07dc3384f2f80d6124c1f74f2d892a1132795ca6506962bb2794c49d01bd3c9e2ab84729e4b123c791c1bd0ae13c8623b84aa9e3f031406981e49e3b0194219807c9e3719ec34c4f198b0e3c5e24784c49e2b0b9c06c81e49e27019407c807c9e230194216807c9e1f03f42c8c38f05cd111604784930889162e2c8858b0d813c2604783a11e113c36246806b08220e7c1f84f0b80ca03ec213807c9e13116c2458444883b123420e83ee9e0f157c1a986c09e0b157c3604f038a8a1a8421d86290a6a3c0635587bf1dff209440b4efd858e099230fc6a10c5210ec30f4efb8ce61a2c2d58ef9900e1f6e40d87da9def09f477ac6ab0e9e1ff440f46678cce18dc779c5570d813bc63508545087614ea25dc4b30976037a777c11902f93bb67768b9f0a0e2ef2776c50b0a222e3a775c6730bfe14543474ee989aa135c01b4b078ce61a3432a82fc960718ac5074af18a821a842b284cf0a692bbe577850b0a1a2bc2577caef0a2a2bfa57acb03160e142457a46898ce61a22773c3dd081d) (ReplayFast.packedGroup 6 0x73406f50e1825a13c20c7c121031d437e28390d2a1bb1fc43ff50db8d56193c34650d99f661a2286bc2ed066143560f98262a19b021c04290cca1a73ecc34650d1810602040c650cf9f8e1f0c404868ca19b165c31050cb899a14ea864c0610f1e3e7c7bc8fa1001e08a2863c08709061f52862c08901e2037a861c01f043543061cf84131e7542fe02980aaa17b0154110507981fe41e285dc7010f1142e612590b78736101485ac3e1202e01d2859c499036e3bbc0ed8570a03f06f407f901ea163017c27e88151e7204da857c67d044136266c485cb1afd42b6045856d01be00940be50ab81f23c460268f10a15306c409a50a7809610d403e50a582020b8a851c03f00e9176e2ed86708757157436043a987560ea433850a19ef608a284fc58d097942761d283d0a133069484c909b872a0e3436050998346162c17382e901ba029c2615097891a0fc2218c48f08621312236c29308d9425615f80fd070a0b7a849c1e920863f82848c10105cd423e07e9076a11b10541f8508b87121b02844cfc9012d421e3d284aca10b0d4c0d34f89855e07bc0428f88a1071504372508185820b8a814c067205141fe2278096a0fb0afc7e0507b85663e8283cc58703c941de1c282e6a0eb156c3605073865206b40b8507187020afc1734f2983920b34794506f89320fd2836c715024941ae1cf906989323cea833c03b00e14196176832aa0c7156c2785061806a088282fcf851ee941762ea83f6a0b704dc7c0822c803304dc79b8018a0b3123425f482181e2208214bc297052a1b0282bc39f1e7541563ea87110de61e4403a800907bd414e09b871b0e25414627e8136a09f160c262504d873e0fda825c5c107ed412637b8074a08f126c1fa504581d2102478a50438de63e14113446d88da02b214ec49b01bd0a6614e86bd053141061cf841507a940fe02880f1052a068c054503d9e6216ba81dc5bb07a940d67af8534a0473d1c03950038e3640e27fdc0951fd71c0c37b80709fcf0e7c1ea4fe38d561e0c1bd4fcb8aae07921d2c3a5074619c27d1c051052e11c40564f9b835e1f527a3cf7d20713c5623e84a895eb1b3c78d4aef8e3604d23a4c2a704da07ac3a48254904b20743e98576904703fc25f4821898a40d426046eb81021baa40fc0611fc51b8e03086e29037021c7f546e988fe1ba236ec0630db9094e04282528883021c220481980c63e8a40ac4811f35204e0408fca901717b47a3480381fa3c523fecaef15e91fee03590228ff311e47fd47f78102400a203c409080d01d602e807480e30174038407780ba01da039c05d00e501e602e80788c471a7c31146218d3e188230ec69f0c39186e34f861a8a7b1a8429e45398d4214e229ac6a10a6916b633a85ac8b5f19d42d74171810605c2113c061044d026604080988137020404d4255810a09520b9c08302e505d6041817487c7018c1f143e180c60f8204ac081012910fe043843e87bf018c1ef43e780c60f9a1f2c06307c908b6030822c84530184114422b80c208aa09bc05f026d04e602f81388277017c09d443d810e10f204bc081012d0c0633c830085ff19e417f43038cf20c0a271c67709c5138633b84e089bf19dc26f42fd8cf20bf212bc08504ad1a2e339868a86571a8c195453b8d4214ea29bc6a10a6d0cc63518330865f1a8c197432d8d460cb2347c6730d1d137633b84dc8b6319d42d845a98cea16a22d5c6750b551f7640587dc8fe7206c40c474d90361d32396c81b0e591b8640186e08fcf200c3f347b990061ee239bc8030e6d1c5e40187168fab204c7f346db90261b6a3cbc8130fe51e1640987968f071e143c147718f0a1dc23b2c7850ec91d4e3c287528e671e1439947d38faa1f4a3e3c7d50f8d1ed63ea87b48f5f1f543d7479d8faa1e72398c7d50e611fc63fe87f08fcb1ff43f2479b8ffa1e6a3cac7fd0f291f7e3fe87de8cc7209433147eb904a1faa3bcc7790ff51f363bc87cc8f7b1de43de47a58ef21e923e5c7cb0ff11fa63e587e88e731f2c39c47bb8fee1eea36fc8150dbd1cd640a87348d57208c355481d90421aaa40cc8190d551ffe40f86aa8dcb207435546638ffe198a00cc6e500311b8637080188dbf1b7c00c46db8db600627bac0611ee940e60848f8780be3e1a7d6c6791f593f1e3508fc69eab02347aa4f51811a3d427a9c08d1ea53d3e33d8f4e8d3b19ec34e441d80d6107278cc0ff1e3102be04480ae815b022405645bf8cfa16fa223c08f088d112e047844a846f01a411b4269811a09a2130c08d04c1098e046826284cb02341324267811a099a34ac67b0d2913c633f84f087e301ac1f840ab811202aa054c089015101f6032807c8d2f19ec34b469b8cf61a6a777c08b1ddd05f6045817c82f7022c0bd4181811606021f9c06b07e50fd603583f49e5f0e9c7974f1380963c4a78ec0fb1e3940de36886c08e9f1ff43a74f8f81d23e3a81ac46d0b153c962c38f2487ef01ac1fb47738e3e1dca3bbc7cb0eed40ce04080e504ea010c04a5031854203cc173502f80660f5a816c15f062d40ae15e82e2a05306e406f4eff806a0f5a77ec1f104411dd60f8821e8e1b023477e453380ca012c03e452d8a6614b477f40c181821c343fb877506bd409e38680c0a04b053c18e4ff180323fc404a50238202123406f50218202407e24780de9fe3)) (q (ReplayFast.packedGroup 6 0x47463ed82130c5e16c2414c0650102021c4148cb508c63442415c82b0279470e8e191eb23ea47dc34991fb0a460354062806b00d2474471f885905ce471a8e8c3f901aa031403480650052006c1ff8cf307aa21642dd82e723a147ee8f58529117147e603580651a1e0ff468c47cf8f521f3c2a48578a16b005c00390b4a3ef0c8c7a751f5864a46fa8c9c62f232547ce2658f64a17742ec04b46d786421b5a8f8c6350d8147be03580651a620ffc76851ed899613728f5c32315e947a6035806900ca33d470482451c6d479e035806900ca0fec2048cf4a3cb22e4287890aa3c708e411d8d08a3c31d8417e51c38646470a749d0911d25477e035806700ca34c466c84fb1a49470e8e18af4a3bb13ec4784d0b8472342a8edc01b004e18cc31b8222a3b30f7442651d781aa031417351d5a2fe3eba8e9c06900ce0db4179831ca3a3339c11c8d04a39f01a40328cf31c6a091470351c9847e08ec70c51c38a520c8c8e491c2a39b01ac03491cb8b3a179a8e4c0d701a615c28e3c06b00ca343c11f8e78a38b006c0138220a3873acc8e0c0d7018a13128dfc06900ce0d9c18d51778d7245da804c6f90f1a0ffc80451bd80ca01f400e81d101bd1b7636e8228a37719ac3378202a37309a413191b785e646d61a58340a36707a415b8228a093129c82487a2a3633cd41f851af89360fc28d6c463089146ae07e838503ca16140b35169855a03947d050e3815202b4782c34d1e0905d629881748edf06ac08481368edb017c0d98fb0875f0ebc338461f855e08b229ec1b1026d0cae077807c83b7438c347409f8d062ecc34086831796195432986730c3e0d5c1b9837506da2b7419585630ada23cc47880df15ba2f3404f8f0316c618dc52591690a8e076a195c8f311e21b4436386390c8a037c1958547039a264a195cbcd0caa193c328832b149614f45b18637236114f63278651087618a43ff87f10c35027e5e68f0316c612e48d6832d0ede1f1c29b853d0a8e10e44c9809f1e4d187e34186510ca6195434091ab16022f2c47988f10da2193c33986cb0d92158c2b7856d0c72191c06f8bcd0eda2b7430f834b069a2a5c52589930c56151c35587ff0f061d943f882fd0c3a09b41bf461f85e62f3447988f1067e0d041268169235e2d8c778861f0f8b1fc43e251af81be12e48d98263014218dc8d751b3806207340be476d979a3c0c5b191b10c6e292c8d6876ca36312e45e691ad0eda292c05091af9f2e3c9a8d6c16d03b7076c4c951ab979623cc47886d122f60d9c2b7856d0d92191c0f180dea2170d2488547bf80d208dc01680de831b1efc0c64d2786921b0236cc6d91a4d46a627884d507a5469e2cb85a8a303194c32a9180a2f70d9c8bd51a58cba16ba87ec5bf00b243f28d1c3530c6e029c14f51a187660f1401b502f803e40ba8cfc053015d467633c81f6a33738cc72086191c951b5e36b8696a3331b5c2918f1aa143428403a51978a4e3c6a8cac2751ad1464e10685b0a323449c2bc518f8f5e13728c6c54f21a5462e2af8472a3130224046829f053218d48b747618fbe1d828c3c85d0bf624520fbc1f71f5946163ae8faca307165c2d5518189be0bfc8bfc7650f6145f600e802d043545ee36986caa2f30d3c044801d011a00b479e9177a15e0a823b6c62b04a20cc430e87f10ed945d63ff87df0b5145ce3f8861ca2e30a7c06780c305cd42de23f90b6a2df00740168220a2db437430e516b923e18ac43451698d460caa8aec76522b9459e2628472a2cb0bb47b15163807601cc7e487f68ddf1bbc26f4871824221c28b0c0cf01860b8a8afd0fb09b94576408868aa2b70b0c0fc8236a2b30af48a8515780a602b28aac6510cba13fa13cc6790eba1fcc13c8302865718ac12888171f4a0caa0ffc1ff040219c28a9c085054e3ec28a8c1f1046d440688083530155453e03081e90db542361cf908c85bf03f41c782dea29b120c1cd85cb07cd452e04384810fa9452615a81b51f41451e0e0833b02f5451607e91438376037a8a0c55708c21b0289fc0fd227b06f406f513b85760b8a89cc48d098144de15d828304c307cc130513586f61df43bf875d10122c1a899c5f9168d3fc62fa85ef16853be6266853699933be43454cbb80be021c30c8cbb1a5233ec66480e5008209bc1cd81ef020a3fc2898c0ff01e2352a897c6190e9144b601d912b88a6025a894c531087905c60d5810902e13fb67f684a8a24f1f4c40e507f81c600ec83c8587097e061483f5125811a0b1406f51239e123522890c105021234e288fc117030544761cf805308e202b431a83d6a2371b7c37a4fdb820a061c0d581711fb604da88cc059222f16ec110511580b200da889c5a30ce1444624385c307c1443e06e80cb046e008403e47dd89261f727a9c33b1ea50ba62a485770f9e1ea427142e185d20324170510d9eae1dfa885c36305e60cfa884cab3137e17ec55451078996140c26f51058e5a1f3a881c3251e351f761d383f087b31f743f743cf879e008c1ec510181ea02b287fc05308c643f61d083d0a1f71ebc40e50f98a8215e287bc627219943d63ff87f10c4143ce3b58f571f5d43b628390ed09bd43c6398881ca1df168401b50ed8f5e43ae407868ca1d316842cf8036a1a3153486850e786961b02865c54321954396341868d21c73ee41bd41cd83b6) (ReplayFast.packedGroup 6 0x243a67ec2a9055e33f26d8cf37027536a613a80988fa315a43e6872487231f448eb83898722422a0aec38902c605726d2c1e9044d368e2c68cc49b23034c01281831b1f0d340be438987120fe40ae8cbf81ae03147fa438982ba0e240ac8da4871332fc032815d07fe0e2265fc15d00d605646d1438982b232fa0aec15d07f200a400d83891983155c2aa83d0997b1a0c3464389871205741fc80d7018a119c25f43899b6e055c65e415d80ce33046d88389080605740ab8d9082bb0574714838982ba01ac03480670712393c6d48dc4871336c403580670712055c6c7438982ba0e240358eb91b523a2275cc2a9198208fc074815d03661d0a749c68b1ed20bfa73fc0e9047e0aa43ea813d0de600140384db1998201ac1c4815d00d2019c6d88ea31bae391473f84fd047e21326d8c06b02ba01a403384031ba638fc8e38dab89ee2132660c15d00d6019c0328cc11a4638a466b4cc182ba01ac03380651982334c6d4c4f711e1330627a88f087130e2465e83f901aa031481d91c1212236b436c82e2997b01ac65e8cc11b5610246d44cc188060ffc6d84cbd80d6019465e8cc087133a4c75c8db70712475a75cc6b90d7a035484d90909d27055c6db83f901ae03142628db707f240ec6d6858a9b6f01ac6db8e9308060ffc7584e939d4610247504d9f80d60194174880b1b3e0fec6974e2989fa23c2174c40305d136ce27e88e89b3f01ac032880b1a650ba61ff84051dc105766d98e2908060ffc1748d9f1d260ba40ae8d9f1b6638a4201858702ae3ae22d8c7610b613a4e0ab8eb09c530ba46cf8db300d638a4749840902ae3a82749c06b02ae3a8a714c2e902ba161c714473b855e1cea6d6c0d7018a36b2704c23b2125359671580e900d601a47048d65007e09d47f587f69c570b3c11f91e89c5301ac0ab8ea49b773a4c76f4db983621d0a6d9cd9f05d236cc0ab8db780d601946878d1507f6344a6d9c15d1b3e161c8ef88f09b5b11a42604da184de1baa6cfc15905d1366e014801b07aa18cc1e84d998476388a0aec15d1215331e32a82fe920b01ac0348e4f23ce3932416ce2b081238a2269c4d30812102c76944d39d96103476642e982ba0fe4035806900ca00a400d82e91b3e33046cd8da9081636bc6d084d307a616ec66344d382ba0ba403580651982366c6d4840b1b5e368c2048dab0d263684487882d01d601a46cf805b1b320f1c47484d31209366603580651982102c6d780691b3e0fe44258cc7998e36626d0c2e900d601946608d9b1b5210246d585851b59134e3418689100e20143ed87b322aa13fc2d684d109a600fc0f4911b1fc1366e03582e91b5a161c662c3f923810ba61fc80d7018a0ba41ff8405080633146dc8db5209e36ea662c2e902ba0fe466291c11b35214611f88509b370ffc6d091c51b3536860348da1198f08ec4284cc585d2100c1ff8cc50b0e16146d84cc59b6e16346d94cc381ae03142604cbd998a0fec66142e980ca331c0338cbd197e05740b18cc507f613ec661858711d105761fc80d7018a01942b984a105d205742628cc29aeb1e347cf8f371f42003409b415d8ae6470c90584a105d20fe406b80c500ca05742628d1282bb0574174806501ae03141fc84a1098a34b2685c5970c4e16aa67cc59d0b7d21266858cf88fa3035406286150c6a0b8a174c2e90fa205746ba47d18fa217b42508849080646ac347880f0fa615f28e7c2b50e8546ae42484030fa20ba425083f92386035c0628069004e131472991ab1c5a08ec42f51ab8b7642f2424d1c3241612841fc80d7018a01ac8d547d185d235d425083f901ae031403587d1109210340ae91ab898a3b2a424d1c3241601ac0ae8ed28fa3100c20282e91aea12841fc80d7018a05742628ee085d312841fc80d7018a0ba43e88405098a36d23e8c4a107f2035c062806b0fa10ba625083f901ae031403582e90fa313146d442e989420fe420191c105d21f448e186148fa301a46d085ed23860f1c2dd8d9b0476217c424868f0a961f42174c40307f247040348da11096366c11d82e8a07700a400d867f0cfa0f526bac4a107f2035c0628d75098a36926bac15909420fe406b80c51aea470c9054e699cd210342018ea69cd33a8c2028eba9aeb1314758484b8052006c81d44a5a392473a174c2e9109512861fc91c300d6019490191ef1a1e102475184a11b4613b429544a1a3de01ac90180651a1e1024751840b1d4a019c6e984a1094612941fc91c301a6047401e8105241e1bcc37a86fb0e361c0438a875921523a5c7348d75242246ac0c2812509b614aa908c06700d6374c0348e3f018a016c00d8e79238e0aa416c826b015a02a42318e9f010e1f540d581951bf539a6032806b1a1e00f408e80d300ce009c04b87f7030a061c1358dfb1ea646ac734826f1cf1483e032806b1a1e3a9c0348e3f1fc238848e2c5bb238948262dd828d043d47be90481630812035c069857123dd483641387d4a413470c904920b8a2a142447a5209a4060194035920782c6348a902c06900d6019467a82b7056a34a43628d1ca407470c1fd83fd12461a3c40387a9240623742a48f4d11e1480e25188c52406470c1fc83c70c29480e1fe83ff00ca346403283fd07fe0fec0b18d32a403139429551ff873610f28fec1ab1f5547ee40391f58eba0bf28f5c2111f59))) (q (q (ReplayFast.packedGroup 6 0x5740b883ff00ce37540828db707f240ec38a8701007a034c014802500360e0c1e883d30cce136c27585b91aee0494432818502f50e0e0698025089e118422f84631aee025c0c2818702f73c7c6fe838702f50a260ae817107fe019c6ea810500d2390c6db86f50e2a1bcc01e83f900b600a400d8eab010e0e6c8a782531c4639ac42585bb09b613ac1e98125030a0a248ed847286fb0fe406b80c51fea01940ae811d066b019c0b34197836641420b8c33502e201ac0cb83f901ae03141be8ea708163fd4750417b9a4e05ea1bec33500d6065c0b880691c7e0fe400d8027197e3a84075837d0de63f8488b8e2086fb065c0ae806700d6374c082833506fa161475281b315dd0df60b8819700d60fe40ae80671ba60cd465f8ea101d601a471f805b06fa3a940d9847b070639e427f82a91f1e48343794383832e0e0c06a80c520ed0e0e033806906350df60cb806b07f2019c19a8cbf1d4217b428080690ac6470c250890f07060df41ab831a86fb01ac73c8e97070a22941be8fb90d1d0e0e0b8806b032e0fe419a8cbf1d42158c250806910a238fa19ac15d00ce065c032811d02cd065e0b8815d07f2035c062806b00ce00a400d884502c60e0c7448dcd081210347438e8d066a12fc1e985870b763a2c0cb8daa866b01ac4108d7101c601a471b844f066a1bd47f091c51c350cd6071806b00d238dc01e8701012e47140c28187032e386c6fc833521250e0e0b183f9207605740b8806b01d20e0c2c58821120a08fc15491c5212620b2333c0c50052006c05583d1030a199a2c5c06b07f2035c062801b0e26134c44a84bf2202162a1c1ccb7020a03a41fc80d701a60314035806900b61cd426989031e1223942068e511d920aa47c786f30dea1c6c38090a91d820e0c83f8cbb1da9239607480d701a60314035806900b6393c4728ec705523e3c1c186f30dea1c0483f8cbb1da1240e6c3840d1b051cd665b80e9108a00f41fc806b1982241411f8f8f0de61bd438d87010e6a471441689031b0210246c1490383d200a400d890304ea113c10a85a707a5330606b80c5098233048e281969983116c22780e9007a01c437986f50e361c048e28d650552240c78c8cc0920701ac01380970132061c6d4826b04de240c6f78f531c253306035805b1b0a35fc65dc1b3229532de074803d00d60fe403480670036009c6e28ddf047e10242068ddd00e2378437a870110423554661844f013209ac13a8fa71b7d208681d80d7018a006c410846b2201240e03580671b7e389c08290a891cb03a4035806900ce377c7278ebf047e0aa46dc489587f201ac6d684d2908b0e3c8eb47b581a603142af8fca8e2711ac26941a383461b02333c4db024913fe0358069238e38fa1c9c55d07a10e2e23180aa866b01ac01282a9056a0abc74291471cc10b7e34184ff0f6a43aa04ac7010129065e715806b23d208ec70d417180d601940ae8d0f02e2065a144c0c500360a1c0544253810a07bc36f419780d6019490383f901a60314014801b04a6136c287851307a20b7c0cb855703ca0c9448741979b3601940358c15032e1b041c98f1f0daa23d20cbc06500d6019c669810500d233d4069802507160cd409b87230eee0a2466f817b032e0c9c68e82b506c10a26032806b00ce334c08281370e3a1c04014801b07a2113c0348cf5018a020c3338cb721fe11ac0548d1f1a420a2414884771a0e33f40768faa8ccf01047ed818701360c9c135835485bf0fe412981d723c9094e032806b01a600941298cb705be337c0ca817c85bf0194035806719a6094c65b8105182a035c062801b035604dc38e872705be02ac0548637106e11bc472816d235a225468f834b02ea1b0469285891e450b7e032806b00ce334c08281ab026e1c7438a872704a632dc06b8185024a05cc0228ce9235a347c2988d25018a3e8c032806b182a035c06981a503461b042c4857084a70194035806719a604141298cdf0356414c432425380820194035806719a6041406a80d3004a05f40c18185024a1c4c38b871b0e0642a409b8d1d01620cec04a8d0104d609bc16f8d0682e30574032806b00ce334c68783f91c523ae46908ecb1a46101c27b850d0a0a34942c4866702e234741298d9119bd094e032806b00ce334c082806919ea42a438e8715108a3e3415a80c50036219465b903f01520a24674826b1a0207a412948658082061c092484580ca01ac0338cd3020a06140d18125008232da0b8c33500ca01ac0338cd3020a016c0cb8cdf010605c490286c51a52211423e81a31f22039c65b48458646240c422816d114505c635e806500d6019c6698105182a031400d83270696438c65b8041030e05c409287170e51065e0698025032d0cd6032806b00ce334c0698025036206ac68e8cdf032f065c19a817a8ccf3304034806b00ca33d40338cd3182a047406a80d3018a006c01386c11e1e366c2dc8d0709e246a41548667228211c46d082631a3e32dc0d881ab1a02347466f826f0d8a42b4432818519753306014801b19813686032806b1a42305408e80d500b6006c01386c11e1e366c2dc8d0709e246a40768667089e450423882631a3e32dc680847700823682765c06500d6058c6874eb99c520194035806719a6161c2c68d2509ee348a714c06500d6343c0338cd3240e13dc284850d2386) (ReplayFast.packedGroup 6 0xc6a5a2c50f0a222d1267ec2bb05cd33d67ac830299ab19d466a4ce983f20b0c1344b2f8a1e14442818b2e99c326a431389a299bf03b47b94cdb8c4e2faa66cc6271749335634f862719a9137e26f8cd78cc20bfa66ac59721e9334e7d9868e9237246c313891094cf1a8c34f8a66953314442818a9899a3143c2888a76999f142c8694ccd9552189c5574ccb81d64122662c47f2171330e35a9176998303ac8044cbb81ee46f265cc08122d132de0309148996b06cc8584b3f85623f92374c0eb0dd12bbe0218da882eb06bc0ba49098c4e469a482c5ef2265240e080913891d30afc8a2444188fe110240cc2b3103120560318814902700ec409456980b215a2472c1c302f905ee079817a91af0c948cc48cd8a92441a45fc1bd20f111b607a846c8fef038c3fb48218da620821c9c1c3072522ae36786948657011c19548a583863bba44ac6cf0d9121962a0854b117d1e763ce845890bf037422348518b961b72425c65d0a752116041808521ad1d3e48e874f110d20b624e82c701bd1d3e33c882d0d3e189443387ff010202143a7827f0416216a41bc499218120b634f86250c6a244c86e90cc9057084c13f482985e60c52410c3670d91202e018801f04411f5e24b82c70c911b7685a86dc8c3f07bc30f47cd8da21b2a02ac05502611cd62a187348f6b3abc75e86191cdd1cde39b8bf70c5a2e0a39bc6290c4e2dfa39ac5510a9e25c2389c55509e1199e2ce85e285d30ba4405458b81f20b9a269c34505063d22203c2e91a5e101c69942e985d2134a2becb451fe22cfa22fc03b08bd15ae0f482b5044d15a614185bb09ff07cc10f44eb8a8e3daa25fc671074a12962d28036894317548d7446183f23d4222fc0e31ff50e4e08c818287070af411b417b850a014c05441718c5a16a20aec15d11ae142c466415d8a22141c474402982f600a40b8815d00ce01a422f84031b8e10146f491c51b8207a41fc83ff1bca0e0c6e782a9047e3e3c1c986f288bf019c03283f900d2335c66683fb0802335466d8383199e33142c38cd909ea47146658239109911763798070872b1c0c39b821487273e148ec822887230654055438d8a86133426e40d78a86133406b4029805205ee0b1817a870f449c2bf42938b0615c206bc7a909b9016e26c8670805305c4034805b08060ffc01480d71b3e394c0f091d71d2203a411f82a9238a424c71640d782ba00a40f085870ae60fe40b8805b020a3c2441080d70366121427e81970e4a1f342b540d782e210141ff815d007a100c06a80691dca39646c58edb1b7602041cd8f8f0de6453c8e28e2e805305c40bd80d7005213f419188f4805305c406b829307f2016c201903b02ba0ffc082817b00d2470c2be87d70f0633146cf8e53070e22ac01483911d223e3c379871b21520dea1c3c0691ca60e3c748823f10bd00a606980c50052006c0f287b507250a4e4878db32385035e1fc80d7018a13140b8805b07fe100c06b80d3052613f42b88ede8527057402d8171080a0ffc01e8403020a23a4347880f0fa615f42bf81970a921534836871c80b7016c8ee817080b705ec0b8815d07f201941498d2d08f20e341c38395020a019402d81351f221c74040808700061c5465c8d2b08c6199a1c3c06501aa03b41c3439580ca034c01281ab19c2474c0c1438d80d2019467b80d505520e1e7878d08852705c40ae83f901ae031414984c486fb0dfc2bf87d30f010a4e08280d3018a0194012801b0ae6161c69881b3090a13f40cb872503ae1f3441b856902fa33840c38531197234ac22e80aa82f705c40ae806700ca006c013817b19a204141be8d1308f247e414981b309fa0e3468283870082011465a920919cd0e1e230844f072a01940bd83f902ba019c668810506fa36dc689817108f20a4c0d984fd071a34141c3871d0e2a1c048fc806919e6304406a80c500b612846cd884b19ce07a436f839b1a22117c231909b196a039c7ee8098894301940338cd1020a01a406980c509b604940c2851f03ca0e1418d446180ca05ec1fc815d00ce3344082837d1b6e344c0b88479052606cc27e838d1a0a0e1c38e871523f23044014801b07a20f4c26d84eb0b7216ec84d8ce7008a04940c2851f1e3d0e561c3871d0e2a05ec032815d00ce334408283f90102000c4148cb5089e199a1c6c06500ce33440348cf3055203b4415429382f601940b8837d1a2636dc0348cf300d6019c68b858524060a4c18d438782f601940b8837d1a2636dc0ae806719a204140348cf300d642a468681971a2e161490182938d8a346c2e589090bd6094e336831882f705ec07480e302e20ffc1fc82531cfa20846b7425382f6038c0b8840307f2035c062825309821314235858d1af1094e0b883ff02f6038c6bb8c8901aa031400d82e705c607541ca838d052602ac23786c082f705c420283ff00d205ec1298e431d6a3f848e28e2284a7057401e817b00e20fe41298383238a12921c1cdad2076035c06a80c52122130426282e308ce1b62144c45b0981094e0358da31cd105ee0b8840507fe057401e83f901ae0354062806b00d2019c02d80270dea1c040bd8e691c92376475a858d020a12fc227845b08d63abc6bd839b0132094c13582631cdd05ee379871b0dea05c41ff815d00ce0df46db8dd5020a42a474c828902f616140cb8eb282f7)) (q (ReplayFast.packedGroup 6 0x440a5b8cb710a8615145ab4b719732153c5b84371869a0dc40bb8340a2d315b40e64ff186de3fc419f5167897212c406f515f976e14348af51658aba13c28afc3bb166d333e3398cce8f8b186c3e2853896ef15145bb4fdb8d3e15147ed4ebd9d7a16aa252c5a3094945560b490cf152d3e3e28585151f1e0eec5944e8986da3a22867c50b219d453e07684a8a2971e1437f5149849a18e430e427d849a09f2713ce271de1451e8bf84e0a28b43743ad41d983b2037a81ad0350fb13a261798e89105145065ec8543173d27ee4ef854513f544e636786cb21de15c2899c6450c1d3b2e765862b0c4e2972893c12d0a4613c288bc5970c39444e1918f1a9c5b1a7c71650b98a9242e2886c50f0719441e8f09182a2031a8434f8be2a1ff1a8434f8bdca1f71ffc2cb9172a1eb443417f50ef8d9e2254876c49d0d9543ae24a85709473125c1d6844c896f12bc25b429d80d60a7251bca37147136ae33a8daaa19f1a0c86747098e1210fa871c6390ac63b4286fc495089143767af8536a1b71a8434f8b6ca1b3158c86bc3571b35434e1918696a19b0c1c19f50b98a822e5a85ac031006a1362696c0351a593d6e1b28f5aa1631254223505180a6069a6e9c5631ba5384e34190de969f158c3654a7f9c262d3a518d0510a69285e50b86310c52290250bcb530c5628c2509ca1314fe285a856c1a701e202b2849c021006a0f425c9c6a10d3e2f5a5a7cb4f0a9615045a64b4f969e15145c94fcd8ca63772590c67d0b3a19c2588cb110a962c82668d0090eca0bf432d865521a5295652a86290c5628d252acb770c62295259ecbab0c56290a597c4dd160f1ec43d78765101e2c1a53bc6a10d3e2e52537ca6f14ee2a9c2878a8e94df2cbc668851514dd2cbe539851315112c9e044808f018603448b3433580ca0cd2203cb3d165e101c5934d2d806213647e64bbf85f60cfa5d0c0270406097c06f4b3d974234b459e4ba197122e842868b2097233cec2f44b3d967a14145df4b2797221424593508b83a6455c0d3507f8ce61fca538c50b14e141e624a84971da12a76350869f15392ab655689bea0ef26fc2ff8a74955b17dc5564cd38ce6334a53fc63114fd41b62a5854114f5414e1a08343011a0bea828c5631fc9413e045808d068541260b188aa917300a445c42fb85f20bec01b503f811602240d3503b8b42080a7f5c34d05e60db47f5833f08c2052c4144f5b868602347ad4f638cf23d8a5f2c6a10d3e2f92804c81121b53fee15d82629eb71b4c1b28f5b06863fc616386c89fd70bcc1b68e8906393d5619f8f550ce13f9636983650d953f6e40b8f5f1de13f3633e82f90b4219c2531ca630c5218ac51d4fcb89462cd27dcc4a316913eae5f1862b149d3e9e5ff862b14c93e8e301869a9f1f142c5ac4f6b84160bf27b4c2331ec3179c2f28f5389363cea7a8c54516b53d26179836d06813cce179836d067d3cc6294869a9e3f1df41bf4edf84263cca76dc2750605298e5c1863114c53b4636786c69d972fdc3178a629d8f0e842254ebf9df6201c32f91f49d7b19548f040a9809e02a275cc54b0a822db274cc6790e5e1ccc7ab86ab0cb60bfa74bc54d03152cae285851516553a4626785349363084c10889b097b72f6c2a2854116f52f6e5ed854b16e13a2e2d286709537084c10889b694fb29f42a28a9a9d13118419f4e6b8cd639aa743c34506820b141314e858ce6434a5e9c4a30aed2dce5b9854517a539ae11985ea9cd319cc86c4e618a1a2eda501c20b14051dee398877a86d70bcc1b5833e9cb314842784e539ca6152c2a689749267154c4994e5396e6154c4cf4e518c522d72727c67b05e619c271bc2f3068d33263138cc9234d38be8c787e09c5b3cc48d34e1b8eca386a715c50f09b938a602c83d49c4f05a412683449c431a046db4e1b8caa0bf2709c5430a9e15245b34df981e202a26f7c6650bc537962df83cb21dd2e2e5c58b9a9bbf1ebc8f64ddd8cee457a6eac5f91211374e36386390c350ebe02880ae875b0eb41d74b7d8a0e14445db4a378c4e28da509c62b0c52284a52dc34905e60d8c1a04a3994b618bc3168a3894b7296c3188b7c946f18ac3148a368f3b1e7440e4dcf8a2237360908d289b8f1444694d1811a513716314862716e5370604882a293db08444f64dbf8ec61d943d786ab0cb213826ddc36d0d9536e60908cd799ae13826dbc67921a536ce17991129b5b189c3f94dab8d3e165c3138da99e6216aa6d1c50b17613686019844c9b3f19cc33a8aaa977714542868bba9b371b3c3654d919ec20cc2667c683199d362e15d82689b0b00c4019826901ba11326c1c16921ad12de25b80de9b0319ec36a86c09aff0b3c1bf4d719f9a1a325c5c50b171535960e580de9aab0db43664d238da21b1a683c6d30d8d200634f85990d022004691484b8d46193633c91648c97212c325864d0c421f1429d484b902e341c7af884a840308040f985be9a63141c2898b2c9a5f1444696c513167534ae18b81bf837e044c0be4d298d1a137e403875d0f52137a693c0ff098934968fd868e9a47201c3454cc78fe61b944038f57198e1a2a58ed0fb09c1101e285851516390ba617484069a4304844cd4d1fa21a0dfa68ec4cb1a39008e01182209a3b048434190ec9a1b26ac0908bac9a1319cc33b8a8e9a0f1a7c87a4d01863e) (ReplayFast.packedGroup 6 0x4a96046808b06da38da1a1c08d01160d2c1a15049a09217b47a78926a093412449352a390d2247c12888a0a09317b482452a185ce0a626f2c6331bc93ae634f86290aa61fca71dc6a915bf17ec71d49818a9a15244c0495d92ba2b7c2a6895a92bb151c2a0895c97af125c2234b779d722ddc5eb42f1854203cc055411f85e2047c17f52998cfa4a6294fc67d0cfe410463c529b983a4a6c654529d9f921fda94dc3ff19394a560a68316a5071f6c8fad1f50cbe16b2843d295210e19ec5e850878a224a0a830c0eb01d231f25d3d0070bc92a8e082813894a72e9c10889f0942b01cc84386fc937b26f4551820d1429280e02c906107a926c64d88a0314a54a66146821ca52f197c17e52958cfe2e3a5cdc67d0cf61852544c67d0cfe2e6c4f5821115114a4e80b923ea50318bc940529183d20aa4114528f88c60f5a077c43701de42ee23590be9557039c91f84532175269633e867b155604844d2528d882a3072945c0fd054538b63138e2c968b2e9c5a28beca513144c9444b37966e2d1459152898a2a2e6a943c04d1fcd4a1633e867f1fcd4a0e5de8a9703ae04844c940ef81ea03bc21b47c58c5210ec2a287c4a42f0bb412883309eab0d948778d9b112a0d243699216867b0cf44528f54875719fc1a983aaa503084c75e527f8ce20c342f5521584ba3d1271dc2111d79383631a85be99db127490a44bf94b212fa0d1c67d034611c431a9156909338344248cec9c1b383411f823b1c3d383670682451c7537ae0d581af1bd502b602380aca06b150c266859702e210ec81a527d811a0b1c90d527b856a08aa428c48710a143b60718074912743b43244871858e09a22f9c871112517be2f785f3142149e650589c1042626da93bc20b041a2aaa2f7d277141217bc50652778bee17ec5fa45f397f217cc5fe52758bfa2fe21cac04304ea0e545775267807e499a939c24b00f149c601f8072a4df07f411b526d805e0f4a935c10902e549a63438614a4cf0914038526589f6145a931c41107dd49861cd847f07c1497e01d8072a4bb02140418d5aa4b7167430185bea4b3124c1d383f6a4af43241f08ebf8022005c40f4ebd9d7e194475e4ebf9d7e1a2a92ac1210aa234a287cc56521f1088e02c8eff0445494e23b84a8a4a315348c8524f8a8e1fca926c059159d435e2b190d706f543ee33a90faa49714c46f85249941e491e31489e29f27096c7f541a5836e022c07f8f92834706940d1470b80ba1c2a423c08d01120a6442352458bb24232921c1b309ee47ea920c08d0586037a91fc47f07360f7a91ec11311c946fe18f91bea477148c57a52398a522bd23c9c7a90f2548de7d7917fa2fe23325a7c357169d48d60748074a46715248f6523188f23c7a6e3c5491b8d0d061a68340a1c315748704e598aba04b472c432d85da0cb2917c54b0c5a333a916c6a305da198a377c6ef0d1147f62a791ec921f179c336831c91c705744718503121d479e2f08e7e998311e46604b3f835a2cfa30dc6270c35449e2ae9126a22f189c88b4aef81ca2bba481c41b1205465e3679226a13318d48f34d9f8cf2367a7c8c6d50646465a7bfc2b91efd3c7e02f8f909db703d484c4d7580be35d268fc08323f909de13b8eda84f3347c7d742778d4a09dc13c8f1e9db71fcc372877d1eae3b6c1bf522b85ba0b6c06f52298a8a1b92913c6c7059a1b2a912c6470d91488e19582989ebb1a2c7ae8536a44304847d7521f8a9e3d3290ec05707a1486e07f8fa89eb313ac7ac8faea4331b241638ff10686045c0be47138a3e1c4a90bc397242b0b0489f45798a9a15e2909c5ff141d48465ff8629170941b615182a105b609a2056c0ef015929f68368a7ca41f150c2a788c0a41b16fc2cf83d0a417150c3f952098e4e1bd2588cb110a92153c58b412b85f604aa903c54b199d481626b8182a4071574096903e82573ba40958036a3cf168410b85be840308041345053806e05e482951959c4a35ec1388e6e841f083c7d64ac7a32a2b7c2a28ac6a32b15042a58ac4a187022c04683449c23397c8ca8e10959f023c5674bcf8382060a5dac03121852d965da8b65179d2b3e1d08036957f479c55f8513159d479e28891e6a3f7041409b51f9858a09a2558cab11435095630c82548ddb1bb417e4d098cf234220a9c31502a60c728f7c2c9046d04ae8ec812b02f2053408d51e994b219c28e4c03d00e534166828ce72392381a8f3c515157547961058faca3c30c6408a8670956329ac1288ab09a1f0ff42058d0e944b289c2888a2494b30bd48f04a2f945e29642878a44a3bb0bb4400c673100134168ee8d04a3c30bdc01b4e7f859608da030c0611cfd477e2a584a30afd4776122823919e5476e68c8e81047e39228ecc55d1dd200dc09584f0a38f069c0e58182a38b029c8c551c18cde0c528dec5131579341671a91c91a0946be08781110ce135960e98d64a35746ac71a82431a09363669988131b1946ae120824b19e546363398507231946a654b850d14e9469e5d5850717992ca62838bb288873c9c7cb84431e592c7e58f85130a0e2ca258fcb870a1a2c7a8ccc4cd0a8643722d8c5b105f9463e13a845ea2d345a42c9461b8b2e186a2f8c5f117f9460e2fc85fb13b12d9621d8b64a2ef2e5c2a28b54a2e717ec4e7510394ca084c55950dda1ba205a5ccc6d50a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x354c2ec8d47090e32cc008931480df32cc6a18245071e3502008cd4709fa354c2e081a902761c943c8930f07ce01bc00880151e3e164615c92fa82cb32cc06380d90496350c2c88d408283036411b85d723ce351c98981411a6e059427e9315837a353a0b2c0d9028234dc6a882370b8206a409d87251e6e1e4437c81651966101403b800907c54c4e06c82370bae35448f38d470b8206a46a68401028234dc27d813b0e4a3cdc3c886f907c60f94004847900ee352c988cf0b19654c3669d8249261a354220cc48708fa120c6a38d4b1a9210647974f7f9efe3502987c4fd07c93fd62178ff4a61b036c06c930b8bae1922984c0831e3d4c1e0088d3f07ce17048ad530583e24462981d2671a754c0614182e2a5ff042404181a90dcd4a3e9478d48a5fb0adc23a8642a5f307dc97c92fba57e351297cc2ab057235046a981010922401a97bc4fb02c6353297ac1b125ad4bce2c88d42a5e345649688d3aa5df01a41888671074a045477484d8a5db0e6c1f052eb87f20fd282dc1b100be003c7d0813d0e7e004c116400f801a003c82d52e985924ae469e52e7854a0af469e81ef25cb08b47c0876e85b30a9c13682d8a5c711dc23c8d4924b2351a970c1b31a6e05246d2cda51965005e00a8017026e3e0411452df8f1a1e3c79b8f79026e004c1144db19b621e3296ec06501f2037a96dc313207234da96cc3ff0806352c2c18d4ca59f13d496752d7810a0ac47d052d58296350a808c2a9055e35048088d3ea5a7089c7bdcf7b00f14b4611d8d43061634f288ac3a522294b161858d368feb0aa4076849d092e353c3fa8d48a5530fec95447f5810e11e40319153258a3e7c7d081b30fe94b2e1f085c71aa136968a98d4101da091401f80750de63e149658d3d05523692965d1531a8203b4122803f00ea1bf43d286fb0eb21bcc3c392cb0b824b346a9849d092e353c6a4923f09fa13d469b92cf829a3532966cd41048a03b4156915b05b209b469f52cb88ea03b47fc8d49092e354c2b3c56709594b2607b91311966454c122803f25854b1e1c08d42a58b48fc3fa84fb25514b0e0758074a2a70ffc1fd92a919651fd60a48d368f974ae469e80ed0f2e1e7c3fa8f9f0f96121c03183ff095a159c2e0915b22a234fc16491531a8a4b060d890f39a6e1c1e1858d428acf0ffc24387f91ff20f943838d490ace43cc6a752bf860e350a95ecce906764aee81c8d388dc7105c434445d84561b8c7c2800308b93c761208239047e354469d8cb325723c746a552b9a5461f9a954cd4d02cb05946a152a381da0adc11f83ff10a14a3e22d8444a50b3bb450850a18006003c850500b810e11dc80551db9e5e35228d5c0791965453e3a18d36a1e711e487987970f3e453c22790dea1e70ab423c86428f3b35141898d368e0f004415680ed08f2018c38887070f4a1de4256879d0c81404e8ad8d3e8f3b152c1cd8c21184a18a43ce47558eaa092c3f3ccb30eeb057c6a147558b860ff415684790eaa0f84809878e8eab0ab42e184790eaa1fd43214755802e002415680ed0eaa0b6413585c307fa1bdc39f87e700ea08a43008cb31a7a169c02687751a7609b42308d3e8eab170c15684790eaa1e5c321432da1e60cb2250c41509412b8634f8ae099c70d2c6714ae18d421a8c57051878936461a8c6c67d1df9461e8f385e1006a0fda8bcc085257545ae0d08fda996332c464e85cb18d93fce7f987f8a2c701641eb504981c6458a7edc04f02613896029867d0cfe389277fc057026138961d0928e951319f433f80211dfd294e07584091429281e33d867f140e294c281850b151d294e503867b1c4a2a22503c67d0cf6294c544850717da08445034a538cfa19ec33f85030a16294a731c49b07ed31be63785c50b8e327a637cc6f0b86319a712c507154d38167df84a89aeb456c8ac82a099e3014c942437d8a9a0df2677c13d1aea339e00a83de99cb08f47128e490476346211ecce5048608f46734ce59c0e092467946958a4e1a52671cf4503820cfa48fd1ab23b523e60e1817e91ab08f41218cee9093212447c8e0511aa212447c8e0519c923e64248247049208f467848d58482338a45ec0f910d3013403e48438042160601a83d48ac318a47ed41f7a092461c48080cf0186023c044808d231a15842c0844f123e21a421d88bd11f24a8c4218d6b111207dc13a8e6303aa0b920fbc561231a1604480891f087622f4450854522d61a84824867303ed22f643488e1011e0224015801d1fd62224098884301264ae22c0c8c9077a23522b0d0490ac223548c689010d4219cc06780c301120234173829925520ef410288bd1192247c31486e51eae22247d688a08ac323548c683bd0c6a45ec8bc81d50b0215828c6c3c111ab22ec46a904891d71a0c8c648d98d461a7c44e48d191a2141c28888ea91a3234428588d891f321a495188f91191483e12888f9811e0224046808b012635ac6ad843b02da227246ac5ff10b9230e2ac9036918323544618541118123562a2854b11f122f690788d50a8a22f2412c56510494aee1588f1ea57304846a452b78692430a783c6371e0d4ad633685e2a56715347f152b181a2033428e85709c0b090c12582491c092c9e31983bd164d4abe17990c2a55b023404582f31e894aae2f691f6a5530224046863506960a7a953c5291155) (ReplayFast.packedGroup 6 0x352a388c1751aa64b5469b81ab0106045c6a3805f017611d424b849d09221c446a48d4f1a961e441cd84fd22a60f7a149cd41052609cc59f81171a8e0094015801108ea11e489880de852709cc08b8d47006603748088b3e82eb05d46a082731e8d05d685480dd022e351c0ba8d3d0b964b5469b8011057634fc0f792e7214a13ec7a38d4f1a9a26b41498d4aa167001c7b84f47822e3d1c6a350a9822e351c24381751a7a172c96a8d370356020c05d81031e3e32d608b8d4725aa34dc08180250056004407089ad01be352c247848b1a9e32d46a44175806205d4854827307063502854cb3f022e351c012802b0022121c23c8d531a960b2c90d4175a57e4b540ba89ad04e6352c6a082bd21220bdc1c7831682eb05d46a885d7022e351c6a98f47890e2cfe96a8d37010606ac08180bb1e3d05d66a28169022e351c96a8d37004a00ac00885ed21520b2c2ef8b3f08ea11e406f8f4702e92cfe96a811702d217b485482cb0bbe34dc0d5808300be02ec7d88777167e0d8469f832719d142a695a85e30cd6046a80cc48d1a95176e0658f3a822f045c24c8d4f25aa34dc23a81b3091a352c4d681030176124c6a480871e3d045e0198f3b07f2045c79b86f9082e32cc2ed8d3d20323504139927320fb49146a850198062004480c82bd20f9176e20b8cb3022e3cdc37c87231ef20fe405d85db2152350405a9018a1530fe405d822704861de620a8d50844f089c03a45db847e3dd4113c007044d045e96a8d372152351490480bd0356406469c8d410eea045c08c8cb3216634f411f80bb0066308c1fb85c10bb608ac6a987450ef2190a859c2c92165482696a8d37020604d2854d2d51a6e040c854504b90b61c2a80cd2d51a6e017c05d81030066406416082bd057e0aec6a98d3d1a8a34fc0d8808520963e844d68d4b1e76106c6a885c50c3e3de439190a89f033e0430f5019804a00ac0089018a16700ac012801101be4b5469b8031184606cc0d58d4f1a7242cc08b8591046d41f683e8d530bc208da825c73f2096187a8dcc24300f1404623f844d1a913f8600882410486350496e8cb28bbf0094015801101c226b406f84911a9516462ef867082eb352c08080fb1a8232cc2029272817702ec0ba85911aa53ce609b8f39247d1ca665a8d3682eb02ec152803102ea09a469f82b125f505d601582a5004a02ec019801f0062308c17d8175046e1b862ee867082eb0a94018811902e9134e3628d4e866746d4230834682eb0db48dc8e36817702cc15281030066007c012802b002234f415b82b505520abc6a98d451a8234fc05d92dd19661b8419382fb06760ccc69c84d31a761b146a7844d1a923f8490481748dc334f415282af1a7e02fe0188268817734f41578d3f054a00c413482b71aa6125c6a4849b1a8e0e6c24e8d4f004a40446a582af1a7e0aa46a082b51a8a02fc05d80b9020600cc00f802b064e0bec19d83331a7205d43948f9f09a634ec0f486e1007e32cc85592a92595404615b8d530022124480852d1836a0c246a252bb83664b5469b406f806a0fdc92c8e6307e612646a48d53010e4aec69e841503f234fc15981f11a76353c4d68d51082e32cc124803f00de1e760d981b50f394aee0f384151aa21f9c8f3c5c5056e090c11487450ef24bf2890c60d0bde3542735c2f51cd63a2a852c2b709fa172c972507d88fa121c2418d4b1a8e352404787faa04f0b0406f82e7093a45ea809d15126053fce0d8805f135a3fcc81386f30dee1e1c38d8135001a00547d48d53230e351c23c87f925ae17048095027935a308c1d2807307f20ffc2058d471aa217641f94ff38362017c4d680030012001401f81351a761c9438f91590f2217043fc8d470bc2354c7d4c47d05723e827bfcd450362052c69b4f75847e48d27b9c2c11f513c3e30c91229aeb1d147c287910de60f8400480769acb35940da8d45258e41f26b2c3ff135a121c03182b3010a409c3ea87111e6e1bcc3c88d651aea172c69e91591a7600fc03a92f11a6e13f4673cce7032d35d604282b3090e018c4d687110f221f5437983ff1fe5359603189ad0e221e443ea86f307fe17047f9425585660952612c5c1184a34f415e82e705c60d3c6ba86350c1a0c846a14c258b82172c6a9849d18430b0432449c7a2b634f24e1c08504da3dca09dcf790c3d004609d8d4b002211ec98a41bb8baa42320b2c7a5094d004609d8d4b135a004469e81a9037206dc0dd81651a6d26b607587e68ad701cc00483e082cb351469c9121056a4c2209dd311027606ec6a2413b827605940088d3d01b21c8c7bc856b047e35047878d428ad7004469e81a901b2473c2b58f7501d234ec69f8d4105064292494c1ff04d11c1e379807880df102c037427381d21f9a0fdc0e924cd05960dc81b7257634da008c7070eea00420a0c5d9046d004669b8011196501be23d870a802306ec6a281bd1a9e06dc69c801100de05046a9903909120ae439192ff0eee03a47bf406f837635140db8d390022036c06c80d3019a308461281fb03e207e469d8d3f068e0ca40e88d65039e271c49489c30a9a064439987310d561e0413989ad1afe0a62008c77503520364659801122a2456c69d930d1a7e09149688d53010a0acc6a08d3700de42446a592e301d606dc8908f1e8023004409dc1b91a6d00460b28d510bae)) (q (ReplayFast.packedGroup 6 0x1bf437b87e90f4a180425684a90b4e15d422783cf1a9a13942c8814d1a6e06cc7d4830d1a893d1e0fb8775196600447a38d3d0fce0af48ac8d3b1d7e3d9c6a387fb0282352a7b3c7751966101401f8475216e01d46a486f3092a1e1c6a7930f21e53d1e3948d5303ee1dd46598011056e06bc80680df1a7e0e0439d8f850de63d1c6a384871e393d1e9758775235506be15b81f70eea32cc00880dd08ea3afc78e8d470ff612642498d4b1a9e3524205900b23ce06bc0da81ef1a72351469f833b226e07a469d4f1d880a1b7275fc77519664b5400b472983ee0044160872901bd36c63ba8cb30486092469e91591a751ca600881f7022e352c3ba8cb3092e352424d8d471ff21e4437e849d1a9e102c4d68db11a7a01cc3ba8cb3001e308c002803f1a7607c488a83110e5136c63ba91b91965369618291149aeb350469d8cef85764c0265fc2e304d609523fac4210bb2443c1fa42279a8e34f41138d3b0fea4ae46a942278552018c4d6847501964ae46a98497093a35246a780870736454c65f92571f621f547d085c71ef21bcc7cf8d5107be13d46a68227214e32ca65fc1b31a6e1dd49678cb3247e1e4437e80788feb0b3c3fa8da493870b3c6a9849d1a9e018c4d6847503e207e469d8d3f054e4b844e14b3f9a8209cc24d84931aa6352411b81f103f234ec69f8247225d05064e38d4f08f626b48ac8d3b007e01bc6a8840b049201d437e87a5073e12b42ba8d4d08260fca037c06f0281271e24c904c8fcf004480381011a961d1e6a1830b060e0c1469b8ff31a891c4611f82730dee01e231fcd370362453a12bc4871a9a0ab4139840304ae34fc042863f1a7a3c74428463f9a9a100c1838d45061634dc27d81b119dd095e156827304ae456c78e8d3c84af100c42889c68377095c6a08d51092200443ba80ff196606ec11f8d3d09430b2c2eb87be8377177c6a68273092212840dd8d3f0de6417c69e82cb2615177e07f84911fe906ee3ba8cb3092201e420181bb1a8d12863ba8cb301fe1244008808d058e49f4814806b005234dc6a385df1a9a13ec03c90170941177e2178cbe894348fc891435f873e128212bcd510922308c08082c1084a13040598d43020242441c4863705c502ce2608557098901b66a2837706bd005e0fb82731a8226b46a5801100da0e043fd8d471a6e1c4469b81f704e635044d68d4b002201b41c087fb1a8e101405a80b10166095c6a79021091e01a469e8fe10b8e005c96f83e084af34dc0fb82731a8226b46a5801100da0e043fd8d47080a02d40588db104ae4c3c03485c71a790e0665982731a8202d416082bd0576354c69e8d3f0b8a090c39d83811a8e10146ba438199664b5469b82731a820af469e82430582354c2e282bb1a7e1cec7c286f30e823cdc4d68d4b016204d4002807707f20fba12bc01101c226b46a581f704e635047b98d530ff6037c6a3848b02760e6c6a4417584ae05d469f42578e360c4c95e8d3682eb120c30c879702ea170431f41758c320b2438d8747001e004411b81e704ae0c9c0c192db1a7104ee2029110822f04047b940bb801e00b400e802f011e07dc6a48d5108fe351c2ea841b2361003e01981171a8e003c23a9010801f00940158011001e353c09d83811aa6127406f9131022e351c8a983811aa6003c6a785df0eea32cc96a8d370176017c3f3813b02ea3afc82a81b10e8b1b146a245df8702354c2ef8d3d001e353c012802b0eea33b4659823f1a810e0609d800f1a9e1d146a087e725aa34dc2ef8d3d02ea02ec08b8d470b960e023a2c1171a8e177c69e800f1a9e04ec012802b0eea407c65992a31a9504ee3f385df1a7a045c6a392d51a6e02ec09d8b3f1aa6172c82d8d45057e0b146a08d3f1e3a4ba439d8d4b0e8a1e448a6912282771f9c2ef8d3d022e351c96a8d37020602c41398d4105820aec09b8d531a7e1c8c2e5813a967f1f9c96a8d370176040c16682c71a8a34fc0d88f668fcf045c6a392d51a6e1c4697b8d428dcf3ddc30f45df8bbe4b5469b80dd001e353c08b8d470dce13ec6a685851e451b9e2ef82bd1a8209cc96a8d37059235140d882c31a7e021405d87108bbf1f9c96a8d370bbe003c6a781750176040c59f86e703624bea65ac4951e452cfe08b8d4707fe003c6a780330022021c0018d4900e6125422386fd0ae2113c3d28573094d177e0078d4f004a00ac80f8d4a82eb0094015801101c226b406f848f1a95003e0078d3d0bbe0b2496a8d370366045c6a384fd02ea34e405d8103167e04f40428d3f067633a259fc031196a170411b45df9a8a045c6a3810325aa34dc0cb87250f221c7c0078d3d036613f402f80bb0bbe04f496b93068bbf05d469c8119184609cc6a082bd24de170465a400f967e350408b8d470bbe354c2e58f4725aa34dc0d984fd0176040c65a800f02793d1e08b8d4725aa34dc08182bb1a7e3e040cb4381a0b635146a183811f81177e59f8d4125aa34dc0d981171a8e13f405d81030582177c09e8ebf80663afa59fcb3f0fcd0a4e2e58f1d05252cfe13992d51a6e06cc08b8d4709fa02ec019823f0526172c6a98b3f1d7f021c6a4849708992cfe96a8d37017606cc08b8fe91a8d1c46081813c8527432475f83e682eb0a4c0ba8d5325aa34dc0d58083022e351c05d8103004a00ac00882c10bbe1c4406f81012462) (ReplayFast.packedGroup 6 0x11fc1cd824b048a35440dd8d3b1a86354c8a8830706160c1415685c10ba6351469b867103623e847cf83e1102a0fe42018d4f1a9a4b643499200816701b46a580690022123406f802f03ee35442ec841b212d01be0368d4b00d200440378d4f091e490406f8d3f03ee06ec12a406f80da352c00b8775196601bc2028403037635346a980b30366053469b40b3855a11fc04382730eea32cc02e8fa11f3e02cc40a90f281670ab413987751966017486386f30b82404a037c47f010e01b46a58069002e09cc3ba8cb300de06ec6a982ad01661e2c38585c1007e454469d40b38eea32cc0da8d4502ea1c1a037c0170eea32cc00881f701be12446a985c3055a4aec40d406d80d2005c1678775196600440368d5103ee092c20580df00de2cfc6a387551aa6127424b8d4f1a921e7487984fd1e7248fc00287910dfa0852037c775196635442058017049601bc6a383eb13b101be2e087751966102c00b82730eaa354c24b8d491ff21e4437e927280db005c3ba8cb300da351c23c806f0b82175c6a982ad016603041228d3b0f96190a060c2730eea32cc10a8039001200fc3fc8d3b0f1e16ec0f887592036087a059c4790eea32cc1ff82730de61bf43c387a50acd01be0368d47002e0b3c3ba8cb30022454469d803f048a085437d8759259a08dc4e187be80db176403740178eea32cc6a080171aa203040598d4b00da34f415e85d9028101b60598d4b1a8203040358011053a01b423e84771aa63524160808f01bd01b615a816f1a7e0abc0428775196602cc6a589ad1a8201b402e86e6856b350c6a090711efd0a760b78d3f03de0abc3ba8cb31a8602cc6a589ad1a82030402e80dd08ea1264249849b1a9e35246a9829d25a206cc69b429d810a3ec43a58cbe82df1dd4659816f047635d20b7c0b31a9626b46a080c100d601b40088d43053a40340b784750932124c24d8d3b1a9e35246a981e9010e46cc15b8f790712207a14ecd430166352c4d68d41018201ac03680171aa21dd4659805d002234fc04282af0e761cfc7bc82b5053a037c23a84991f62353c1c4d2d10eda34da14ecd3f011e214c14e8d48856b34fc04289ad0eea32cc02e82c1057e354c6a28f7f1f510a762ea82559aa6186442a416f99de3502059cd410022005c6a880c1091a05bc69e80b300d6403469f81ef083606ec6a9806d05c209ac30f873d1f1a09548ed416f857a17643df40b3802e3544060848d083602cc14e89028183005c6a88389018205bc21284c101660a76234829c82df164400b8d5101820e240b782899a921094144416f9a8e005c06081bb1aa6121c1c4806d073605bc1f087891f1a0b9c17082bb04d634fc0f7825482df1dd465983f9080613142c68d4c81830e246a3806d0022352c1f68d4902de34fc046900d200e34f420c80671a6e1dd4659842f0dd20ad4060442f836203020b7cd4700da1dd46598d4b07da35247fc878f1ef205bc30f8d3c82df10bc1268d4700da1dd46598d4b07da35247fc87890f320e2400b8d5100221284803910b1aa6022c1598619088234e4374816f113910be1f68d491a8e352c21785919f7634f2217c06d0eea32cc7fc87891f1a07bc15786e9203a350c6a98f7f04aa0afc7ee43ed9a8e352c23c8775196626b41c4805d0022023c8038d3d07da106469f82e7203a350c15f8d531a8a3dfc96b873f1031106600891d720190fb61c78d428713037497943818eea1d1c659429d98460e246a1421587fe4b0a060c3851a8901b6060901d1aa601b469e85cb1a8e170410a8f6e818301b469e85c1002e3544060908105c6354c06e85cb035f42346a340c1802e354406081af082a351a10ac0170ef106be060801700da34f416d829d0b82354461281af042a44820d7cd4b07f209ac00b8d510eea32cc2d381af0b7634ea060c01705b617046a886130182351c6128215a58e366a0d7c23b03d200fc96182150e721bea060c0170b8201b469e829d1a9600443ee81af0932030424d8d528183353c6a48477010e26b41bb87751966017415b92c71a8a06d406041af80d606bc06f429d8b82354400881bb1aa6172c6a3848d0ff6106c0d7c02f07e101b62e080171aa20af48ac915b00da352c84882e3069e0a8431a860f224210bc34c406d8b82005c6a8915b1a7e00440368d53057a1efc0d78d470eea32cc6b28c251a9d01b615e87bf01a201a481340178eea32cc0fb80170b8236c40368d3d0fce456475f8d3b007e06bc6a385c3080a354c03a8497093a1bcc6a48d4f0f0e48fc6a184fd258906be15e87751966050480c406d802e07dc00885c50b8e354c6a382c10539005e6a1806d002e03547e940178eea32cc0348d3d0486019c00b8d45056a18fa036c1f70eea32cc0078c2300da090c1248d3d1a76350c0f88da480db1ca46a981f70bda1dd465980111e8e01b469e85e9035e403406f8d3f07020afc042873b1a8a1cfc7c286f300f21dd4659840d1a9a20dc20c8cb71a9d01b67a387291aa607dc2f68011200e11d41f68d47256a16446a5848b091e4be46a48d4f0eea32cc1cd813b0f1a3f7c0438405057a1e743c58017062601b47e0459183ee003c61189ad1ece34ec254c1f122290fb623a800f0932124c1f683eb1a9e3524254803904663cd2254c0870eea32cc15e81f700221fec6a5840b135a017461192c30df6))) (q (q (ReplayFast.packedGroup 6 0x8c62f88bf8844f08441138302845b189c87d422b84563974718823b1a6908ae46a8cfb0492383a114c6571df5089e3b085ac843f3a7473783291bfd07e67cb847283df118418e41e99b1e0cfa0ddc55112c906be04f8bd882eb023c24a913c800f001c6b98d6104da35b2060cb6f0c5a2f7a05ec66f062d02ee03484a880df0bb43138213242e09444158187060101ae2a8812123aa138a030c50121c100e635086772331005e31b91c4802711ec0da87d480230b348a1400f88c63b1a003c0071cce09c470f400784ea09bc70b40058afa24145a54003802e350400182ab1a8a0aa40034003800600146a380bd25aa34dc00880e10196032406187751966003c69e806b08fa11dc6a98d49074e1d0c7f0905d1aa1003e0089131000a351c23d847d1a9e354c2f089c6800b004423c9130800700140018007a57e34f2001c013001e34ec0f49043002600440708775196601c40308003000d003e00b8d410026001496a8d3700221dd46598039000e06cc6a7913100c21bcc7c2800f1a8e4a8c3628d52801f004400980cb018a030c0078059073e00dc0f3806f0451018600892d51a6e44c40d98d4f01c21dd4659807922a610246a388371a99001e00b8d4100264b5469b801101c2032c3ba8cb300ba1f547d08f7100c21bcc39f800700f208a41fc83dd0b820fd46a34039a5aa34dc00880e10eea32cc05b8742802700443ba8cb3047e00e2002d2d51a6e35140d8801101c203143ba8cb3001e001469e8013010a021c0068d3f1a9207e49268d3b0182352c08080ba8183003c0428d3f03f2021c6a48011018a493469d800d25aa34dc0d880e10eea32cc1c080bb80da3502059c585196901b609a8f7d24cd004e009806ba2620042009d2d51a6e06c43ba8cb300ba004407087d50de6032c06280c3001e308c1c08d411a860c142548d3b007e0914964870b1a8e102c83e4005a5aa34dc6a281b1002203840658775196601748e78e09048608fc69d8d511a8204046a5806b0faa3e8478f86f30e7e00140098073045a0ffc2e081ae80d702142b48d3e807303f46a0401781fa00460368d470022005c24c92bb1a9d005e0368d47002e00e469e82a90eea32cc11f806b0de63e14115806f8b824132035c06d1a8e1dd46598017007234f411f827300f20fe482b4011818234fc046806f00da351c0358017007234f41548775196608fc139805d00220e7c0598fa1010e352424980df058e354c05d85c1214205061fc8f2e817701b46a380871a92124c01c8d3d211a24642e28d50816701b46a380bb1e7602ec0368d470926352404383f30b8202ca060c06f002e00e469e8775196608fc1398f8881771dd46598017007234f41fc8710816701bc00b80391a7a0aa43ba8cb3047e09cc02e80b280df01bc05d8d4a80df01bc6a78017007234f415482730eea32cc11f92d50c7e35140368d4700d611f423b8d531a92023c79440bb80da351c05d8d5309064a3a05dc06f1a9e005c01c8d3d055209cc3ba8cb3047e4b5431f8d4500da351c03580bb1e5101be00b80391a7a0aa41398775196608fc96a863f1a8a01b46a3806b002211ec24484811a96354c6a482cd1f2901b603680bd25aa01ba036c0391a7a01b46a580c10eea32cc00b823f0552050413986dd080635341fc814d1a6e06cc78c8d4e828300e469e806d1a96030400b82a90eea32cc11f827308b903062e585c70376354a037c06d1a96005c01c8d3d05521dd4659823f04e634dc6a1806f0b8203046a981bb080a3c742428d4f25ee1d1411f927b0e823e1479b86f30a7a00147ba40c18eea32cc00b80391a7a34dc0368d4b055208fc1398851090e0a4c1fc840309fa35346a785831e2d01be00b80391a7a0aa43ba8cb3047e09cc02e806f1aa6172c2438919016742cc40f406f80da352c00b80391a7a0aa43ba8cb3047e09cc0dd85c7080a206c6a487d71a7e3dec39d406d87b6005c01c8d3d05521dd4659823f04e60044951822707fe11e46a9806d1a7e023416380df00ce34dc059882700dd02ce0d88d450366134a037c05d0e4101b601c8d3d03de1dd465983ff002e00e469e82a9047e09cc9694039802e09cc3ba8cb300da0b2c1618d531a7e01bc6a580391a8e0ffc3aa816f0182354201cc06d01ba491401c801700de352c3ba8cb31aa2092c20589d8807301b41658d53002e01bc6a582c31a7e02141648d45054a033c139877519660fe40b78d3b02820fe423e82730eea32cc05981f100d2003c01c8037076608820a0c7751966005c12581411aa101be03680170eea32cc0378175049610946a842158b0e32d20bac2a50596354c1618d3f1e1e0fe41398775196605d438387970c8105d61658d53090e10446a3416f807e091403a86fb0eb20b62037c06d058634fc1658d53002e09cc3ba8cb300de3544125816f1a763c3c3a4416f80de3544034800f03e249340f880170eea32cc125806d058634fc1658d53019e01a40078d490c32016401b839f1a8e10144eb406f80de3c346a341418eea32cc12280c1a60a34ea037c775196601bc03682cb1aa6005c6a1816304ad02ce960870a80df01b416582c301ba005c11882891aa634fc167861900de446469d829904da26ca037c7751966091488c8d3a80db01a400b82730eea32cc02e8011184601b46a58f951a92021c0598d4700de) (ReplayFast.packedGroup 6 0x12c20b80bd076629640af83170c8a0042153c96d12f625bc39a8728829f141c28889f2827326a43148978817b07c43338220815b10b401581f703e2012c0328221027e468202fcb0922e62c3a015cf0b00be00ac6f38f0b029e3ad2015c04b03e2088430f81f11cfe17742e080bd07060fe420b815500be04e423c804b231a01941de802b011a2f4c9778d931bc637446de92ed01da1e2438080951ab20a1c05640958082061c895402b87820ecc0f8861f1cfe170405e838307f2105c0aa805f027211e4153808b011200ac6c98de31ba2372c6de8d5925da03b4020826f030e02543c4402b809600ac0f88e7f231a0c4426c86e0854f0ecc30f81f11cfe177405e8383082e017c09c804b231a01948d082a7022a47a2153ce7f0bba170423c806307f2378c6e88dcb17a6021c97680ed054e36f47cf8fa11bd606b43628dda8c3f0e0c02f842b009607c40328b0d22b608dc0678221254e0f048d0813f1bd2378c6f68dcb0c32469c5ff43838706187a2c5c3a10b15187e1d081f100962c3411b80dd0442162e1de8446870720ac1de8b22817b07c4025915904422c341d983bd17ae012c215805f070607c411083c1077a0ecc07c902b22b22c342ee92a7051a0af48c680650b160e3c0f08385029202f46ac8de323d2114c46888ca870705246f441399bc2053c753413388fa12b202fc1550856105c78583f9009607c402f8db51dc23b3427d8aa304421c941d983bd0f2248fc76c882b0cce217c11b405f8856105c1fc81f100960194099838322b608dc8f78e7f019e037411083b3077a4684223810300be3b5c7468e711d8211f407681b122f1017e02f8139026a13ec0d88ec480bf11e402f87250e3e1e443a384fb247e39d4747861f1d851d1e02f8e951cee3b1430fc0ed25e904ce21583f900ca170411a813308f2187c392879117221d1c1f284fb1dca03dc0ba461f961a17740aa842b009646340f880652072088430f8aa309f62f4c701461f97a63652099cb0d0bba08d42e081550856105c1fc804b231a07c40328ed31b5e03dc0af822107660ef40998bd31c022f5c0d590390e4a1e447648477020a3b4c032861f09ee2e8230fc1051da60194764861f17433b5424e86c5037a43145d080e71b0d2f4e1d9808b234204648f44133877a0ecc099808d17ae1de48d091e91d920c5c08c84771e5238046f58ed509ee187e29885750c3d2e865c88e711d823b2423b9178972311e41f292ed09f63b7259fc11116420882586cb0d1647012c77e4b0d882e199a262d09101ba1312269c6d10f9a134c2c94a278d7a1abc312836d1e66452436449d788de42fa4e3c051044124ce2a5893293873bb45f98bd10a062eb20f4c1e9068d26ce3c58979135b15345bc486381120a64431482d811a20b2482c0831f35240e27b876e91ab19fc83a489d86920cfa42ac5130a22289a3cbc6110f2d214e3648ced0d9521461708e7c898b040426247939d2e1534878440f8a0a3d343c9840e9057125c224482786e64892412c2b70bd5208e1de8612903f039409e481b8cea38b240cc0a103f31afc35e81f88ef719cc66344eb8ef613aa40ac0f70a651fee00e926c8fd31a042fb868a8fcf181467c47dd975618a45aa47d78c522a023eacaeb0c522b223cec01b004a01943ce47d1835e3a4a3e5d09923411f060b691451f5d1efe02c85bb20811e7609881668f2f001475d478f81c6419a3c5c54b0aa62682164c66d05911c1e17682110e0d19362a881210c991de617b91a08eeb1dd4569476d8eda2aba3bac961024229a23b6c95f02422b423b0c627161901ae035896a8eb3268c5548ba51b9a2fe23aac6690cde24a23a5c66d0cde07fc67488710bc91d262299048825f1a0c5964129825204bc01b44bf827e12fa269c0ff09a51d1e242930e8e8b1524715418f8aa2063a3a1c47f23fd1d062b981ae8e7f038c92f473d807643b2180c6d10601095e0d0825684e7064c139473b8102497239cc0f521750dbe1b792188e5319dc709472185f22e82325c6a10c951c461a690528e1f0bdc8f0470b869e41b2383c627220d1bee33c8cd08dcf19cc80446dd8cee36fa349c0e91989190e1a48f5a8c830bd4745463f8aa2373a30fc7d123f50fbe79783ef08e5181e07890be8c03104482c439181e20e421f8cb9107e117e616390d48be306d438745b18b623faa2eac523222516c631b8f0485b31b4c16c45ad8f8232f22d5d04d086d128619184a08b2308cc101457d8aae40da2b4cf4905e60db469545678a8e05b486e453d8c6e439a271c67d23e1134e248801089530dcc36444438142110a250c6071e61124e24884c48503024c2a98ef50501123633a8677164509a62d28268890f163441142c9862e0c64164926e890713ac88290f8890315546c042d985b21b2a22ec6731f6911061b282d91fc910be108841b8cf21ffc35587df0eca4a5c2d54419827e0c721f6c50b19790fae28191fc875319f433f83ce874f152c5e9438985da16c21c0c5410a122092180c56d0c8a1b1a16cc6d3072e33b436442cd812209bc70842b787523cea15ac031006a424c6f283d4816b1e2437a83df016a01ca157c48122510a7606180cd03c90a4e37286570b510a26086817c84e704340db817c84af03c4055c04f015509561d483f284633f2c5b74005800a08c42fc85f517e9)) (q (ReplayFast.packedGroup 6 0x1d623a9c82d12c6259228ec543099a451c7d7442f8f06238a133c251085d07fe0ff826686670bcc0e381c306660c72220c1bf06390cf61b2834922f6208419e910a885f10ec267816d1b2214ea0ddc50b0fd106360c6853a80df23c428e842f14ea23c44b588bb168606ec33a823d0d561d943a988171f4a0d9c18f84410f5a2b041a78a2d00de2d223d6c31f05b106ee2178535069e06ea3d3c8930d9113ae3ec87eb222d06ee21786d30376189446a84ea885f23c4217851d92d6151c59a442f8a3a1e9c45585ed03761b3c417823d168629d44ec87ad085d1e9e53a8b4b16861e9c56f89d89247077c06f482f837623a45a5851d11e2248c4b58b3b165a1534285882e924723c40dd823d0aaa22ec5608b43169625ac5968b35099e1e9c33985670ac6134e2698d22923705b4778482d8a8e154c58a451d95e606ec48d8b4314561b3c3d6851d0cea140411e8923105a2cea3d6c6250a6a1eb41a588d4945714040dd89230a3e2d2c5968b3b0a9a20ba4b1c54512c5248e478896a923706ec29185010f122d0c5608b4b0d1e201c3ae8a7523d62762275c4eb0f5a2c6248bc51f03c924462ae84f109ae471a485c393179e1b2a478c1bb11d223c247ac6791e0123c60eb8b3b16962cb42858b350a821fa2474c6cf0ba900ae1b9802a86b30d6c1ac847b19bd238e6bf80b091bb0d4c05391c68c370d4c30d48c5a0620a6a412c66b0cde20923cec5590f3922e6341845c905b494486c92b28037006c416444180361102269c01b09a5214e00d88528253006c09444bf803612fa3e5c01b0f951de600d87789163006c7aa42d980360b620bac01b02e90ad600d82b4894b006c25248af8036445208bc01b022d076600d81d8914f006c8f448a3803643a2445c01b177d221600d922a834b006c0d2487d803633b2388c01b0e2104ae00d812a90f3006c567487580364762436c01b22cd216600d8a58896f006c25b42fb80360bea426c01b1bc920fe00d91a08f27006c89f477f8036449229ec01b11d112ee00d90c4839b006c0e6448d8036407a06fc01b01bd106e00d84ba806f006c01b43eb80363ba21ecc1690f2506ee592848d07b206ec3bf8b4312d62cec53a87a7024208f440e87af119a2cb20ddcf9103750f660dd86cf0cf6106c246823d07b216c45888b430f5a0fac58d43d9883606ec5a1867b0ab21b3c29e8b1b16920f6459a482f966a1fa62b285ac83772cb40dd8b43105e1e9c3f4482f8a922cea3f4c1bb080e2d2c341823d1b6e29d23d6c62d163506ee0eb81ba8f4f189c5a441bb83762cb45a58a751a3a25aa3cec01b0da245a229ec53d1fd51dfe2a8854912cd0fae59d86e50f560fac59646ef8c6e3cf2376cddd0ca63a1229ac62f0c4e28aa0ddc5430375120e5cc8367039e44e220dcb250a6a4aac29a83cf1582120c59a8543168628b453a862f042608f420d4483966a1b3c33d8f0714ea25ac0908f9106462cec57a8b2d0a02120a29acb25166a1e2429a8b4a8c3718dc05382a08a6b2d0c2a1823d1692189c22e8cd3013e34ba1ecc43b0a8a13341ec85ed115614041c687ad0f4e1fc47af861b21c614d21ecc43b206a438c1ec44eb8c5a2d0a1d5c6130b7d0cd60f3911a847b1a8459a406d81d201b20edc0fd19f9035611985e4818b193c32c86ee80d308e4606401ba37e006a032c6a108b9009e33f8555206d009631a83aa80372164013801b004a08f411081db06460354062806900ca0b9c3068848847b0094191892303b6245c45c8859110a1fa440387a90eba0f041de88dd118a153c66b8121107e075c485851123da23c20edc8b903b618148e641db804a0c8c42c88851236244456f892282bb1a8491440d38a1616b2058c353014e019e31b82a2805302c40394025804a229c451802900ce21d40ae81da80cf22e406980c50a420cd409681e48053019c45c852503ae0cd408e88a700d200a4417831b23a60d5c43684eb10f900a645c8525066a0474453806900ce0c6c1ab831906f60bac87a402580520094445823d1216136c45c85250f3908f6033806906360d5c2888025114e439443c4025914e019c0328025023a059c28088a303b701a4033806506360c641ab82eb06f61bb40ed877f040a08f44048cbd1099228e0148922804b136c45c8029114600946e3890b0f3b019c4574025914e00a445c88a30cee136c1fc806700ca009447a81670f3a45ac0c281d71216238c2a48d15191a35e413b8812914714044518d290a92149448548a391ea1494485923723a6228a457c1d70f3900a657a852900523e4448591c3115e15944584bd38aaa164a5d0c24519ed1d5602b905088830d241b2904f08810b161628754963b456c41446dd8dba0bfc32d866116392e4608c90ac964703dc4344b0d8b4207c42df49bd88a61fda1ecc90907b2186a024c04900f926c64d889bc90bf186473d4815991e1e263c49183168617fc5044789969649d4508474784da357a2edc3d507a218cc67c44ab809a105c03e839f082e176a04cc0990955004600888148c3f02040438d5c8bbb0d2c19f438385a6299205ec47708a6129c04ccfbf013102b605e898480970e0c2b8402b8da24892008c42d005607dc02581f100ca02b400891ef254e17bc1d98a5920590e0e36886c8817b1cd403dc55316a900462168b2300ca00ac0fb807b015a) (ReplayFast.packedGroup 6 0x8142fd83bd19f61bec280879d15c217da2ffc06b02360dcc1ba81f7162117de33986e5233a3d5c2dec7750605046e035836706ae01b41028eed02362ab489a8cfc823717b42fd811b213201ac776836d00da08140fb85bd155e41dc53383bd0ef229fc3eb8b2109922f4a2dec5bd0bf617dc1de8a7e8bef3bb4035836706ae01b4102913519ed16f62f685fb02364264776806d040a07dc2de85f7077a1de43ee8b2109922cba2fbc5fb0bda1674343806b00da19f40fb852b03520c1c1868cc5017516f6776806d040a1bea08dceed083201b410285fb0cfa086c0fa84c902362ab458c8b0709ba27bc2fb8ba8823701b420c821b03e207dc2fd8bb511463db4035836d040a17b47b083bd14c6046a20cc05900d9046e3398eed0236299c53f87f3100e32f454b406b80da17ec33e81f70bda01ac2fa80590b7a1b4436485b521321de44f58e7f083116f6036806b155a17d410285fb13e62c6437d83bd19f516d65da8f6d043613640fa40ad8e6a02b21bcc115062d080e18f831480d707dc56781f700da01642fd867d0b3a01ac1d988a7099221641de82050bda3bb410187cb023229fc8da8ae117a61f7426e87b10f5e1d94407868d0caa0bf4199c7d7155d080e0fb806d00b217ec33e806b076621645da80bb2001046e7768a7f0df501ae2fd81f70bda06a411a806b02131b441808c25124501ae0fb806d00b217b42fd81a90466167433e92ef002216f42e086871dda14ac03590fd213a0f4425e82f30e960c141cf8eb11bae345474d8e6d1d5a3a8c0d882b10dd101ae0fb806d00b217b42fd81a90466086c2ce867d076e229c42c8037167e04648da806b0abe029c842406b9dda41dc5f785ff158201ac677406d8bf601b42fa8aad077a04241ab836719fa080c1ba81f706e60db42f689630a4a05fc08d85bf0d760c26515856d09a5046e0fb83c5076621643358b0d11460c240ab811a840733ec4f989db0df61b9c3c18379048e27bc507869f1c421ca44fb410980da17d42fd867d03ee0f141d9885902121abc2da87a70d92347433882c7059604548dd883e821307dc2fd806d0bea0f141d988590bda16fc2d088a3027e0c7411b8e7f01b2037402586cc80db17b42fd867d03ee167467c8e0d0c4a1aec35e863300da0f141d988a710b21324084835706ce0db4101883f235e0464570908b159e19cc7768a7f1bba1b944048cbd15f2262c959897c821317ec33e859d03ee01b41e285ed0766229c67c8e0d0d5e1b2432286cb0bf618cc0fb8acf1dda15c435786cb099218941998ae114fe3a143738ddd0d061d944f38a85147a4794565406d8bf617b467c86330b3a38340fb907700da0dcc1ba810916230c0449141a98b3a472c1cf8f6080db17ec2f68cf90c6641dc357859d1c1a48943648645021232ec83b81f70bf617b467c86bd0b3a383431990930d5e489413187ad0d963ccc676810905c21b24322806d124504267768b1080db1a1c0d4856f038e070c776852b1b9237dc6818e151cca04240364d1d8f4e1b24165831c99fb273c2fb8b0a99f72e042fb924897032fec3148b8096a30ee45a84cf795e617fc4e74cef93de17fc5924b1199de2c445318e850ca6377437d89ef0416290a677c69f242608f248bc3eb122d33b667685ff16922b041288a2c99db3e644da4cdf8c522f3266bc15d172d33462a78b6e97eb0bd43bc4befa0ee27bc92a8936968f08dc15e829a96332c642fb8ba90a922fba586c5b516192c66502854913dd2c0e58189b4941b032406e84c28beb17d44ec85f7168d17d62ff85f51419053e0a78b1897a71bec6ee8a8c973b16740fb85ed079a0ee47b48b8896232e745884311860a0c440b34b9d8bfe2fd44f74b518b3a0f345c4491782521c4a06dc0db093a245c5e949eb83ee20fa4edc9eb16a215242a585f713b527ae4f58bf50a9e17dc5ba49f393e6334428589ea93e714442838bb90bee27ca4f5cb9d0bee27aa668cb8d0bee279a586c1f70bda2c3409f88a2998f105c00891ca998b04fc18c8011197f46bc0b34b0d8cda2c3265bc3cd11452c3618c8b0d062d32ce2d08128961b2c348f74c8d8196036c0f24c2586ea15bc3654b518a92152c5a84c238af22d3c1bd4b39876221d2417c6a3105d2cae5958b3897eb15242a789de92ff15144bf41ef94b6442c0df81ee840708cc06a870d040515860b68560971319fc1f588a69317262c5c4925515212f5e8128314977f058c0a683189633279c28589ea962b40a418e4ae78ab62b9c27883b502512b9e1e483ea938f0a6c4e3829e94b33ae40ae897e8bf71a1c2f78a590bf52b3e180802b1455224e8bd849d104106ee2a081ba8bf71a1c3c488930bf628144fc88930a161a0c34688070f5217ec56789ef077627fc4f186a1245d2b3e285923291271a1c44985ee850318c414047c18a8e1f02449c89314b300ac18081f714570744491499f876204a24c0c5511a39258e292879d03a2106a449c89317d523c611985e683b312740ec4893955228244498bc511e20fb4574880705da1d7417e8f6b040a29744b181d51611258e1f688110f062ba435188e316fe1cdc90348f1869a3d240b490cf17bd22ae323864501bd1eb61b387ac91272fac2d6c9a30a9a2f1428585ad0aca2f7a417c69f15cd20b65d2882f105a2faa417c9810aa2267a416c6870a22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334a132c2f50b2107fe23082650e1a07fc06e88249a0745ec44981e11e4533fe3098053241933f61b382d8949b0f141d98710946b3ee45f84a33946a152c2a08a328b6b201c3d485b4946b29340ae8a3499f705a484545b58b6a2a3267cc12109bf460426f868899ef04843bd4cef8d0e01ea4cac80902ba201c34f8eb9132a1fca66bc96d0a1a1d4a4b2c9650a1a2622538c809100e19cc0ae8eb9166614345d849ada1b626b43f94a17942e14545384b13962618c4677409981ce02623c7d29d0f1d2d5619590ab05312a4635f82a2942f2a442868a728a9f19cc2a78a1719ae2d522a7c38d0a9d33be52b85151459153e5b7854f149d14fe29f87f299db456c11788c4888311048da4ceba2b6433266fc513071932b66568a2099a3090c71c438387062842662c98913223c0c4b74ac5958a283a423c08d03ee02244234cbb82aa10da116c639045927ee04680890186033c9504847800e212442349e581b20dd43d347cd8b0621b41b987cc927324e44f28093136d0e0e1c18b0e8fd328144ff87e913f113ae2758d0a93bb27744fd4cad8c622b22646cc8d14110da636983692449323631689e2984b26d431889e293d30f0430949dd8a82152c4ee492d925a151c2a889e8875719ac1d54bef90da3c9a5f4cbff0c4e2fe25eac2cf1b812f4e8cb864896d32da40374bc18cea40f25d0c43b0c950c262928308930f29145ab8093130d2e7638682250d9125360bf81c103861b2a39acbeb0c5a2de2353c6a70e6a201c404894c80b70e9402d4b419a622d025c8c6830d022f025b6c65116d925fe4bf85510a8626725c5d0b922812dae5b58a64970f150c2a8898896fb32346934b758c5e25225a2cb7517f11f7e3ff8ddd0fbe469259bcb3725122d125bac62d17090bc6178829a96db19d46d44b6b8c5e2fe230cc61923352da6305877496cf123c2604ac58c4e2822556c03307a922de50284a313c5126e24d8d06911f223c67946d98aaa1b6245ac8b50b8a171c75448b59c7e170c72548ad9a662ab472d488f9c7e0ffc721486190c2478c675823f1c39218671c8ba11c1520d645b88ad111e218441a920f1169217e7038d6304e238ca30cc85f047e186242fce5f10be3a0a556c23f1d292a1e8f68a4a800700f401d80028eeb1dd468c8eb507fe3a9a52cd06f208e3b42512c4a31709197633b87ff0fbe16a432e8ddc92ff2e5c2a389848dcf1b9c8bb496d96b2151c4b7490b89ae242a491c92316d615045ba478b8f161aa45898971155a151c5b3494d94b225fc4b64943929a154c512493d927a154c2a28942927b24f42a38a3292b325642a9854512b52566562854712b1254e34187410a8e15144b7494f950e254c2a1894e950f15442a38a86925b24c42a1892c96b71f6c4844b538d063d440d74b4d8d06142c73444c78a2a477c2638eea85271a2c40388090fb60a4a5a3c08d011245c2270c65d09c12b2e0468089054129663148a5880f71aa403d4abb957614345654b17932e143458d49958a962652589cb130a2a14345ad4b139626142c58b4b41971e143459246199a22346c30c8cfe967f18ac50c4b2f865642ac151494d929a15144a94b198c26426217cc9550a8e2a7a094c12d0696430c17c812888b310ec22c43458d3e19cc6d642f985f209741a28ce305112c4648690d110812c3605881db0c352c1e1508d8b05452be643c8016955b153466945f58d3e334a2a7c6310a9e17d2400c4cb100125ce12e91ba92e325cc4b84a858cf248b2431c08d10c502560738094826703b4099474b8cd21d2a114c64f04510ad601682b4909b0edc42640d58b4a035230fc6d118490cde041861e858b0cdc16242778cf209da2b3c6a30acd28fe34f916c852719d414943818d420e0234ac6d50d290dbe06c836e8e4300b4390422d8d3e08b2114c6a504510b3616782cc856b008415a41a381e2068a517c6a32339215642a8a2e9117413c4454a258a8e29ea42aca2510aa145451f4a3d8c6616fa062c06b19a6031453b4a2980d6287e5708a7f19a527f66568cd293ef19c41d284e9243925f64be8547170d266e4fb899b0a8a25da4fbc5470aa62db24f9c6bb0ce246bc5c849e78d5e1acc14d46e78a8633422ffc6e70aa617fa4c1c6a10d3e27f22f2c6470bc90a9e2888bf10c522de203dc73500f60a9a4bfc547169925ce2a089728d4f1a9c4c1854f12ed1a9e2a8855316a50a9e353873512fe0a9a4f0c5531345277e502850b13f1276e2858a9693932e942838bc4933f2a942888a8c932f337c5b1498b9dde3d12290d01724c1071e290899f09e107160e381c50d9525e66e28be892eb1a8c34f89c892672df45c5491b899a246a495c93313be153449545f1891217c24b1c9e10aa624d2491c5450a962f523ebc3530c6a02c415180a324191e7634384068a6b14d4514862b16811de63bc89790a8a26723bcc5530a8e2dba3bacd0f1a26101475046ed887609440498d6a8dcf265c2a289748bff151c5b445fb8cfa18cc2be45f7841627622fac53f0dd916d61c68a9e8a7f196426e44e3894a1792035c06b0bf60f045ce85f488371a8c34f8a1e88330d4c271411b8d061a0454a40ada2b62d1a036c68116bd01ae03585fb00da046c2ff85f50cfa10642da83bd0da214fc2718353015901ae2ff8aad00d60dd40fb8373023617d420d836d00da) (ReplayFast.packedGroup 6 0x250c03289ba84530d2495787ac83ff009455481ef15d20bb42ff8a5d17ee2dfc4d18bc504ce2f7a0f7c36705e607ba0bdc0250e6d04e630a8c8e821308a45b6845c818b201c3ed919280db14541d340259a0601b406289fb0c6a1f9c2ce806b0cfa1a1c0ff83cd077221641728ae116a2229c4fb803104ca08cc12c84e7049a04241a98025238e075c04e8139142e1ff41788ac702f619143618b1482f708cc735882509321b341ab875f20c904e6036859d018a340c4fd81ff16a209941dc867d079a229c27386350fce21644fb810906a600c417291c7050a383459784e503ae08cc43089dd0fd10426036859d018a340c4fd81ff16a2099412683b90cfa0f3445386350fce0b94570806b02121e2c178868f19a605ec35981390c522fc45a484c7141d0bc6119867312e2285c4b7845d0ffe1aac32886830fe21dc430e87290c724194735882506ae1264366417b818a18d4036859d1c1a1f9c597867d03fe0f3468189fb07720b94570806b02121e2c5a888a709ca08cc1328cd30f2a05ec4309248821301b42ce80c51a0627ec0ff8b5104ca096408442e58b3a0ee41e6870d1a0d07fe036859d018a340c4fd86350fce01ac33e86870ce607fc17886bf06a601ec2b48ae105ca14044b8854f163e134c22e85630ca61a0c2b38cc48ad31a1c20382e59a421f7417242f1a1262c1c0298b8907a20bc414d839f013a0b9c80e82350bd5153e55d8507237907fe03680c50c6a1f9c7a582f30b3a19f402d40c580da167433e80c50782153c2b481ff04ca14045708d0314c60b84035867316a2030c06888690982168446086e508ba3d5c3418a170e52218c8f2884e8b4303441dc867d0aaa075c1aa88351e7640dc2dc82e88ad30db403680c5254a2d44119882905e640522a7c54f15c201ac34788070eba2024531856919a6075c3bc454f80da03141798b21254a0db40358a631a060b845a884e504662f5c430898319a61de40eb89dc8a7f22dc4ec40c5818a01b42ce853f0a9e0f143f386af0d7a3fac5ce82651a36075c468454f968214fe035854e87570d3479942e58a7e17d466940c5a33e298c1d580c51dda01b43028a631a0601ac567802b011a030c95288d905ca1a9c003868310c50eae5a08a63018b01ac343807b018901b62df83c10fae16fc1e283b31a06232443a863500da0d4c4fd885909e20eac2d088a3027e0c741b991f905420a6c04e82e6875716fc1e283b31a06232443a806b07561a3c4fd8859100e1ea433e8671099229fc26e87dd14512326036887506a616fc956836d149a3cca43ac5bf078201ac03683ab1dda298c7f58a1e8faf0eac77645bf80da340c34385bf06a61f5c90183cd077221641a986350c2613c484c8bbf10e91f5e03685bf0c6a340c33e8687212623241a986350c2633fc3eb8d8b054123261a982f31e664274051879583b60a8a2dfc79500da3fac3438613119214041e6855d025a438433585bf0d5e1af448590ac91930eac0368feb14c601ac347880710121d7457085688f2b0eac531868700d6184c20386870a5629fc4fe45919e86006a2b4c67319a62b1c53e8a3323ca27722a7c68f100e20243d4854e89e333b405640bd81ce02f21d5c1d700d90a9e564854515c501b6278806d0ac20eac03589b3054d1586350869f1b462e4a153c45d0d06348a036c4f1054e1b4430f845115c20eac03583c10ac2335c22e868300d9158633985690d16194c34186810e82263c56c8561179115a6339880914e205744b244f189e201ac34783ab12362024339899502ba2f8a278c61f0da20eac035845115c21642228c2f306da1b2468e87a7027e0b1c0f443ab854e26b42288b8114c601ac347880d0f2a18941538d030cfa1a1c1e683c1077214ec2b488c910b204e435982f119d20eac272815306e624a21d5c6b1075613c209cc8110f06203c3e9813915ee308c5bc45698c52265c51a8ee7169114ee179836d06961104675856888a301ac347880d0f2a201c3b382a70d0e298c33e86250da215548738b810782114446483b907820f3458c891688a31aa4314899702722d245758be31dce133c0b684510a7513c633e8671196613c248dd0db0ce61a3c669891b100d26b61e08971962e18a44cb850d169125be5dd8b2a923726b44b8472995aa145455e468986960db458e8f328a7f19cc29f88070d12193c7e6453f8f5214fa153c06b0d0e0a9c03d87dd14ee2a522fac6a30d3e2b42153ca9d00d61a1c03d85f5054e1a1c03d84df018917d61a5836d1e66096c3d386d11dda1a1c03d84df0bea246c34f872892372abc67c89a88beb17d467b42a78a0e0a9c54a86a30d3e2b6a153c507054e2b0c4b7875b0eca3d7c408868b0d021d045e4898f12362d7a4b7cd290c5229e4910896e9a532abc91089909a471a045e54d218d1e201c3ae87a923da2a5c56e9221132533de5578cf913212b0e561862915b52e362658a8489bf1aa426f4a9d80d6298c343807b22022a5622e86830d022a544c78cf7171903160628cd30d421a7c54e8d2114ed1a9e339868b0d4e117268dc3b30cfa21644f9883e949b097452642c98cd60b2268ac6d31a1f45ec44989e50ae1342e3ee8507132d137e3ee833309be048409c4d0784ca2d4226fc7dd09be0cca5c4d09307a20e8c1cf8db310e333a443885ea8e1b09745c445918ef2)) (q (ReplayFast.packedGroup 6 0x3ac25387a31f3e1bdc2b546098cf61b3c2d845059eda2ed426c44c58456204200bc175091a005a0d3c1a7049a360a13cc2ed0d1e34944dd8810816302c4167827886a34264304909284571e0c7e242018456234442441d38a0a47ca025c77f0036012a0e5cd0d1565055e0ea80a70abe0d4c31a81cb02ae462c49883b70402069c586897102f20d446c280dd03a5080631a8157076e157c49881271389055e42783b702ae3c2c4e9415783ae157c59381d5014e0d4c31a8157034e2c344b885bb02f20ef469384c501ba08048d149d3876e274c0eb855f164e029c1a9884d078e049c0d3811302ce0ef429549d383aa16ec58649c583aa25c458647338f061ccc1bf8bd5032126ee102842e813b1abc1a9809d25151b7633b86dc935f12dc1df8af889c31ebc27049ad8c6219e4372496b8aca15048c848bb8cf21a7c51f865f1ec5205630a8814855f00ec07182af2296025a3f0c6750fc11e76042907a8ea7114c6bd45f78f2a286a1b1c21d18b608f693c823d24ee2a6c50d423d941649dc52f412f935e15245a58a7506c62b0411e82051f5a1d94408812f0d1508f61b18ac10a921d4c5798a7500de08f44b58b4b004a22ec2fb8353078e17ec3ce868f085e204245dc02505da3eb4692876510220f1c345809f0f3917de51685f714e90d8e037823d12d615245a588bb135a00941a6836d1e660f2c1b1825d1fd526b611e896b069a01bc33e8f3305e626b446186d10c6a3fc486a49ad847a25ac2a48b4b166a0d347a481691676433c5964753847a07544b54363876e1c4211eca75135e15245a5818506c605ec10287530ce608f44d689b98d56386c22e49ad86c62c6c3148b4886c715245a58363135926be2a4806b16950d8e1b183c7168526b6035854916962c942a88b4119f10d8e2d3806e86430c841b1869891a3248461045498a922b04179836d06464a5457a454994ea1b3c037832315ea1404596923b164a3e4459d89d9246e04844b581d50a9247947d68a2d040a23422a4c5491bbe1d8a4d0c7a90eba26562a88db8931f08148c24983947a00924bbc3ff000525d652782d313fd25ce180861f0056037a4b8c219042e00da001c00300e52596031808708fe3e824b1c641046625ca4a9c05900a62c1a498c089011e11ca496cd111a2e14c466e410980d6042248bc67d122d0ce619c911e92571c6c3c384fd090a339a0fad0b503e924a652182d315f50f4e01983d2924303747fe491b803e2ab2223c3ad088d245e3198ef2922b41bc82386c69217457418147b5811a1ed449048dd8c061a5a46cc25d04c9234631a83530346076a464cbd31da122de8f78e7f11290cfe8ad91ef067d213684c80370432213243ac3cd07d51146368861f08a1218e09381e48fd719f42d987ea909f19ec427437986f219c2427c6cf1e0d20d61dc891685133bbc144871290530f1c01248258d062a4a3fec609254d1fc61db83cb10b11fae1e684e50fd30ee445347e18cee19e454547df90f211ca3ebc34b1e911f3617087890c2a387a3caca450242252a3c5c3bb17b51b0e281850f13a5074e0e982e72345076e15181db0541174e1a78cfc8b5f19d42d7420d841a3e2c4da420d841a084c4df42538ba6094a225c3ad08950f4e83183d286c70bcc1b192948b531b0c2d4465985e60d2c7f8836d0f4d16be3ef86570cb238bc2d746c38cb21b0c3f0477b954e2a64547475f9356154c5c2473d97e628945a54729954a29a454b86a316991c363178ede851f18dc147817a8d871ebc3a246a78c3e1f32329c01d005e0f52328c36d1051187602683d48beb3f2439e43519b42060a0ecc6d306a20d941b88ff11fca076436445f19832204c6194023806a008a2dfc21d00c9029605283d48b4333845f8863f1755153e71d892c89cf084449a441b883615042a389a088372f642a6899c83ff07fc08442a981d201e4154904282f7009420d8b7f004a106c273817b1ca601ac2d0854e8b732e4422e44e7883600944f085b900d605ec45c84e68b73106c01290fe89cf01ac0bd841b004a19cc5e1869f102e11743f5865109cd168634190ff08b9153e20d80251789131e34389c90eb1106e2a785a1098e2b7c495841a898f131c54045a18a9e131c0128735018206ec5b1454f898e01ac01287370526254c2a78547199225da2b4c6a10d3e2ec22b3c683152d153e03587411992266a273c6530ce615cc36881af0876374c78144c78c5a139c56f84c70aa6151449844e79286131e316841b80d60a4e33982930ca2193c8ba41ff83fe2aa21d3c77b0c9e196c74942658b4a099206dc0cb01b501860308406867b157c46e418d8a8e0632172c2b90be1099e2168cc684070d9c1014259867a296a0b7c0e902dd019603581d5004a01941d38c8d04b224ac178897508ba1a0c4fc4259804a0e9c646917b0ac6208430f82e504ce2b8420d825908b9106e33986530d061d04497856713890e9e01283a70e6e2b7c032834f11121eb21d3c065069e009448a87ac85e30d3c95687ac85cb45ec2b188210c3e17fc1338737105e19cc22e86530d061d0456b85671319099e88581e300350966664896283ff18b454041efa50226d2032c1ff004a28dc0f7806504b24a0449e89af083622e212cc1ff00ca009451b8ade80cb009451b8943021209644dc868300c909661068a1880cb) (ReplayFast.packedGroup 6 0x33cc075840901e21e8c3d086f70f3249c403980791c0e00247ce8287087e247c1af861880fb015c009841700f903c60a187391c86004c055804f1c8a01242b980eb081203c2027c04902b6013c0ac805709da0e7c7f3921d0aae18cc1f7404f89da05940a1804f02b60e7c2098eff1ede043c2ed41658092004c0a180ab0aae02a4631858f052d056e00980490286056c67985731c7e05640c48e43111e11e407584ed02ca113c2b584a70b821e8c37b80d90e7e49c46b18e07015211c42ab85bb052a3604308416581d6050c0248573002642fc90e8d6307421cfc72086fd08a605920c4c58d0091056629280488287050c0d08d6281e3113c23180f1094d050e0aa81850092064c6f888d10356050c2c3858d1c8e3914481871d0e4e49ac2988f091c81050e8018e4319e6038c37f86f3225a1cfc72083f91e5e223a099c73f01c64222093c99f0ef50126099804907f2108c21384111c8a33cc71f81431b8613ec0938e410bf248fc6b1878d0e723cdc0cc8904824f33cc71f8e451b8613ec09386008267050c0ac8e4500920fe46e181330112023c0fb8d631c823924216841519e61e1471f41339b86390c0ac8e45009204cc71f84fb031210b42748cf2831305640998cbb0091051e24e80de826701240998e47037a015c00984150932037c82688ab06d2218c271413788a6358a00ac7870e360f7c00a81368267390c0ac8e450092050c6e1814702220fe409941478e36240c139413381d611ec2ba8fd68223055467940d99c920f6c6798f9f0dee1cfc03980791ac6002448f8ce50ff222d41608fb6809303640248e4515ea101a06cc0d91c7e04cc0c4845b1c820e6c2358d6308d2119c2278049028e370c0ad8cf30a56044402b8c63037e391c27e8b2d080a392434886c1026206140cd82af1be106fe0c480131e2d0626024815b01b2223c2a4852a8267056c024852b01b212f44478548824f11ac22d8d63137a3902088c0491236042c6e180d91c7e015c63181111c8a14ac0ad8cf3235e16cc72484050a91044600984fb165a100c3fb40d980ae01246318fe701b23bfc7b7859d235d043e088810f073e318c09940d98092015c1cf83d11fce157c59381270092015c7f3839f07a206246f88013006e228c0ac807d02ae06fc15a835f1c9639140f385a7038e0ad47038e4500260b8c06c80dd05760afc390908d1c6638f47d1832910aa29bc55f820b1399071e6798e07089e38d468281fb072a1bf46b187a508d6411472141bf9c8a0e7c00987bf1c9221a4679840d037e247c4e886c313a906fe17180dd05820fc20c4c049021a3bfc02480571fce0e7c1e886330abe06641f74049823a136c21e8e4309da39140e383b11c7e06fc6e189fd009233cc075839f143e04b4539896709ee145c3db87bb0e361be43b7873f24e233d40c444f789ee282a50fc3b11c7e0e7c21e8e4309da39140e38575141741a47234049838e004c02449fd802610240248cf2837f13b4722843d1c8606fc204814519e506fe2768e45087a390c0e383b11c7e41ac7238575025a3cbc7208e47166206fc92544e999823cdc3b7827384e637c21d8c4ed1c8a10f472183fb025e071e0e383f909da391421e8e4309b6004c1dd84e9076210b420a8cf31c7e27846b18e59015527864f089f789f623424f0c73f0df21eec4de85171c8219062ba84efa162391a0e3c4ed087a32ec0968e4907f210f47218013077613a427783b1217e105c6b18cf301ce1cfc37e87a5038e49647318e411c96114c78a41c783ee071c631864093b311ec4e9c57514a5180600989d2887b10f4009860113a7122c261460193a6109c679843d0026180471f84ed1c8a39044ec8e47091e130a4ecc4f5137a095c6b149d3887a12f23fbc07d19e510f63fb843c938b09d43c749bd880617e2482c76f1be11fde2768e4508d6116c6b18e4102aa050c6798dc30f27100c3c2c4fb0bf34a4c39f45d19a3e370a21ed2631c7d0b461608497205109860738e05012d04ce2e883f2818705346e140bd88fa11ec725887d1c8d004e48280bd0186032c00980c90f2638d407b8cf3138a274c82440f188ee390205ec44f002603fc05e8e4281c313ec0a28dc2817b114c86f8e408027004c05e8e3f019603fc7218e470aea098205ec0cb1c8e02f472089d9018e032406584bb1ac603f471a89d3018e032406580ff1c8612ec6b180f719e611ec4e280e11c0a1fda05ec0ff1c8603f471a80c70192032c25d8d6301ee33cc23d89c50736114c05e89bd0e061bfc7cf8785247e159421e40bd8192274a009c0ff1c86391c23d89c501e2358c07b80fd19e638d401d81331c82114c00980bd05a2332a099c0f719e600ec07e8e35026603fc721847b138a03844f084a719961e8468287010fee09ac13785f893c3032c4ecc44f089123460a18dc28267392c09980fd1c6904ce07f8e43138a04cc3d186f701ee2342482c0f11ac51e7e2278453088a3902130d0c11c89004e679803b00ba38d404080ff1c8611ec4e280e10192114c05e84a7199609ac137879f1a0a38cc482801304c237c419d8e3c93a709ac13a826f1c0e435471949c581fe390c06583f9138a39141fd90571c7d27164e280cb2181271607f80f7111d13fe27f8e3293774124577826b04de381c2fcc5f91c65234639f8cf28eff0cec719456b88f2))) (q (q (ReplayFast.packedGroup 6 0x246ce81050006390471f839b00c6021c00984531ac6014c3039157072206146f881ab00e203ac0768cf31c6a0584142828d1c8a38cc70384fb000207ac00c4071835600246ce81051c7e000c72080710e3a1c7c393896502e60a942988e47037a12ec24e8e4b055a0acc71a82851c6501c60d5849f0012367471f91fb09f639140b08cf3111e00f481140478116004c15280df0922392c15c82b30efe38f2007c0091b3a04140614003808e00240078d6300fa38fc0388e4301ce0584679888f00061bcc0a68dc3125602cc7234071808e122c2118070808f02a46b1804708c61112023c0a91ac602640238013071603647238e451c7e13d404c80a91ac6118c7848e43017a15d4596842d1c9220ac45a85e903ae2ee204cc0d91c8e10e404c40d9815203646b140e1829233ca06cc495235902a60048d9d015237c40c380d88153038421c80991c8e3c9421c80e10132391c6798e45015238fc201849501c6390c0058185247a3c8c0788dc2815310e407080991c8e33cc00480a91be208540058185247a059a054c0091b3a061c0a080a881c30384085c0130dc503867228e3f1e12390c1fd8e3f1c8a00246ce8e430016039c0c281871be205246e180f1196a391c2ba80e081e315cc0708e4711ca00cc79640e188f224ac7eb40d99e12002a04cce451c8200246ce8cf3007a3c244ec8e4280f333cc7228e430012367401e89d880934a4c039400b80f2016406c8cf3001638d4024891f08be09ac0704049801638d406c8cf300f201640048d9d0092041c6f881051b8616ec04c881304d609bc27f409999e601640458e4318c60fe44478409073e1efc72283f309ca12fa005c0d9013209ac00583f9111e0e7c8028f3a8017036404c826b19e601e402c80091b3a01240838df1011604146e1800b0206390c0738041002604cc39f844f08a61bdc72083a110f242c40f98e471c6611ec16890951c9638f40da879c81b3012400480d91b3901e60048d9d00f2012406cc10501e101e603c809999e600246ce8049020a370c72188130812023e0a68e448093390c0048d9d00820124722808f074202f406c8cf302661cfc409844f0dea09ac38a812509b6026403c805904460f442dd8436813300246ce80411c860124722808f017a036404c8cf281c309bc7e78e3280f309ac048801300f244ec42f40d980261b8c72180491c8a023c05e80091b3a010471f80d9089e038409287190f7a437c72384f50aea145a070ce3f0092391407084fb01e305246e140e19c86012404783a101b2113c02684db07a210b40708e491c8638fc23c80491c8a023c05e80e7095a1e8c3dc806b0a31038622786411c8903667218e3f08f20124722808f017a00246ce804104c102f61fd81411c7d023e0248e451c86039c0048d9d0082004c7208453012e1c0c38b8125011e33cc05e83f910d102f60048d9d0082390c7228e4108a6023c67980e7012e1c143d284770026129c2818aab0dc638fa047c4090265012672180e700123674020816119e6023c7208453225a04cc38183f9111e102c38b88371c9204941af84db00923b44295408f82c233cc72180e700123674020809100fa38fc447897702661bcc227807d1c7e0e8404784ee8157128c09740a98012367402080998266113c222408f9256030a03ec4131e5d01e66798e071c6a34148c7407188b6121a02bc7391ac5012600986e3073e15cc72180091b3a33cc01e80eb00923cec23a80571c92102c50a40579c860e7c0248f2f1c82015c79d84991c8e021c7a98e4b08ea03747b785c119e603ac0048d9d007a01742b9801318c61efc1728f211c7a1e8c37b80711a0a01f403c8d6280fb0264135909480f30e7c029911d07a2155c84d82e680af113c22983d1009f014c6b140499c8633cc07580091b3a00f42b9801307f2105420980731c921a7437986fd03ee1c6c3d28049095a11d423e80df1c9601ac160891f1421012672280091b3a06f472392430372370a004c0791c86002471f804f1c8a3c2c6798403009e01e47218f0b19e6050c39c8d63001238fc02b8e450e7e1bcc37c871b0f76012426d8131021604346e18df109f61dba024c04f1c8a01242b9926511a101e60048e3f009e39140a1801307f601e43d186f700fa39040478d630e7e0442047c463015501e60048e3f00f202a40278e4507f611e424f8057028601242b9815519e603ac078808f094e358c720844f0e7e48741eb86f9086e1eec2dd817b0a3213d427740a9809e39141fd84790742390403e87a30222023e024857301d603c409b84a680fb013c72283fb1f3e27dc91f40798286004c04783a1076a390485f8d6308a601e403e8cf2811f136c71f804f1c8a0fec0a180490ae6004c03e8cf301d6023c3d186f70f72036439f92710a36358c7038687015616ec1dd8614811f03ac0278e4507f611e4024857301e2129c6b1844f13c101f626d8e3f009e39141fd8479009215cc0708b2d0a2e10b41dd87b71c921e1c91f83e51c8220ac45a4009809e39141cf800919e6105c0a28dc309ee01f472189fd165901f60048cf3073e1072004c00924c6390a004c0091ac61e7c03cc04f1c8a102439f86fd0f4a1bd438080e3009215cc253847d08ee392c720808f137602f471a4009809e39140a18013015202ac39c8463089e390c720847700fa) (ReplayFast.packedGroup 6 0x33340ab8b3e80532a5c0dd8a9e803f157c1a980a7034e186a00dc06b1171006600c801500362c245048a5d178a1a0c262868a8037006400a820d0036286400f9283100d007e34586831495006e00a80190036007c06285670d15007e00a80192501006e0f789be803301ac00aca6505c20e0c10e823d0f9a00646268b6b1b3e017c00d801503ae26ac3af855107762eb200dca1104561aaa00ccbf914ca2acc5878a1123a21df47e240158f162e2a009c3232471003e0d692d6800f07dc044808d22c2001c435400b9caa3b8c2e58ecc8013395c2e38ece800703241608ba6800300040018e468003000400784110016005403c40038032113c000800f0822390c0018e4108a6358c303839f00a6002c67983f90012367401e80eb00e61bd438a8185072237c4083812509b60f5c0d186fd0f4a105472481f708ee00547228013037a12642c480df095a3d0415285030ba100660058cf3001e0fe40048d9d007a00042088e4301d601cc37e87a50006494c7204015801e104c000400f801236740058cf3007a00041cf92631e76390c23a84991c8e003c4e98e44801f00041cf8f3b1ea63dbc007814d00021264723800b19e6498c72180eb1c9611d40018e41010e370c0d980151c6a0ab478f40159c96000424c8e47001633cc07585c100ba000c7208087002a0b9471e401581ba423a005c10b000300040a480011c7e33cc0058403011d002e0048d9d007a006400a81850016000c7208e3f0736018c0438c630bf248fc05a8d630f221c540ca86fd1be201dc8e4810701d21b7c0918e35040e3b6c703805108d9006600c80010292223a00cce430002006407580e08033000c720800b1c7e48fc3c886fd000200246ce91c901c1005600580011c7e000c72080091b3a0054721814919e6223c01e80eb0091005600580010006390471f814919e6053472289bd00ad002e71f80151c8a13d4723800b1e4a390a005ce3f002a3914000800b0032052467984030012367401e80eb00e61bd4380801303720794631813f0036358c30389d700a611c479e8df8803700040dc80031c8200246ce809502fa37c200cce3f002a391427a8e47001600040018e4108fe15cc2c38e4307f603840018e410012367401e80eb00e61bf43d284a7089e114c3038d62802b0534000400b800205340c28e3f1c8a13d472380150016013a00ace3f1c8a13d4723801519e600640eb8e3f1c8a100c00f8001022a00246ce803d030a000c7208e3f0736018c043801a803f391457a80608033000400a8e3f1c8a13d472381d719e6100c0048d9d007a06140018e410736018c043813f0032006e8e0800b1ac602240ca8df1020e006c72180eb074601cc19a803680370dcc246400b9e4a002a00cce3f1c8a13d4723801519e6100c0048d9d007a061400980191ac6002c099848f201d00660049165000204fc71f8e4509ea391c27984f9002a33cc2018d9d007a06140018e41073611fc031808718c2319404481951be2041c7928af51c8610dc09380eb0bda01cc37986f50dfa1e1c36d87150f4a49840f3859b05de049441f86630a06141c3ec84a702e22fb200ac149000338fc6e18015000213ec0b08e448003005400080091b3a370c08280031c8238fc1cd847f00c6021c00c923f00521c743cc87010e8610fc00d8e470a6237c400f8185032a358c020809701ca026c36f8e3504d6079c1278ffb1c65007e0db81b30012367408280031c8211fc043817f02c239141fd84011c8639248558739008e38d440f8d62803738fc0018e411b86000400c80290e3a1c8c3bb87010e4e48fc00981bd008a006c719807d01321b1471e80a91be205f447c801f00660d2444540a985620ddc0d5832906b901f60c280a900fa37c2054c18500123674045819510fa358c71a804101ca025a03ec1bd0026006c71980091b3a041483986c51c79011671f80031c820e6c23f8dc3000200641f380290e3a1e6421f85990e861c8c3bb923f07f200540048d9d020a018c043801318c23194725919b0c7a172430b85331c0e011436f81ed00fa14b46f84099837a004c054407d80c6000c720808700123674082839b008a1b7c0f381bd002601c471e81b100fa0264054c1e5117e161472183fb1c8902660048d9d008a1c543808185032a048c6b18209013501f61bb835d064e07540bf4071867647e2014cdc300122a8c6ce4019801236743c68f37154500566e18e3f000639040048d9d19e600f40148019002a48fa00cc02900123674679803d0002370c08280031c8238fc1cd847f00c6021c1fc888f080610147228e490bbe392c78c8e470366065c00c871d0e4a079c3cc8791087e0f9c8cd863d027a03a40718e351ac60a147fd402999e600046e18e3f09fa391c01483f91e32223a014c0091b3a00f40018e411c7e11fc7928e4301d63fb403940158f1a1e4479b86fd005247ea000cdc30002390c2278e3f002600546b1807119e6109c5b38e47036601c467981611c8a13ec21380091b3a000c720847f00c6004c8fd87250e3e1e4491f84011c9242ac71a84c11972124472540718006390403e87931c8900566e180011c86113c0018e411c7e11fc0048d9d18c61ce40ca8df1035601c471a8f0b19e600f407480151c8a01f6211909e802b100c27d8073002a1bca038c73900a611b476d4001889e)) (q (ReplayFast.packedGroup 6 0x514341850d029a013c4cd83bb12d105362868547029a266c1dd8b32829b1a0c0274145828a151c5d94145826e254471d892e826f04dc0a2814d131226342a283c712d905360a285530a8e2d641e38bae828b2e1c4be41378a0e04dc2a38b970a8e1de40a0c3c717bd04de4c28779078e268a099c41b171604dc33f850100d605044b790e1099219ac33784d509ae2a9409988c116a6013c0a1882912e216ec05d8feb1ec22b948ee89228287398409741339716050409b8aa512de1aa403583c7026601bc4848ebd250214340ea87e3040a291c2178afe82832e2c09b8b8b07760f045bb8b53009e2dca09bc54b0a823e3a099c3c722bd045e7e18116824b366468941239f5a2b92088ceef07a605f2087c12104220c0c11384e10ec50436108804a82171f6c10891f4820f341402540b386e6347202ec5590831012e02380db0642272c02e811d137e012c50288d70165036e04e89b5137e019449b804b140a153402e811d1422371c4f7806b074e4a040888c24813b011c4df805d023a02747d782f11395027602e811d009628143b187af013a042c4f7409d80ba04740328937009628142a687630e62062c0c887d30eb63d7c023809d13c6036c22a84570af627fc0b6852f1462272a06dc9e31eae26fc33c815d13fd027633f80470ab61bba023c065126e012c502805d023a273c04e81231606036c74b8169020e1d743be804706f5041e03289bf013a24dc02e811d009628142a680db032202440918b0306961894181820510060a8a06dc123013a2c0c1a58a0f248e2b143128065137e273c02e811d0e5e1cc47ab878106060dfc1bd8205059e0d5c1e382a3236e04347ed409d809628144df8065126e153402e811d013a212c4e5409d939e012c5028065126e017408e89bf0a9a3a6474b8169032219e4507869f256609dc1ab91b71369019603280db1396012c04e89dd00ba04744df836d07562254924824d0c7222ec507406580ca284206dc04b013a277402e811d137e1a8c17692491ec502760258a05137e017408e810f025a27bc04e89ca816727bc04ed23713f101964df805d023a012c5028dc7025a27ba02ec85d020e048c06d8133026e017402c822103e60eaa02ec1250246017403280b280bb049442e81070246036c0998137191a28244fc804b13ba281402e8a0f0d3e206c66785ed21a6284202ec2f3069a19fc04e805d027a014c1d2812a827b1abc0ed405d84ba017417389e6826f0d342ae841907720f34095825d042e01744f3910b013a0b9a099c9f90096281409180db024a30944ee834d020e26fc33c89ff0aba1a8440b8f5f19f63f1a092c12301b6043e0878609142104461e38a08821f012c50289ff037627e206dc10f142201ac0258937020e28144ff812507760444097868f13f2203c2b287d301b504964ff86a1009626fc49b8a050a9a05ec92482050135048e083812311d22842091c1231396044402589dd137e01ac3518cd30d1e3234403898f0049048e4e581070cfe26fc2ad810f142201ac088868f100e1d740918fad078e2824377820c8247041c0878a11022201ac4e78123078e0062091c04b0d1e20443c1880f0fa6272c4df8a0510b6215c1358279126e15342bc837b06fe0d642bf41118096277a087c8e9020f041c508804b13de053c035868f100e1ea41c689fe820f004c083410b919a27e2083c9ff009628145c5812f13f227bc2b2850f0f9e3d32082c2670fcd03c633f86d881db169447840e780522aca070c1c10671036e28a857881b31af44f940d38cca0b22062c42d16a9030e1828cea816b124406d404b93fe075c49b804b139605b405a89ef13f2133c2aa854710ba3e4428f8a1109a6027c03585631eb9012e05a89ef0c3e075c14486d11b7615b41b6861f1c6e077c02540b5937e075c49b89f9130202d205ec121099a05b43e08b4f065902d67c88a1081670c8450840a98e661ec204dc673137102667d682051051025e557869f1b5902563678658811f0d241b2904f0d923f9432181c303ba22aa03ec3b7109901e60b08b6880ef126424d4073805a00748c4821a80db048436e406185e6110202fc5530c621b9202ec25f06d5015e11e8c4e80a3154467c404980d61a2a022c3bd004901061de812e80532a5c0148a8d0a0e16d465e402980522a040248aa50a9601140bd820500d601040ff8aa88083015c54f8049154a00a4540806b0a2a1a3c40787d3008201b2022c06b00522a040248aa50a960144509872900920d340228aa480a300a40288aa9004a19fc4448217043221d402e82f30256167c338405d80522a040248aa50a960ccc3944057878204ba028ca970d060142024c0491552027c028caaf009f01ac664404980920f048d44049953e00a454085450d42027c1998e8480532a7c1e38aaf00d61a7c6668029154a276c2a08cd28053075c1e38aa90ab619fc0358aaf005229b4377825910422864534863904a20834275404786ae46da014c2f900520eec8d44029808e2a9454b809f12aa00a42278883110e1a346b8880710221d9c3c1837b06ae0aac3658563153e1a842678e911d0a14dc16f847f073618940b6816b11aa29a41a58a19167e0b54384404792aa153454b802907da034c40885630f060dec1ab86ca80531b440148aa4808b3d248aa8a9e8083159454b4033955e) (ReplayFast.packedGroup 6 0x2c4209ac087010a062205cc25d10e902061798f3307560d1c35988a50d9501fe2ce867d01ba191c11a85e50bd6181415b400d82e2201c3b4874d00e201fc006836d02fe05cc05c8b21026a20a426b84d512e2020209ac36d02ed02e60b88807001a0db40c98176801b05c4403800d032602e2006c171100e003405cc767016f020c04388df219623fa006c07102e2201c3a6807f001a04fc4898b21105213544b8891d0103221c0c78866801b0c7418b867f001a0eb451c8f2d0d990036038801b010e021400681631ce5003600680b70172021c0408ce908c20c9c1a581951afa355c1b0877302690656038808305163f440138829120e23ec86788ec832701c400d8171100e1da40358083010a0bac179817f10520814692833110dd06465fa81a882ff2204422889882ef1d9c3b48083010e05dc0c8884502fd06463b38769112221140bb418f80e21a1c04080850c5609fc0c6c20b01b506262cc862282ff432c44b41778106021c43b90cb10fd05ce5578845113505c6038814580d602fe00d868e80e305c445480bf00e2219a05fc0bf110e0386105804a817f221c05f82d3009502fe070892501060204042827b0ea21cc4868818f017e175446f4071924a01c404386cf02e605dc41d883d106220e457887c90ee221140a2883282ef24940b986cf02ee05fc47b90d10e563e944228145112d05fe0b888a902e6249448685470106021c868872b0e623d7c3c090d70a7105de0418087010221fc43d84cf031905ce7c8892481c301c442040bf8daa2432038c9251f2201c47f580bf00e2020c04280e1064637ca070c6cf173902fe3678071173a02fc0c490790d9e19ec0ce819f0d82119422440bf8d9e01c433d80bf01c205cc0ce819f03821b043a78b8b240a449a0b9c0710d9e020c043808502e5038603886cf0106021c04280e102e72e746fa40e19b3601c405f86cf0cf606740cf83930d821d3c8938b8a817f1b3c0438081010a2e746b54071810e0204042817300e205dc0708d6b066e366c8cb80bf179d038683c817702e619ec0bf873b109e366c070844682ff05dc0388ff71da105de03881730106020404281770386072419b8d5b1fee22520bbc07102e643ac33d83370306447c1c980310ce215c40408087010a35ac06e849d093209a40bf891880e318240b98081010e3b1c0428d6b04ba0cdc0388177227106260408085064635a20bfcd89046e359a0b9c90d014e231c4328083010e021448e88ff0c52192a0b8c171173224920b8c90d124a1a6403f83250a52148c0b8887f11ce22cc46984cb1162225c422876b0f561d120b8c6990a4614a40bf807f064a1a64294852302e21f243b88845116205ca0bfc1710f861eac43d887310ee133c3a2417382e21f0c3d58891221a22320b8c083010e432c57888ce82d7175c73f41678d0e00620b2c011000105767ea82a2806f00dc17d92148247048c552415b940227c44e6851d138105665f4921102ae3e9a0a7cc3d0d81051e0de8146829b03247ec41438416084452e4067879e0f540298066826f3dbc174409f869e0e5c141889c809f14f4429401b803623cc00d812d0ad2187c36881370aaa1404269856d009e265c57381df05ea25cc06f8373016608bc7ff404f813e04b200dc50d025a013c0a6814300350536350869f15c223f40a64143826e04bc1dd83c10e6d04de09b85071756050c09b850714ee013c313801a828704dc2838a770286013c5d1814f003504de09b8143025a013c0358bcd029e206c477845d159e2e420a7c627139105365678450826f1a8434f813682872d0402791010286141c1de87dd0035050e34380e71682050c027806b171e264c09083a7077a342a0a1c1d7025b3bb40358143023a04b40a68159179a053c10283bb02f50566027806b1036056434f8143023a013c035815b178a142c66d415b88ba0e9c4124159878205320a7c50b0d06242c552414d82860474027806b12de285c1d38627029e20a410283030eca20443458683165a14545de4143809e01ac0b2814d028608140ae8158828705340b28aa50ac2013c035809b0e6a0eec4b78dab028505360b28aa5029a1584027806b1052056c102816701362954956821716a214ea0b2c5150a162cb41e0850b0a2a2cb41dd8561009e01ac0ae820502c905761dd814d0a02158433f804f00d605ec7f592ad07862ce40ae8963052616e20a6c561009e01ac0a6816b0a2a142c59683bb02f608141e0816582e2026c0b28dab1ca105c65578dab152505ae0a68561009e01ac5528ae502ce05ec102809b1f5a1d94408868b0d06265a0b3c04f00d60eec1e3815992de206c0a1414d8ac2013c035815b02ce053451b83bb12de14d440d851502b10536035801b0526053454989f5041629220b3c15b0a02438426b8561009e01ac339833d06a62444048815d0ffe006c149879b17862ebc22c8b5c82bb013c035815d0a161cd20aec15d02cb2f0c3168b6082bb206c728415b8a0243842ae8561009e01ac41483c1078e081450b809b16260d4c81f815a82b3013c8af8159176d056e26b84d512e220a20acc9790035053e09785150285053604d882508b905161a58f4906da3ccc6dd81c30b221b2204fc04f00d6027c22e4133944e230a027c04f03ae04ca09bcbb10a0e2e52027c137009e153c4a7404f826e)))) (q (q (q (ReplayFast.packedGroup 6 0x26c01480bf8d0e063204dc02b0176026c05d8ad3028a201c3ae80290f520bf433084dc800f00a40a288070eba001c01282051f5a2b22003c029028a201c3ae8025040a3eb405d80070f522b4c56e921f025d00ae05d8029028a201c3ae802b004a081405f402b8176001c5a080290176030406a88e101d627bc1058a43060217ec30f802b01b225ca075c0d501762e7c0a2880f0fa62e3c87c8b9681b321b440c40d580d600a40288145100e1ea41c6899c818302ec0148145100e1d7405fcfad0b7902ee05d8829042e00a40a288070eba08147d688a116a102ee1e3801b00520514403875d105208147d68cad054e1bea003c3c1017e02ec0228007077a00a406082f30a0a2c82060c145100e1d74102831f1f5a287455b8ab515720bf4318865b11d502fe05f8028817700a405d80bf878202fc5c585250c6a04141358145100e1d74022820506063eb430283f900d6006c5678089255a17cc6c640bf805201141e08145100e1d7410282fd0cc2196c1de87a90ce61fcc00d84dd0fb902ee1e0802900360ddc0228bb522fa18141de8145100e1d7410282fd05de0bac1fc867d00d6298c170808b1716149474a8267017634cc72d80bf055102be10c83cb0049026e0eb8b8a8117026c327865b0ead01c628a8b9e801b00347c1400f826a322a003c7fd0c0a01c41e280ed001e086c1e08d090766001c0fb83c510b219f42ce860500e203b4035800f04ce2c844f58379077a03045f28b7106ae13242e992110a0237747f18afc80e3003c13383b3000e07dc1e2885916420f042ce867d0826030402d400f800e07dc302859d0cfa1f9c1e28e0d07661af442c88a7001e104c20b80c1107e08cc13283151d120892007c00703ee1f9c1d9867d0b3a0f1445388590d7a181470683c100ba01ac1de80ed0bce20fc2308119235e03642258e87015e01c4007894b0bee29447ac8a22801f072c6cb820b02b5001e30283bd0b3a19f404580eb01da179c007805d0fce0f141e08e0d07661af42308007107e21644538119235e03647438da7015e112c03891950f29003e302859d01d6179c75380d5077a0fe42e080111a32003c24884491d5e49843c886fd0206022439f8d7a820718140758ea707f2170406a800f09220ef42248eaf24c21e3479b83c507661674076867d107e040c453400f8b3a181407585e700223a9c06a800f086d03ae2098605011603541de84451d5e104475a859d0cfa1784387869b01d61f2c0448753119503ae302841701aa178404583c11d761a6c0758e81123e0e0c0f0928481d70b848b081910405035604586050cce03541f483bd088a104c20b859d0c0a19f434d83c50f6a229c41f80c1822a32fa045c10f0182167402286050bce3a9c00d8ebb001f18140088d1908463ad40078eaf092e162a007c0eb08f2181403183f90b8249843c68f9f1e6e05dc1798bf50e960c340458e6f1d3a003c6ff4177878218142ce867d1642016c081c103022a04646ec8f871bfd030630280c0821f181433380c18036104c75d405d91ba1abc92d40498382070c6cd4041809201045ef8a9f0d9e004c1fc85d51f220c8c8698b9717b22ecc46e85ed17c229641ee848300ba02545719237024226740ab8231081d017658282e112ea39e2024c6cf0092136c7c88b8a80831b3c33d88e9153e010435486e712fe2e2c42785b1149e2b8c10983890bda1a52020c0411f222f62020c013008217f40254041953e23a45cb80130a1e169c020870d0cba293c060884f133a043c02540418cae1a942d4401380822f9c009812e809317545cb40419a0605fc0208a9f15c604bc0c787410da201740248bdf03122a7a024c025040a3eb43b28811009101763a08b6f018218c40128a4f040a0f0402e806b02ed063e5718a9f17b2063c0608025040a3eb43b2881107da2eca0c7cb6f17b2152c5178205004a2f7c0c4cadf008d01060bf804100de2a7c5718b0503360bb403583bb172e06244ce8b2904f1062631f81210fa105fe0c48041032e0d2c0c4806f17be240403582f30fae063c7998be304ba096c313817f08360a4a0cbc197033701ac0c94197808206260c48167004a08141b682f3149e2dbc5828631032e1d0430f8049100e1d345da897504fa07a20cbca9f17b2152c5d9850b0df5064e54f8a4f25022f7a0c4c189032601ac5ec8b6f018244042a581958036334a0c9c189031f1b441a5806b06da3ccc364824d003618e434788070fda2f7c88b8be283130d2c33e8635031e230c0c4418f804a081400d8a9f17b22dbc5f1854b0c521bea0bbc68b100e1d747d6895b02ee2b320c4c6d10c3e0db417987d70d92018477786e108a1007e00f86f111c505fe1b88179135d05de090863f060606bc8ae4173a10e30fa0b8ce11059a09c470c4135a10e30f205fc0bf047e092c72d40bf99a23a52039c073108d02de411860c810f45fc1814085823a007a041ca8312ae024c50d4071955e2a0c4ab8aa114d61bb450d400d801a01c4035891d21ee1fbc40480be801b020c0428171100e1da4006835706da0cbc44f400d9226003448c8171100e1fb43b4872d010e021405b81730b3204d431086390c5618a43648867118e1b440bb40b79226003448c8171100e1fb43b3874d0e5a021c042891d110e063c05b859910ce1884513834b0c52009c463817782ae) (ReplayFast.packedGroup 6 0x14429d806e80c30d2c34480c300c101be3ae806f040a026c2ca8961134e03544c9406f9f5a2582028c00700fa01bc06e8145100e01e45c58673012e0514403806b00a22d6c5d54051828a201c3d487db00d601e403e806f00e200ac5c58f4d00a237544c840dd805601e4343807117161d6205fc6a50d3e02fc557407d8056023c0a288070eba037406b807d02cd037603c802b028a201c01980d997161a1c33987f30c4e168407340d78d46196c34f8a670eda0bfa019c07900d600ac019407d80f200ac416836d05e6177412680790056051440387ed07f22e2c339807d0c72445c55780130d421fcc5d5811919c101f63eb8169028a201c3b387db00d60fe403c8b8b1aaa158c48480131df22eaa019c93301d500ae06b803302ae00941028145100e1d740358079171601f41b680d70066055c012821707560bcc01586891f2608dc80a40d781ae1cdc03c8b8b028a201c33991010fe5035e0478079006603641d5825d1f260d4c7a4817905e60dc49528145100e1ea45c58673135e01bc06b910101ba03b46d68baa81db1ea43ed910d1baa2f8a06ecb9f19be2f62038c51300e1035e04780790066036495283ab1f260bcc1b883531e9205e412e89af028a201c5c586870ce643fc59b80dd0fe6336406b8bde81bb2e8c06b8bdc81b31a1c06c80dd01ce01ac5d28b0915d203b45f540dd81b201ac3438ae101ba039c3b0862717562fc457580ed8a2209e206ec145100e2e2c83f40d9828a201c0358b8b0ce61cdc14980b3905e1fca019c67300f22e2c0a288071fd600ca045d1e5009501f603d807c80f3075c03c404582c632aa019c04514ce1fcc0198a12808b022c0228ae28117051440387a9008a2b745698507071901160458ae1028a201c3ae86731f5a08140228b410fe6201c3d480d88117023c0b34079828a201c339810f00f226140768b9680f3043c06e80b30da2023c03c808b122e0d546dd8563000e051440287b3100e01ac3398d310052014408d86a12415046e009898903a62662087c6d1011e01e404580dd122e0d546dd8563000e051440287b30052043c315811b172e2ea45c780b3099e04bc5a08f64823726a4014811980d6045600d8050821f290c5258981129103760a2880700f203743548029098e2dd431789a11485037603c8145100e19cc4bf87f30d42066a059c3bd011700a403c817b040a33bc53180be80fb19cc3f9808b14cd01e600d807880f70ccc7d687d480f3040c5708145101201ac3438079005601ec1de861300fa1b4425885870d8e489c324407da132155c31a861f0da224c403e82f7027e347405991ef023615b45df84d280f71a1c339807b09be1b9203cc10315c2051440386870ce601e439b807b0fe501e603586870c6e043c082811500f2046406e85250c1a16ac0af8eba8233155c1844079822a18dc08781050da21a1c48a806f0232058c03c411b8c6e1b4432480df08861b1a08cc60b026e057c3cb41158c6e043c2ab86a70b0e134a087c5570ca612d4498410586021b4441386370c3e25cc0508f9717dd040e368834b06da4a941b780cd145503062dd8106816f1a8486e400b9c2205c43a38d6e80132ff439e84bd0c260024005408f83c2023a04dc687004a02dc706408f811e030413586d30136343a06ccfab071a2cf2060c08f0182040c08280d913050416047859d03c23452081c08f01820f1c04780c10cfa07d41e5821a81db1a8492740c183c208a457081d51366298c06040cd8d961274364408f83aa078468a8367011e0fe400986a10ce61b4c36580ed0ade03347658145100e106c3f940cd81da0d3c06687ac81db1b4c36480ed069e041408188aa820b46248b7828f1595040e36986c90c8a1b2c0f1857081db03b435f86bd1d96023c1fc80130d4219cc2df8105126205141dd84b5020504162df80ed0da61b243228369011e12dc1df8df903f1040e5c58fb281db0c7c369839722c20b62075c9a3005201445d240679c52019a047c1e1011e224c693408f9126023c93483f500de0c7c5918774811f07841b3882101d6023c8c38d00811f1b4c934808f129a01bc0758145101e1f4c8bd856306ce01ac4878ce9063e3a9c591821f1a322b944ae83ff080615da047c6d305e2023a075d17b11263cfa03fc07f12be18ac49d407f85da01fc7b5862b126901fe00d807f128224fc400894481b31a1c00380b681ab1a145c64009801217142e18e4c818301ac0ca40bf80d6022a05dc6a12105020632a82fd023501fe4a380511481001e05d8007013609ac33e859d05e619c41b6807f010234b413140bb878e001c4148205013609ac014806b1fd602ec3bc808a817709ac531409b800e19f42ce82f30ce2026c05d92ad00b7016c43a40bb813620a4102802900d602fc05d81d714c624f404540bb817e001c014809b1052081403580bb1fd626ca05fc3c70137026c0eb80290056006c03580bf0056290a05fc051129102ee531808a8137001c015801b05e60514403867d0b3a19c42648b8b0f521374521402b8b3a00ac003405b842e2362015c34b0cfa0bcc3388f490232016a003c01b00520514403875d0d0e026c7d6818d0056001c05d80bf02ae03042a18a42818300ac0038157149d02fe0038029028a201c3ae809b1f5a00ac0ab80bb0f5202fc5438a428137001c01581571442)) (q (ReplayFast.packedGroup 6 0x91c8518fc92065011635b86b90136011203fc005008601dc208806300a21adc35c807f182e389422d8045011a026e0d2875480a317b433282cb0bc6014203fc07f008601dc03a8411017e07dc2f6809b01ea03bc04ec1cd0985026e03f8077082230540028c0b0006303c1fc80430cfa19ec601808d030a40cc3818f9f00f24982046cc0b0006303c60182750d6a1ae4151867d0cfe40bc33d8eff02f617dc602407f80ee104460a839b00ea02fc0028c0b0006303c03183f90086113c2358c0315de1c0c7cf911124c2307c2e082cb0c9101de03f804280eb010c33e867b08461e22039c0510085018e02185ed0cfa199433d807680870234211808d00c6026c0468005008601cc2128074812f091491a407587f2000c6418c5b193a0914074803f00ea1bcc3c392611e123292039c4110119010e0468411011a02740028c5b0b82010c00186b70d72005425a8a8923de01cc04b86c509a502762e0809c817f305460c867b0916123c25784b3182e306c09684f516c9026e04d808d800a19f433d808d0c2a316c0018c83048a19f433f83cf08d6113c4e28c34811b19f433d86151839010e021842300862e6c0b18c8e80870014021808d084a316a046c043011a026e2128c1c811b010c1fc926301361704001803f018e31e464e8c91048a03a415580750de63e149488c670bae327c0b780bf18e2326c04682c30919031e01f809b24c6010c03183f90b82000c33284251906324c2f38def048a03a415582cb00ea031c07f86f3195e1e1c0ba92611949031e0da80c6819b09140254063884a32aa021d263000a19f433d812f019a010c30a8caa8087000c33e867f019e303c6098c150556018c1e7845b08d6113c60b8c0308fe010c07282750dd606d478c8c1a819f04bc001867d0cfe100c63c83cf08d6091422789c5185d03366058c5308063162063c403090a412a061c00301d2027c63c825709ea421c61d409b8d5a026c36540bf836a122482540af848a17d4577409f800603a40718c2881371ab404d80cf0f4d027633e867b0c19026e33e867b01361094305409b800a000c60e8c8318b603a4122803f1e3212342c383f9141a01d4227846b0dea30d43808aee812f31bc65840898006090c1208c0e80a319f402840798b8217ba037c9c70439015633e880b043a000c35c867f0d6a13ec84383e3180a1e3485e80551e6e05743b781991811011633e867f0742116c1eb400580b2000c33e86b90cfe1ad410e8023215e0f5c235815c80070224001867d0cf618540018005013601bc60e8f130656011408b8078800b026c001867d0cf6025c3088005117a307204bc0970136000c33e867b1bde12ac3c48c1c8137000c04d86b70d6a027467883ee813b000c1d4409b800604bc33e867b0136027464b840b0c2a327204ec09b000604bc33e867b07fe101430a8ca88137000c097867b0cfe2e6c0448c9d080632ac2c6852a812f000c5cd4089800601fe33e867b0f1101e635b867d0cfe1ad460e83cf12360ad402687de8007000c037c01d011a00b40448cc322c1015e33d80da8007000c7e082bf057a19a48004003871e000c00780571821003e0a48421086a05546228c87191613ec007405783aa0e141c783f90d6e19f433486b90d5a19fc35a8057189e4a6410e880b013e0154616826b0302053c4098187188d015e0f08385071e19a400a92951915005633e867b0cfe049c9428a07042224cc5e3400387f2000c00a8057019603e408080f303be10dc280806f1f2e01fa03bc5e70bdd01be33f8b8b01e6040407c80cb018e19f433d82dd00de2dac11e80611816309c6008c5318ae2eb42f7873f08f21704379878707c20f942688ddc80af01e402280030cfa19ec2f78def0c8a015a036c0592319015e03c8015063e015c0e78884808b0c7c64740038006005600d806b008a323a001c01500ee005407e800305b6073c06f40038cfa199433d8fef200a0b8c03080030bdd00561fc867d0cf6248403c80f9020203cc0ef807f088a113c860801500da09ac60e9049186901b633f8b8b0cf619f400a8be922122eb4135806d138617c203fc6b70cfa19ec35a8473168a19fc33d867d002a09ac03f9109175a19ec33e80150cfe2e2c04e8bf9138608442d7407f983a32a46528749186901e64908fc30d5a037c15f82c10d9101c610989a480df19f48b788850439015e33e867b043a015a030c67d0cf60d8a028c67b0bdd011e33d80e70422027200fc11d003d00ce30191f6805702bc33e800d1052085c1f587e8801b0514403875d0f5200cc015800d132a2aba006c079001a05144038b8b068900ae03c802b001a2e2c023869f017e139c557404780f200ac00685a7028a0364403403380f200ac00685a7028a201c5c580d90d3e02fc4f68aae801b01ac019806f001a0454014400d8d0e039c0a288110f06023c0158afb00de0dec1bf82ab06ae20343f288070eba20140358051023e2eac0238ba911b6166416b89290d0201845698fad041e0d6c5428207047217342e7863b073a0032037c02b0052261403c802b028a201c3ae806b00a22e2c339806f00e2035c03f87f280e301e4028836d00e227946dd807d819a15c2038d2a505e60db433e86b31e923ccc2308bd702a60c74089807103e622ba038c08f05c2006c430804a80df00ac0a28805100e) (ReplayFast.packedGroup 6 0xc8c7504065979a4ab45ff8025028a006c10c880f0fa620d45f890f90025016e95682f300b62c82031c205015101860a2880700d6042c025405f8d762a4202ccfad1f5e0814042400380060de202bc00308950156001825480a3000c461404d800615f2023c0030ddd011600188ae8087000c93f404180063c1a01fc0030e1d00ee0018db2806f000c873402d800607f2015c0030749007e00186c08027010401b8be7002600b40ab8025003e0d4c31a8b470b6e00aa01bcbe7028a201c3ed806b17c624245ef402d953e44045f386731f56051440387f30eba01ac0098193005a3fac5c5809915c500b65278013005a082c032402d80062f9c5f18145100e1fb43ae801305fa3eb432f8ae3069a04ca00fc1d50025005600f80b0802700545f38f910025005654f8145005a267400a8806805b00ec0a2806b100e00b40bd82052506250c53d862d021100b6009802d0a3e2404573402d807e00ec17a802d0b4e004c28f8037033500fe571803b028a201c54f875d021a3eb201dca9f133a2f7c1e3803b002605ec10c8217120220d201dc3c702f608140a2880710121d7417e865b0ce6293c02f8b6e806f2b9c0188021076a04a412e803719c60eec088401593422e5a009c01300822f9a009c673028a201c40787d3001a004c00d8bd9083644045f191df0fe6189c0a08b6e80230f1c0bd400580060d2c1798f33017219c2001c0110006001433e867b085a105c6f785ef02be323a008c0051e1600ea007c0fb0b0610c2001c00302be0012001c005001e00fc0218015083e323c0018c75000a19f4332867b0bde012c2f382470022313a00ac043191e000c63a80050cf619fc6459285002a09040b28c4e808710b4002403f801e0014011803b800a1adc33e867f0d6a01341e783d507420cac239402381f6124a007c0050cfa19fc0118c89001e04bc01d83fd250e321a01dc00f0cfa19ec09c400f800a00ec0078c8e80770014215800318ea008c0fb80050d6e1ab433d859301ee051c16580010482036a011c005084e19f433d8814800b19ec06d8045007e170401d8005000619f435c867b0d6a010c10e829f00a2008c6068c110112307430a83f9183a4a342148e25182a306460b839b00aa052c60340238d6a000c35c867d043a271c010829f0046202c33d9061049608fc6358c6d0c2a0fe463685c10cfa19fc3df8e2522c6319c63480a71ff204c43c880471871014602286b500061ae433e803b008608744e38021053e008c405803f0b82001433d867f18fa303c62f90610112320c30a83f9253e38948b18c7b014e3fe409887911876011e37e91c8808b01140f98059215d011601d867b01b6010e0218045181608fc6244045848a01a2021c003181e312c11d8c5e807f00ec001867d0cf618342f78c1d190631b411f80da8077000c33e86b90cf61ad401d860d0bde456c60e8c83007e010c62d829b048a26d2021c0030cfa1ae435a81f100dd00fe33e826b043a000c6418c5b04da31ca01dc67d0cf6010c01f821d0076302c01ec0e70286012a01dc03b0086011c01f80450079011e002867d0cf60fe430a929a808b19fc02285d7001a0182022c12f0cf619f400c821d0cca178c214804b048a316433d867f03c2270a021c03d0076176460e804b048a01b462d403f807619f433d803f183a1854036842918163064023801b17f100fe01e803f009609140368c52807f00f401d85c1000a000c35c86b50086175c654929b00da0a8c62d8e25007e025c0228ca4808700f42e080050cfa199433d85e30c2a0fe400186b90d6a01b41518e250086315c650803f0a42025a021c04318ba329c01f8097008b405c7fc4043855a012c1228c55189e1ba4183830b18a206c4620403d807617040028003190631f460785d90bae31e46428043185231d4183830b18ee310c15c81b10dd200f2021c00300da312c33e86b90cf619fc35a80910546003411e403b80da000c01d8c0f0cf6312c12480da807b389463d403b8076012c123806d181500ee1258056800b01dc03a8043000a104403180510076011401e8ca2808b000c63f8c590d721ad4712845b008a0a8c619817b013500f603b8075007630640018c7f000a316401f84111932010c34985c100e500ee02180770822018c02881f7000601fc03880830076023424680c3190100ee002803b008617b403b841100ea03bc038807f007a00fc03c81a102e6075c503403d8822314c03c803d034230da01dc08300e201fc002804300ee104404f808d013a314c613803b00f1027635a80030d720a8c33e867f205e0fe433d803f012e1bd43808079185e09d481981851dfe05ec2fb8c3e80f319f433d80790d2502360028043000619f433d8c791896092401f8079216d020e03b867b0cfe12d44e1407180fe01dc1fc8005000601c4227845b08d6315463d80af186101c603f8005008601dc208806300a20fe403a81f70bda000c33e867f00e203d40778e2500a6325462a8c7b07ae00fc04b83990de61e1c09d8ca709220272038c67d0cfe40bc03f8005008601dc208806300a20fe400186b90cf61ad4151808d1dfe05ec05f8c4b185230ec4c3808300e217da05fc00502f61ad400186b9054619f433d80bf047a309a05fc043049600140bd867b1271026e33d827514c9023604f8003030a011462a8c7b1862))) (q (q (ReplayFast.packedGroup 6 0x18431582f100110096006802700b601ec032802501cd009e030862b00120034035804d0052004c03286d1017a039a012c08d246d00860458008802f004c010857301ce005c04b80110d4619e440b8f5f00ea02bc21d8060804301ec02d81d700b6004c26780750a8a005c073867900fe0044035816d1096025428f855509a6158c05b4017802e00a403a8229004200440128033069a0184009804b01ce151434f8679135a082c40e8f5705fa3bdc3e3866105d6389a012c02105c20024073804b00d619e4105828100a20ebc62640218452022200bc029002e026c073801100421f5c0b48e99031601aa010c02100c2005c073809b0cf21a7c008881d0f8e01d40128013087602ba012c11d002e026c1a58013004e10ec31a800519aa093438981d10cde262a010c01301ce19e400b80610d3e004401080250876015404e4025802e004404d834b0fae015c7994021802e040a00fc0250ca6007c78d8f91007617ac3368bbe803f246c1e7863700a61acc010801e80a71a5c2f186b30042129201dcce9079e18dc11a8a0300761b5c34b86b3118900ee67483cf1406186c31b8843003e014c3858803053100961e78f2f24c60e7c039401f87aa0e8c1e786371086168c01d88710132246c501861b1dfe031403385d706462bd4348801f004a0a4408340678746010c44a405f879e3e4450186bf0abe11bc02f8803079e18dc190870b00421602015c0b1125a02b47528dfb0a623a7a012cf91074211cc01582f3073e168c8fb88e900ce3c648bd8501093e180c3f08b8b16fa004c58686a11d960e1c01240679f220c442f584911a4d015603b812100d9014604982e1011230ac1404039802e3faa019c009002f0d34037800500c23d241d581690026093400b80390d6215746dd8563006500e61a682f307560974957836d0072028c0158710807300e400b834d1e92004c0b4836d00de001403085970d5e02e46dd4039869a4abc1d5825d1e9205e4179804505e602841a6813d003d00ce3138032802f0eac12e825b049a0d347a4817905e60dc4957836d00de18dc02a89af0056011400b8066806700e404f8076802f0d34028834300de001403080331716005c11686cc802f03f400b40b98d92158c31c87c500e902c60588eaa80df004c03080bb02ae0d3431a805100de039c006834d00a202e205dc15700e902e621d869f11ea02ba05aca2f005102ce2cb808f178102c675985311bf902be02d8af100f501be2a0854500dd02b61ff812e81530f7409740a78a1204ba010c02112a5008e2198022814b1a844b5400385ee000a050d2b703b1027e2a28ba0813b01bc03683d90fad026e009854700d5026635f846f14060a82012caa515ca26c4517401b803609440124005800a2fe204bc00517b5025600281ca81230014558408f800a440a046c0051a1902260028382810b00147d34083800a2fa2040c0051e5501fe002892680f700145e84079800a2c3a03bc00516ad01d60028b8480df00145bd406d800a25ea035c005135501860028bfe80b700145f94029800a2bb2012c0051399006e00289b680230014908400d800a0562004c00514c9001e53082d31615001600380050012075c0308bea800f0014004806117d600340028687011e006400d806f028a201c035804b0da2040c00383bb0c6e235430a8011016a15b436340118022041430f86d101be12a416082cb0c720b1c012829903f214cc35388ac804b0a5419582008023032c05084b903f1001e03086730e6e17fc0594005801a0014008820500ea001c014800d004a0014008820500120514403875d00b6048a014c0130d420514403875d0ce6114403d80291f5a25643f9402580ea00340028011040a1a1c00d80e7000e0514403875d01021de400986a114c636da002c009001a00140128828800b0bcc1b692a5068205e465b80051fd500961028145100e1d740eb81228013003403b8009078e0094102805b028a201c3ae807b101219cc036400980ee023c0308b0900f201fc006801b028a201c26d806b00c219cc554800915d202cc13c873680ff1504009407980c216b203bc08f0d0e00640a288090ce601d4531806c80eb0f1c00640338c36097401940738c6e02942394071815a0002030c061005101be8b789fa80db02ec00940698a86004a00aca2f040a005202bc169049a192a02ad2ad00670bcc01583c90255002602a8009174a0d2c019863711aa015c3678beb178a2fe400990cf02d21f5a019cbc5006604bc02b8aa90e6e2dfc5f584a30cf20e04009404d8696013202bc34b00ae013631b804c80af004c5bf803305e610ec02b8f910a3e2fe4035801b0c2a3b72019c3bb0e6e2dfc03484a117f201ac01992ad159d00ce0198bc480d30eec04a8b7f0e6e2f145fc806b08a200ce34f8beb0a962d32004c00900ca00cc04a4065801a2eb2004c00900b74ab42db80048013002402d863501e23452004c635255a016c032887506960bcc025833f00120a8c034806d07820caa036c9e9109101a61e08e4f065616cc424400980b602541dc805b12420fdc61082f300ca0d2c19f83c70c6a00941e080270011019631a834b05e6019202ac34b05e62fdc5d5863500b60154032c21704ba40ec88584f080ab0f1c02d8635069601941e0848117f62f3409783dd05e601545c184bd146a) (ReplayFast.packedGroup 5 0x127402680270062012c021402780a2032c00f8f110082280c01f8028803b007c8998026800b01441e7891b000a060c023817c802b005c00e802f006600541ea403380660024593855f006d00ce068802f003a004400b87fb07a200e4019803c807f0c4c0834031803e094c0694003806200fc8f78002805733a418c82c50635004e01580128047054400b400f801e008c0134051802a005a026c60f003d012e1d184d8801b003451d40499a0a14fa002c0490009011e30480048083340c490403d9192001201dc8b7000900e646e8004806f340c14e4033a5620012014d0ef0009009e7688004804b366c00240219a063f0200fcf4f0009006e44a8004803314a400240118d9e0012003c323000900060029239000a000400b8523000e00148fb86031405001e00291f70b76183a000c04b003204940008d03000e3ef473e4007800a340c00f804b003601747118247047209140108eb50002344c00387f50021007e0258e23152e082c525801f00430014025801b00ba388c1678239048a0004689915b2445007e68180050036005c711804b152e082c52586350a4e2ef402e8bcb1602148c2808e7d06fa2484610899307ea3adc1a981571d42172c1a880708037012c6818e2300360064689824510a1006e711801704d6007c73e80211aee006c0b08d128037091400d402186560334689401f9a06007c6bb832b01e6012c0928fbb0001007e002826b1c46005c29180191a26006c12481251d6a0004348860f0bae0f3c02f8637006e007a00dc005002e148c1e7844f0f1d00660b0801795ea001200ac523000900360558a5680133e44002c017001a01ec00c801500c2005c02086d100120eec00286750c4e004c02d80a70149006604180050032026c073810d0169006600b8039013600241dd800500c21e2440d40158032002400b855b008e0184042869f078e001400a8feb013602ca00ac6d3002e00242ad8047173a01841dd821d007a1e2430a8e170036018400b80090ab6011c01e800507761e243698b9d043a185470b80910e0e00a2008c0a91d4100361e3800980fe002400683490f590036073802900ca004403586a3001a1932008c0290d4600445c5801700ca19dc00686ab0eca1dc400a805901cd00560088015000a00a45c5800d01ce023c5174015801a019433b8017005200445c581570d46039c3558765004100460f0800981ce002404680650136003436e4009801a019403c801700d2039c01c8029002a039c0328069001a28bc07380e100110036008802700c218ac354862500ca01ec004800d00b601ac0128029010200cc03c80e7012a233403180868067)) (q (ReplayFast.packedGroup 3 0x142dd80150012005c00d800f02a20cac00083190056002c3f880c50019006e00f80c10009004e00f80050b76004401c80130036032c7888106803700440028039003e004c2dd8015001200f432486c50192053418a8f1100021fc4024401380823082002c0150022007402780511086001400d80230026041a00dc01f02d60c4c00d4023802200140e280511236210c00a8009008a0c3c03e80248027008c002c0511086007c002801b02d60c6a002c01d002e43040138029074200740028009002e05840094029803a00140288009089a1874009cd270025009e00e800906ea15c200ec0511236005c014801d106e) (ReplayFast.packedGroup 1 0x7002e006400f80050022005c00a87eb0072000401d802d006a16cc00184d880030004008801309520082000c651003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29029 : (runProg 6 (evenMask 217) (s29029,get4 s29029 0) p29029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z5170 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z5899,Z1826,Z1826⟩,⟨(R Z2689 u56 56),Z7381,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z6522,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,Z3373⟩,⟨⟨(R Z650 u109 109),Z5015,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1637,(R (R Z5744 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u80 Z2484 80),Z7017,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5232 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,Z6029,Z1854,Z1854⟩,⟨Z2744,(R Z7524 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z289,(R (R Z4412 u56 56) u120 120),Z289,Z289⟩,⟨Z1127,(R (R Z5395 u90 90) u109 109),Z1127,Z1127⟩,⟨Z2035,Z6654,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z459,(R Z4716 u117 117),Z459,Z459⟩,⟨(R u91 Z1427 91),Z5665,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u76 Z2283 76),Z6864,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3427⟩,⟨⟨(R u80 Z689 80),(R (R Z5039 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5772,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2542 121),Z7102,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4111 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R Z5273 u117 117),Z977,Z977⟩,⟨Z1897,Z6178,Z1897,Z1897⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7591 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5529 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z6741,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7780,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4928 u107 107),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1496 u125 125),(R Z5694 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3503⟩,⟨⟨(R u71 Z745 71),(R (R Z5086 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1752 98),(R Z5802 u107 107),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2613,Z7211,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5304 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u98 Z1956 98),(R Z6409 u28 28),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z2947 57),Z7636,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4580 u56 56) u120 120),Z334,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5562 u109 109) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2161 u34 34),Z6775,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3321,Z7844,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4976 u56 56) u120 120),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5721 u107 107) u117 117),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2396 u109 109),Z6957,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3568⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5144 u84 84) u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1788,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1788,Z1788⟩,⟨Z2658,Z7276,Z2658,Z2658⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z869,(R (R (R Z5180 u56 56) u84 84) u120 120),Z869,Z869⟩,⟨Z1836,Z5966,Z1836,Z1836⟩,⟨Z2706,Z7494,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R Z5375 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z6550 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3092 u64 64),Z7714,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1373 91),(R (R Z5640 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2247,Z6835,Z2247,Z2247⟩,Z3384⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5021 u107 107) u109 109),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1643,(R Z5754 u107 107),Z1643,Z1643⟩,⟨(R u80 Z2490 80),Z7026,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z5252,Z940,Z940⟩,⟨(R u98 Z1858 98),Z6058,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2780 62),Z7547,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R (R Z4459 u56 56) u120 120),Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6682,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3191 62),(R Z7753 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4907 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,(R (R Z5672 u107 107) u109 109),Z1461,Z1461⟩,⟨(R u76 Z2288 76),Z6868,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3445⟩,⟨⟨Z705,(R (R (R Z5051 u56 56) u117 117) u120 120),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u34 34),Z7153,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4146 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R Z5279 u107 107),Z986,Z986⟩,⟨(R (R Z1921 u109 109) u117 117),Z6350,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7595 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4544 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5539 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6747,Z2083,Z2083⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7821,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4934 u56 56) u120 120),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1530 126),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z6895,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R (R Z5111 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1756 98),(R (R Z5807 u107 107) u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2630,Z7234,Z2630,Z2630⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4244 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u98 Z1962 98),Z6426,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2953 121),(R Z7645 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4594 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5574 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u98 Z2171 98),Z6799,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3326⟩,⟨⟨Z599,(R Z4998 u117 117),Z599,Z599⟩,⟨(R u127 Z1588 127),(R Z5726 u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2423,(R Z6972 u28 28),Z2423,Z2423⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R Z5149 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5839 u117 117),Z1794,Z1794⟩,⟨(R Z2664 u123 123),Z7288,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z5190 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨(R u98 Z1845 98),(R Z5990 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2716 u84 84),(R Z7502 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z247,Z4383,Z247,Z247⟩,⟨Z1116,(R (R Z5383 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z6574,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3114,Z7723,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4682 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),Z5653,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2254,(R Z6842 u28 28),Z2254,Z2254⟩,Z3390⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5025 u107 107) u117 117),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1650,(R Z5759 u107 107),Z1650,Z1650⟩,⟨(R u80 Z2500 80),Z7049,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4059 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z5258,Z956,Z956⟩,⟨Z1862,Z6078,Z1862,Z1862⟩,⟨(R u62 Z2792 62),Z7566,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z6710,Z2058,Z2058⟩,⟨(R u126 Z3202 126),(R Z7759 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4913 u84 84) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5680 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6878,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z5066 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1740 98),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2586 u34 34),Z7163,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5290 u109 109),Z1032,Z1032⟩,⟨Z1927,Z6366,Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z7616,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4556 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R Z5547 u117 117),Z1183,Z1183⟩,⟨(R u57 Z2097 57),(R Z6754 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7827,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4943 u90 90) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1542 126),Z5712,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),Z6899,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5128 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u98 Z1760 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2642,Z7246,Z2642,Z2642⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4260 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5354 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u98 Z1969 98),Z6466,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7671,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1245 57),Z5591,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2185,Z6807,Z2185,Z2185⟩,Z3341⟩,⟨⟨Z620,(R Z5004 u109 109),Z620,Z620⟩,⟨(R u127 Z1595 127),(R Z5730 u109 109),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6985,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1814,Z1814⟩,⟨Z2669,(R Z7322 u28 28),Z2669,Z2669⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R (R Z5205 u56 56) u90 90) u120 120),Z909,Z909⟩,⟨Z1849,Z6014,Z1849,Z1849⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4399,Z270,Z270⟩,⟨Z1123,(R (R Z5388 u90 90) u107 107),Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z6638,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u123 123),(R Z7736 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4699 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5657,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2267 u12 12),(R Z6846 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3420⟩,⟨⟨Z683,(R Z5031 u109 109),Z683,Z683⟩,⟨Z1659,(R Z5766 u109 109),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7088,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨Z971,(R Z5264 u117 117),Z971,Z971⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4502 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5512 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6727,Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z7763 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4919 u84 84),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1485,(R Z5689 u117 117),Z1485,Z1485⟩,⟨Z2319,Z6885,Z2319,Z2319⟩,Z3495⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u98 Z1746 98),(R Z5797 u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2598 98),Z7168,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3727⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1050,Z5296,Z1050,Z1050⟩,⟨(R Z1949 u34 34),Z6386,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2943 57),Z7627,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R Z5554 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6761,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3306 126),Z7835,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4968,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1555,(R (R Z5717 u107 107) u109 109),Z1555,Z1555⟩,⟨(R u126 Z2390 126),Z6915,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u98 Z1764 98),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2649,(R Z7255 u28 28),Z2649,Z2649⟩,Z3775⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4278 u90 90) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1095,(R (R Z5364 u90 90) u107 107),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z6506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4624 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5608 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2197,Z6816,Z2197,Z2197⟩,Z3355⟩,⟨⟨Z631,(R (R Z5009 u56 56) u120 120),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5735 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6997 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5860 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2680,Z7346,Z2680,Z2680⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5172 u84 84),Z859,Z859⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨Z2694,Z7393,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6526,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4642 u109 109),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5623 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2243,Z6825,Z2243,Z2243⟩,Z3375⟩,⟨⟨(R Z651 u109 109),(R Z5017 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1638 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2485,Z7018,Z2485,Z2485⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z5233,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1855 98),Z6030,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2745,(R Z7526 u28 28),Z2745,Z2745⟩⟩,⟨⟨Z290,Z4414,Z290,Z290⟩,⟨Z1128,(R Z5397 u90 90),Z1128,Z1128⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4722 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5666,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u76 Z2284 76),Z6865,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨(R u80 Z692 80),(R (R Z5044 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5775 u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2547 121),(R Z7130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4112 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5274 u56 56) u120 120),Z980,Z980⟩,⟨Z1898,Z6190,Z1898,Z1898⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7592 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4528,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5533 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3246 127),Z7785,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4929 u109 109),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1497 u125 125),(R (R Z5695 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2354 62),(R Z6891 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R Z5102 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1753 98),(R (R Z5803 u107 107) u117 117),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2619,(R Z7217 u28 28),Z2619,Z2619⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z1957 98),(R Z6410 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2948 57),Z7637,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2162 u34 34),Z6793,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3322,Z7848,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4991,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u91 Z1580 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,Z3569⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1789,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1789,Z1789⟩,⟨(R Z2660 u123 123),Z7281,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,(R Z5181 u84 84),Z875,Z875⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨(R Z2713 u120 120),Z7497,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z5376 u90 90),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z6554 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7715,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4662 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),(R (R Z5644 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,Z6837,Z2248,Z2248⟩,Z3385⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5022 u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R Z5755 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2495 80),Z7031,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z5254 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u98 Z1859 98),Z6059,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u62 Z2781 62),Z7548,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4462,Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5406 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z6694,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7754 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z473,(R Z4910 u84 84),Z473,Z473⟩,⟨(R Z1469 u30 30),(R (R Z5676 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2289 u107 107),Z6870,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3451⟩,⟨⟨(R u7 Z716 7),(R (R Z5054 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2582,Z7154,Z2582,Z2582⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R (R Z5282 u56 56) u107 107) u120 120),Z989,Z989⟩,⟨(R (R Z1922 u109 109) u117 117),Z6358,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),(R Z7596 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4548,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5542 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7823,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4935,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1535 126),(R (R Z5705 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2362 62),Z6896,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3524⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u98 Z1757 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2632,Z7236,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5338 u90 90),Z1076,Z1076⟩,⟨(R u98 Z1963 98),Z6430,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2961 121),(R Z7647 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4596 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1235,Z1235⟩,⟨(R u98 Z2173 98),Z6802,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z3328⟩,⟨⟨Z603,(R (R Z4999 u56 56) u120 120),Z603,Z603⟩,⟨(R u91 Z1590 91),(R Z5727 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2426 u63 63),Z6976,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R (R Z5840 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2665 u123 123),Z7290,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5197 u90 90),Z882,Z882⟩,⟨(R u98 Z1846 98),Z5994,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7505,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4384,Z267,Z267⟩,⟨Z1118,(R (R Z5384 u90 90) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6594,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3117,Z7727,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4683 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),(R Z5654 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,(R Z6843 u28 28),Z2256,Z2256⟩,Z3412⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1651 80),(R Z5761 u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2501,Z7051,Z2501,Z2501⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z5260 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1863,Z6086,Z1863,Z1863⟩,⟨(R u126 Z2815 126),(R Z7568 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4483 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,Z6713,Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7760 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,(R Z4914 u84 84),Z493,Z493⟩,⟨Z1475,(R (R Z5683 u109 109) u117 117),Z1475,Z1475⟩,⟨Z2313,Z6879,Z2313,Z2313⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R (R Z5069 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1741 98),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u98 Z2589 98),Z7164,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3716⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4172 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1044,Z5292,Z1044,Z1044⟩,⟨Z1928,Z6374,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7623,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4559 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R (R Z5548 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u57 Z2099 57),Z6757,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7828,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4944 u90 90) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1546 126),(R Z5713 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2368 62),Z6900,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5129 u84 84) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u98 Z1761 98),(R Z5817 u109 109),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2643,(R Z7250 u28 28),Z2643,Z2643⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4267 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1083,(R Z5356 u90 90),Z1083,Z1083⟩,⟨Z1974,Z6486,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7674,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5595 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2191,(R Z6808 u28 28),Z2191,Z2191⟩,Z3351⟩,⟨⟨Z621,Z5005,Z621,Z621⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5732,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2454,Z6990,Z2454,Z2454⟩,Z3609⟩,⟨⟨(R u65 Z843 65),(R (R Z5158 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R (R Z5850 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2670,(R Z7333 u28 28),Z2670,Z2670⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5206 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨Z2740,Z7515,Z2740,Z2740⟩⟩,⟨⟨Z272,(R Z4407 u117 117),Z272,Z272⟩,⟨Z1124,(R (R Z5390 u90 90) u109 109),Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z6642,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u123 123),(R Z7737 u28 28),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z436,(R (R (R Z4710 u56 56) u117 117) u120 120),Z436,Z436⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5660 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2268 u12 12),(R Z6847 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3422⟩,⟨⟨Z684,(R (R Z5032 u109 109) u117 117),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5768,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z7090,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4091 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5265 u56 56) u120 120),Z973,Z973⟩,⟨Z1879,Z6126,Z1879,Z1879⟩,⟨Z2837,Z7586,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4504 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),Z5522,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6730,Z2074,Z2074⟩,⟨(R u126 Z3207 126),(R Z7764 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4923,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1487,(R (R Z5690 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2320,Z6887,Z2320,Z2320⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u98 Z1749 98),(R (R Z5798 u107 107) u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u98 Z2602 98),Z7170,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R (R (R Z4179 u56 56) u84 84) u120 120),Z88,Z88⟩,⟨Z1051,(R Z5299 u117 117),Z1051,Z1051⟩,⟨(R u98 Z1951 98),Z6394,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2944 57),Z7628,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4577 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R (R Z5555 u107 107) u117 117),Z1210,Z1210⟩,⟨Z2136,Z6762,Z2136,Z2136⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z587 76),(R Z4971 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1556,(R Z5718 u107 107),Z1556,Z1556⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩,⟨⟨(R u80 Z799 80),(R Z5138 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1765,(R Z5821 u109 109),Z1765,Z1765⟩,⟨Z2651,Z7263,Z2651,Z2651⟩,Z3776⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4279 u90 90) u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1097 u30 30),(R (R Z5365 u90 90) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z6510,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4627 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R Z5614 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6817,Z2198,Z2198⟩,Z3357⟩,⟨⟨Z646,Z5010,Z646,Z646⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5736,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6999 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u65 Z851 65),(R (R Z5165 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1823,Z1823⟩,⟨Z2681,(R Z7355 u28 28),Z2681,Z2681⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5175 u56 56) u84 84) u120 120),Z864,Z864⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨Z2695,Z7490,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5373 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7698,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4650,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2244,(R Z6829 u28 28),Z2244,Z2244⟩,Z3380⟩,⟨⟨Z652,(R (R Z5018 u56 56) u120 120),Z652,Z652⟩,⟨(R u80 Z1640 80),(R (R Z5750 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2487 80),Z7019,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5248,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1856 98),Z6031,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2772,(R Z7529 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z292,Z4442,Z292,Z292⟩,⟨Z1129,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨Z2048,Z6666,Z2048,Z2048⟩,⟨(R u62 Z3181 62),(R Z7751 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4723 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5669 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2286 76),Z6866,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3430⟩,⟨⟨(R u80 Z693 80),Z5045,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5776 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2548 121),(R Z7132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,Z5275,Z982,Z982⟩,⟨(R Z1919 u109 109),(R Z6194 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u127 Z2868 127),(R Z7593 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4542 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5534 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),Z6744,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3257 127),Z7792,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4932,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1498 u125 125),Z5696,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2356 62),Z6892,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3506⟩,⟨⟨(R u71 Z748 71),(R (R Z5106 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1754 98),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2620,Z7220,Z2620,Z2620⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4238 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5310 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1960,(R Z6411 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2951 121),Z7639,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4590 u107 107) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R Z5569 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u98 Z2164 98),Z6795,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3323,Z7849,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z592 76),(R Z4994 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1583 127),(R Z5723 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2402,Z6964,Z2402,Z2402⟩,Z3570⟩,⟨⟨(R u80 Z808 80),(R Z5146 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1790,(R (R Z5833 u109 109) u117 117),Z1790,Z1790⟩,⟨(R Z2661 u123 123),Z7283,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R (R Z5184 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1838,Z5978,Z1838,Z1838⟩,⟨(R (R Z2714 u84 84) u120 120),Z7499,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4375,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6555 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7716,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4663 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2250,(R Z6839 u28 28),Z2250,Z2250⟩,Z3386⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5023 u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),(R Z5756 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2498 80),Z7032,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R (R Z5255 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u98 Z1860 98),(R Z6062 u28 28),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 Z2789 62),Z7557,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4472,Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6695,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3200 126),(R Z7755 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4911 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2304,Z6874,Z2304,Z2304⟩,Z3452⟩,⟨⟨(R u7 Z719 7),(R Z5059 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u34 34),Z7155,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3712⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4154 u84 84) u107 107),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1023,(R Z5285 u109 109),Z1023,Z1023⟩,⟨(R (R Z1923 u109 109) u117 117),Z6359,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2936 57),Z7613,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5543 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7825,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4941 u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1536 126),(R Z5709 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),Z6897,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3528⟩,⟨⟨(R u80 Z788 80),(R Z5113 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u98 Z1758 98),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2635,Z7241,Z2635,Z2635⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4258 u90 90),Z141,Z141⟩,⟨Z1077,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1077,Z1077⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z7648 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4599 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5584 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u98 Z2177 98),Z6804,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3333⟩,⟨⟨Z609,Z5002,Z609,Z609⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R Z5728 u109 109) u117 117),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u127 Z2435 127),Z6980,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3594⟩,⟨⟨(R u1 Z819 1),(R (R Z5153 u84 84) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1803,Z5841,Z1803,Z1803⟩,⟨Z2666,Z7292,Z2666,Z2666⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z5201 u90 90),Z887,Z887⟩,⟨(R u98 Z1847 98),Z6002,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7508,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4386 u107 107),Z268,Z268⟩,⟨Z1119,(R (R Z5385 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6630,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u123 123),Z7728,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4684 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5655 u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2259,(R Z6844 u28 28),Z2259,Z2259⟩,Z3413⟩,⟨⟨(R u80 Z680 80),(R Z5029 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1652 80),(R (R Z5764 u109 109) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2507,Z7066,Z2507,Z2507⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),Z5261,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1864,Z6094,Z1864,Z1864⟩,⟨(R u126 Z2816 126),(R Z7578 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4484 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R Z6721 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3204 126),(R Z7761 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4917 u84 84) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1476,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1476,Z1476⟩,⟨Z2316,Z6883,Z2316,Z2316⟩,Z3489⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1743 98),(R (R Z5794 u107 107) u109 109),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u98 Z2592 98),Z7165,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4176 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5294 u117 117),Z1046,Z1046⟩,⟨Z1934,Z6378,Z1934,Z1934⟩,⟨(R u57 Z2941 57),Z7625,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4560 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,(R Z5552 u107 107),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),Z7830,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1547 u90 90),(R (R Z5714 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2386 126),Z6910,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5131 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u98 Z1762 98),(R Z5818 u109 109),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2645,(R Z7252 u28 28),Z2645,Z2645⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4274 u90 90),Z164,Z164⟩,⟨Z1088,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7676,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4614 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5596,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z6811,Z2194,Z2194⟩,Z3352⟩,⟨⟨Z625,Z5006,Z625,Z625⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5733,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2459,(R Z6994 u28 28),Z2459,Z2459⟩,Z3610⟩,⟨⟨(R u65 Z845 65),(R (R Z5159 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),(R (R Z5854 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,Z7337,Z2674,Z2674⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5222,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨Z2741,Z7518,Z2741,Z2741⟩⟩,⟨⟨Z287,(R Z4408 u117 117),Z287,Z287⟩,⟨Z1125,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z6646,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3123,(R Z7739 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z440,(R (R (R Z4711 u56 56) u117 117) u120 120),Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5663 u107 107),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2280,Z6849,Z2280,Z2280⟩,Z3424⟩,⟨⟨Z686,(R (R (R Z5033 u56 56) u109 109) u120 120),Z686,Z686⟩,⟨(R u1 Z1674 1),Z5769,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R Z5268 u107 107),Z974,Z974⟩,⟨Z1893,(R Z6130 u28 28),Z1893,Z1893⟩,⟨Z2838,(R Z7588 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),Z4516,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5523 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),Z6731,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),(R Z7768 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4926,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1490,Z5691,Z1490,Z1490⟩,⟨Z2321,Z6888,Z2321,Z2321⟩,Z3500⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1750 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2605 98),Z7186,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5300 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1954,Z6398,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7632,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4578 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1222,Z1222⟩,⟨(R Z2157 u34 34),(R Z6769 u28 28),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3318,Z7838,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z588 76),Z4972,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1577 u63 63),(R Z5719 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),Z6926,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5140 u84 84) u109 109),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1773,(R (R Z5824 u109 109) u117 117),Z1773,Z1773⟩,⟨Z2652,Z7273,Z2652,Z2652⟩,Z3778⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4282 u90 90) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),(R Z5366 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),Z6514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4636 u109 109) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5615,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2207,Z6818,Z2207,Z2207⟩,Z3359⟩,⟨⟨(R Z647 u109 109),(R Z5012 u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5739 u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7003,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3615⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R (R Z5866 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2682,(R Z7357 u28 28),Z2682,Z2682⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,(R Z5176 u84 84),Z866,Z866⟩,⟨Z1835,Z5962,Z1835,Z1835⟩,⟨Z2700,(R Z7491 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5374 u90 90) u109 109),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z6542 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7713,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),Z5636,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2245,Z6832,Z2245,Z2245⟩,Z3382⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u80 Z1642 80),(R (R Z5753 u107 107) u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2489 80),Z7020,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u27 27),Z5251,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u98 Z1857 98),Z6046,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2777 62),Z7532,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R (R Z4458 u56 56) u120 120),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5401 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6670,Z2052,Z2052⟩,⟨(R u62 Z3182 62),(R Z7752 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4724 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1447,Z5670,Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6867,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3443⟩,⟨⟨Z703,(R (R Z5048 u56 56) u120 120),Z703,Z703⟩,⟨(R u65 Z1698 65),Z5777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7135 u28 28),Z2560,Z2560⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R Z5278 u107 107),Z983,Z983⟩,⟨(R Z1920 u117 117),(R Z6254 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u127 Z2869 127),(R Z7594 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4543 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5535,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),Z6745,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7819,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4933 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1499 u125 125),(R (R Z5699 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z5108 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1755 98),(R Z5805 u107 107),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2623,Z7223,Z2623,Z2623⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4243 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5336 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u98 Z1961 98),Z6422,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2952 121),Z7641,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4591 u107 107) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5573 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u98 Z2167 98),(R Z6796 u28 28),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3324⟩,⟨⟨(R u76 Z596 76),Z4995,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5725 u109 109),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2408,Z6965,Z2408,Z2408⟩,Z3589⟩,⟨⟨Z811,(R (R Z5148 u84 84) u107 107),Z811,Z811⟩,⟨Z1791,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1791,Z1791⟩,⟨(R Z2663 u123 123),Z7285,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z878,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z878,Z878⟩,⟨(R Z1839 u34 34),Z5986,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7500,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4376,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5380 u90 90),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R Z6562 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7721,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2253,(R Z6841 u28 28),Z2253,Z2253⟩,Z3388⟩,⟨⟨(R Z677 u30 30),(R Z5024 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1649 80),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2499 80),Z7046,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4058 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z954 91),Z5256,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1861,Z6074,Z1861,Z1861⟩,⟨(R u62 Z2790 62),Z7561,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z298,(R Z4478 u107 107),Z298,Z298⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z6702,Z2057,Z2057⟩,⟨(R u126 Z3201 126),(R Z7757 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4912 u84 84) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1471 u30 30),(R Z5678 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2308,Z6876,Z2308,Z2308⟩,Z3454⟩,⟨⟨(R u7 Z720 7),(R (R Z5064 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5790 u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u34 34),Z7156,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1030,Z1030⟩,⟨Z1924,(R Z6362 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z7614,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4555 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7826,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4942 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1541 126),Z5710,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),Z6898,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u98 Z1759 98),(R (R Z5812 u107 107) u117 117),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2637,Z7244,Z2637,Z2637⟩,Z3759⟩⟩,⟨⟨⟨Z160,(R Z4259 u90 90),Z160,Z160⟩,⟨Z1079,(R Z5353 u90 90),Z1079,Z1079⟩,⟨(R u98 Z1968 98),Z6446,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2963 121),(R Z7650 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4600 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5589 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u98 Z2180 98),Z6805,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3337⟩,⟨⟨Z615,(R Z5003 u107 107),Z615,Z615⟩,⟨(R u127 Z1594 127),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),(R Z6982 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3595⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R (R Z5844 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z7313,Z2668,Z2668⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5204 u90 90) u117 117),Z897,Z897⟩,⟨(R u98 Z1848 98),Z6006,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2722,Z7510,Z2722,Z2722⟩⟩,⟨⟨Z269,(R Z4391 u109 109),Z269,Z269⟩,⟨Z1121,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6634,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u123 123),(R Z7734 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4698 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5656,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2264 u12 12),(R Z6845 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3415⟩,⟨⟨(R u80 Z681 80),(R Z5030 u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1654,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1654,Z1654⟩,⟨(R u57 Z2512 57),(R Z7085 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5262,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1869,Z6114,Z1869,Z1869⟩,⟨(R u126 Z2818 126),Z7581,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4500 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6724,Z2069,Z2069⟩,⟨(R u126 Z3205 126),(R Z7762 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,Z5687,Z1484,Z1484⟩,⟨Z2318,Z6884,Z2318,Z2318⟩,Z3491⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u98 Z1744 98),(R Z5796 u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2596 98),Z7167,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3725⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1049,(R (R Z5295 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1940,Z6382,Z1940,Z1940⟩,⟨(R u57 Z2942 57),Z7626,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4562,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1199,(R Z5553 u107 107),Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),Z7832,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4950 u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6911,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5134 u84 84) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u98 Z1763 98),(R (R Z5819 u109 109) u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2646,(R Z7253 u28 28),Z2646,Z2646⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4275 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1092,(R Z5361 u90 90),Z1092,Z1092⟩,⟨(R u7 Z1981 7),Z6498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7683,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4623 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5605 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z6814,Z2196,Z2196⟩,Z3353⟩,⟨⟨Z628,(R Z5008 u117 117),Z628,Z628⟩,⟨Z1606,(R Z5734 u117 117),Z1606,Z1606⟩,⟨(R Z2475 u64 64),(R Z6996 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3611⟩,⟨⟨(R u65 Z847 65),(R (R Z5160 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,Z7339,Z2675,Z2675⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z5231 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1853,Z6026,Z1853,Z1853⟩,⟨Z2743,Z7520,Z2743,Z2743⟩⟩,⟨⟨Z288,(R (R Z4411 u56 56) u120 120),Z288,Z288⟩,⟨Z1126,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1126,Z1126⟩,⟨Z2030,Z6650,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7748 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z446,(R (R (R Z4712 u56 56) u117 117) u120 120),Z446,Z446⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5664 u109 109),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u76 Z2281 76),Z6863,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩,⟨⟨Z687,Z5036,Z687,Z687⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5771 u56 56) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2541 121),Z7100,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4110 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z5270,Z976,Z976⟩,⟨Z1894,Z6142,Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z7590 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4523 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5525,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R Z6738 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3209 126),Z7778,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4927,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1495 u125 125),Z5693,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1751 98),(R Z5800 u107 107),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2608,Z7208,Z2608,Z2608⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5301,Z1060,Z1060⟩,⟨(R u98 Z1955 98),Z6406,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2946 57),(R Z7633 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4579 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5559 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,Z6772,Z2159,Z2159⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4975 u117 117),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5720 u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u126 Z2394 126),(R Z6949 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5141 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1787,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1787,Z1787⟩,⟨Z2655,Z7274,Z2655,Z2655⟩,Z3780⟩⟩,⟨⟨⟨Z194,(R (R Z4283 u90 90) u109 109),Z194,Z194⟩,⟨(R Z1101 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),Z6518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5618 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2210,(R Z6819 u28 28),Z2210,Z2210⟩,Z3372⟩,⟨⟨(R Z649 u109 109),(R Z5013 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5740 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7016,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3616⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2686,(R Z7360 u28 28),Z2686,Z2686⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29029 ok29029)
