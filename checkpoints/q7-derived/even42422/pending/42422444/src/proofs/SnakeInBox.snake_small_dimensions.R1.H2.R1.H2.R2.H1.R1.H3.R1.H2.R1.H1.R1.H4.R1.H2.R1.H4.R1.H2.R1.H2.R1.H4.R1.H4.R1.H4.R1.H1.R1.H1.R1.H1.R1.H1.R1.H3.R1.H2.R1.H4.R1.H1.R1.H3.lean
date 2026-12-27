import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s37896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 425995) (lf 7231979443291280621590) (lf 57349)) (node (lf 10805829783) (lf 14227767368) (lf 8191327257303536304202) (lf 10805829783)) (node (lf 125358554259650) (lf 8456421448) (lf 125358554259650) (lf 125358554259650)) (node (lf 958517) (lf 6493992579054663139336) (lf 958517) (lf 958517))) (node (node (lf 9731907717) (lf 954865381221548043) (lf 7674593220167616217120) (lf 9731907717)) (node (lf 56628540203047) (lf 9150449846254446313516) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416017) (lf 1103490769484300296) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 3422724115) (lf 125354795368476) (lf 8191291207615796346916) (lf 3422724115)) (node (lf 3691421747) (lf 1026937269984591924) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 1103486373048336416) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408183) (lf 891813890684928012) (lf 3408183) (lf 3408183))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 882809992917844030) (lf 1269787)) (node (lf 12953559213) (lf 1116994970222919738) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264549) (lf 5903588682303826657288) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506533) (lf 8191147083631627206676) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597573) (lf 15301959780) (lf 8191327228716233981974) (lf 1597573)) (node (lf 106113677910173) (lf 15301640278) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1008926177526235220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16645021878) (lf 8560036922513145774088) (lf 16645021878) (lf 16645021878))) (node (node (lf 95118293049477) (lf 119855827861576) (lf 1044936279357980704) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 123156845740076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933972254741) (lf 1103490769752735756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 5903633720499123699724) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 981870486713958428) (lf 999900283486847014) (lf 46732801187861)) (node (lf 34638307581975) (lf 136347898544180) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 1103492970386636836) (lf 6241820701) (lf 6241820701)) (node (lf 3195205) (lf 8560181039900245147660) (lf 3195205) (lf 3195205))) (node (node (lf 8043492070650799079562) (lf 116559775957036) (lf 999907981276201030) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 9150566947541339553850) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273252903) (lf 6124985639985762959368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473785) (lf 7674737328758622568468) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630585349) (lf 94563771711499) (lf 7969741122048971030554) (lf 4630585349)) (node (lf 1335331) (lf 1032294) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 15033417814) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007725) (lf 855785093397463048) (lf 1007725) (lf 1007725))) (node (node (lf 81605370723245044590002182) (lf 15033090059) (lf 8560262115688654241824) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 94566456541228) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1103496267847827476) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211553) (lf 828750301761896460) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044239291965446) (lf 837755297430192156) (lf 7969786166841337839658) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 954863182198407222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 1103496269324222506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178833) (lf 828747003763834900) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 15301640244) (lf 7969885257028256448574) (lf 88521223397517)) (node (lf 106115691323553) (lf 954868679890862144) (lf 106115691323553) (lf 106115691323553)) (node (lf 892973) (lf 7010438362724686807048) (lf 892973) (lf 892973)) (node (lf 3506559) (lf 6051252714582900473878) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 119852807651339) (lf 7969885237237047148570) (lf 13221798021)) (node (lf 1351717) (lf 819749698637578284) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 136347898544230) (lf 5436432397) (lf 5436432397)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 136354475212811) (lf 936849888569327652) (lf 5436088337)) (node (lf 3154468903) (lf 102263037575220) (lf 3154468903) (lf 3154468903)) (node (lf 1549304248486510676) (lf 1103509462121775126) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3260715) (lf 7674593209172499939340) (lf 3260715) (lf 3260715))) (node (node (lf 10805747849) (lf 981870486714122268) (lf 7305766433879904206896) (lf 10805747849)) (node (lf 11585104749883086422042) (lf 123157516959798) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1013431976714764448) (lf 1103492972534120516) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277145) (lf 7674584206371291693076) (lf 3277145) (lf 3277145))) (node (node (lf 8117414157133615939732) (lf 12482838586) (lf 7969903274725300846660) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 981890280339488832) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 7969687068957837836296) (lf 679987) (lf 679987)) (node (lf 85766739034123) (lf 7010510428015306260502) (lf 85766739034123) (lf 85766739034123))))) (node (node (node (node (lf 548869) (lf 12885426187) (lf 8191210135125922136086) (lf 548869)) (node (lf 12819095707) (lf 15301640264) (lf 8560289168072744091736) (lf 12819095707)) (node (lf 1026937276495052932) (lf 119855223881800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 123157785034763) (lf 828759099197227040) (lf 221195)) (node (lf 10847144912193109417990) (lf 981879282807144492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728595) (lf 1103509461182251016) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 774704902646890524) (lf 828755801064947750) (lf 10134659219)) (node (lf 12550856883) (lf 15033090100) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 1103496268653133856) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 999900281742016524) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 123155772129308) (lf 972881985465417790) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1008922877246472250) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 6493884492663606050824) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342697) (lf 936849887495585812) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 1138790) (lf 828750302701420570) (lf 1597575)) (node (lf 123708011454623) (lf 15034171482) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356253318) (lf 1026943874570682452) (lf 13356253318) (lf 13356253318)) (node (lf 1693419988264583256) (lf 7453250292487068925960) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774704907479523466) (lf 9060532296) (lf 8191210140623480274976) (lf 774704907479523466)) (node (lf 12550758563) (lf 1008926174841880620) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726246480931749908) (lf 1103503963892465676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162395) (lf 7674521151578461880332) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 1116978477548339228) (lf 7305793449980110340134) (lf 10537312403)) (node (lf 101717107957927) (lf 837769592020877366) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1103503965503078436) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 8560226075896518934540) (lf 3260743) (lf 3260743))) (node (node (lf 1286173) (lf 125355869110316) (lf 1044946176573243466) (lf 1286173)) (node (lf 105565935583390) (lf 123157785591866) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731273498697) (lf 7231790284410349322248) (lf 57731273498697) (lf 57731273498697)) (node (lf 3219847) (lf 7674755343157132083220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 882806692369694746) (lf 2483200005)) (node (lf 3422871587) (lf 954857684640104492) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 136347898544214) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007229) (lf 936849886690279432) (lf 2007229) (lf 2007229))) (node (node (lf 1302667) (lf 136347495612427) (lf 828755800930730020) (lf 1302667)) (node (lf 103915728511141) (lf 954863182198259764) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470487) (lf 1103466581167652886) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326241) (lf 7674566187574735667212) (lf 3326241) (lf 3326241))) (node (node (lf 12282224791) (lf 8412553052910864777244) (lf 999900283755282474) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 100064014434358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212510) (lf 134702926594110) (lf 15034212510) (lf 15034212510)) (node (lf 3375445) (lf 7674539170375017906196) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186389) (lf 102266795671606) (lf 7969930293024530235454) (lf 103914386186389)) (node (lf 106115288670369) (lf 954868680964603968) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638077617) (lf 7969669054559328321544) (lf 15638077617) (lf 15638077617)) (node (lf 105562176487435) (lf 7231844335302459260950) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 319495) (lf 136348770959412) (lf 8560226083593100328986) (lf 319495)) (node (lf 10773132750418740527108) (lf 837764094462738476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315529741) (lf 666607519493423112) (lf 7315529741) (lf 7315529741)) (node (lf 3449251) (lf 7453376393276635529224) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 136348502524006) (lf 7305766427282834440228) (lf 11879456909)) (node (lf 35737416622125) (lf 123158187737140) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930389) (lf 1103475377529241626) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7969759128750899150860) (lf 3178801) (lf 3178801))) (node (node (lf 14563844233) (lf 85770363273244) (lf 7674728336952530599984) (lf 14563844233)) (node (lf 103916399583387) (lf 100064014680118) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 1103503967650562116) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7010510426915794632724) (lf 3440987) (lf 3440987))) (node (node (lf 1302559) (lf 125356808634426) (lf 8560226106682844512324) (lf 1302559)) (node (lf 14161633475) (lf 123158188245056) (lf 14161633475) (lf 14161633475)) (node (lf 2007219) (lf 6272613635771236352008) (lf 2007219) (lf 2007219)) (node (lf 981870486713761803) (lf 8191102048734865047574) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 286739) (lf 14227767307) (lf 7969876227838769135638) (lf 286739)) (node (lf 14966841503) (lf 14227783764) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 15033417800) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 105562176553024) (lf 7674638256163890004000) (lf 1269899)) (node (lf 100066766635142) (lf 94566456295468) (lf 100066766635142) (lf 100066766635142)) (node (lf 5839151171) (lf 1103469879031496716) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 7674638259462424887334) (lf 10403111059)) (node (lf 12550824083) (lf 1117012562409111604) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867162) (lf 792723702222815268) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277119) (lf 8191210129628363997196) (lf 3277119) (lf 3277119))) (node (node (lf 102815008792731) (lf 1026906485403975708) (lf 909834889216999492) (lf 102815008792731)) (node (lf 69823350956079) (lf 981886979388653626) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304034852) (lf 7453115184498247565320) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391859) (lf 7969849205141493235732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 1032203) (lf 7674566195271317061658) (lf 1335443)) (node (lf 106113677893777) (lf 15302656100) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259987013) (lf 1026937271729553492) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835801273) (lf 828759097586614280) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 385041) (lf 116557292945492) (lf 8560172043696106668064) (lf 385041)) (node (lf 26941055131661) (lf 1026943871886327852) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 1103469879568367636) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235))) (node (node (lf 14295474325) (lf 819740898920677404) (lf 7969885243834116915238) (lf 14295474325)) (node (lf 135802505339063) (lf 837769594705231926) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008927827197329564) (lf 101166210834470) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3457353) (lf 5682272796012252938260) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 12214255668) (lf 999917876880851032) (lf 15944730714125)) (node (lf 35738356162593) (lf 1116994970625966138) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016101) (lf 8191020976244990836744) (lf 16712016101) (lf 16712016101)) (node (lf 3441021) (lf 8560262109091584475156) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 100059182432267) (lf 7305766421785276301338) (lf 10000343173)) (node (lf 12013838499) (lf 1026915279751774252) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 123159933075546) (lf 57729796874249) (lf 57729796874249)) (node (lf 1720444884832141374) (lf 7231979435594699227144) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1140957193) (lf 123159933182042) (lf 7305703376888051138596) (lf 1140957193)) (node (lf 846773498580123812) (lf 100064014286900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65426780905495) (lf 1103475377260806166) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 7010501415318493364236) (lf 3162407) (lf 3162407))) (node (node (lf 12416376981) (lf 7822284264148849655836) (lf 8560181056392919564330) (lf 12416376981)) (node (lf 16711688377) (lf 954863183406465078) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179345) (lf 134704671424600) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 828750302298767380) (lf 3490133) (lf 3490133))) (node (node (lf 88521223348365) (lf 12214517814) (lf 8560262132181328658494) (lf 88521223348365)) (node (lf 869299194036617376) (lf 123158187917376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 974947) (lf 6125012661583527231496) (lf 974947) (lf 974947)) (node (lf 10470088732) (lf 8191075027137100775446) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1368199) (lf 954863182198259723) (lf 7305649331493499338784) (lf 1368199)) (node (lf 125905692565637) (lf 837764097147093036) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1103469878763061256) (lf 5436465227) (lf 5436465227)) (node (lf 3178761) (lf 8560181037701221892104) (lf 3178761) (lf 3178761))) (node (node (lf 14026940553) (lf 100066027552796) (lf 7674728330355460833316) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 119852807815220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 1103492969715548186) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 7231916387398939181068) (lf 3309873) (lf 3309873))) (node (node (lf 14564139169) (lf 9150539909450900865052) (lf 7969885249331675054128) (lf 14564139169)) (node (lf 855787295844221098) (lf 1008911882130030650) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876195) (lf 1103509465343000646) (lf 1876195) (lf 1876195)) (node (lf 3244383) (lf 7969741118750436147220) (lf 3244383) (lf 3244383))) (node (node (lf 6375612447) (lf 116561118134336) (lf 7969903275824812474438) (lf 6375612447)) (node (lf 5704851525) (lf 116554004594760) (lf 5704851525) (lf 5704851525)) (node (lf 1859795) (lf 7231844327605877866504) (lf 1859795) (lf 1859795)) (node (lf 1026906486276390940) (lf 7969786155846221561878) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1106053) (lf 1835143) (lf 8191246163922941165590) (lf 1106053)) (node (lf 1297054836638056464) (lf 136353669906516) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687899719) (lf 136347898544200) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679))) (node (node (lf 3020136461) (lf 116553870278663) (lf 882806692772347936) (lf 3020136461)) (node (lf 32438747504683) (lf 8412670155297269645356) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 792710508083281932) (lf 14698569923) (lf 14698569923)) (node (lf 3277077) (lf 7674512144379207122956) (lf 3277077) (lf 3277077))) (node (node (lf 14161240211) (lf 837755296490618908) (lf 891813892429758502) (lf 14161240211)) (node (lf 1387172460461703188) (lf 136354475212852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 1103486373316771876) (lf 6241869909) (lf 6241869909)) (node (lf 3408193) (lf 7969876222341210996748) (lf 3408193) (lf 3408193))) (node (node (lf 120409073885339) (lf 100067101294636) (lf 1044942878038360132) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1116994970223034426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099005867797004484) (lf 5534689829625983565832) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375481) (lf 7674728321559367811092) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 864785690750451723) (lf 7969732114849716273178) (lf 1089541)) (node (lf 15100813457) (lf 15301656676) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 1117012562409111638) (lf 44535120453641) (lf 44535120453641)) (node (lf 1121530463204868280) (lf 7453277314084833198088) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 385035) (lf 1117009263874179083) (lf 8560181050895361425440) (lf 385035)) (node (lf 11068532857727317475340) (lf 1026915279886385196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406036) (lf 134702523645972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3473693) (lf 7674539165976971395084) (lf 3473693) (lf 3473693))) (node (node (lf 1237015) (lf 819740900933943324) (lf 8191327237512327004198) (lf 1237015)) (node (lf 105015642841239) (lf 1008911881861595190) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1103503965637296166) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342667) (lf 7305586274501646270484) (lf 3342667) (lf 3342667))) (node (node (lf 10478164982626875817996) (lf 14227767348) (lf 7674728344649111994430) (lf 10478164982626875817996)) (node (lf 106115691421873) (lf 123158187802688) (lf 106115691421873) (lf 106115691421873)) (node (lf 1663147) (lf 6051207670890045292552) (lf 1663147) (lf 1663147)) (node (lf 3359103) (lf 7305604289999667413014) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 4832264203) (lf 7305793443383040573466) (lf 11074117765)) (node (lf 15235080355) (lf 7084369473998944649260) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 125359358984292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3187075) (lf 8191210127429340741640) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 119855223881739) (lf 855785095276511268) (lf 2214731785)) (node (lf 846773498580074636) (lf 102260353220660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426882133) (lf 1103490770423824406) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 6494001588452941152268) (lf 3309863) (lf 3309863))) (node (node (lf 14563942551) (lf 9150449837458353291292) (lf 936849889374634032) (lf 14563942551)) (node (lf 34638576050203) (lf 100062403936310) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 1103500668712976446) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424599) (lf 7674566191972782178324) (lf 3424599) (lf 3424599))) (node (node (lf 103914386137229) (lf 12214648886) (lf 7969885260326791331908) (lf 103914386137229)) (node (lf 5033746499) (lf 105561572687936) (lf 5033746499) (lf 5033746499)) (node (lf 1007699) (lf 7231817306008113594376) (lf 1007699) (lf 1007699)) (node (lf 819740897712504843) (lf 7674584207470803320854) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 9740205138888510980100) (lf 1026920777309929483) (lf 828753601639006240) (lf 9740205138888510980100)) (node (lf 125355399856260) (lf 8043645201829859950636) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449))) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 8191246171619522560036) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 8456306740) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 1103472079396962336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473717) (lf 8191147079233580695564) (lf 3473717) (lf 3473717))) (node (node (lf 972878685320429716) (lf 1026906483659030556) (lf 8560226095687728234544) (lf 972878685320429716)) (node (lf 855786745484361882) (lf 102260353335354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 1103509466953613406) (lf 1859747) (lf 1859747)) (node (lf 3375461) (lf 7231916391796985692180) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 125357211287616) (lf 8560226107782356140102) (lf 4228112407)) (node (lf 6778691653) (lf 116556688949320) (lf 6778691653) (lf 6778691653)) (node (lf 2007157) (lf 7969714090555602108424) (lf 2007157) (lf 2007157)) (node (lf 1116978478823964700) (lf 891813891356016662) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 90117) (lf 12214919222) (lf 7305766419586253045782) (lf 90117)) (node (lf 12819112095) (lf 704584) (lf 8560262138778398425162) (lf 12819112095)) (node (lf 116561454579844) (lf 123159932780616) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040053) (lf 828752500516749320) (lf 2040053) (lf 2040053))) (node (node (lf 79174032212100) (lf 102260353220619) (lf 7969741125347505913888) (lf 79174032212100)) (node (lf 10846928735012479320070) (lf 864785694911365164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1513254010252492816) (lf 1103496267042521096) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 5570207763) (lf 10469818396) (lf 8560226089090658467876) (lf 5570207763)) (node (lf 3959857203) (lf 1117009263874179124) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439131) (lf 1103489671583268896) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424567) (lf 909828289194442764) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 981870487519576092) (lf 891817192172601406) (lf 50031738724379)) (node (lf 12953559197) (lf 102263037689914) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520133) (lf 6051162634893771505672) (lf 59930162520133) (lf 59930162520133)) (node (lf 3539301) (lf 855785094202769428) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138823) (lf 835591) (lf 8560262110191096102934) (lf 1138823)) (node (lf 123705863954589) (lf 835670) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821732469624815622) (lf 8412697198885266473044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2039929) (lf 6494019600652427411464) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 15033491528) (lf 7305766425083811184672) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 1026915279752052780) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400632900) (lf 1103492968776024076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277079) (lf 6493929530858903093260) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 123155771719708) (lf 1044936279760633894) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 7084387493895012302902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761885) (lf 1103496268921569316) (lf 761885) (lf 761885)) (node (lf 3162439) (lf 8560199054298754662412) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539944263818) (lf 11543429164) (lf 1044943977549987910) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 981886981804605498) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400238713586335814) (lf 6493920521460625080328) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3506553) (lf 7969885233938512265236) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 981879282806915083) (lf 7305703371390492999706) (lf 1409392645)) (node (lf 2617548835) (lf 16644030584) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 125352782102614) (lf 57729796874309) (lf 57729796874309)) (node (lf 893021) (lf 882806691161735176) (lf 893021) (lf 893021))) (node (node (lf 1187979) (lf 125351037157387) (lf 8560289137286418513952) (lf 1187979)) (node (lf 103915460059301) (lf 1116987274044571692) (lf 103915460059301) (lf 103915460059301)) (node (lf 65427317923927) (lf 1103500665894404116) (lf 65427317923927) (lf 65427317923927)) (node (lf 3244321) (lf 7010483400919983849484) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 7822257242551085383708) (lf 8560081977201117233194) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 100061330079798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034212570) (lf 1103500667370799146) (lf 15034212570) (lf 15034212570)) (node (lf 3244369) (lf 7010456383720266088468) (lf 3244369) (lf 3244369))) (node (node (lf 103914654638235) (lf 835636) (lf 8191246185913173721150) (lf 103914654638235)) (node (lf 106115557171377) (lf 8043735284817523802176) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908945) (lf 7231799291609604079624) (lf 1908945) (lf 1908945)) (node (lf 3539327) (lf 6125039690877872898070) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 125351036878859) (lf 8191246166121964421146) (lf 1105927)) (node (lf 55528894275619) (lf 7084387488397454164012) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730061) (lf 134700107522068) (lf 5033730061) (lf 5033730061)) (node (lf 3285391) (lf 7969876220142187741192) (lf 3285391) (lf 3285391))) (node (node (lf 5436219409) (lf 15033417739) (lf 972878685588357156) (lf 5436219409)) (node (lf 4228243499) (lf 105557948629044) (lf 4228243499) (lf 4228243499)) (node (lf 12691900403601495457864) (lf 1103469879971020826) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309867) (lf 7969741114352389636108) (lf 3309867) (lf 3309867))) (node (node (lf 12416458901) (lf 123155771883548) (lf 7969849220534656024624) (lf 12416458901)) (node (lf 105016045559979) (lf 1117015865104990262) (lf 105016045559979) (lf 105016045559979)) (node (lf 1013431976714698912) (lf 1103496271069052996) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342681) (lf 7969732111551181389844) (lf 3342681) (lf 3342681))) (node (node (lf 8117414157133615939724) (lf 116560715481146) (lf 8560199085085080240196) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 1026943873228505152) (lf 13624729795) (lf 13624729795)) (node (lf 111830139851395718072385586) (lf 8559982879317617229832) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954848891969896476) (lf 7305658333195195957270) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 155659) (lf 1105992) (lf 8560145016600784257046) (lf 155659)) (node (lf 14966579355) (lf 835656) (lf 14966579355) (lf 14966579355)) (node (lf 125358554259588) (lf 125359358771272) (lf 125358554259588) (lf 125358554259588)) (node (lf 8523817079) (lf 8191093033839028895752) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 1026922976333217803) (lf 7010555469509138186272) (lf 352267)) (node (lf 88859811120685952352403462) (lf 123156845625388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 8191120071929467584550) (lf 10403094675)) (node (lf 12282388643) (lf 8456421428) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 1103500666699710496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 1044936278015803404) (lf 3440955) (lf 3440955))) (node (node (lf 85232590831888008332066826) (lf 1117015863360159772) (lf 999903583229689918) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8412670162993851039802) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304280612) (lf 828739306377019400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3285391) (lf 1044936278552674324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 16644104312) (lf 7010483408616565243930) (lf 1204363)) (node (lf 10805813393) (lf 125358956118106) (lf 10805813393) (lf 10805813393)) (node (lf 1630342) (lf 1117015867118256212) (lf 1630342) (lf 1630342)) (node (lf 1693419988130267224) (lf 7674611221371986198536) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 774704907278172292) (lf 136348502523976) (lf 7305793446681575456800) (lf 774704907278172292)) (node (lf 837764100167843978) (lf 8412697176895033917484) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400518164) (lf 1103509461450686476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195163) (lf 7969669056758351577100) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 85770363109404) (lf 7674728331454972461094) (lf 14295408787)) (node (lf 101717107957911) (lf 1008908583326662710) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 1103509463061299236) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 8191327223218675843084) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236565) (lf 11543560236) (lf 972891881070067792) (lf 18143888236565)) (node (lf 105565935550622) (lf 1026922978078392378) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375485) (lf 7969930269934786052116) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 891813891624452122) (lf 4630683653)) (node (lf 3422904355) (lf 94563771777068) (lf 3422904355) (lf 3422904355)) (node (lf 57729259970569) (lf 1026943874973335642) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810621) (lf 972878683709308936) (lf 1810621) (lf 1810621))) (node (node (lf 1302663) (lf 9060728918) (lf 7969759141945038684196) (lf 1302663)) (node (lf 97318390243469) (lf 123157516566580) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 1103469879702585366) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 7969714092754625363980) (lf 3195173) (lf 3195173))) (node (node (lf 819742003734659206) (lf 9150422815860589019164) (lf 1044936280029069354) (lf 819742003734659206)) (node (lf 12953526455) (lf 954863182332723254) (lf 12953526455) (lf 12953526455)) (node (lf 14967062686) (lf 134703329247300) (lf 14967062686) (lf 14967062686)) (node (lf 3391829) (lf 7969687075554907602964) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230805) (lf 105565330604086) (lf 8191291221909447508030) (lf 121506572230805)) (node (lf 869299194305118384) (lf 9150539929242110165056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15570960560) (lf 8191029983444245594120) (lf 15570960560) (lf 15570960560)) (node (lf 116557292929035) (lf 7305631311597431685142) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 581639) (lf 8456142859) (lf 8191327230915257237530) (lf 581639)) (node (lf 10773348923200854310916) (lf 8043618180232095678508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124504285802479684) (lf 1103463281693196296) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 3514795) (lf 7674737322161552801800) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 136347898544139) (lf 7969849213937586257956) (lf 14026940557)) (node (lf 35737416605713) (lf 1026926274868150324) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 134702523695130) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 8560054939110678544396) (lf 3211569) (lf 3211569))) (node (node (lf 14564139157) (lf 8043735265026314502172) (lf 7969876242132420296752) (lf 14564139157)) (node (lf 105015911276715) (lf 864793387868880954) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 1103509465208782916) (lf 6778806339) (lf 6778806339)) (node (lf 3490139) (lf 7231871355800711905300) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 136351925076026) (lf 8191327254005001420868) (lf 2214846491)) (node (lf 15235375299) (lf 1026926276613275712) (lf 15235375299) (lf 15235375299)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651)) (node (lf 123155772399644) (lf 7969759134248457289750) (lf 123155772399644) (lf 123155772399644))))) (node (node (node (node (lf 548883) (lf 14228217940) (lf 8191237156723686408214) (lf 548883)) (node (lf 8191210140627843104918) (lf 15034122324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56629748359235) (lf 1117018059967332424) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523800679) (lf 7010510420318724866056) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 954868679756480523) (lf 7969786161343779700768) (lf 1400971)) (node (lf 12215181446) (lf 954857684774584364) (lf 12215181446) (lf 12215181446)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 774704904660156444) (lf 7969786164642314584102) (lf 12013723795)) (node (lf 837769598262853778) (lf 119855223881780) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999920078253801626) (lf 1103478676735262756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309887) (lf 8560145011103226118156) (lf 3309887) (lf 3309887))) (node (node (lf 120407194837147) (lf 85770363519004) (lf 936856486981271620) (lf 120407194837147)) (node (lf 34638576148527) (lf 123157785264186) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474425541) (lf 7674476113383164837896) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424627) (lf 8560145015501272629268) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 94561490010123) (lf 7969714100451206758426) (lf 1597587)) (node (lf 123705863938193) (lf 1835110) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 1117009263874326612) (lf 40136939708425) (lf 40136939708425)) (node (lf 1121531563521933528) (lf 7010555456314998652936) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 647185) (lf 1026937272333533268) (lf 7674737335355692335136) (lf 647185)) (node (lf 24741897609229) (lf 123156845871148) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1103472078591655956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375389) (lf 7231817308207136849932) (lf 3375389) (lf 3375389))) (node (node (lf 14295408773) (lf 7822239228152575868956) (lf 8560181054193896308774) (lf 14295408773)) (node (lf 101717107859607) (lf 864791188845625398) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 5903633724897170210836) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 12482723892) (lf 1044953873154637912) (lf 18143888187405)) (node (lf 175926223028272) (lf 954868679756546112) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907236) (lf 8559955857719852957704) (lf 16644907236) (lf 16644907236)) (node (lf 3473789) (lf 8560289130689348747284) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 102258474123275) (lf 7969849208440028119066) (lf 11074084997)) (node (lf 15235063971) (lf 1116987273641361452) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 9150612001129799385178) (lf 57730333745161) (lf 57730333745161)) (node (lf 14093884496544902398014) (lf 7305766411889671651336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 1026940568519524363) (lf 7453277329477995986980) (lf 2214731789)) (node (lf 792728653582860428) (lf 864793387331960884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 134702523662358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 7674584201973245181964) (lf 3211559) (lf 3211559))) (node (node (lf 14563860629) (lf 864776896133988380) (lf 855785096081817648) (lf 14563860629)) (node (lf 136352328261814) (lf 954863185017077814) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 134705074077790) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 7010483405318030360596) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638229) (lf 119858981978166) (lf 8560289153779092930622) (lf 103914654638229)) (node (lf 869298094524989600) (lf 1026926274868330560) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 974931) (lf 6493947543058389352456) (lf 974931) (lf 974931)) (node (lf 10469212171) (lf 8560009908611962896406) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1630343) (lf 100061329932299) (lf 7674584212968361459744) (lf 1630343)) (node (lf 94569074278532) (lf 864785691287486508) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1103472077786349576) (lf 5436465223) (lf 5436465223)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 11879587985) (lf 102265050841116) (lf 8560172045895129923620) (lf 11879587985)) (node (lf 1369129474381430800) (lf 15032975412) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1794139) (lf 1103496268250480666) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 7305703363693911605260) (lf 3375413) (lf 3375413))) (node (node (lf 14564139145) (lf 954848891365916700) (lf 8191246178216592326704) (lf 14564139145)) (node (lf 855787295844221082) (lf 8412580091001303466042) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789635) (lf 1103496271471706186) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 8191102047635353419796) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 12885606464) (lf 8560199086184591867974) (lf 2080595991)) (node (lf 6778593349) (lf 123159530078280) (lf 6778593349) (lf 6778593349)) (node (lf 1859763) (lf 7305631303900850290696) (lf 1859763) (lf 1859763)) (node (lf 85770967498780) (lf 8191147084731138834454) (lf 85770967498780) (lf 85770967498780))))) (node (node (node (node (lf 1138821) (lf 1835019) (lf 8560181045397803286550) (lf 1138821)) (node (lf 1297071879269629968) (lf 14228111444) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56630687883331) (lf 123159530094676) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 116557292929096) (lf 891813892027105312) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 954857685848326188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 134702523580428) (lf 14698569875) (lf 14698569875)) (node (lf 3293461) (lf 7969660049559096819724) (lf 3293461) (lf 3293461))) (node (node (lf 7748434236364146507923) (lf 85766739230748) (lf 909828290939273254) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 15033417780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 761947) (lf 1103489671851704356) (lf 761947) (lf 761947)) (node (lf 3440961) (lf 8560172032700990390284) (lf 3440961) (lf 3440961))) (node (node (lf 120409073901723) (lf 102266124582956) (lf 909835988728627270) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 102263037804602) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099005867797004452) (lf 5682263782215928414216) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408249) (lf 7969876226739257507860) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 94567060275244) (lf 6494001596149522546714) (lf 872488965)) (node (lf 15101075617) (lf 136354743648356) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745223) (lf 119855223881814) (lf 57730333745223) (lf 57730333745223)) (node (lf 1040507) (lf 7674638242969750470664) (lf 1040507) (lf 1040507))) (node (node (lf 385055) (lf 1117009265149542484) (lf 7969930276531855818784) (lf 385055)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9002984002601856041108) (lf 1103486372243030036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3490077) (lf 7969687071156861091852) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 9150404801462079504412) (lf 8560262118987189125158) (lf 47832447049751)) (node (lf 105015642742935) (lf 8412580088802280210486) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 134702523826218) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391821) (lf 7674521155976508391444) (lf 3391821) (lf 3391821))) (node (node (lf 10478164980977407000588) (lf 704564) (lf 7969876249829001691198) (lf 10478164980977407000588)) (node (lf 106115691421857) (lf 1026926274868215872) (lf 106115691421857) (lf 106115691421857)) (node (lf 15168258218) (lf 6124994647185017716744) (lf 15168258218) (lf 15168258218)) (node (lf 3383707) (lf 7674539171474529533974) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 116553870114827) (lf 7674728324857902694426) (lf 13221601413)) (node (lf 12013887651) (lf 819749695013699628) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 136354475212902) (lf 14698504387) (lf 14698504387)) (node (lf 3195139) (lf 8560145008904202862600) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 125359358771211) (lf 882806693040783396) (lf 3288473609)) (node (lf 3288719403) (lf 981886979388424244) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 1103492969447112726) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411))) (node (node (lf 12416376969) (lf 864776898818342940) (lf 972878686393663536) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 100064014549046) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890896033) (lf 999903578733396030) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490135) (lf 7969714097152671875092) (lf 3490135) (lf 3490135))) (node (node (lf 121506572181645) (lf 136351656640566) (lf 8191246189211708604484) (lf 121506572181645)) (node (lf 13356277955) (lf 1008926176184057920) (lf 13356277955) (lf 13356277955)) (node (lf 1007667) (lf 7305604282303086018568) (lf 1007667) (lf 1007667)) (node (lf 837755296490422283) (lf 7969732112650693017622) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 9740205138888510980100) (lf 864793387331960843) (lf 7010510433512864399392) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 1008911881190506540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 3326217) (lf 8560226073697495678984) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 10469687324) (lf 8560181053094384680996) (lf 1204243)) (node (lf 12953460881) (lf 116554004594740) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 1103473178908606496) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3506485) (lf 8560081960708442816524) (lf 3506485) (lf 3506485))) (node (node (lf 972878684649324680) (lf 1116978477548617756) (lf 8191327243009885143088) (lf 972878684649324680)) (node (lf 12953559227) (lf 981886979388538938) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 7305703368091958116372) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 12885737536) (lf 8191327255104513048646) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 15033090120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 991349) (lf 8191075019440519381000) (lf 991349) (lf 991349)) (node (lf 85770362912779) (lf 936849887629803542) (lf 85770362912779) (lf 85770362912779)))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 7674701301061115166742) (lf 155653)) (node (lf 14966595743) (lf 14630469704) (lf 8191327260602071187536) (lf 14966595743)) (node (lf 125357547602052) (lf 1026940568519524424) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007269) (lf 7305649318299359805448) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 981886979388424203) (lf 8191102054232423186464) (lf 1138699)) (node (lf 10847144907794593103878) (lf 954857684640268332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206673) (lf 1103500665089097736) (lf 15101206673) (lf 15101206673)) (node (lf 3293453) (lf 5903624713299868942348) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 136349911810076) (lf 8191327236412815376420) (lf 1812127763)) (node (lf 3557187619) (lf 116556688949300) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 1103490771094913056) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522871) (lf 936849886958714892) (lf 3522871) (lf 3522871))) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 909831590682116158) (lf 50031738740763)) (node (lf 12684992669) (lf 954865381355978810) (lf 12684992669) (lf 12684992669)) (node (lf 59930430971973) (lf 6124949611188743929864) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359079) (lf 882806691967041556) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204359) (lf 1106022) (lf 8560289131788860375062) (lf 1204359)) (node (lf 12953329823) (lf 16643981398) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 9150566961834990714964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13872496543863466164312) (lf 7231889363602151653384) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 702640716170477700) (lf 15032975371) (lf 7674701306558673305632) (lf 702640716170477700)) (node (lf 11611234467) (lf 1116987273641639980) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400632852) (lf 1103496267310956556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293463) (lf 7231799293808627335180) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046450943836164) (lf 1026906483658752028) (lf 7969849215037097885734) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 837769591081353270) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 936838890701586468) (lf 15101305051) (lf 15101305051)) (node (lf 3211591) (lf 7969930265536739541004) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 119858310889516) (lf 936859785516154954) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 1026943872825851962) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1908841) (lf 828743704423596040) (lf 1908841) (lf 1908841)) (node (lf 3539321) (lf 8191246162823429537812) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 123156846141484) (lf 7453277323980437848090) (lf 2483134469)) (node (lf 2885984291) (lf 819749693805723692) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 136347495743574) (lf 44535120437257) (lf 44535120437257)) (node (lf 1711434936395595868) (lf 891813890416492552) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187975) (lf 9060532310) (lf 828753601907441700) (lf 1187975)) (node (lf 95119232770189) (lf 864791188308672564) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1103503964429336596) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 7231844329804901122060) (lf 3277089) (lf 3277089))) (node (node (lf 10671546515) (lf 837755298369716252) (lf 891813892698193962) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 123157516714038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 1103509463463952426) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260753) (lf 7231817312605183361044) (lf 3260753) (lf 3260753))) (node (node (lf 121506840682651) (lf 16643981364) (lf 8560181067388035842110) (lf 121506840682651)) (node (lf 106115557171361) (lf 1008922877649125440) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908913) (lf 7305586267904576503816) (lf 1908913) (lf 1908913)) (node (lf 1105931) (lf 6493974572352735019030) (lf 1105931) (lf 1105931)))) (node (node (node (lf 73735) (lf 9060532276) (lf 8560181047596826542106) (lf 73735)) (node (lf 55528894341157) (lf 837764093523214380) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383245) (lf 134700510175258) (lf 5436383245) (lf 5436383245)) (node (lf 3293443) (lf 8191237149027105013768) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1117018059967332363) (lf 1044936279626416164) (lf 9731940489)) (node (lf 4228243495) (lf 105558888153140) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248486510664) (lf 1103472078994309146) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3391789) (lf 8191102043237306908684) (lf 3391789) (lf 3391789))) (node (node (lf 14563942549) (lf 1026906483658915868) (lf 8560145030894435418160) (lf 14563942549)) (node (lf 105016045559963) (lf 123157517156406) (lf 105016045559963) (lf 105016045559963)) (node (lf 1013431976446263456) (lf 1103500669115629636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359067) (lf 8560027921910960783380) (lf 3359067) (lf 3359067))) (node (node (lf 8117414155484147122316) (lf 12482953274) (lf 7969930296323065118788) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 123158188048448) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 6051252706886319079432) (lf 2023669) (lf 2023669)) (node (lf 85770967367708) (lf 7674593214670058078230) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 286731) (lf 1138760) (lf 7305793441184017317910) (lf 286731)) (node (lf 12819095703) (lf 16643981384) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 15033221192) (lf 1630279) (lf 1630279)) (node (lf 8121147495) (lf 8560027915313891016712) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 1116994970222805003) (lf 7231916398394055458848) (lf 614411)) (node (lf 100066766635142) (lf 1026915279751938092) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107603027) (lf 1103464381473275916) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 774704903586414620) (lf 8560054953404329705510) (lf 12013707411)) (node (lf 12282388627) (lf 123159932780596) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1103473179177041956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 7305766414088694906892) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897477251082) (lf 123155772325916) (lf 1044939579503476798) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 9150539925943575281722) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678058756990325784612) (lf 7231754255613330292744) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3482023) (lf 7231979442191768993812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 16643981323) (lf 7231844337501482516506) (lf 1335435)) (node (lf 12953329821) (lf 136354072559706) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 123159530422356) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905775456441) (lf 7969759126551875895304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139275) (lf 136348770959432) (lf 7674728328156437577760) (lf 139275)) (node (lf 1417261) (lf 981879283612598316) (lf 1417261) (lf 1417261)) (node (lf 121510599237843) (lf 1103464382010146836) (lf 121510599237843) (lf 121510599237843)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 6863008536317934354460) (lf 8191237165519779430438) (lf 117108525670547)) (node (lf 105015777091751) (lf 8412553067204515938358) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 101166210785318) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 8560262104693537964044) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 136350985551916) (lf 999913478834339920) (lf 18143888236557)) (node (lf 105015844192414) (lf 1116994970223165498) (lf 105015844192414) (lf 105015844192414)) (node (lf 66527500738633) (lf 7674512142180183867400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391869) (lf 8560226080294565445652) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 936849887898239002) (lf 4630814725)) (node (lf 11208532131) (lf 981879282806980652) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 123159932878938) (lf 57730333810761) (lf 57730333810761)) (node (lf 16376365244) (lf 999900281473581064) (lf 16376365244) (lf 16376365244))) (node (node (lf 86871083401350) (lf 8456421387) (lf 828759099465662500) (lf 86871083401350)) (node (lf 103915728511117) (lf 1026920777309929524) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 6493992581253686394892) (lf 3227941) (lf 3227941))) (node (node (lf 10805764245) (lf 837755301054070812) (lf 8560145027595900534826) (lf 10805764245)) (node (lf 136902151184567) (lf 1008922876978036790) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212121) (lf 134703463465030) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 6051252713483388846100) (lf 3424597) (lf 3424597))) (node (node (lf 103914386186381) (lf 12214403126) (lf 8560226103384309628990) (lf 103914386186381)) (node (lf 869299194305118368) (lf 954868682575216704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 958515) (lf 8559964864919107715080) (lf 958515) (lf 958515)) (node (lf 9060401163) (lf 7674566193072293806102) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1122439) (lf 837769590141796363) (lf 7010501426313609642016) (lf 1122439)) (node (lf 10773348927598900822020) (lf 1008908582655574060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285399777292) (lf 1103464381204840456) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 10805715081) (lf 94568469331996) (lf 8560145024297365651492) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 116553870278708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 1103486372645683226) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 828759097855049740) (lf 3244337) (lf 3244337))) (node (node (lf 12416458889) (lf 1008922875233206300) (lf 8191237171017337569328) (lf 12416458889)) (node (lf 105015911211163) (lf 7822284280641524072506) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 1103496271203270726) (lf 6913024067) (lf 6913024067)) (node (lf 3539291) (lf 7305658332095684329492) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 12483280954) (lf 8560262135479863541828) (lf 2214846487)) (node (lf 1613893) (lf 105561572819008) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 828750301493461000) (lf 2023635) (lf 2023635)) (node (lf 123155771523083) (lf 7305703369191469744150) (lf 123155771523083) (lf 123155771523083))))) (node (node (node (node (lf 548899) (lf 1106006) (lf 7674737329858134196246) (lf 548899)) (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 125352782102600) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523800663) (lf 7231871349203642138632) (lf 8523800663) (lf 8523800663))) (node (node (lf 1663115) (lf 105558888153099) (lf 8560081971703559094304) (lf 1663115)) (node (lf 100066766635142) (lf 8043735273822407524396) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916739) (lf 1103473177566429196) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 855785095410728998) (lf 14161207443)) (node (lf 29140480991253) (lf 125359358771252) (lf 29140480991253) (lf 29140480991253)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 1116978477951549468) (lf 972885284000301124) (lf 102814874558611)) (node (lf 69823216705591) (lf 1026922976333447226) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 7969624018563054534664) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506547) (lf 7305793440084505690132) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 819749693805658123) (lf 8191075029336124031002) (lf 1597603)) (node (lf 123708011454621) (lf 16644833400) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 1117009264277127252) (lf 48933703852103) (lf 48933703852103)) (node (lf 1121531563521933496) (lf 7231916385199915925512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 90119) (lf 1026937269984591883) (lf 7969885240535582031904) (lf 90119)) (node (lf 26941055082509) (lf 1117015864433901612) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 1103473178103300116) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 7305604284502109274124) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670533) (lf 819740899860201500) (lf 7969930279830390702118) (lf 117108525670533)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 1103496269055787046) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244363) (lf 6051207677487115059220) (lf 3244363) (lf 3244363))) (node (node (lf 10477894764999764770828) (lf 12885426228) (lf 1044957171689521246) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 105558888218688) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859787) (lf 5682272789415183171592) (lf 1859787) (lf 1859787)) (node (lf 3506557) (lf 5903651740395191353366) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 8191210137324945391642) (lf 13221568645)) (node (lf 11476983971) (lf 94566456131628) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 1026940570264436826) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1720444884831944766) (lf 7674701293364533772296) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 3288473613) (lf 1026940571136852058) (lf 7674638258362913259556) (lf 3288473613)) (node (lf 846773498580123788) (lf 102259413696564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1777753) (lf 1103486372377247766) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 7969732107153134878732) (lf 3227943) (lf 3227943))) (node (node (lf 10805764233) (lf 8043645193033766928412) (lf 882806693846089776) (lf 10805764233)) (node (lf 1531963) (lf 123157516828726) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 134705745166440) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359063) (lf 7231844334202947633172) (lf 3359063) (lf 3359063))) (node (node (lf 103914654638221) (lf 15033876534) (lf 7453376426261984362564) (lf 103914654638221)) (node (lf 1597507) (lf 105559962075200) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 828747002958528520) (lf 974899) (lf 974899)) (node (lf 774704900767711243) (lf 7010501420816051503126) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1122313) (lf 981884780365135883) (lf 7969732118148251156512) (lf 1122313)) (node (lf 125355869642914) (lf 7822284272944942678060) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 738665113934135304) (lf 6376005711) (lf 6376005711)) (node (lf 3227913) (lf 8560199052099731406856) (lf 3227913) (lf 3227913))) (node (node (lf 14027071633) (lf 105563585773596) (lf 7674737337554715590692) (lf 14027071633)) (node (lf 106114751766673) (lf 125351037042740) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905947) (lf 1103500666297057306) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391797) (lf 7674638245168773726220) (lf 3391797) (lf 3391797))) (node (node (lf 828750302433935496) (lf 981870486714236956) (lf 8560181059691454447664) (lf 828750302433935496)) (node (lf 855787295844155546) (lf 864793389882146874) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789603) (lf 1103509466014089296) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 7674611227969055965204) (lf 3342687) (lf 3342687))) (node (node (lf 4228112411) (lf 119859653066816) (lf 7969930297422576746566) (lf 4228112411)) (node (lf 55531042054213) (lf 1026937269984591944) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728691) (lf 7453205256490795139080) (lf 1728691) (lf 1728691)) (node (lf 1116978478555529244) (lf 8560081966206000955414) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1204357) (lf 15301640199) (lf 7969930271034297679894) (lf 1204357)) (node (lf 1297071879269613584) (lf 14630469718) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 56630687948871) (lf 1026937269984608340) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986667575) (lf 7969741112153366380552) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743109) (lf 116553870278667) (lf 936849888300892192) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 9150539918246993887276) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 101164466003980) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 954848888547082268) (lf 936849888703545382) (lf 1220629)) (node (lf 1387172460461588500) (lf 125352782102580) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 1103490771363348516) (lf 6241869853) (lf 6241869853)) (node (lf 3522881) (lf 7674737324360576057356) (lf 3522881) (lf 3522881))) (node (node (lf 120409073868947) (lf 105564659515436) (lf 936857586492899398) (lf 120409073868947)) (node (lf 106115691405495) (lf 1008926175781404730) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099004218327990436) (lf 5903624711100845686792) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424633) (lf 8191237155624174780436) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 954857684640038923) (lf 828753601236353050) (lf 1409359877)) (node (lf 123708011454609) (lf 15301853284) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964745) (lf 125359358771286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007707) (lf 7969786148149640167432) (lf 1007707) (lf 1007707))) (node (node (lf 647199) (lf 116556688949259) (lf 8560226086891635212320) (lf 647199)) (node (lf 97318390292645) (lf 1026915281496997932) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522845) (lf 6051252709085342334988) (lf 3522845) (lf 3522845))) (node (node (lf 10256632915856606773254) (lf 819740902544556060) (lf 828759099868315690) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 864791190858891318) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913148743045081579550) (lf 1103489672254357546) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457357) (lf 7969669061156398088212) (lf 3457357) (lf 3457357))) (node (node (lf 10478164982626875768844) (lf 14630469684) (lf 8560172060188781084734) (lf 10478164982626875768844)) (node (lf 106115691389105) (lf 1116998268757803072) (lf 106115691389105) (lf 106115691389105)) (node (lf 893029) (lf 6493929528659879837704) (lf 893029) (lf 893029)) (node (lf 3408255) (lf 7969687076654419230742) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 9060401204) (lf 8560172040397571784730) (lf 11074183301)) (node (lf 15235113123) (lf 7822239236948668891180) (lf 15235113123) (lf 15235113123)) (node (lf 119860392116362) (lf 15033417830) (lf 119860392116362) (lf 119860392116362)) (node (lf 3227907) (lf 7305793433487435923464) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 15033491558) (lf 891813892295540772) (lf 5435957257)) (node (lf 3288719399) (lf 123157785034804) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 1103500666028621846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 7010510422517748121612) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 954848888547246108) (lf 999900284157935664) (lf 14563860617)) (node (lf 11585104751532957909018) (lf 1008926175512969270) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622460577) (lf 1103490773510832196) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178841) (lf 7010501419716539875348) (lf 3178841) (lf 3178841))) (node (node (lf 6936696433977169445004) (lf 12214845494) (lf 8560181070686570725444) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 8412697187890150195264) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 7453178234893030866952) (lf 811091) (lf 811091)) (node (lf 864776894657298443) (lf 8191093041535610290198) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1188989884648439812) (lf 102263641669690) (lf 7231871362397781671968) (lf 1188989884648439812)) (node (lf 125355869642884) (lf 8412580083304722071596) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 1103486371437723656) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 8191327221019652587528) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 119857237147676) (lf 8560199067492894195748) (lf 1543675923)) (node (lf 105564995944592) (lf 981901273039798324) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825607806998102042) (lf 1103475377931894816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522869) (lf 855785093665898508) (lf 3522869) (lf 3522869))) (node (node (lf 972878685320429704) (lf 85770363387932) (lf 8560262124484747264048) (lf 972878685320429704)) (node (lf 12685107373) (lf 123157785149498) (lf 12685107373) (lf 12685107373)) (node (lf 59930430972003) (lf 5534653800828964536328) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424613) (lf 7674638249566820237332) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 136352327729216) (lf 8560262136579375169606) (lf 6375858207)) (node (lf 125908377182403) (lf 125351037157448) (lf 125908377182403) (lf 125908377182403)) (node (lf 958565) (lf 8560009900915381501960) (lf 958565) (lf 958565)) (node (lf 11543085067) (lf 972878684648833046) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 7969849206241004863510) (lf 286725)) (node (lf 10671579287) (lf 1835080) (lf 8560262142076933308496) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1117012562409111624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 7453223270889304653832) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 123157785034759) (lf 7305676353091263610912) (lf 106507)) (node (lf 10847144912192639614982) (lf 94563771940908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15034097808) (lf 1103503963624030216) (lf 15034097808) (lf 15034097808)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 10470015004) (lf 8560262117887677497380) (lf 5570224147)) (node (lf 3959873587) (lf 119852807929908) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 1103492970118201376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 972878683977744396) (lf 3359035) (lf 3359035))) (node (node (lf 50031738707987) (lf 1026943870812586012) (lf 936853188446388286) (lf 50031738707987)) (node (lf 864795044787617948) (lf 8043735281518988918842) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 57731139018789) (lf 6272523563778688778248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457383) (lf 891813891221798932) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 835595) (lf 6051252716781923729434) (lf 1335431)) (node (lf 15100813471) (lf 1032278) (lf 15100813471) (lf 15100813471)) (node (lf 13356253318) (lf 981901275455766612) (lf 13356253318) (lf 13356253318)) (node (lf 1693419988264583272) (lf 7305676339897124077576) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 774698310208405636) (lf 125353386082376) (lf 7969849211738563002400) (lf 774698310208405636)) (node (lf 12550774955) (lf 94566456410156) (lf 12550774955) (lf 12550774955)) (node (lf 102762974708232082422267924) (lf 1103500665357533196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326231) (lf 7305586270103599759372) (lf 3326231) (lf 3326231))) (node (node (lf 10182981059645083369476) (lf 85768752496668) (lf 8191210143922015158310) (lf 10182981059645083369476)) (node (lf 105015777091763) (lf 7822257256844736544822) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 1103500666968145956) (lf 14832853205) (lf 14832853205)) (node (lf 3227975) (lf 8191291194421656813580) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539877081226) (lf 15033794604) (lf 972888582535184458) (lf 8043618172539877081226)) (node (lf 105565935583414) (lf 1117015865373425722) (lf 105565935583414) (lf 105565935583414)) (node (lf 66527500755045) (lf 7010429355525432049672) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 123156845395979) (lf 855785094605422618) (lf 4630618117)) (node (lf 2886000675) (lf 94562832252972) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 8456552534) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007261) (lf 909828288926007304) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 136348502523990) (lf 7969741127546529169444) (lf 1302673)) (node (lf 103915460059277) (lf 100060390408244) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1103509461987557396) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 7305631306099873546252) (lf 3293473) (lf 3293473))) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 972878685991010346) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1026920777310076982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373598) (lf 1103489672657010736) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342673) (lf 7305604288900155785236) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 1032244) (lf 7969903271426765963326) (lf 86322065875085)) (node (lf 106115557105825) (lf 8412670166292385923136) (lf 106115557105825) (lf 106115557105825)) (node (lf 1712305) (lf 7674521149379438624776) (lf 1712305) (lf 1712305)) (node (lf 100064618266635) (lf 7010483406417541988374) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 188423) (lf 136347495333899) (lf 7969930273233320935450) (lf 188423)) (node (lf 55528894275589) (lf 7822257251347178405932) (lf 55528894275589) (lf 55528894275589)) (node (lf 6241787917) (lf 1103458883646619656) (lf 6241787917) (lf 6241787917)) (node (lf 3318163) (lf 8560172030501967134728) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 125352782102539) (lf 7231979450987862016036) (lf 10805715085)) (node (lf 1450033) (lf 981890277923356724) (lf 1450033) (lf 1450033)) (node (lf 1549304248486494280) (lf 1103473178505953306) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3457325) (lf 828755799320117260) (lf 3457325) (lf 3457325))) (node (node (lf 12416360585) (lf 1116978477548503068) (lf 7305793455477668479024) (lf 12416360585)) (node (lf 103916399648939) (lf 1026920779055136822) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013430876934635680) (lf 972885279906660420) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391835) (lf 828753600833699860) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615890572) (lf 15033909306) (lf 8191291225207982391364) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 1117015865776078912) (lf 15235342531) (lf 15235342531)) (node (lf 2007251) (lf 6125039683181291503624) (lf 2007251) (lf 2007251)) (node (lf 85767678558219) (lf 7969741119849947774998) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 7674728322658879438870) (lf 548875)) (node (lf 14966579351) (lf 1032264) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 136354475212872) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121147479) (lf 6494001586253917896712) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 102263037575179) (lf 7305703374689027883040) (lf 1155211)) (node (lf 11208507526) (lf 1116987273641525292) (lf 11208507526) (lf 11208507526)) (node (lf 6107619411) (lf 1103466580496564236) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 828743704692031500) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 828759099599880230) (lf 14161191059)) (node (lf 12550824099) (lf 1026940568519524404) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867210) (lf 1103475378200330276) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522875) (lf 7969849200743446724620) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 891820490707484740) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 954865384040333370) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076771388835266596) (lf 7305541231908302716936) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359091) (lf 7305766418486741418004) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 1106046) (lf 7305631313796454940698) (lf 1597579)) (node (lf 15100813469) (lf 14630764634) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 9150611997831264501844) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905775325369) (lf 8560054936911655288840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253969) (lf 9060728904) (lf 7969876233336327274528) (lf 253969)) (node (lf 26941055131685) (lf 981879285223211052) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1103466581033435156) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 828747003226963980) (lf 3277083) (lf 3277083))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 7674737338654227218470) (lf 10537312389)) (node (lf 105015777091735) (lf 837769593094619190) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 134702523793446) (lf 14832803997) (lf 14832803997)) (node (lf 3424585) (lf 8560289126291302236172) (lf 3424585) (lf 3424585))) (node (node (lf 51129505521691) (lf 11543756844) (lf 1044949475108126800) (lf 51129505521691)) (node (lf 1581121) (lf 102263037935674) (lf 1581121) (lf 1581121)) (node (lf 1621361843598295112) (lf 7969660047360073564168) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3416479) (lf 8191327227616722354196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 94566456066059) (lf 999900282681540634) (lf 9463472261)) (node (lf 11476967587) (lf 123156845461548) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1117015867520909402) (lf 48933703852041) (lf 48933703852041)) (node (lf 1720444884832141406) (lf 1044936277747367944) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1187857) (lf 123159932780555) (lf 7231916400593078714404) (lf 1187857)) (node (lf 103915460010125) (lf 100062403674164) (lf 103915460010125) (lf 103915460010125)) (node (lf 65427317907479) (lf 1103473178237517846) (lf 65427317907479) (lf 65427317907479)) (node (lf 3309861) (lf 828752500785184780) (lf 3309861) (lf 3309861))) (node (node (lf 10134659209) (lf 864776895194464284) (lf 7674737340853250474026) (lf 10134659209)) (node (lf 16711622839) (lf 8412670160794827784246) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212113) (lf 134704134553680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473749) (lf 6125039689778361270292) (lf 3473749) (lf 3473749))) (node (node (lf 121506572230797) (lf 116560447045686) (lf 8191327250706466537534) (lf 121506572230797)) (node (lf 869299194305052832) (lf 981890277923536960) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1007735) (lf 5903651732698609958920) (lf 1007735) (lf 1007735)) (node (lf 15033491467) (lf 7969714098252183502870) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 1237127) (lf 100064618414134) (lf 7231862355198526914592) (lf 1237127)) (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285802430476) (lf 1103466580228128776) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 10469408796) (lf 7305793448880598712356) (lf 11879456905)) (node (lf 1369121227842879504) (lf 5771952180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950553) (lf 1103489671180615706) (lf 16711950553) (lf 16711950553)) (node (lf 3260721) (lf 7010555458514021908492) (lf 3260721) (lf 3260721))) (node (node (lf 14563942537) (lf 8412670146501176623132) (lf 7674737344151785357360) (lf 14563942537)) (node (lf 102816351084699) (lf 864793388808405050) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024035) (lf 1103500669249847366) (lf 6913024035) (lf 6913024035)) (node (lf 3211615) (lf 7674593213570546450452) (lf 3211615) (lf 3211615))) (node (node (lf 4228128799) (lf 12885491776) (lf 8560289157077627813956) (lf 4228128799)) (node (lf 4899512387) (lf 1116998269160849472) (lf 4899512387) (lf 4899512387)) (node (lf 2023603) (lf 7010483398720960593928) (lf 2023603) (lf 2023603)) (node (lf 1026906483658555403) (lf 7674638250666331865110) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469643) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 14227914836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 8456552520) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 123158187737099) (lf 855785095008075808) (lf 1155085)) (node (lf 1400875) (lf 1008922876306948140) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1103475376589717516) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 774704906270769180) (lf 882806693175001126) (lf 12013756563)) (node (lf 1387172460461703204) (lf 15033221172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810525) (lf 101166076616740) (lf 1810525) (lf 1810525)) (node (lf 3375425) (lf 7674728317161321299980) (lf 3375425) (lf 3375425))) (node (node (lf 120407060603027) (lf 11543150636) (lf 999906881764573252) (lf 120407060603027)) (node (lf 69823216705583) (lf 102261427191866) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 8559919828922833928200) (lf 128108474179749) (lf 128108474179749)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 7010501423015074758682) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 1835134) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874311) (lf 123159932780630) (lf 57729796874311) (lf 57729796874311)) (node (lf 1121531563521802424) (lf 7305703361494888349704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253963) (lf 116557293076564) (lf 8191246169420499304480) (lf 253963)) (node (lf 59926672416805) (lf 123156846067756) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 1103475377126588436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 7453178237092054122508) (lf 3440925) (lf 3440925))) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 8560226090190170095654) (lf 954848892909928580)) (node (lf 135802102669463) (lf 864791189785149494) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 1103500667102363686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260747) (lf 7231799298206673846292) (lf 3260747) (lf 3260747))) (node (node (lf 10478164982626875818004) (lf 589876) (lf 7305793463174249873470) (lf 10478164982626875818004)) (node (lf 106115691421881) (lf 981890277923422272) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859755) (lf 5903633718300100444168) (lf 1859755) (lf 1859755)) (node (lf 3539325) (lf 7010456384819777716246) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 9060286516) (lf 8560145018799807512602) (lf 10000375941)) (node (lf 12013854883) (lf 6863008545114027376684) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1117012562812010586) (lf 1663051) (lf 1663051)) (node (lf 3162371) (lf 7969849198544423469064) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 7969786163542802956324) (lf 5435957261)) (node (lf 846771849111306380) (lf 954865381221548084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603593) (lf 1103489670912180246) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 8560027917512914272268) (lf 3260711) (lf 3260711))) (node (node (lf 12416458903) (lf 8412580074508629049372) (lf 891813893100847152) (lf 12416458903)) (node (lf 34638576115755) (lf 1026920777310191670) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961617) (lf 1103489673596534846) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408215) (lf 7305631310497920057364) (lf 3408215) (lf 3408215))) (node (node (lf 121506840682637) (lf 125356540198966) (lf 7674737355146901635140) (lf 121506840682637)) (node (lf 4765294659) (lf 1116998268757917760) (lf 4765294659) (lf 4765294659)) (node (lf 1007715) (lf 7010456377123196321800) (lf 1007715) (lf 1007715)) (node (lf 85765396856843) (lf 7305649325995941199894) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1188959098322862084) (lf 123157516566539) (lf 6494001599448057430048) (lf 1188959098322862084)) (node (lf 1026915284114751620) (lf 864785692227010604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 7969930263337716285448) (lf 3260681) (lf 3260681))) (node (node (lf 14027202705) (lf 10469572636) (lf 7969885242734605287460) (lf 14027202705)) (node (lf 12953460909) (lf 136347495497780) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1103509462390210586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 7969786150348663422988) (lf 3424565) (lf 3424565))) (node (node (lf 972865490509791368) (lf 123155771998236) (lf 7969930285327948841008) (lf 972865490509791368)) (node (lf 846779546229620890) (lf 954865381221662778) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 1103509466550960216) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 8191120062033862934548) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 15033958464) (lf 8191291226307494019142) (lf 6375596059)) (node (lf 46734143692805) (lf 1117009263874179144) (lf 46734143692805) (lf 46734143692805)) (node (lf 1108019663920054450) (lf 7674566185375712411656) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 1116978477548142603) (lf 882806692101259286) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 8560226081394077073430) (lf 1335429)) (node (lf 10805829789) (lf 1835094) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 116556688965716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130743) (lf 8191102041038283653128) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 9060401224) (lf 972878685319921696) (lf 95118293082253)) (node (lf 10994520702001000833034) (lf 954857687458938924) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1744981) (lf 1103489670241091596) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 46732801122323) (lf 85767678754844) (lf 972878685722574886) (lf 46732801122323)) (node (lf 1499191) (lf 8456552500) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 891802894427799588) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 7969885229540465754124) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 11543314476) (lf 972886383511928902) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 8412697184591615311930) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099005867796758692) (lf 6051198663690790535176) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3449251) (lf 8560172037099036901396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 94567060389932) (lf 7010510430214329516058) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 16643981414) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259986953) (lf 136354475212886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007675) (lf 8560081958509419560968) (lf 1007675) (lf 1007675))) (node (node (lf 647215) (lf 15033491542) (lf 8191327234213792120864) (lf 647215)) (node (lf 103915728511147) (lf 1116987273641771052) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834291348) (lf 1103490770289606676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178785) (lf 6493974566855176880140) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044682629126) (lf 7084387479601361141788) (lf 7305703380186586021930) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 864791192469504054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357382577569822) (lf 1103490771766001706) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490125) (lf 6125012668180596998164) (lf 3490125) (lf 3490125))) (node (node (lf 88521223397525) (lf 1835060) (lf 7674737351848366751806) (lf 88521223397525)) (node (lf 106115691389089) (lf 105561572573248) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693613) (lf 828744803935240200) (lf 7315693613) (lf 7315693613)) (node (lf 3441023) (lf 8191048005539336503318) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 5771788299) (lf 7674737332057157451802) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436432453) (lf 136354475262072) (lf 5436432453) (lf 5436432453)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 136354475335800) (lf 909828290805055524) (lf 3288604689)) (node (lf 4228259887) (lf 1026922976333217844) (lf 4228259887) (lf 4228259887)) (node (lf 1549287205854937160) (lf 1103503964563554326) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3244331) (lf 7231871351402665394188) (lf 3244331) (lf 3244331))) (node (node (lf 14564139159) (lf 85767678918684) (lf 1044936280431722544) (lf 14564139159)) (node (lf 11585104751532957843482) (lf 1026943872557416502) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1013431976714764496) (lf 891820486613844036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227993) (lf 7305649324896429572116) (lf 3227993) (lf 3227993))) (node (node (lf 8117288054694580748428) (lf 105565599039546) (lf 7674755369545411149892) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 7674539163777948139528) (lf 811059) (lf 811059)) (node (lf 85770967253020) (lf 828753600967917590) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1188989885118226438) (lf 102259413696523) (lf 7305658338692754096160) (lf 1188989885118226438)) (node (lf 1368103) (lf 864785693300752428) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1103489669972656136) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 8560262102494514708488) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 15033663516) (lf 7969930278730879074340) (lf 1812111379)) (node (lf 1466419) (lf 123159530078260) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 134702523744288) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359031) (lf 882806691430170636) (lf 3359031) (lf 3359031))) (node (node (lf 972878685320413320) (lf 1008926173768138780) (lf 8560289146082511536176) (lf 972878685320413320)) (node (lf 12685107357) (lf 1026922976333332538) (lf 12685107357) (lf 12685107357)) (node (lf 57731139264581) (lf 5682227753418909384712) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457381) (lf 7969786154746709934100) (lf 3457381) (lf 3457381))) (node (node (lf 10805829787) (lf 12885934144) (lf 8560289158177139441734) (lf 10805829787)) (node (lf 125908377182341) (lf 6845808712) (lf 125908377182341) (lf 125908377182341)) (node (lf 958549) (lf 6272631650169745866760) (lf 958549) (lf 958549)) (node (lf 1105972) (lf 1044936278686892054) (lf 1105972) (lf 1105972)))))))
set_option maxRecDepth 524288 in
private def p37896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b41e9428d80ca0304032868b0f2e1a84146813ca6e30ab4177536f8762085a9b6c3210cc54dae3918670a6d301c421553678dc6086a144c28901814abe17092aea6cb03dc9b147338f521cca9b1c09301994d8617c80cca6bf018420252e181824b8409f535d80e203329acc1f501124d629a8c06526a14d6e19092bca6b304141908142a6af4c1c36f465f81b611dc32f535581b611ec2d0865e80f70304345930700f54d4e2ae8486a6a3002403c46918d2203029a7c065027d4d361d782fca6970e2c10b428d863e0a3232fc43f00ca197a343c687018109f613e82848e231c4406047918f5e1e442f15349871a27229a3c3db0966100a9a2c065007e01da9a1c2f7079d4d0698386eca67f036416e92bca5db0194020844b00f14b7e1d882f2a57b019496f87730db20a0c008800725794b7e03286790d4a4bb2144d2df05111c46346878b0e214b1e06092c704354cf615682fca6774b8c356472d8e2a1cb299cc059058a4cde12782728d131a2406052cd86b203049668188a46b030424192350d0d4cd607482fca6674c2410b533185ee0b5296ac24d25a94cbe03280d1013601e4996d3070d014cae082813c85370d6414d52a580e24a92994c08b05354c562fd9314a64f0e341d9532583f607e4946835d26471ef4384c7af0e114c8603280d903da085c09e86e3a5c61b0a370c78b0dc11a1637187730d094c7e07482cb05f94bde04780e905964bda98ec79d0e354c6e3b98664a633189c98bc6450f361ebc3d6466b8cd61d4298ac60b0c4d49ee3de87678f5e1d9a383d27b0e0d1e763cf879c8d1f1a3c060474b8f5e1d2a989c60106060c62988c303062d4c3e10483aca61b169c911530b860e0e541ae47b98f761ee494646958d2a1ea4339466781ca199a982c60106064c12965c29d0dbb030496586dc8db71e9c36d46d58f2e1b52984c6c3260f1e5c33a52ff80d24bfa0a1c06701824b840a15305862e49cc1ae53038f761c1a974c601062e4a2c31340a7811e029a33fd2e90cfd4c0636e92e9a5d20bba97fc03d00ed4bf63d4867ea5574aac17752258bc61914912878e8ca719bc32952fb8bf619bc94652f98b164ace2f192b30ef14bde02c80a2a5df022c034824725de0a7436992f58f521b7296fd2df0da94b7611a83d28da301a49774667811e013c05146598da21b6432c86670ce21cac96e47278d16030232fc0c10d0e1a2c32c865f0ce21c9c96ed2dd00f54bce3cb8726a5e31bc417752ef848e0a12976c077000a04f2975c053246d0bb604d82ed0cfe4ba63d486eaa5cf025406652e5a5c20302331c66301814b8e3cb86a0a5c31a8496fc7970d15198e331868c8de3199c37852dd8012108234ec7a70d394b6e03392c2a5b3019c01f80d925af01dc954c0c1255219c296ac071065a0a32351c78b0d5d198e33186a302794b4e04780a4a5734ae436852d183e604f2967c7a70da11aae3d486aa8e471e9c39152cd8d564b2e3d48688a5930f041d447378d5e1e2c39b52c7a5521afa0d1c09103454b1606382fca5870304343865925831afc10c52bf8d461e2c36b52bd827a01dc95dc69d25731e9c33852b78d824ad63d48694a5671eec3c752b18cce1b6213ec6d90182199c347427584ea007c13e41a78122069a957c2470505069e08881a6a55b0bb4955c0c10dd24aa63d38686a54f031c1d652a5849a0a32951c5330ac54a863078aa6a53f182c328929da436189294dc021253300d4139529780aa48b294ac6510cdf1ee433787ab8f56191290ec091034d1c16305921c8cdb19b43825273a4e61c1a12cc25704b217da949c4ed0c060d4431b466b8cd61e8a948c6070c994a3e30685ab0c4906de0c181b6a51b182c93b526ba4d61c1a945c79b0deb1ebc37a46698f3a19a438d83b2a5130b9c1d9528781ea08fa942c6190832134a941c21107514a0630f8603069a18da93fd23d006d49f630b8652a4f719bc38b83b4a4f30ed419287170dff1eec37f52778c76194a37bc6f7076a19a438d52758f7249ce3dd86f2a4e30c6491fc645247e1bda314c5fb0c511e4e3c985e2a4df1adc3a6c79f0e991d963b287bb0d6549b63dd8764a4d71eec3cc526981e60bf2933c2350acd4996334870306491d2626987490eab1eec3aa52638d6e49863cf86f6a4bf0bec066525d870619322ccc6050b31496e30b838f064549662ff84d70916128a92bc01d0066100a92ac251049e0dda929c24f05860aaa928c3e308b9493e9278e77086e39b2927d2471cf610ec735524d85de1b443d386e8a4970df41bb524987021932923c44d086a39c2000c009000a00042398435098e107c09f92458e52490e3c586a2a48319143be923f8f3e1ec291ec25104a617da213c073084d48ee1028544a4730314065823e8c73180c31c408380da03bc041523780da020a91ac7a70e81117604a845ca467156c32652318a9e1932917c09507ba1172214c07307b610a2916c06d01e2020a915c64507661eb43d78718a4530e1432652278c8a1d94912c7bb0f55488e2fd86270b1648863cd877b8f5e1dea90fc6450dce1e343d9521d8c4e194490dc79924331eec3dc52178232068290ac5fb0c2218a2909c495092e00da908c5fb0c52175418b520f8c7e0c1c1c5835a852b095414a520d97a2136c5dc520b96aa136c5a246258bf6189222ac41908a9) (ReplayFast.packedGroup 6 0xa12a14c32126564afc141542783ae4b4aa12c3e108050f1e1e3864ca84716842105421898a04faa0fd25504f15076121934525720a0aa0dc1ad042d506623a8686a82f0f0c3265415889e01e4a09c67b0e8e120aa08c057014d4b0634e92c0a81f15c42cc53ff87520eac1bf93fea6f701bc9bd540d8ad2163aa05c0f32466121aa04c01925a5501e1ac82e30d521b6ca0180110541501602b92d2a7ef03a402c93f6a8070d640fa8188a8030eac9ffc30906ed4ff61c282d6a7f70e7c06653f9842224fa9fbc2cb014d1b36122829d0d9a09aa9fac3d7083d4fce084814aa7e3018420153efa5fa1b029f6c3e1080d4fae28f8644a7d30a1400a8420a7cf15c42dd53e5a56a04929f1c6a903151a161598684a7c300ec03b53df86060d6a9eec7950e7a11b29edd31124e60d6a9ecc31f07494d1e02f9346a7af01bc10680cc8cc304fc9218660a7ab031c1d453d3859e19329e8c3db08054f3e01a8404a79b180c32653cb827e1a7434953c9894204929e3c1a9026d4f1603980cca78704fc99d818aa78308442a253bf842203329dec02704e54e26158803b27114eee02c92d2a773199437953b7809e4b4a97dc2b125f54ed613982530b754ece02c80e7059e4ec60ea80a2a75f49042c753ad81ce029a97dc2db25f54eae0ed864ca753165c20353a781d6121a9d2c0eb25a54e8e04d868127434c1c03b539f81d6029a9c7c3db080d4e2614e9383a6ae01da342c045048a026c342829ca6b319149aac71d07690f861f083df0bed4d3e15680a2a67f01dc997d2bb25a14c960ea81d70c994c2e0d492d2a60b1bfc379530185b60abc12292fba6020a72366c6cd0dbd0bb606a8045056a0bb2977c3b1271d4b7e07a84868daf12341f884a28cff19fc04d40a580ae07440524347a55e1b5c92192d0867f0cfc2f78346851b01c4146439b83fa0e6a96dc1f725b50bb604382ec84fb01a413e428980d20a22329c63b0ca5197e046865ea5b30b749aa529f83e64c9232cc06b0cb149f60f692d8a49f0b8c9c4429b81160a6a923c4750905483616f92de8f770b949ac47b78c764bea3dac087265d1c1631d87048f67169492747afa41a2f9a3d6c1ed27051ea60f6934e8f4f07b499f479f85c24bba3cbc63f26091e4e31f930a8f1b0174139478b8c764a7a3c4c63b24f91e1e227924680ef019403b407d80ca01f203cc06500f101fe032807e89fb18f427e458d8bfa16322c7c5fd0b1d06260448188850701a4141429d81160a720c5c0890315063e044818e884701ac211442180d6108204dc0870135107e035841e884b01ac212418d81120632143c069050d0a2e034828a850b01a4142413f80ce04fa0a0c067028104f6033813c8637180418d43198c020c6218ec6010639129e2ff84a6895717fc25544a98bfe12a2252c5ff09490c5e30083168543022c1504459811a1162313c5fb0c4d193e31d864e86b718fc1ad44fb8c7a13ea27cc63d09f10d8631f836086bf18fc1af435d8c7e0d72315c5fb0c55128e2ff84a28ca318ec32846558c76195214fc08b053d16462fe85908b1317f42c4458b8bfa162a3bec79f0f251d663cf87588e5f1e7c39747038f3e1c0a3bbc79f0ef91d7e3d787ac8e771ebc39d46e58f5e1b9235ac7af0d6919763cb865c8e3f1e5c3af46cd8f2e1b3234bc7970d2d1a1e3d386868caf1e9c32b471d8e3e1c72387c71f0e1d1bf638f86fc8d7b1c7c35e476b8eee1daa3adc7770eb51d463bb87508e7f1ddc39f46bb8eee1aea3c2c78d0f0d1cf63c6873c8e631e34398477f8f1a1dfa332c7bb0cc91dd63dd87848e2b1c543c447738e2a1dd23b1c7150ec51d1e38a87468d9f1dcc36747618f161d82362c78b0d89196e3d4865a8e431ea439046cb8f521b2a322c7b70c891ec63da86448f5b1eb432247958f6619123c7c7b10c89178e3ca85e28ccb1e3c2f140178cca005a330c661002d197632e80168cb7196c00b46578cae005a999c0d900ca4cca957c069255d4b46082806725a14e560f59394a623180498852538126494a055c08f0155166e302859a852301c4148428f80e20a3a149c07105250aae04982aa8c67180c31944b98c0e12e20a5c06f0295028e04780a28153023c054459f8c0a167a2cec6050b3912fe30384be8977181c25d44b78c0e12da25ec607097918d630186348c6f180c31b52178122485a0d0c0910341067e048819e834b02440d2442b80e610aa9cec3e3084d4e6e0298082a73303c4975429580e20a5297fc0df03d606ac97f86758cea1e5c9cbc6c304314cce9998076a72b022407f81ab031115de2bb80368dcf1e34373539381b64bfa0efc38105a107760ef864b03b91c4616f80df0e214e2604581f506b24e240c45391809e039491b46a181120d6417282470d414e3e0fa932b0dc6085a350c2a10dbe1e5c350932b83ea01a4190932aa71b155491d471187620bc2052c08f01ce02921cdc5370a6a1c441cd538b840a152a9c4c6af05414e1e2a99385840a1522370c37d06e91abe37086ae8e271dcc389531b8c960f2a39cc7150e711aa63d386a88db3005c98d86d8a70703f409e5381806610229bfc091041624fa9bec10b006d4dee10080cca6f300d42045377849a09e29bac14702354dce063854a8d1b1b7415040c18d1a030249fc0f7019924b6496838f127d1a663c586988d17)) (q (ReplayFast.packedGroup 6 0xbf2adec37b079d56ee294864cab73552498955b78032009c13c55b5818a121aad9c0292b63141422e553f8c9254fa9a8c6770e5210e49a8841eab5f0b7413e46598cb20a12ad6c3092b570df41b955a98a52079aad3c3d7085e107aad2c52f096d568e0108029005e00d490984ba8a13142490e55a189ee063aacfc08b011238ac1b68ddeab3b0fac2fb559b822a052aaccc1f3020a06ac9e1559787fe01742ce559583925302a6ac37b29a93d8e037806d047605da79acf5f1ec6131c79a559380e20a3c01680ccab231e6c3bd85888ecb1d940dc558f86f61932ac6c60d0c4911ae2e0846aab17125420254b98e9e1d4c3bf86fd297156262ef831aaa9b174c2ea954ca867124c2aa855d0a2250cca52558784064d8aac2c60b0c49560ea0881e0a4a7494c9f354b38b36166403094b288df170404c87950e7a11baac0c1bd24de12a29c0c01d270155fe1c783b4aafb13aca52557b80b602aa91fc601247d55e6708911708664462abbc78f24c20c5aabac4ed0c6d4ae695c8078a297452c78582b122bd55ce22f91169dcf0ad47735571812a024c2f585baaadf13bc31b556d8f564864327556b84760f4a2f1c5e30ea2128aab4c51f28c1559e1c195658c0e50b2ab1c09501264f9aab0c09905713d067a88f41035a3a3a425c0950126212aaafc6fd0f4a18a2425c5bd27ce212aaaec08f0036024c016827905ad556e047809305a955662c595578efe1be2aaac3010631551e1c1808f0122551aaa9c5250c9952eea5d8644aaa30eb41e7523fa47e4c42aa7c79b0dea4c42aa3c52d046a078a799c0950122149caa34f319e623a040d68f32aa9b1294aa5c3192a931bf43a9554789261452aa0c01b005a09ca7a9cf532a815516047809305ad550e2998788aa830e04047801b012600b4924953f8e260b5aa9ec7950efe1622a96c2d72663006c01682789ea7192c047809326613b0e31f875e9d633b0c758466d8c2219b2761d52d1ea606c4761553ba4ca1efa758ceb120553d0e37e8f428cdb0c94314866d0f4954e61819270aa6f08b41e65535811e0244296822f03c549e63088307071649e275cc1b303563ae2a99c77d0f7d1d363a6878eaa6352a4251552f8c960f4a7a1c7a50c4d3ac67a181b31d6154b60d581ad1d2154ae0d88ecaaa5309541475527889654962c38a08aa4728541f98a00aa4317442ee84d284b7096c12e85f6aa3f0934147551da73e0e14969551b839a0b1c055465780d2090c32b551981e60f2417e5517820a4b82a8ac08d08f21a1aa89c2e503fa1c9aa88c0d501be3602a87c20906da067aa86c6130ca1542e079950984060332a83c0f32a0b08140665503857a540612782aa8783426c8ab918304060f041d2441b820a07cc03386890e4e050c32d86d508360a2aa7fcf0b00863e2a3dcc7b90f3148869108626a9fb4d8c066809106ed53ee3088624a9f30fe41f888a6a9ef118422f8e92a887510c20f527ba4f613e2a7ac7630cf553ce07a80e71d3153c60f9810503114cb61589393265a026aa77c555090d4f2602593c88d2b1124250869500f153b607e81051d051a5634a8124a9d7196c33952e180ce4b8299dc1f303124cec09f54e9a6ae4ca2a73c2b129cb091c99454e38b2e09e2a70c2db048a0abc14e54df803e48daa6ec2070222052a972c1ed25ca0502a6dc20906da0e92a6cc36d05555166291809908de51640dd54d781d2029aa6ac39d06120dc2a69c395242a486c93b54d1841a0eb2a66d4cd07a5533e2778638a99b4fe42b354cb8ad2162a97cc56925f15326277852d0ac1531e295864ca98b14ac25b54c38c3e16c431a54c18216067aa5fc493096d52f627494a4a9771af40dd54b98636177c2c7440b8c0648a2200c4010042102aa5bc061081552d602d94b387ba100aa58c5b1295f18cc2f5859aa95b16c4a3554ab86021bf418b54a98ea21ec2a53c2150ac1529629384930971528e3a5877b0b12177425154a18a3e0fe423644fd8a6e13f2a4fc493097952761c6835ea9371814326549986020e3c19254978be2166c2cc806107be100aa4ac70b24c24c4aa49c2a72495524626c94850949523e1bf864ca91b17a4326548b846a0f32a44c38906e5521e29481990a2152163a894838f4618a23a6c74d094952063058628a8ff15d42b98036a8fb124c287547b86fa1932a2dc51928b551e62428562a8ef4c741da42338466088c0665475826212e2a39c121037551c61c483b4a8df05ac0f0546d8c8a173c314546b8ae2166aa34c7ab06064c0c1b05467a62e1892a32c2a706e1518e1818360a8c34c5c314545f8f3a18a2a2ec4850199516e24684faa61f0db498754598e7a1ae2395c0690e564bcc95894578e4e00341425455811e039c0665453803a09ca9f7c21727de026aa28c05b25a5513e02e8278a89b03d4066544b8086019c06994490f5a1a7433e54498366026a389c60504f10e6616f83b10d1e1c4c1cc54478a5a079aa22c42128874dac03c5441a88245c42249166a88310cc21e916aa87f081c088819ea87b142490b543b81364fbc10c543981de50de02a9236a86b07e4190813ca713036c1708247271150ce08581ff037e067aa18c05b014d15de2bc8576a85f0b34326542d8a5e19321f3c3e707ca17da966c08b05c64b32346c08b05c60d64346542b887e168403e92b9a572) (q (ReplayFast.packedGroup 6 0x1cc2e190b91ae2592432696552c124712b2ac06f00e6406c0f680d900e258a4899564980de01cc80d807122660c7c3d385c722e9575603991fb23421124b2491daa40b57549024dffac5620643e6807300da37fcaca96551cda39ac22096511cb95956aca806d2caa39dc21696511cc55956aca806d086a10bcb288e60aca71ee498a5651ac7a592e0b18566ab2b01cc0368e451c9610d47244dff8f9a2064b15964b00de01b42aa817d10321f34b15964b0a9e01cc0368029003237fcb28843b088e320472e9657080a56546c7562586fa067aacac06d00e6320491885551be65894065807300da009c3c6837d070a56543e881ad1bb558962d294af2c4959466ff854f00e601b4b2896532caa595c6c7842f1b19594e036964d2cae170c6cb565180e201b4b2885c31c4159466ff855500e601b40148019004e5944202857b2ca637cc73880d3289e17247028e370486011415a82dd04d60bbc36586eaaca7593491885c30b8e01b42aa8dfd01a601bc6e684c71c7e596cb298e2f056220fab29c02705560da42dc9652acb701b42aa8dfd00de373426380cb06fa0e14aca8de3035a1f92b2cc2b5255559462e1807300da591e738842f1ccd37fe036854f190a595c6ca8dff0b8639fa6ffc54f2cb215540368df900e238740398e6d019616846ff837d070a5654b2d4dff80da16942a796590aaa37e464280c52c8e594417e8dfeac8f01c40368e1d00e639b42d080d3010e01bc6e481ed004e0b74b2382b11c5a0aac1b4837f2cb737840d687f2ac8f018cb2392aaacb301b4642864cacaf031400c8db0acab01cc0368c85190210bc63f4dff80e601b46ff565380e201bc036843b1b9a38846fe8e751bc6131c16e81ed011a11dca8b565180e601b491883c31bff38fc71b843b1c79360e0368027055a0aac6ff8d83055e361ab27cf432aa937fe15882b51bfd593601480190c0e1814203564b80e601b473e8e4d1cde10bc7329649ac6e58f60148019096a100ab1bc1630ac158ae40c87cd00da58f4b15855102d63932b15c7cd103258f4b1b962b02d613ac216806d2c76390ab15c7cd2c7a01b4b155647882a20fa739ce7308c6364ab22c1992c7f0c241b948b3a9f20fcc4595637ac7a58dc3e65521aa42168ab1ec8190f9a58f4219844507da01ccb2285512c7d5916039816b2c3558f640c87cd00e658f42a8816b09d658ecb2253c780320364039806f004a10e42288ff9234607b49d490dd268a19dc36293c704315916af49192aabf557c9895643a13a10e484d5641a15610e4856563f82d64682b1ec4eb2c7945b62e4916cac7b58ec0b59196ac7700a400c8402ac73393c2188e42908b0e14422563780e601b40b58e44ac6b175418c56338f3658c637a9554abbf01cc03891312bbe44ba87bd0f7089e43d27d7cfaf089e11448fe4fafa3ea114c8fc47cd90321f340398faf1f623e82ae8c79b0e9612aa7d8c07300da36ac2278fa318d257b27d7c06d00e61f347d2806f1f5e20626d8d51d0c991f3606287cd087210fc21e8db11f623eb47d98f758aa2121a6d8c8190f9a10ccb11843d08720314038806f005200646d895d11e763dbc7cc8fab0aa615347ac80d903da13ac9d484071ec219342bd803f04864d1433986770d961b14135821904360ab40d483af01460e1c74c81ad05663d241b48f74aba301bc0368faf8aa23e762aa81769b633ebc7ce8c6980520064474c4eb0805232e285922e918f01b40388da105ba17146d148c59b5e10d46d647cd80da36c40378d991b4a1f346ce81711b5e10d42638dad0aaa22fa3e6c06d1b625744036806f042a05dc2a88dad09d60384216843708e613bc26a8d990f9a106446247cd80da01c46d0806f1b3231a403187cd118e583c38288ca918b23a445b88c509961344253866b8cd61892ae8c06d2ba236c2b17c72925e6490c393800b027d58b62188e60ac5705ac724562985ca4d6aaecc31f2bb1513e2cb944eac4f1bd418e5625904a16ac4155623805200643038605080e32f2b0fd61f08a6588621e91a2ac3f467c21f91b2ac3b58742258433234558768c7843f2331586e8ce96198866464a9d4c02900324ea2b0bc2c904e556de092849f09e150262cb95b6a05f0314a044eb59d6a40bc0d88ec69d6b06cc0d58eb4ac2b1a7409e56138f8a1a1ab08c60b0c9d583e19082e525c958361c6928cac1707cca8b56098196581e1db83aaac0b1e6cb01c6f5062d373e6c08d9d1af606b46cd4d81ac0636040d88dceac0706cc0d58d7eac0309942df8590abff1f3497055fd8c6201cc0368029003213b445f85b111ba101c20c95fbabd23912afcc07300da391421b8e4ea88b00540039444abef01cc037806d1b9a10dc6e255f5842a05d2ae2c37f2b8957ce2459284abe30e0417b83d2abdf07b434355ed80e657b421c84451f2957b6039806d2bd736ac2168da8abd310e4222918eabcf187c1a68634abcb01cc0368e7d087247eaaf1d3450ce20a0434355e18916128aaefc07300e201b421a844f1c2d5776aab8316abb74d0417755d9819601bc80e832107564722aebc3890691575690485c922f5574e039806f00da39f46e584c71cdd57460658548ab9f01bc0368dcb06423962ae6c61f0c69572e1c787892b930eccae3c71d0f855716294819903c1570e20c8814ab8314bc20155bf857a) (ReplayFast.packedGroup 6 0x39ea463d5f5118d366e2168e1a9b33364c2168d8c918b38d42168e3a859f3cdc21288c500e601b41678d991b3637cc0b18daa9b3701b46cd8da902c637c26cdc06d1b3615740b58d9c9b3710b403688c702c637da6ccc2cf1e6e1094462807300da39147218ded085a157472442cf9e6e1094039806d059e39147219639085a170c72442cf9e6e2314039806d059e05ac6d542cf918a109479b82cf0aae05ac4634d8380de01b46e1883f885a371a3e6c4372c590b3e2128f37118a20fc3e68da1059e1932463c06d2bda36b241fc06d02d631aa167c06f00da20fc167816b1b3120fe03684311b350b3e266847b03e201b441f82cf1b06192c324806d00c60064013863102d635ec4638273010e034c92480c106a6490c18f8140859f006401382cf04e520fe2668533042a192c2b1847b03e2031400c8d9f2a3a20fa6cfc06d1b0705ac6d9483f842a192c2b1883f0b9201b40b58da2907f037c16e8d83107d366e0b58da8907f032c0368025107e0e141be9609033e35ec6cd80872a2d360e0368d8306fe58246cf82b51af5368679b88c500e201b4708816b1b413cde462807300e23cdc79c911902d63db279ccf6b0082112c79b88c50f9a01cc7d8942f0aba578c0f88f391f0e3e9cb04c025003213ac09b4fa781b206a47bc4f3980e63ce40b58fa69e7303642ab807300de05ac65f8f390c9a5824b118f7903525872b11ccbf282e0edc7bd8f951f1d587603980c50032028c74a806f1e72598c06c83871ef24d6c0d68f8f06ca3d1ab04c07300de3ce4b318cbf01b2032c924837d0b923dec3d3935b063e0e947c755e380e63d5c0b5909aa85f56d47d8cf6b088a3cdc4628073233a05ac7d04f9586421e9a7bcc67500ed3dae79b8425118a01cc8c7816b1f293cde3e688c5084a10cc21c8fb11e6e05ac7bc4f3780de3cdc2668f6a9ef310cc21287cd00de59847fb4f6b88f601c403780632c463e6479b8f6b2b6a07ec2ab85c92cae3de474980872cdd3ec621f8433084a2314039961d02d63e7a212c8c50052006420184b3084a1f34062806f00da13ac2438fb12c1236627d8c06f0872598479d4f5f80de01b40f881fb1b6d1f3e0629417285e0bf2212c425118a1f3403995e32c6e3e84039806d1b5611447d3966308ea01bc79c8029003205c47ab84051f62165c3e7927d1ebd59960e092d2acc701c40398f6d05ba17147bd5637884a57d60b588c4abc72314a27cc692b6943860658025243a0dfc0d044258052006421284029ea31bf418e4425884a231425990e11ea24f1e2ae95b4a1c301bc03695f4884b2314039806d084a12cc6d28f8708723e22212c06d118a1f34038806f00c64f1c23d944f1f1239247fd911d087e07ec26691af27520594870909d007e036403b86710e461a740a087a90016004caf18424a89f1f349e3944f00da231429984391b4a05942b1806d00de58246df53c7918a01cc7c3919d02ca01b40398e45278e426aa27c8c51ffb00a400c8daf8962100a462cffd0052009400c88c50a5a14ac201944f026e36bab15c60f0c51513e0128019026e01cc036944f1b5611247ca544f887a10bc6d448c5ab6a23126d7c07300da36bc7d184331f3523163e685332b2a231440c81630ac93ff63e685332cca3ff4462944f2cc658dc2af962aac6f598c29984c12c6d598e039806d0a6601bc7368dc5098a58de2af88bea89f5654039806f2c6e513c227966b2029513e0398faf2bbe14cc037802723ea45c480b844508ea0b748ec944f21ee157c0b190b50f9e49f2b1bc06f2cc53ff63e6853300de59a47fe95b52ce210f4b3996371e7959ce3e696612ce31f347fe95b50a6601cc03796712c6e3ce2b38c7cd1ffa56d4299966b2ce14a2e313928b063159c603996371f4559be06d82dd0d0e4b84338800500ed3ff6b3480730f9a01bcb37919f2cc23ff2b37c0730f9a01bc21e8ff92cd7131440a566980e601b4b348e451c9610ec2e18e4eacd356d43e6966b2cd159b621d84471cb959ae2999636acd301cc0368dab1b5e10ec2e18db2accf19341e28560918b01cc46296671f46113c7d05667887a10e47d548c580e601b44628daaaccb1f3429985c70abe2062b31c43d08724074b30c4cd1029565603995952cc210f421c91aaacc3467cb2fc44f23395756039806d1bfe1eccaea84351cf55976b2e91d908a64772b2ec449089647f2b2acd6f08923572b25c433087e10f48f6563d9ada11146ae4dff887a37fab15c06f00da3724b04c4cd117d5756039806d0f6639fa6ffc439087e481a3e6c7cd103258ac6ff95d5087210cc21e963d2c12171cb25563dac7a47ac2a791e4ac1337fcaea843d08721f3440c962b2c12592eb2591aaac93091c13e56098f9a2064b158dff2baa10f4b249655087e01cc038806f0b86587c860913b204645f406c81ed0f4e0b749ad831f2c124742b2dc26b0af61012b2ac55502c646c2b28c5bf04ca0c74aab8590ac9310cc21e864d2c0f59346b255d58f9a2064b158dff00e65754b038449089e475cb28919cac0f01cc8cf91f5088a59448ec55d58f9a2064b158dff2baa032c039807100de153c2aa9649233e405c89890b51ade03640f6864d0b8e45c416e87a726b60c7cb0391c08da30b84368564990321f34b158dff2baa1554037806d02fa37fc22988190f9a58acaea85550a9e)))) (q (q (ReplayFast.packedGroup 6 0x26c1568da320e24d1412186730cb64ad41f781252156127c20148df80e63b1c068803d274119b60398ec701a201bc7e5807120fe00f40d48eb50cda428c34cc1f92c5119b601280cb033e0d540628073077a543c843933d00e201cc83f824705c203449c19328884b0b3c039806f02023f2c07e807120fe0f14065802527260b7433886db0d3a50d48518425035219b47638eb52a1e067c843835529cd19b616783c5020201cc21281a900e241fc9c986790de20b7406d80c500324dc4051442580e601bc7e580fd00e241fc9c98673256a00f4092849f2c760fc48554101859e0f1401e807300e201bc212902f0d32336405d81ed03de3fe47f190151fda111422784512726403480b901b0ce219cc31892cf256a58ec24f812500220404141866d09d6237a66cc3c5059e036401e8f788feb127c0924699abda43d41e28451089e11143fa902f1f720b3c06c803d00e6018c014801919b203f40f68699077a0864361869725c604943d6849f063e100c1a991d923ba13bcafe46999f721fd41e290f5088a34cc1678cd901fa40bc06c803d023a01cc89f83af23aa127c297812503ce1a4c34c931f0d3a19dca1a934521d147561e290f5088a114403980290032171420191dc9a6701cc0388029003234cc8ea912899b301cc03780290032336480691d5ab82193289fc03d03da4cca87ad02f084a0f14167806f00e6405407e80d9007a00a400c85c523f2112c8eb8077080619cc24f93e48feb40bc167811d00de01b40bb83c5059e036401e87eb0fea07c47bc467583da036433a502f884a0f1416780d901960314039807100de009400c81a9036606ac817912f202a3c7482f81ed0146067c1568355227e4bdc16090f5229e4d1412182e129d144fe01280cb033e0d540378073202a01c4897916f227e4e4c9ad8671237e1b6ca8794e5229d40be16781a9078a111422781b31f7201cc8178f1519423c7c8b0cffd0c9944fe039802505ba0b9417091612a1e44fa7dcc425078a0b3c03980c50032192c40c856723aa3ee40d481ab2906111499692d31d69520e0398f1d2032417a7dcc425078a0b3c06c803d00e601bc7dc901503da3de27dcc3c5059e2064212864b0ace475406c803d00e601bc222932d00ee19dc362821903da07ac7dc532d80e600a400c901911d23c528eac4250c9620642b185330ace0f14167811d019600a40128019012e06cc3fa837f03ba4874285932d088a23a4039846123a91fd626a84eb09de1f8c3f287f50916183c269875b290557d60658365074957b6167811d00de01b40ba532d80e201cc89780c5004e0dfc1c283830556453c99682fd22dd4cb60d980d9007a4cb2af1c1ed279703647bc5019819603140128019039a58940514425884a07b4037807303e24064167806d023a56d42a88176884b031424393cb0849545e2ab9656a7970f1416780d9007a4ef69d086c29b4700649de48c7818a505c17e4425878a0b3c06c80cb018a01cc0128219043606a40d983af084a3ad40cf88c706fa0d9478683b105fa3bca463c0cb0352009403982cf084a3ad40d08525036601cc650864c884b06a481743c580e601b4167806f190239146e280fd078a231c7368da31be607b409f92e30d864f2c2128e6b0aae578c0699516abc7155c036807300de37140f68c81043206cca8bd6571b1d1096036807300de37140f680fd027e4b8c36180c50032038421253cb80da01cc0378dc5059e39141e28da31be607b407e813f25c61b0cada8e6b01c208640d481b31b1e01b4039806f1b8a07b407e813f0d4a1bc4062801901460ab4a8b93cb1c4d545e070806d00e601bc6e281ed01fa04fc97186c30d3e4bd40388e1701960094170824726520d5410c819f0356376a9e5c0c50032028c156807100e601b470b82c11c6e0b7406f82ee9f4f031400c82c501453cde04582470cb5368e039806d118e05c473648c780da01cc0148019118e127c25084031cb9231e0368073023a231c6d18d8f018a0064969806d00e601bc6d18d8f09aa04740bb806d00e632049924da380da01cc0378dc501fa368c6ed81f327963ec26d1c04300da01cc0378dc501fa01c470b80cb004a068490e81a9024a1a4c34b869d0d0250d409f8e53015e07b41b6809b1be6389c15682b12a3238da463c4d5294a22c21e2c2cf00da01cc722811d0052006440c88c71cd6368c73684d7088239746d485671e6e0f147298fa71bb64384a17d4a508053e9e036807300de371407e80711c2e50d434f92b51f4e4bd417280c500323ec46c793b301460b1c70282ad1c4e090c14d4fb1808606c40924fa780da01cc0378dc501fa06a40ea81250086363a1e2c3c500da01cc0658f391bb60ea4036807300de371407e80c500320d541be80a71b1e010c0d894f11ed7049434b86ac9e73032c01281c306ca067a79bcda900e601b4640864c9b5300a400c852b0805368e40c84eb00da01cc0148019080639741f8880e918f20640368073059e047401480190b86231c27584031cba503c45948c7918e01b40378176918f01b4039806f1b8a15542ae8e6f098a39b2212c219035206cc9698d8e859f031416784871e6e1094039806d118e3914721842d1c91231e2128f37118d3686039806d1b3f37c46fb842d1be53676039806d1b3a397473584431ce136763e68e67085a) (q (ReplayFast.packedGroup 6 0x10cc0b8807100c619b4a0487c5102a44ac856841505ba57ba336c0db007a01dc33892cf0d3a03f4038963b087210cc89590ad21e20b743d4824308320a1220dc49d0bed0756167818f02020474038806f00da075421e84330872581c40c841b2baa44d48f28da902ee3d8c117866d22ee036c16e940921fe5764a0e466d819600943e7864d2a323c941be819f20ce06c43e8441b859e0474037806d083605da240c1b303563aea20dc41b103215540ea8101086610f4b3091ea88370b3c08e88190aaa04040ea843d0866581c07e90871b625984080843f08720b3c01e843d00e2482489c8f2b2402481404383d9272619c432b9409220907560ea8101077f131c40a41d5859e0474037806d02ee063c08082cf00da106caea8e77085a11cc73187c703aa36a41df866d090203f40368063027a198c34f808700064ad43fa8d948cdb01b464280d701c636543e78e3c890301b4080841b1cee10b473182cf023a032c0fd95e52c7652942a543bf80da040420d8e77031e0b3c07e8473077e01c470e80cb063e0c841d58e5683ab063c080841b2baa1f1c16780fd00da39dc23983bf01960314031823f035219b43b98e570902075418f83a506aa36fc06092e10d461334ae994f1247606646f04dbf83aa04ec45f41d5831e040420d95d500da39dc16780fd08e60efc24080cb018a08fc33681d50f8e3214031866303e637840e2864c8f8f01c40368e1d05ba171471e477380da032c06283bf047e19b40388e1d00c60b9419081f90902198a336c087011236540e08de0877f01c40368e1d00c60f241df8e3d1cae0b74071832103f2198c1a587c68837040416780c5090e03f406580c500da009400c85551cfa07ec23d84cd078a1a9c11787730fca14f427981a11bc206c49698d9483ab06a4239807100da387407e80cb00c6009c0ea81c3070a0dfc6ca8de10556021c02180d703e638b41708247259a106c9ec8e56831f01b40c782cf00de36fc07e866d2b2a39240808473085a390c76381fb099a3ee47188fb10d3e4ad4af695f918f600a400c8403080a127c2588597078e380c0248125035213ac91c4fb980da01bc6df80711c220b7407195fe9d8f57b40c7806d0cda3b1caca4fb1abda063c03681010cda5654167806f1b7e03f41e28ec79c9a154c40c4db1818a0064243951d1b5219320c7c101018a01cc21c843f031e03646d8961f235e4d4c8504db1831e036406d80d1020210e42198ec722b245547768db121113b1e2e4818f01b203440808439018a01cc00c95952c36353c78296431ffa193416693b08d3703140148019080a029c3fa857b055a1a6c66cc6cf04d5063e167803d00ee040421f8439018a01cc0c7961f235e4d4caf6418f8ce21a74339810108720b3c037818f2bda19b4aca8ffb01fa33642a983c5235933661678101087201bc7fd80fd2b2a593495a803d019600a4012801908061fd424f84b11e0a04947d881a924723364826466dabda03149a9806d059e0474037817a878b07ec1e0c4cd027d063e08084330872170c8c94101818a01cc1e28101031e19b41e095e91d8d0f0633683c500e6063c08080c50782468c2288ec7a6a6467266cd58f033d0f063368073031e0f140808019004e4f1c8ce80dd078219c49a294e321b90f060c783c5059e01bc0398ff901fa040433693c7233a037440c8553234207ec23a8cd9071215646a68215018a006434e86a9027a0c7c76383c106aa193479c837f06fa412c05194f103623c02763c07300e2446403182dd2c25336603780731ff201c488c8063067e460c17283210f8e198a336c2cf00de063c036811d02f5063e08083c5059e0314039806f0cda33640c791711fda113c8b784870aaa59ac8b9418f99b2063c08082cf078a00f476380fd1f7236c4aef9393205f19cc95a87f5818a00a400c92d3080606a43fa4fb99d8e036c08e80c500e601c4031902f1f5e421c8478453226647cc16e93930ce253bc7dc91fea11f036c062807300e2018c89891f105ba4e4c33894ef1f7247ea843c02900324166a17922ea05f00f403985c32bbe4e4c33986cb281243dc8178f1d089e3c7a817c2430052006415a965a9f7307eca8a4ec781b600f4039806f202e113c229901500ee406c33c86f11b623a9c037807300e23f8c16e8029003210142cb82ef056a3f5a6d8d64d018a0064a138db09a0b0ad404d4cd982e204020c7c101078a0b3c039818f02e2336229ac3f509ae47620c7d5b50aaa156c0398535278e599c0c7453582e259520c7c66d00e6032c038806f00c605c4a2080db2caa341480b913101fa4e4c16e86710d3a1aa4a1a91c12b6a48cc2aa8f3923f641840fb808925a21a1c09f831f0a6a0e941aa818e9a0b01cc062807100de1124806912901fa4e4c338869d090e01cc037900d00e244a4a1a91b72466155479c91db20b207dca10466d80e63414b26866d0b9258f2699cd33088a112c8fc4d33a3ae11448ee4d0580e604740628029003217140b88faf2cba121ca058403080a156c25c85f10b360b246d14cd999b2113c22491d699b3476422291f48cdb01ccb268d71084b112c6ae4101878a0b3c039810121361094847866d018a006496980731a0a1f3c296881891bf031400c80a68cdb01cc0378fcb01fa01c483f803d00c600a400c8ec7010e034433688df0d02) (ReplayFast.packedGroup 6 0x170c6fe48b780da170c71f48b180da170c72d48658762086a401c0fd00e201b40318e151be238d472882dd03da037c1d888b08fe704040ea813b0d361f2c33a818f02e20b3c07e807100da018c3f9880308ee0f6432d8e151be238d472882dd03da037c9b6465b81fa01c40368063009621946f38deb1bde0b740fc94350642198c34f95110cb63cdc1218de926723792432c04b01fa01c4036806303da21947198e0f286a0c84172869f0cc6196c79b80d30486388c6c493391c0121960f680fd00e201b403180df10ca384c1d882df11631ffc10d486581be07b407e80cb00c60b74331885d099a573c417c5510a91200e0368e5f0862170c73a47f38202075409d869b0f9619d40c78171059e03f4038806d00c6009c4018df51c32397c71c81ed07ae012c06f82dd0fe61aac97e865b1e6e090c7148e07105e53641558ddd06aa06aca78482f855a0b14a248d909007063c08081d502761a6c33a82cf018a006423b88032a3a1f2c0b880fd018a01c403684870aa213ac4178e151c6a399416e84cd1be221760f680df25c120be32580cb004a006401388b30fc643841b2850f033e17c41c2882b84e616723f1c11d00da36040ee83f10fc5200e0ea813b0d360314243855709d619340368605116631fa3e5c803018a01b424384eb2a2e1f2c1f88c7e90071f24044808d010e01b46338d7f1b2256cc32647c98112021c04580cb00da009401386c71afe361c1b482ab070a067a363c0c50032547234dc13b020201b43e4869b010e02246cc90191bbe10b46ec469b8f92040409d869b00da19d446282dd03aa063c0b88da101be07b416780fd00c61fcc3638e6110060f5c0258f36900701b40318e611c560f5c025865b048638241618da28f93040409d869b00da19d446282dd03aa063c0b88da101be07b416780fd00c61b1c73083d70096200c3e487ff0fe6085c79b865b035206cc71582431b323e9c70447c980da022c04487c91c56377c1a5930f079d200e34d82dd01be032c03683af07623954401959f0751200e0368e6100960f5c0f6869b01fa018c3f992b51e6e38ac40183f102491fce34f87f30d111b1e080813b0d3601b433a88c505ba07540c781711b42037c0f682cf01fa031400c842d0d8e0ebc1d88e51105608640d481b325a63662363c2dd01be07b40368063004e086c36186c70ffe4b8c378808b011250d41788e251bb2394415694d8905707b407e806d00c61b0c3ff92e3011602243d68e251bb2203e18f94da900701b401281a90356543c6ef47ff8d861afc97186870fe7105409f47d183661f1e06993ee8ceb040409d82cf031e075433a85c51b391a6e038806d1b36385233ac0c50d3601b42e4867502e219340368675118e032c0368025070a0b341be819f1b021f4233acc89086231fa09dc6750276040421981d5031e05c403887c7289e41f23e3c6750276040421f843303aa063c0b887c7289e172485847c782760754a278675020210fc21982cf03aa063c0b880fd2162423431893930ce21a7441583c5286a594c417469b8aae121a33ac13b020210fc21982cf03aa031403186750ffe121c06c80fd005200642a884eb0d36100c0f680fd0f8e4b8c361821903663c6c2e48ef08d3707b406c80c500321dcc34d87c7878a45b48f74773ac9a36c233ac1ed01b204ec0808433059e075407e80712b6a154427586750ee60f1469c8db122591dce06c80c500321a6e97186c32616086233ac1d50aa207b416780fd020201c4b1d8edf225a06cc96083c482770404167803d03aa063c0b8813b0f8e1a6c06c86750ee601dc21c843300e2200c895477381b210cc21c877300c61ffc3f9880f10061f3c8b4480fa68a1f3c86a4803807a03f481747f380c61ffc21984390ee610fc3f991790596231a3ffc1ed01b203f49c982dd0ce24c1c34e92cf0f52106420a94568fe707b406c843308721dcc07e806328121f3c8b4939305ba19c498387c50e4e1a7420a87a88ceb10cc21c843f0fe619d478b94091e5119d606c803d0cea01da3f9c0d9087e10e401e80fd00e2018c40187ff226e1fcc881480381b210e40658ed3268a19c434e83c50a923c9a3ffc63101b200f407e81b300ee19cc95a95b68ceb06cc33a47f3810e1fca34dc433087210fc01e80fd00e601c40319641210242f434d8ec9010e0344a0490730fe7090c3f99345082253aa34dc69b281241ca34dc071210200f4121869a8fe7090c04380d1268a19c434e92cf0cae04fc20980bb05091f1e1678101031e075409d843302e201cc01480190f8e36bcb2047c783aa3ff43e347e58e96128a3e3c1d5031e04042198439087e47a431887c70a5e13c23e3c101086610e416780c500324b4c78b866d83661faa09dc439086605c40658029004a04ec2928da90a5a15340d0845d215a479c82d91df099a13dcacc413b89d610cc21c8773087e05c4336813b0f8e031432682fd070a1ffc40181210fca10643f948039162106445b47ff90ba106443247f5901e1f4409087fe8f8f00f4062807100520064848917922d2444406c81ed080e4ea42bd90d5268a090c7bc8673035206cc3658ef5269e09aa09dc34b02751dceb268d6282770ebc01e8803101e20543ff813b02421f4499983831a121932336c4eb087e10e4219866d2c7647a2336c0db007a01dc33884eb0872))) (q (ReplayFast.packedGroup 6 0x4df289ac70b0c16517a888c063115d22ae03188aaa1ff018c44850f7871e3f2287ac209075143c6018921ca1d3047418c50e18bc20c5a86ac617071e1942856c21f0199428e3e0864ea12349cc9ef508f8c7e1804a9c508d871a4c5493593dea1130fac1ee859884bb0974127859a9f833f043df5087a4ea194283ec20702220682839c6291dbf1e6c37a874b1dbd419eaa484a4a067581431546f78dee55527dcc63b1f7140be3af878f0f364984b1a8626a04752a42544ded8c6237b280cc3a30685404e571838f158d1ece112835107991e1e3d987869e4b3c942545011a9461e6a7eec48b1fb93ff601082789b07360c0be4fefa8c649cc98847b98f7218a27f4c3f524b13f760908fdc9fcb19ac2514fdd8c1e52427ecd63324293f26a3b92149f8709c42ce4fc18f3a4c527dfc5fb0bfe2c0a7ddc1ff01993ee63af879b26293ec603392e49f5f0e343cb4fa78c761d7c7cec79b2b093de603188569ec71e6c3124f5f82423c9a79bc0630fbd3c9e2558f25aa920c7278bc06311353bc60ff823e9dbf1294769c5e106313b1e31f94689d7717fc09094ba9d4b18ec30594609d434c5c3154e7586a6354271ec5212b0111be291846e9c73185ca694e3381a650ea715c20f029538a60fa92cc8d1b07d434648c781ba231a09dc5a702751b1e06f86c69c4b03749a84e2380d2544a70ec0d9043138662e094589c270b94a144e0f8c764a7a6cdc0f31b351fae23e87ea91bb023c46e47cd887e1f32704d64b2cb9381e0fb95a09c0314aca194dff845e53226fac105267537c6021944889fb123c27e429b85c60a6a6f7c0e1248d37a606f920c8f6b00ec3da47058bf61c126cec2571b391f3e10587ce8cb7082c32d4de581b654426ecc38f0f11372e10883aa9b7f03aca8e47ad80ce1eb208cc20b0231212e2e0884a9b7b082ca1e4dbb8a2217d41bb4db98112022ca314db58c7618f446c4db184ca0ae26d7c4fb091e217a6d1c031003a09e26d0c0e72761367619482909b370f2411f4d9988ba4f9a6c3c5f50689108e1eb84229b074fcc0bf4d8181d602a2388c2af0e211966a2286589aff017409b4d398b822a52240c4812a5640ca682c52b097131a630c860f0c2a318246fc0f701e615923f5c4391a651ece3f587b28f0f1fac73d87871cfd1fae6ff8fae8a1300ec3f541198232142246ec06d01ca0332463c44f0905231695f8140917f090c1728282916f03949db48b392220fe44854277849e09da458c52510cb124c2884845841653020dbc51d036d2066305929d0c9d20561d683ab06f60dda3f5c0d127451f3e28585468f9323b4480826511dd1dce29692288cdb00f406d80768caf08341d54413854e0b421b2c259051d09b6121828304da1b2c36942cf80b6028a0c7c5bd0b1104ee30685692b22189a080c3012449018e031813b02020b3c0378071031e10f47f3843f204610cc80894091fb6090c21c901d0b923fc416e9393116619c20c7c06f00da372421a8dc71032063c6e584c11029063e037806d023a3e72031c18f00c604ec080865708660d94209465780da04ec0378c6d031e018c0808413ab6a4584432418f80c604ec08080c5031e0fb421984871b05063e0c7806302e201bc036813b02020b3c06284131b6e370c32b84871b8d195e036813b00de063c16795f7281236e432b8dbd0cda35f480c88df1b6a0e140d587ea8cdb0b3c0d982b5108a1faa32bc64b0c9201bc03687cf118e35f41c2866c882705c4325864900de00f421c843f2b6a219480f94091fb23f3406c93450ce219cc97e84131fde1f3c4638ea9055a5122209d2cf00de01c47f2824305ba0a1420986c71d5240647dd808901fe195a363c1b31a09018e09d818f02020b3c45886c70866018c3ff836580de593466b4063887e10cc2a8855d019601c40378063017602bc3e481eb03de07c481290131f7e40247f4940906ca0edc1d287731fb91f2605780bb00de032c0388fc91f863f4c7e8940903ee07f47e08fb51f8e0d941db83a50ee70c7ca0e4063887e10cc01e85510aba01bc03880630f923f247e18fd31fa21dcc2e4847b1d423f1404380d105ba4b5a3e4c4330f92031403780192a3a31a475247c981b200f40d98f788d8f22c4037806d027631b43ff86c70f9235f4037806d027622c4080855d0aa2372c7af847b1b6e0b3c02180d3036622dc6e688bf055a50ea45fc06d027601bc0388dbb0202168423d8da31b721f2c2e38dbc916f01b403780711b76018c2e48dbd05ba1a2497e8d05013636e41568da291674b3cae182849163040409d8c6910cb01bc6c184330872403a401c42d1cf11fce28c848d09451f963cd8519091a1f923f1c64f243618a23e5c2432b5d1a6e1c796528ceb19a431541d5a5620a1209dc019027600a40ea840309d6040445f841911b90afe15f82fc8cb7142c0d0413b827607540c782cf0202031433a869b0fe6121c0b887cb1006196c07e855109d6219445987e30c0a1ffa3f1c0c5003254743f1486583da01c40368e151c6a399416e80df099a11ec97047e3805211741db864911661f8c2b895f50a1a0cc419385f6900703f4062807100da00646388de71bd60b7440195b50aa237ec0fd847b099a4b84a8e95109007031424387ff8aae193232dc0fd00da018c40183d70862196c05f80bd01661ffc45888b710ca) (q (ReplayFast.packedGroup 6 0x2e1429b8b869723122c5c856a38e061efa5d0c7f3174142b629693cc821b043408785f6845708ac85656a184161522b4fca0d1432135c51251a9a3523c2c23091aead3b187cb01569b8a52143a848d311071a4242b4cc30306022caa598d3a3166145261c285710c0a16ec8a4859907ba56ec22e5693aa9e4c52b19d63321a9457693a864ea2930e148a485c505a1452613796930ae216ec04a8657070a18142d885c50c9a0b54294852f039e075c0ed809f27221174014803307d203348a493d72d1945262a18213029215c43028313209f18842fb4be5a31646848d69121209e45248ae806b08e6038c346c2470d192f465dc8bdb17ca2f4429b841923415a5e24d8510ad2b189cb45d31529d155a63068c46a41b0e343824dbb8bf61364ab44657870a0a9cb458657033214a46dd837504224ffa32bd68b0ae20a9c2dd83850c0a11741ee8599241a16c42e2835328f60b540e781d703b64e441ba865702e95a4e3028772ac2314b43264fc19f825842a7ed0331609483601482a7070a0c2490694fd0b8a027c16a5691841a5a32b47c38f0f155a362788176ad171814b4582a70ae216ec04a845d00520a9c1c2968727f60dd40c880ccad1714a492456898a5a4922b43c385013e0bd416a54a984ca52a2543d68709ba136454356879526136c54256859766136c5e04315862a12a26e1d00f1b8610e4806555984ca5562b41c063107531163098c44ad03031c1d5567f845e159ab3ed2970ac959eeae08624acf312342458bceacef09944d05675aa921fcab39c7bf21a94ee624793b8ace3571c328527b8c2a14dc247927b0c9d59ae30a9294a77317f49dc56698a3e30a2b33d25f07a547de8fb858aa8e314dca3856638bc213e2b1bc5bf2c6d51862fe9460a8e31e6c3cc8767243251c427c47b98c161ee2b1bc5fd04ca1e3c3bb9261063a0c5c08e85df2c6e12f29dcc26506024ee23bec3010c2e1df2a30c26528c159862d38a32acbb185c30e8c40acb75524254565784ca26fab2ac615091e14dc93d9276a77318749dc93a2ac9b146c514564b84ca26bab21c5330ca558f61a89536ac730bfc1b9563787da163ab1acdd92c6749d49d1562d826213b425c56258c02194c2ea9270ac47047425543e787ce109ab0fc3f123c347948f084611e3158762cc806104e5586e3149613a4361942752c5fb1d491c9695a8724ac134eb4b03c05b03c958160309299a532100ab01c34f0c6957fe1d58372a8df05c4a37466b8c1e19ac92c55fd87e24962afcc30124e157de1808324abbb147caee55f583020772af7c4dd07e252143f955ed87e21fcaaf2c3f128894eb60f093ad03c9577e00f80350805577628d8c20abb3174c9ee5461a8da1bf418b85db0baa5182aeaca170b5628027f2c5e10baa3f92ae9c3010c220c8aae7cb1915e6137457f4b4d969a13745a240238122008cada55c9ab5e0dc2ae1d5c927ca570aae4cc1b1856136c5f955c3981e135c61f55c18c1618443068b68905700d40108573105556de2fd8ea0ab6b0dcc1ba80932b5d56ce048809306e956be1878311006d49c63009270a8db1e94a3652738bb6175493955a1824a4adc10c559f8c9e49d418c559d86fe526a874c4890bc243a2acac60f09b649caac8d5c90ca1560629b9610aaef43541c795c8a1d343a425e5561a47a09caa22c63d28891d5e37a8756aab34c54aa5d2230f36177cb0151f78baa577273cd1e723ee10cc73c5539aaae532aa95c5bf2a5554c613289a6aa570994a34551d84ca26b2a8bc537187d544e2fd9460aa23146c5ed54eb84ca2692a74c60d0c1e311aa33c5fb28cd539e22684470876475aa72c5f306e1538e08e81baa9a7149c24984b7294a53261ee94c380be1012a5dc099150552ae26d8c3ca953556418e54a38a4623faa48c523130d5226291898c9247148c49154838a4e124c030805d097951c69468181291151a6300935aa8bf18043af46698cd2189aa2cc5bf0ebd30e6246848b18714896132899c8aff15fc91254578dfa50f2a27c5bd07f24f72a24c061080d511624693dca8830fe4a51543d8baa0c5aa1dc5bd0ebd48ee0d0923b06e950d63009576a617552c2554781a6161e02a19c5ff0a3e1e52a14c4190b56136ca14506789ae122c83354298c521e843c285a2a84f0854a38542184ca4c362b4860d2619502e1c49288a813555c18e54018916419caaa53ef869e530a9f2c4d909ba2fea9eec5ff2a614f1e13291f3a3e64852966c60d25994ede02c80aaa76303bc17e53a984ca4e8e1808316a7270fa4ace53839ea219129bec37b27994dc626c8c3c87d700d401083eaa6db0994ab0535ba95619129aac37b06120e741b95353847615829a8d21f05714d3e04c93dc87d70fac1ee882aa67b100c2ce533b8a3e148c4b653338a4625c2996c52312a14c5e3c087830dfa1d4498b831aa0e7553483946f7871e1bda98bc5e109514c2e3a884aa9f3b528c7ce52e58936067428852cd8b4e189a94fc6fb0dfa1d4432285d909514a762de813a9da73b4c25452738c025182923d3550f8548ee0d09400a47313644bb520d86120e8c1b85205a4960dc410481a0a40349042c551f3860258128f8d31306320c0459651d58b5628e28bcc18312c945b604a9213096e12e41ee812d006d458630a85370ca544fe0959374a273025425b84b907ba) (ReplayFast.packedGroup 6 0x15823abc26d0eae31162b8859c89eb1c243c884f506b91d5e5ce805904e600d43ab4add8c023efa55bcc69188929b60af83488eaf20ac2968b9d04da181402c82730aea16642d28a6d2c2201649cf93b30ac614cc139803104c2127491e8609156e2b743128c5718c22c8461a8bb11832312424693110eae4a12536c059273e1694139803104c214b49c8961103b24ecc2b185670a661504536817502963e44126825100b25b2c1a04a6d8a66169402c8273049a0944130835302be29b491e8f918c122adc56e8bad8c4a290a55bc8190c9e1ef455b86f5171a4c445814add8f361e6437a875515ba4c445858b05163e57cc57c4add975e2e3c5c195f317352ade3de87bf0dea1d6455b931113892ade5cc8bad2be62e02536c5ed2d960d22474c34906a520ae4158b9d04da18142b8859d0b32570c02c80a72a3e4f5407480e70b4a098429493910c9a07340ec84f12c162adc53688e929022f9a474c79b0dea23a2536c38d14da2e9a55bd0a720a63e448b18e5725fe4492536c705071a29b4382838d14262adc56e85c10a3e49cab05cba918be18ac3cd86f526222c6aa4cc6172931535e266960a905720ac5ce826d0ae2167422e91e0a6930e341da53358f361bd44e3931113d947862b885bb049e5b0a415cb9d04da20aa8bdd0bf239e0ec48bd516f8c164c5490d91e08fcb5adc3f24e3b9c7645a4219916e973b15c45ce5305886239b28a4d3a3260a52626d0c1930a212e76136859d058a452255bc70520665aba136c60504da0dfca16826d0c0a0dfcb088b9d0ae252d42dd952900b64e4499c96bd0b8a193405381db03ae073c2019257018e033c6d08ab72bfe0c7c27895c3223e392c87196ab22b5451e4d78a1b145e44ee2e094449b430d4c18484f107c20cdc0bb4b9d8cae09b255bc4f1156d2e160c883a3043e2dc60a48212956f0c241a9814b02f909b655b82ad2d4e09b499a85ca93b70e3459248e995d24c445b8439b807a01e2136cab7055a016ca6b8ab7055a5a9c136852d073652d4a1880e72d7d0e6e1cd826c911327744f6838b13fd0e6e2968ab7055a5a9c02d86050c9a36842b385932d8600d4474430d960a1fcc589426d956e181413694b5245e124c1569431018e0c321c8d4972692272a136cab704da0e441a99391055a50c407380c70a5e164c30296c3006219340ec814b02e909b61c88353074e165c2d28ab7272215ecae184f1170a456c8718e4b23120a5ca9482df007e447c1cd949704da272c4e4908d13b5221e715817487375b2489d8a430e161e74b3d4391946a451c55b82ad2862031c2a48887019e0c7c2d2839b0f5e28dc38283911f810e6e1cd9146910f124cb4d439b956e0ab4a1880c70a5e1524067831f146e1694302864d0e0a1f8c0e6851313ee0e461c68391110e2e4c5ce888907355b365e5838d17195b2e9ea80a6a28f2adc156805b080600d415593e6970b456c87182af228d2ade02d8b8529ae2adab63c43708a23912b62c4f102fd2ade5c296a7156e172ab61c2ab0b755af62b885bb266e166a55bcb850c0a2adca5a922f2862031c073852f2d4e5af4b5fc4eb0acd5af6249830d8a5e152428881cd0c990c2e185830cad4f016c9cf551b841e05f255bc5930b4a2e1430285bb0b860aac01a829700b650c420180c701ce14bc326951b0a5e2adc2b185670a9612bc28a4ab7956e29b455a8a4f211a29eab37c3032d490c361868036ac3f121c2e5561b9fea13348ba5497871e0e544ef480b80c6202a947c60b2c351f8e30587e2a42301a4b37435f871a49dc991835e970b0e1430295bb159718141c2961122920a9414b86570ae22e149e694ad0b62145c29782612a060b142cc94970b960fb492b8487018e03d490e81dd023a5a7418985f70c124a3c5658ae9063a484459c4acba3c21ef437a8709063a2b2c9078adcaba314dc942528f985a304462084d7185a3c9c58d52118de648643289203872a2dc28f0d6bd0ca12e163028385285a2e1289dd6a713fd2e1630283852c2245242dc82a50cae15c41568b850b32166c162828f09e2570caee806108060f6ca81826124ae0fb414b913b2406172c24380c701ea48740ee811d23c22f9caee8b1921223c9c5c651e18c1647828d3cf07234e11848d552039486575490187f3145d480e3a987510dfa1e8c90889c6a27744ec796917d23fa480c03482dd010e035423b8461240e121c06380f50752430495581ef23a1478631495d12ba92e168a485b9052e195c1c285710c0a16942e185c50c9a14b4b5f96c305b209842cb96c52b8647845c28b192d7642445f34b85ab0a1e2c3cd86f5170a0e349888ae8970b2064947961f17095b165d496c52d8e5b2662f8be197c230b2b63d1e129fa5ae2b62c30316355b0e049809f01420b149c881db03ae4cf401480cd02fe0d4cb60c14902ed5afe30283850c9a14b427856bbad762e32b5ed0d5071a2caa62dd50d18b55aee1f88b80ad7330641f88c34ad6f2efc1f88bcca9fb40cca7e96b587e22be2b59c30320655ac65c7931116095abe1c68adcad5b17d41a0528f96f614dc5bc4ec78c023b1a594c38d071e2ca25f0c4dd18211f965f78bed177e2f345f087e5251d30861c6835a9837306c29b8c20ad570b74a0e56a986260f82b53c9dd16db483c4f64b3596da0e5459a56a5871a0d6c9918654970b))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7a2e6c11d2af908ce302961106fe15c436b882b012616742cd922f2d86170c01382330ac6159c259854b04160772174c57105d216642ce85a5248e1814b08837f04c22b7431d812f039e173434296bb0e5e2b7453990c9160529ce2e093110dfa4fac50c472f953a0fc454746858e5e1a144dc83f1136d1a163428a7294d30fc4571472fa62a1e6c37a8a7507e2291c9888a648b9b2b741bf85cd138a27ac98886fb143228343a88a250a3e49622e6c37f0b9a29cc9d58685a62a1e6c37a93111a21173698a879b0e960dfc53a8a772c4629a2175c7e304664a8a174c3ed248e1814b08837f0ae22cc409781cf173a58145f2859b1dd22eb42d2845715ba0dfc0d48fa70e5e27f44e289eb05d2147c50c42e9871a18ec2e0878f0c8a1ec42e692610e1e1cfc17482eb26224f7c342846c8e5f294c5378a81151e0c0c55f822f03ba0604285913b0ac61c2c23e8aa50e5e11527d3c37f29021e6c3d286f50e3a29a47d38a73273e4eae28f89b8a73f34441c69311211a3f9615783b29f4f29cc28f89f094e717047d34a69a9021e9438e879b0e961c241bf8a73273e147c7f284a3091629a49a4913b042a57d29cfca67071a4a3a53bc51f14eb2924b598a6694e729d4539851f24b229da923d247146d2e8e31e863f17454a1615793dea48f491c51a4655871a3ebc98881810de6144490c85330ca9491e598959d248e4a3c1c689e6a48f04bc4fb51a78b821e3a8a3c29727bd44f6048809306ed43261f88af69dcf44f477390c8a1e343c41554ee98ae23ba45d6514196625672774c59d00be3ba2865c0952509429e10883729dd3429c99e4ed59daa450477b82b321ad3b5676a82af056a3ba276aced50562432a52bc38f071a295a89dc38d06b9344628f89e2993308ac0ee4c5b9662526a607c5ab1481065e0cb9696974f15242894b9d8c0a19342b8837f273e303a598c52f0a5a570c64c8b31038a04bc296852f0a52145c3258215174e2f945f38c5b071258fc5ce4c5ba48e316a64cc52f0a5232645f2c82b17c932662b88b31038a14b429785290a2e192c097830d1836169431587a50e3a08544fb8d1104c232641da89c7071258e48194d118b3a0fb48a38c99ad1e1e2c1c48373061227525d3d6b9174d17361d9922b0e3217fc2e68d1119321c245c682b306b53efe063848696632cc4294882b0a5e2cc42948be4966314b429795c30a5a14a41868c1b0a5e170c59881cf09e2469a60dc5711835313e8a98efd056a4362598c5710a520c345988c1b8b365af45c2c0610b312cc62e18b310a5a14a4627852f039e150c5c28fbf2b86306a7dfc6d701264ce400c805301f2033260dc5170a5a14a42b8852f0b3a0fb48a38fbf29021f8c3cd8c1b0e961fcc251848b1439313e0978352966314a462786d716624cda5d3cac3186a44ec62b4b318ae201842e28598825f18141c1961107061814a1683830c0a04bc326482b861a47821b5c5f304a25872097c22d06d620ac097838305ee0f3c1c495f10a52145c130834b075a031cb0f85a52b862cc4ae087050c4a2e9c3cd539f8ae247842e294b2a66b082490e412f8a520dac99a812f26734cdc36b53358a5220ac1b581cf03ba4bfc90e80c725d6081cb4652ff8062514a415c6570ae214a41b58383039e1b5c99b806100ba16640ee836d10550dae1c1860506d61932942c3dd006d0dae116836aa4e70344b14516f8bf63e9a853c3dd0b390dae1c1836b07a6313e2b88c0f8b8a166a1b5c1cf070609b4294836b17cb0c345d6c5712d862e8600f803526790dae0e7838304da15c42cd834b06d620ae2e283ce8eaf03f409f436b8a521b5c2b8859d039e18141b6836b03ba017c415933c8daf15c42dd830d87d61172136c2f705b1073e36b830d04da1814ac781cf26aa0e0c0eb87570a5e15c42ce805b296a100c2dd83df06d6413a415c62107c11d5e1b983cf0be60bdc07494310b391b5e186826d0c0a563c0e7935503ae076c29783832c224e4499c837706ea0e7cb46831102950c3613683830c0a50b413683830c0a1d5c41585170a5214b40eb8c4507da016ca5a840324ae00d4014857307be166c2d296c3013e0bdc16883cf052e0e249b183a12b860c4c2fb860917422eb4384874b0dae4f7c1864ba18e0a194458c87bd0e121d2c9ef8ba117191d5e13683830c0a584413683830c0a4eac1368383272220ac29481d70eae0bdc1e795f106965a441d64bad8f362eb25d3c6f50e961b5c988830d2d6a2c1236bcb8f17461b5c5c14b3198562c646078c4f174e0fc4b3a93108eaf016413985750ead20ae1c1949a87d30fa422e4757a67201641398035068311742dd426d90561d5c297826d026212f41a085f10b390d0602c8605068208bc3ab852f04da12f424993d3273e158c9b980a686830d043ab8a6d8a5e526a1a0c7570a5e09b40e681d9070a12f425f85ed0be217d4249849509aa16742cc842704c2016413993390b4a09342e185c506820e2451a862b0f164cd21a0c54309aa29b45f2834116622f4662f9517189d2cc62a1862b0f361bd4598916f17a12cc64e39311166129b653683529f7f2ad4aee8c0f1856313c2e095e4973b2f9c1c78b628eaf1d5c415c26d0cae18141bf85710b3a01641399255039e19323abc26d173a20ac296875709aa08bc2b3939f1f2301646224c61845e) (ReplayFast.packedGroup 6 0x13ac25f55a181fa07b4ad056cd871e0e341d796cd26a62c9ab69c5250a5a0682b68c64b05a932660278c98ad7b017c25b4749abc2122c3a45029872a0c1c1ad4eafad7a40a4757524d856a035492656cf8dda0bbab65c52f09795afe324864703c15af60d98eaead77460c2d09114ad5b17b4b564b758b42005259ecbed16ea0e5459e56b981a201e2ae3c3f3031d55feae3957ea05b157c07a85609d8b13a43194eb39d6606c40d58ec49d673acc0d9902c9e7f3cfc74a4ec19d823a227a7c427004248da7a5ce9b1e9606b47ad4f479e8a06b47aa4f3f9eae06b47a34ec19e7e06b47a74eaf9d8206ac75756b7885e12844ae5029836240a287eca3b2a3a271276bd0fd1dad55860299560ad6b42c4860842f217143f6879846321f938be01f80788ddf1b143774e2d9c5a389c21d8e2e84b30a4c147833504b15abe01d809aad57041409f56a9820a062aa7ac38303c54a4627981a084b7096c15550378a564a421dcc3b90c99375e6eb9345206d3ede0f78fb689cf034c9b394f509cd5a6ea698514ad2f168432c5691898e137a9b3c03b00f141b629584eb02fe15840bb84b906964006107959a9fc314acb5f4f8d803a3e327c9c30706b916562ca96909f1b00cc2024f69806a00ccb544f5d83da4d9c09e4ed19ed23d747c68f8f1da23e4a7eacfe12002402c8018fd51da3161c2d08a388e570e148564697a0da43ac81b81eb01fe4f2434b86c30432034c9c88ed08cbb038410c40158e561084007801504f91246971865d09221d5aaa5cc3109d631628fbd54b0ba247daaa5d54b0c4d41ce090852120e5576e06d95db00f15a46030827aad1f14ccae55533aa6649da3b7c53d03161aac3b7568d844a5a161d083d0acf7116c28756758bf6148c7dc534387024d0a750c5fb0a463a82b1fc0612195452630b9148ac7313dc81e553b8c2e54ec3c4563183fe067a964c203259101ee032807aac5f00f407f81ab01b2062c5d08078ac5b07ec2628756ac4711ecad352b588e6131cad341278d3e4ad4093561d81e201b49df560f88ee0f6420f560b81fe07ac0c54e1d83e23872b02c1110cb51a5601e8694abfb0eec32655f581e23dd2af9c0eb25a6008422e55e58a4e2192aeec60f2abd5676b1887bca4eb49d4989558d8a5206641bf946eaadf06641bf8372a8eb14bca3a556982425552a7ec30306b952fe1c195baa96b10cc8f4547781960094ac7864d0706067aa32c5210955496e86a96a324b5516603980712232514e2669120a88b1bd431f83030cca1d7c28b90e8a8870c1c1c583229147018c45153d386fa51929d9c2111b96563c1d646c780861b1a9d5c52f2c59237610888dc88270df42094df181a637c20cbc529032d2e8e31d8ba2a73f149ca5f53538c3e0d3cab741018c020402982c0692c1d198e0338662873307bc1cc52db81124b6a95bc0672c5d4a8e0f687569c4b111402080788f53389421c92430f52004c0029442a4c717f4a2c52478a361e3a27cc18309f148260909312a283147cafe511180be100a0dbc1b724c64c4a864c4eb1a09421ea3b8626a08313ac9a94fbda9aa0e7415e83ce9bc3378482990412c523ef27d3ce091cc64c1473f4e7da41247ec21f8e7c9dd30cc42fb4d1187160eca011c37f0122024c06493ff0045326607280a68ae715cc1fe859898d3312460c84d71869318628d851f1785316e2cf859b0ae6100a5f2c51928892eb61c68ad497431aac3394ab78c162ada5cec383046a511a598c48d09512c0e29985609597147c5f94a778926125c90e4a758aea09bc2cd48b183fe4872097c20303b9009e0138385025e526a455c5751741065601b81952b690ba66349568825f04bc2948acb004d08ce098822f09d615840ee81190971073e1c690872621009e30281cf16620ba426a802714ee584445888ab046522c653a9111004e0ba426a8b31039e181453b9611046708cc79994a50392074c45885670a82517253bc02705d22cc40e786050caa13542b88be5045e159c53b91e10b8652ca53bc6050caa3ba453b8bac94eb009c53a82eb039e2cc4013823314e92a9e29994a7076929d601382e909aa2cc453a85710b32169463085331f8129d601382e91662073cb028aa714e92afeb4284d909ba2ed2553c6050caa13547748bad045e29de2b0850b03b929d630280270caa2f9236bc51f0a362bf2013c0270dae0ba426a813129491b5eae182e8804f4504013857110561672013d14105d2073c62d85710dae024c9178be52d860ffc013803114ea04c464c4a7589aa07240e1921d018e081c539d23702ed2956299872f89d6158238bd2b702491a16181913a8cab0dfcb0842e985d2491c59881cf04660bae098957c85d30ba492386052c220dfc2b882eb07da5ae42cc859d0b4a098432a94fd14aa0c0c53842eb8ae21a14b0282eb0b311a162cd82eb8b4a290c175865595ba27b431f85c11d42147c50d42eb953e2b04548851f2b1a1e6c3a59259154d0ba617481cf025e2cc492382330c0a58441bf82eb0d0a2714130849313fa19544f546858ae216741fe89ad138a109c24989fd13d60c0c32a838d141a28fc309868507661c6438b870924321cbc89d4685856a1a1420c8a2488ab119c22a472fa4ee060429988b085d7491c40582e9039e2cc41198f3305d61f8c2428533019a064c458468589d6)) (q (ReplayFast.packedGroup 6 0x36401d81ad0d06026c156934d264122be18f8321052644da341c1050d0219f434192e30d521b14968934b031122a62e5842b0196063443e80c70e6f0be439b48a7a6e61f7c2a4487d8856032c43e87cd114647a42198e7a914710e42168e6690fb172c21580cb031a05cc43e91af085a466243ec431086e464a0c6c78701de48dc02a818d087610c421b91e4831b06348f4842f240d0636216843523d9032e06580190b9606343c38e711a66226c43e93610e6f1cdc450c4e90a91227e200929928d5226e00d802f2ac63cfc203487d819647e40c68e7101ba34cc3c385cb041e0844102820b2036471483291a3112244cc172832110fa507403090fa9123180c01484af04b121f606e81e9238a42e443e932b1e424b8c0d6939690fb4714063886f258a0b04350915090df4d0c053418d819647e42e580ef031a50dc8ee418d888247f40b991a28197172c065943910de05cc0c6486fa9ce476442bc44323e906368c784432339032e4068787019639ac2218e5d031a20ee2778542831b172c00c95071be613cc3ef818d1c2e547c0148e05093e12cc2a48dab03d2083c10580491b8a376c08281ab1ed6062a3efc5cb003213a42a093610e6f1ab431ac5b50b5d06362e58e6b0032541c6f9818d279a5a8431a46ad9836100231acddb038616d42dc8e27048e16bc25985491b56084407f81ab249e394a2d7d4b30801070e28a85490bda17c406386350b760d4415f418d896215340928e6908e2150c27985290a0210046ed946b27ce07ac03092f72a06100c6c7835507aa06b422c87370319032e00c85cb101a541c3018d3308a242cc06c80cb0c9a12c42a68029225e070c2a393c103d2083c8df96292029070e09280d909e614a4280840120be51ac9f381eb25ee540c78e8355007606b40c693a10d59049627f922e819700642e5880d2a0e11448598d330c9613bc065849f096612bc2a485431f42083c108820b007a40548df851520be03f42dc81ab229e0494a03869281971004a3580612bbe172cb0b946a8053547ca3580290522007c9bc40298c06187c31a828f1b3a007c9f6401980c6070c45180cb00e601c44548019279a36a4292852b281e152c3ef889a803322bc00c85cb0386228c277864b05ce180c31986390c3e505c43795cb112100660e188a3019601bc03685af0a9615542a886330c72187c03188af10de18ec00c940f273e229c44d85bd0a3e0d440bb889110ae04741c796248033228c2d785510c66187c31c806310de22bc0e1802900321014a35826110ae58d41a890fe8b5f018c2d788a3038601cc0388da90a56503c44d88a90fbf53e48f7912d0b42476a2d7c8a3113e22bc30a81c30032180c31193cd1b7e1f7c2d78dff1e6d16be457863b0a4616bca3d8857107618042e0956c8b5f22bc44880cb00da0ea443e838d1ab63964788865323a616f42d747df915e032c30195e706f649241c1886f10fa0eb441d87df072a026478841c39146070c3198ec509aa018c78b88af113e122c31d963b281e147ca7c88a70b7a4f720e1c5330386018c457889f0a6e22820e1c61f0bda228c3018525279a1444a3b8063115e21bc448838f09de180c29294771122032c01286390ac208540b181c31e6e0ed4a5e819f0a461c6444d947b1ef21ad4b9a9682ae6f1c749934dbb8c1e36eab9ac099024206f2b99c48b09b21292935c095012602441ba83790c9617d428a4f4ba42a49ac907448189023d2a468c51b11a14ff6047809327f955feabf8dd8974f032404a8091174d5cc617186628e2b0dec89e45af807616bcb5c87150cf5414682885a1207d409e2d2843f1a653af675e902703623d3279fc0c91e6613a42a2480daac620326f3cdf30b42379a75aceb51e7d36166c785a11b095cbe061801b246d5cb674385871d255cae2a485250a295ca604a80930b7520a60d68218904300bc00d84048dc3024c04886e0901b20a441085a910195c9e01a803306255c961be82c106ee08240665723ae46147428c8942ae47251c2908b8685470df4ada82a32b9156d601b819d2b695c8601982a706224f9c925819d08b93f0e1ff8fc2ae3f0a9c1be84132e3b0b5cb38c0e925a54ef61c69671269108769de821cae375b9466e92a31a155c660ac8342ae2f09e415282d4a6834d0417948e98bca17a4301950b07924d7447442498486092418b57159a461724689428784860a1ab89c6111e864e8ab88d53114615c3e2de91f6ae1b177c18b570b83661f22b84c5672b855c1e302805304f2093c13a864927224e6c16a57058e461d72b81c6030c0e570ab80c60714254dae9b5960eadbb16fcb6e56ff846a1582959d2b30b115bf6224844f1ac55bee12196f985ba0a12b7bc1f90ead5bd62b4953cade7037471256f18c8e089c1088560a10f18448434c2b93160484615538f80aa4e3ab77c6050c0e4e3ab76c22b019a082cb5f56e58c065b9451284dd14055bae09088feadd326dc09088f6adcf4e440bb56e58c0e2842b71c10b0cb55b8604f82d8adbf181ca16c38528594f6e18193daadbb09948fb53cf803e4f3a3cbc1830f2d3e761f8851f0b7a16b47ce50a78416429a7e8c1f303d607dc7e856d980ca5b62b6dc0db01be038c6fb56d980ce01ac6e242ed87620b7c176513f89260c240ce913eaab3182c2df9558adaf181c293864cadab) (q (ReplayFast.packedGroup 6 0x84410785510c721554242842b008a0d440bb96e7252e4baca0782ed09ce1a5c75a8eb11d7a1a0c76b843b13dd1a5e0ee88f50d2e1a0c83790712d6e3d32341c3b10d051a5e768869721cd1a0e86990cf08c63b32273cfdb0902435c83a90eb218e40e406f92ee85db00a40c684850aa218e4ab8801928ba083c0e1855502ee48dc01c9297281e082cb7381dd25d60d4430f8295052e150410881e90856192c02285330c06139c17684810f920ab4a3d86d90d061ab471990c1086242ba356cf1908623cb2341d1712382405c83090b51e3e037c34186c685db077432586ad0f920ab4a3d86d90f961f7c8db90ab1e2a0bb48b347df8942111c499894312a20e2c8e247cbad6e10ecb5a8e331e351b664b48941123659bc4a746ad9d661284a9144e783ba192c30186231da2139ca3d87c909023ad47988ec1098e0c844e844e783ba0e1c15684e70db21ab43e596cd09ae2ca23e5cb3509ae27ca356c73718c21ab239bc38f13b51b6620884d109ae283a273ce9b090238cc7ad44d196a62e3c1c58bcc88232e6c5ad838b17b1070e30f8297005206342a886390856182432580450a66180c08e8351082251ec161946b02ce100427381c3141e286c2688a2689cf27bc4f989f109a3135c7d34411808a00a40c685510c720d4408e85b90c3e55c400c945d0a82182423e85331836139c1bf841109a20a5c32787bd0dca1bd436c95550e6e0fc44dc44e7852e1f7c12c81c309a109664da922513f1070e32787bd0dea1c240e189b32aaa27220e1d313241e26c2022c0290386011412c41c38c663b147df88a0808b00a40c684e900520634ab880190bd651742a0820b042207a42aa842b0c3e18242f6864b0a66180c25b922f0b76171c022958f2492306c9e796c2808b0a5414b864b096e48bc25c805f1b7e18e40a8811d093e180c31181c3055a51ec161946b080a0f540b387df008a139c71f8dfd1bc6396c6cb81ad05d9139e3e5917d22ea425477d843d09cd0116022803f0f9621bc41d93ca90df3afc845907724e63f1241dc0d900ee19c4391883b035a3bbc75196291db120ee82190452076378421e847728451f2e01f8de5268a19e437882ef05be0b7483d903f10763b72022c86f1bca2244022887d0f9638ca43ecdf91b6e379c43e8df29123363c6be8d951b0a21f621d84c717fd1f2e04381ad1ba2376c6ee85a108ee1f2a437cd891bd6374c022883b835a38ca3efc7df139227744e5909113611f7e3ef86f3063a26cc4e389b5060e5a923efd21926061f7c5b689fe8fbf525c93b41c38c9612dc25c811d03851ece2e082b8838748bc1f6864b08fa306c9d584d103861cde31d8737120227044d4860108dd1cde31d85fd0e6e265c23788ee8e6f0c04acf41c38c7626644eb88f1038626c236cc99913ae23c44d885bd26d9134652089dd147a15a451789c7144e26bc31e93b8882327bc4e68a0f21aa1ef437a9555136d06367df8548805300642e5818d0c6618e42f695712a0e00a420882590c96159c2a18549018e082c28a94d328d60b2417e42598c06096432644118c060f0ca0b8259adae14ac2a14029831a18e41a8860309a2193428b85cb031a18e431985ed04b2187c30485ef005210ac17385331b96104429290ad0a96082c85386ad0492305c5a48b8312d230241c5818320a2415a356cbbf176a2dac4a78bb70997060c93d44118c061344326818d0c66187c30485eb0bde00a42e582e70a66150c2a484ff214e16ec265950328d61042268c0190b96063431995712a0e18e430f86090bd617bc2f6802905ce14cc301864b0786159c9d985430a92082c28a85b929660de4265841188221c643de864f16922efc6888b82899718ec31f8b8288232b2c20842498c9e0924b9b87c284932c94ae58b6a831b13bc0c6940f005214cc2768248894f2bcc9898b7c88231044605424989aa2b2c5078c0d0c26193c3de874b17e62fec12495e0882317f4a1d424987f2302a0c6c5cb0032226c0c6820b11424d8412487cf0d5909260c6820b11361f7c2a541c38a4658da0c6c5cb09de13b42a480c7042218d40c6864b0f661004a3595bf27cd063641d84ed0c6a13bc2e581c32799032ea1c85ca8053172c43e94390b9610ac065818d09da10ac065886f0e6e10dc21f85cb031a00a43178e48805310ac065889f112208444378737087e10dc72a85cb031a21f41058ddf0052386c2d08321114e104426884cb020a02241f684d500d614ccb018b6916a20b9432787bd0dea1d2c5678249094e048c36c828a914f2d6462395e70c3e0d245ea8309071a2e5a448c5cb0856032c0c6887d11360064448486f913e10ac065886f087e10dc6e3486f913e10ac065886f0872373244fc5cb0856032c0c6887d113600641078891914e033239bc0190b9610ac065818d10fa226c43784391122396c9df82110e6d224621580cb10de10e443e85cb031a227c1908e211122393a44fc42b019621bc21c8e4f0b9610ac065818d003221f444d950710de10e46fe81ed01c211cc03588911c420b944548de304162284066936101d2365c44f808700be1c9c6d992e30f5922a617280890f761064144486f8032172c21580cb031a21f444d95071cf642f406c88a9019a4efc0f4820f0416473480f9069115e4b4492186771a663ca402d886f263e4d148814d33820a) (ReplayFast.packedGroup 6 0x171c2dc8950959718146528c9f0b92549c655483b83521ed456546d98db2171c66046d98d2e1924094826105ae013417c82f7055a171c0498ca50f6a06a40d981b11a1233cca8781ff1a9e10862f285e90c060d4c0ab935d069104a634b812908420af441d86d90c0a181ca248c97193e01042e28cab2a3e109c64a8ca1048e0b84a1546d98db204a421082bd1076013430382ad159e11943da81a91afe224465e46d98d2e1b624a8c9511ac51b6609486d91597171c65246d9884200ec15e82ad2a3e171c69a8d41048e0b8414e93572d711086565812919261194210418988ea227a094c2cb16a22d6409484450db2346a094cb5916a22cac16582c11a1e022c09482f916da06a40e081d119ca32cc01e80ff00e6023c032950700f251549bd950b1a5219c40f48ccd1a3211d434e86a90d0e06241c9813c96db2d640398b5116560b2c1608d0f0116023c0948065009a181c5ad8cb3007a2db400f9507051e51546948d0d00f207a423a82e125512db617c92d296b32d44165804d0c0e347421c8b59112232cc5adc057026d2246303889096b30b2c68e812916562d4423982c11a1e01942f481a903820744672924b196603fc71492c91a31276e02d86050c0e276a5a8c2cb15952cae16580dd1597171c691412985ee04a406c80d119f24c7c648412982521a5e2e287ca825304a40268607055a1a5c5658b2b1a06327c3da81a9036635fc65e4b2b857a20ec567c6050c0e5122565c60719f2346c64987b5035206cc65989ff80be04da4edc3dd08111a5e09482cb08431a8468d41298b8e0bdc02081290d2e0b2c691844500f219ec210845f1a4110861658d23009a1cb43a38def1a52276c21085c51a55276e279850b13b63392210c45d24a200d41ea8d1d051e11cc21085a11a19276e0f5860700f258bc33b8cb30d8a015c09b81a90cb91a5e17b85c70252010402686470c92181c34b8ca51926111415e883b00f219ec3a38def1952117c651845d09e6142c64781e303d658bc6bf8c8a8d2f01343028603055a1a5c4dac5b30f9525462318d728d2f1a5c2328d228d2f181c3da81a9036635fc2328cc0825333e4684931f08ca324208dc6050c920be49b09363011e54b2026c6050c060be417b82e7003a368c026811b0212042c4a8835302c605ac094831f136a349c6668ce519f24b4406c92430cee1a5cb8a87cb26ce4b4c64946978c0a181c22793810d2d26d630286072702013401f82f70c0625441a9831f023604a40b1810b0212007417c89ff13b626d24ffc0d901a24b4c64849db85ee180c4a88353063e046c0b581630216042402686052a4e00fc03b86710d3a276c4ff85c919c24b4467b49ff8c8e159cb7e8a0693b733d499f8cdc936b33bc99f8cd692a3254408d8109021633ac3028da31a2a00c40a282111aa6276c4da8d4a93b718143039380936b0134012802b0062046c08486051b4634540858ceb028a542c67f80d919a603ec01989b50ce21a741e284271a9926d67178e250f9617246a7414599a617942f483431a920a4469782431c25046e01889510bd2179c0a2811b0412179417b8603009a01d40ff817506a60a3c1a449b38c0e158c2784951804a00ac9b048af81ba036468481711a9d22a618f80bb015e07e4a0e8d59065a34da453c6031ce9227e06e9414809b007417c923700991d16301970109b228d2203c60306a635342d08d2e809b00740268c830b921f2c64486051b4631cc0198607080e549463f46ad89b22ff2026c6070c0a4e0435682f71142051c636831f0c0a368c63980fb004a00ac1568c7f009a171464485872a0e321c0fd813d0d3e1b2c2328c67058231e4122826a8d5b181430187450b661ab23a2c2f9113e1d12450c60306a631ea44fc12900660074302860708124b4c63f846518cd1d1630282f705f2007401980250056181c3a2840918fe119463396ed25a51d166358c7101c211f43238563190e37bc3a1874525c61b140f8801d0432227c91b8c7a913f180c1a9831f028e1eb4636970102e60484b8d8cdd09b22c6244dc4610366341a448d6e914011f2e2e387cb0d5a181430384011ac521f62008d6a8f971ab43e5844b10f91f2e35687cb10fb171c6ba47cb88621ab43e585c71ad91f2e35687cb0b8e320a437c60306a6355241dc035004254fa3efc0d127c11f2e17c8f4e8e3f008421346ad8d5a110c22084451aee32240b98d548db3016cb7746ad8c0a181c2008d6b08a2113463f8d6502e6352a350c6050c0e100234bc0dd1c5e389468d4683a5c24adc273c013083d0f0e925820906e10dae113856485db089c2b040198c0600a400c923103190afe1058501034509ee1b58274849317cc2db881483870e341c78b2a808b151c5d380cc803300a400c86330aa2063200cc045005214cc00c86230bde17ac304861f2ae2063421584850aaa1544a2e863903d2083c108820b0a82070c2dd83790b8e48bc22e94b3006a00cc01082911b7e29cc1a8813703521cac0b3827b04923e9c76a899e84930afc4f789cd141e1cdc12490d51faa37943de87bf0f861c24381871d076a086436186c1260e1c7c3558dd709ca53c4263920f2886394c9c48f0c857f3824716966d1bc6373472d86a11c41070e014818d0aa218e424281c307860afa0e1c1c30b72187c14a9571005200640c6945d0416)))) (q (q (ReplayFast.packedGroup 6 0xd0c0e385c704d201c410a83bf0422046a203c1c705f248dc00f828e877f191c30189b2869309a4026815d099d09a62e382150c8e159c2038215009a191c1348c850b8e0a1a134c5c702ce09a41a48cc284d3059c30182f7038e0d4c1968333042a0ab41a38cdd04d235643d682c105961a7c6a18d2725ea0914171829c868f171c1a341c7809a0ab40e38c771a5e059c0ad8cb5199e512c9c88c94838f01340e38421077e133e0af8c7a877f013410a86030c0e32141df95c2884308540e3815d077e056c203d7031aa10efe0378647159615821abc1ed098e050210fc473086a120a0e3c1c7042a013432386030c0e0ab410f835718da319ca258c6b02d632142e3970886af071c10f816702e6171c1568269069308541a3c647050f159cb814269994e3374a258cc2843f01342f285e905f20bdc15683451142326c669944b197207460289236838f085402685e50bd20bdc0e881c70bd2179430182f706a60d2402680730582046c104821f18da31e41a38c6e843f059cb5f88b683a317143e582c1009a0bdc2e381d1043e171c9c88c6d18f2320c64081ed05c203842398b74843f32246a28ce11aea35c40b3808b05c207b407084730252331a0e8c5e50bd20d14437840713b1071e1a28145a7222282094c0fd0cc501362e281d101b2051417b860306a6087c197832d063e10841608129007e013415687cb1c5e19c4339869d259e1b2c0e3828704864abc1358d450b42161c69f84291a79071e3038ccf0f5a4b4465a8ce7038e2d6a0e8c14505ee180c1a9821f065a074418f8421058204a401f8cfd19f60b84957941d259e037433886d8843f074417b8603028a0d4c18f8129007e087c0af816b04d234046588ccb03f203f409e92430cee17143e5807c84d3171434b81450c060bdc10f815f04d2335417181ef01b204a4122808b0bd217941a9834900e2108401f82ad0f96338471786710ce601ec36d86cb053609ac08d8cc90b0e082c66b8cdf13b611e466d426981b204a434b82450bd2179417b8603028a0d4c10f815f069201c40b5831f007e17e415681ed077e318c65d86dd05c632bc2e287cb198e38bc33886730db61a743659329027a0504134826b02360d5c08393130b02082c3798cc5099e19921dfc0d902520bdc301814506a60c7c01f8605077e1eb234bc2f70c0605141a9821f02be05ac0e8831f08420b04094803f0c0a334465b8cfd0f5a03641dfd2430cee26d403c421f83a20bdc301814506a60c7c21082c1025200fc03a804d0c0e0efc3a2817716b6071c34b842100ea180c17b814503a204a41608353077e1d140bb8607009a2d6c0e3831f055a091410f80d91075087e6808ccb043e338a41dc42100ea180c17b814503a204a41608353077e1d140bb8607009a2d6c0e3831f007e20ec66a933f19d9087e10f92d0907707bc210807503a205dc303804d16b606a4094803f27951d1618f8151066632c465b8cbb196a0364171941c877f074417b8603028a0d4c03a811d02ee5b04037811a83a30514210808f05f2058c0b8815703a2089c1178745077d1fd604597308e8b181c3fa88e8877f330c65688e900e60efc65f46dd848a0c7c968869f0d4a4bd4958829b107507460a2860305ee055c0b8816306a60c7c21082c102520be415681d1198632dc6568745048a1b740d481c1195e4b446fa86a506b24ac441dccbb065a4abc65a46dd9b363bc40f48203195e050465d821f8d3e4bd414d41d1828a180c17b815702e20d4c18f8421058204a417c82ad2e06350c66e824501fa22a409e869f25ea07446cd8ef1040633d414d8d5883a30b046a185e9055a07049258cf505364b246ac41458c0e0134210889b03a20b0409482f7055a34ec1228cb9028a06a40e0821f19d603fc9ff8d4905361abca0141459136108404782f926f6181c0268421113607441608d3b011e04a403a82f905ee05ec36e855d047e3bc41018ceb028a007c96946dd9972334c03a817b048a022c03282ad1a9e22bc41d823f1de207a4102820319d6354c6a4847505c61b7414d483b80ca154c6a9847512a219c441d49519aa607ec045869d0d0e1d5c17182e128b2542c6a441d183a22d6a44dc421025201343038acf19fe254444d8cb901b2353c6698b5b03da06a410c930910752b3e03a811d02ea226e037889b0c8e04a44a885631597083c08d49518c0a181c2e48d550802549c6a5483b8c0a181c712883a913733fc06c812908420b0469d8245007e0ab403b86730d9609ac3508d4b07f25c0236ccd0900fa17243e5469799d2334467e80d9267d1086094803f04c2013432482f905ee0b5c34b86d908fa037403c86710d3a226c64d860306a6254418f8c8b084205c40af8c910f5a3232210c647194e5b943a28567045e180c1a9831f02ae108464692d1191d25463018353063e191c0b5815102c6329c6468567159e324244dc6d908ca254417b82f90d2e0ab43da81a90db20374094803f00f21194338869d08fa192413082d7009a191c301860706a60c7c44d8acb026e05ac0a8816300be159c6818d6519ae2b3e3a281ed02812b2e36c84650c0a181c2008cbc913706a40d88acb0b72226a565c6050c0e10842008cee8843024ca8781ff084125463028607107710046a546d98d2e1924094826105ae013430382ad0db220ec09b805f1596) (q (ReplayFast.packedGroup 6 0x22407083571af610e4604435780fa3a040ae8356878310b49fa4357802a3a6403e8e810402083c74e8e9b0aca10d42608bfa80fb005474c847302823a240f483571d0a038403e84cd1d3a08441058e911d0653b4172832118cd01f600a8e9906ae3a1423980e10f5235ec03e88a886af005474c847302823a2445781ff040a080c6bd8e831d3a3a4406e84cd0f7501f600a8e9908e6050474484c700fa3a1445781ff040635ec7418e9101ba1eea03ec0151d32038463181411d120d5c1e08c78802b01f474f80151af6031c94b923725d63a4cb9680210b3e28242188295884e3a5203ec0151af622bc74281411d12172474682dd01be05047448c7b1d3a1fd403e808900163a0c10382091d023a4414a8321117d31ee63d820f1d0131ee1058e8304223a440a08e8906424cac45fd2bf1d22050474480151af64e6445f8e8680fb00546bd81411d1201a40f480c124861b74740807d1d3a08441058e9126563a0a03ec0151af622bc74281411d120a54a7682091d2201f49824295802a35ec0f4813f00fb1314454401591360504744801501b23a1410081ff04063a047418e9106420a547099243000e19dc03e401598fa050474481e918f63a542d0843f002a0b9474883c1257601fa63dd39d1d2e31ec74e8c8725da10a47494c8782823a2403481e90ce2545416e8c7098fb02cc63d8e9d0feb11ec23c87f498f7050474481e9041e084474096291d2131e61908e9098ef16e474b4acf81be036c4d9ce85115e35ea1e0c1e9041a08241088e8129da0f0474e407d80fa112c21f8e930e2310a474a4295840207fc4d98e808283050414a8d7b14ae31da14ac2570282080474280d900ca083c74e820d1d2207a403b8679260e1bc45678291052a09347458e870e222d6c74684750b8e3a62567ca570281095e01f951f1d0d05065678e810282095a567c8a7159d095e1478e8504063a440ff8e8304ae0954745837906b2089c4f34acfa6d222bc0bc8e9b1d0231dc18f8e851d2a131c1ab86a70e5a31e474e847b159e0dac50f4c7998ee0ca4196952904163a0c7488e8b06f20d644f24c778522031ca6f4c678112198a0a0c141063e0a4a0a0cd7b01b207a4a8f8e87007e4cfc03b8e830ce2082c34e8e9d028213346334c73852a022c7454c718b8e3a3203dc0dd00f531be4538d7a98c30b6c6308e8c98db08340a54c6b852a3a2a631c21f0e8e1a9a19dc1ed03de3a0419d8e9094b30b6c52c4c6181ee3a645b480cf01de35ec07b8e9901e63a146308e8918c6319e9b48e9498c703bc6bd80f71d32033c21c94131c5d318604581ed05c2507493e9629063e11d47478e911d3a311e1de8dca981311d491a4bff842216e4b95854a97e73a3c96a8e86975f171474f4ba780da03bc06640099d3a00242608b6d1d352e6e1aa81a9033d002674e87ad0e460ce4067841f001e0024747807906660cbc9838e891c463a425cbc1ef05be1a1a5c7c5c301f12d6e04582e30e4d0ce619c8b6d16b62dd60ab8e8e96db057c747433982ba0ce25acc2dd05c23a349b28e8a8673322c0aa8b691d322d647488339067a0f9c4488e9496d311cc23887f58fea3a525adcc8b02fe0cdc195832f1d222d6474c847316b52d667428e9b16b203dc0788e8d02fe0ec41a5834f13fa27cc26d89ee96b305240378c8b0dba05fc19b832b16b22d6e1f38e9496b311dc9738e9696a321bc1414b3d9d1e0ccc7444b2f85b60b747458b2baa523a22448c47b11223a72567d5a7252e3a4a565c0dd00f12a0e071848294c310e421a8d7b02de3a6a52cc2af05dd295e1998e8e93b70cb474749b5a73a3a524d9d2d11d052546045964891d33a2ca6d8e82915f05b474748a99d36229e0b98e8e91430abc3cf489b8b863a7a448c47708e63a5c74c80952c390036001800d257121be967883b8ce201fa3fad39d1d2d1d163a28e8e8f9754a474547ad9d1e056c0af8d7b087a3a6a3a2c1571d0a07aca6e8e828dbb056c74746d9a92a53f21b1c363070a0aaa34bc385013e079a332c4b928ea53022fcc5f91cc610e48f245f9885a10cc73b45e99d5e3d022f2ca1b071a278a2c3cb3d175e0e2c5b444cf96ce2fac1c58baa8843101c59d839516e5101e1c7838d16590f0e59e838f071a2cba1dfc3bf14b2298c1ca8a82877f295c530838b14e10d2690a8b66868f480c59c429b81b2085a143c37d078509a62948da0838f53dc7cc4145828a3ea42318e98828b119422f8e968237037c980404d809a05140e38c7104d205c40ab8c8518da5b9426384c51902321c039811a84d3013463d81c7828a180c17b81c706a633fc134816f114d09a617b8603038e0d4c0a28cff02aa334c03696e5098a354c08dc2050235071e0a281c702da05cc1a38d0a838f051467f806d02aa051467f85e50bd20d0c101811a828b013417c82f7038e0c7c45081d105ee071c18f860306a608543238649197205140f382690b921f2c448426985ee180c0e3831f06a632e415681451936013445082150c8e09a4669815d050e229a134c1b3008607b4719414585ee071c18f804d0289071e10a804d05ee0ab40e380710b8e0d2420388a1190631b407081ed04d205d4635832d289603f43d68c7d18ce1a7c16082cb25ea31e463982450fea0a6c23a8c6f0236082c64342698bca17a41a482f7009a101c450826902d6) (ReplayFast.packedGroup 6 0x35ec5678015087211cc0318e8b012603340378e81038a1f1414641c583f20714748406381f63a240078d7b01660b742398439048e08347488291038a3a049eb8091012a3a0c74b83d900c61b7c39a82a1030a11620e2c025002a322c0f981fb03da3a0c74e8e850122033479c864d038a14040d0429181f63a240458473001e35ec21c80b305ba2b3c146c0650519083607d8e89048e022c239800f1af610e405982dd159e0194106828d8d0e20ea106c00f1af610e405980fb1d120b745678b5103f20832036c06d113502ce0598e8c841b0c7c3a28e80828710e456540b381662eba08ac243007e2b2c13586cf0cf102ce0078d7b101a04540598e88822b045440680150b424f1474a4115904a01b203ec43f0cb101b64068142801f10ac74a800f1d3e0454744806d01de03c4746807d1d3101b60078e9f101a01b40a1c015019904564578e85052654a4147951f06763a2c00f8e87246e022c2158e9500d6033c07780f11d1a3a6416d82af08e64aaa03ec2dd08e610dc2d08a830e864bcc36a93e8801f050c007820d1d29003e1468e8d165e1b7474081431d3222bc742807d115211cc0f68435098e04540078682822b10d408a428dae5e00545d3427d81e23d3a0a1c5a5113504560f684c70f7503ee00a9592816700549ae829301ee3a64038ce8f06660cb419a83291d0222fc7484063959e4c1c03f402b9d0a35ec015806318e100ae015802f012a3a5c23b829480c702cc05e80711d121e9c7ca8063063e3a4403f8dcb0cee0ebc362821a80570054a2e8548804b00cc63c8e9502863a0c012847b08ee1a3474e402582863a0c08a8e8105ea03ec012802b002a0edc74e827d067a03341468e9929e64dfc742885d1d190a36148828d1d090a4663e8c791d2a22bc5308d7b05221cb433d807e852331e474a8a61076e3a7413e81431d0600ccb07868c851b0cf463e827d022a3a0417a80fb03da4b8213ecc7d18f23a5408a8e81098e3a6c1db8e9d04fa07b49c38e8484fb0cf408a8e8105220c7c2db8e9118f23a542638e9b00ce0bd439393070d220a3474481431d060454740806705ea00c44a8827d1d16090c1b694d929b63a1ca8182ad075e4ab47464691883201fc6374291822a3a0417a80fb052116de08a8e81051a3a2417a80fb06420a4619e8662851b31f408a8e8105ea03ec018828d1af622bc74281ed067a0a4418f8662851b04547408c7d05ea03ec0188691051a07e474880310b6d1a461db8e9d02863a0c019808d0d1b3a5c344c50b08b90ede08a8e8103f631e474a84cd05ea03ec63e92e1067b022c0468c771d15050e0a18c7b1d12045474081f3011231e474a82f501f60094015801518fa033407b8e9908e63a3ca6b86631d3a0c7c1908c471d21050e08a8e8118f63a240a183211d220c7c0c08033003a00940158015067a0454740801503023a340a1831f18f63a241908e911d1e0edc74e8acf03e60bd404480670d1a1a2435580fb002a0eb42dc835518110ede0158025006600746e583ad076e56bc5ff83768d1b04547408c7b1d12050c1908e91063e060463c8e9500660074012802b002a11dc74b85b9067b0eb4ad7881482873a3463d8e8918f23a5408a8e81004a00ac00a833d1d22050c2398891019a53cc6bd87a71d09050e746833d1d222b3c08a8e8103e6022463c8e9505ea03ec012802b002a050c26684c71d3a3a6c9df882f270e229c07c433d959e31ec744833d18f23a5408a8e81004a00ac00a8473019a3a6407894f31af63e5474245b793b60a4219ec1151d0202240f980fb05ea198a144c36d1d150036006828884930c8414141158056009400a80cd019e1a347488c671d1201a40888e830112045408982f50066322c39c8e97067a32342fb85b704923a2c18f8247255e1b4c36a92f50e661c9c150818516b50cf664580150222044c08a868d1d221ce474b802b004a03340678e8305ea03ec19e8691075a0eac1aa83af24be3a3417986eb0d56381c63147398b6a16e434885f6865f0cbc7474691867a2052346c02b004a00540668c7d02223a0c6338e8900663234348868d1d2d1a460198c8f084e3a5463e81111d06022417a81f518ce3a24034802b004a00540668c8d0d221ce41ec801508b23246279854a991f31f40888e8301120bd40fa8c671d1201a4019802b004a00540668c8d0d221ce474e8c8f1d2e13dc5ad4c8f9d061a3603485b90d1a3a2a646cc8d1d3a11ec14a4c8d802a109c74a84731d32321e242854898fb00940158015019e0332633ca5718cd0bd617a8c7b80620a3a63cc033084d319e01882909813381c74b42f59d120b8474582e51d220bd41b680151812318e74e8bff97fe126c2a54c099d120b8474585b91d2e0b9474882f506da3a0c1aa80bf01f600cc27b8e070d621ce45adc45907b20a5217ace8905ba3a3400a802b05ca3a4401280cd05c23a2c01882ab05ea0ea25acc01516b12cae0f88c08936707e4983806700fa2d6c745867100161a1c1728b2a917f07e4033807d04ae22fc98393691d2a11cc5ad87ca917f01f46458e251d260f8403c843905291fd606c80788f774adc20f43578cf61d1c6f7407d81ba03844d9401580fa3a5400a820d9d320506213939d07b653dc74b407d802a3a640a08e8900d207a403e8e81041a081c10782011d223a0c74e8e8505ca))) (q (ReplayFast.packedGroup 6 0x134c3ad90a2936b13747ce4141828247d20e2c381038926ce090946492a3159c94b817691d304ec1f692cd0f3651143cc48bf8132148c90f82ba915f0dfc2948199275922a6a8385ca914f022c965489b8aba4b7a448d2ff1afd21be154825e90bb14ccaf2483b89d218e227cc53709f12096aaa8a46901f15a40c7474d8bfe1d323e5c6110f8b17ec98c47bb8c7e0c1c3c843158e96180418a87908b1718043ca86450efe1bf42c547ad8b7e09943bd86f50b175c342c547a98ba219423bad53b0f7a1f0c37a87090e3a4c4c9a4959922751d16aa794808e7314bc0f381dd06fe29da39ad25f00151cceb8b82748e2315dc2dd46eb88e61ea236ec1ed04311b4e2d3860d25d11b3e30c87550eea54821aed28d0f7a1c243b3966306b91abe0cf81a50416143a34ace6108c2397a348c09705623b9a346caf507f22bb2341d5230d060fc4504468387f2548a33cc5211ebd197e1a595368cb311ec260841f0b6f5c1426f45a187160e545df45018892387498487f488b303fc34a41e383c6015c0f041e580ba01640f243cb8f1e175c2c443bd86fa0a9cb90865724090ede1c096d68733015c9d2436396522cda1a1c5c10b7a2aaa19ed22f0b750cee2a08268867318fca8942d7854e0df416b43338ef61bd4ac4858a865f16c4a568061281d0cb6300922a86530524184901885eb0bdc2e5418f87f2063a14dc5d724450a561c281e0852314ac2b3428d8c1e2872144c0952a090a161bd83cc84af192c1e642558bda17d41a1420d8706522a0e2c2f7079505062fc84451cd904be1c1837b033d03ee29081212b7212aa062c5c1269d02fe2e080990a464d4205dc48f28e102ce26a947480c70dfc031407d864a13143c44073a0521e4c14e86af031501c608293c280df1364036c48b07f2147c2514063a90e00968538548802b08442a4400f854e16ea006c37f2ac9002e1c183ce80130824097400781c25062002c007063e003474480091d02001403192a51d0e31846354007800e0034744800500123a04031806f1d22002c7458c6117e5002e0378e91001a3a240048e81001e35ec0058063019e009400a825500da3a0c99f8039007e3a1c15e827280df018c07b8e99001a3a240048e81001e35ec00280bf0176033c12b80770ce226ccb0a406d86da543ca6c921d0a521a5a006c00d1d1d00ae1a9863102ed00360078d7b00c6033c0068e87268a19ec3a38005018a2d6474c82dd1d1a02fc2e28e9f08a2120a006c00505ca3a4416e8e8d077a0b847458063018a2d6474c80091d02003c6bd80cf002a540c1b68e830b8a3a7c1d58451063e4cbc03f400b80c603cc003ce8d165e00160318005000e2da4a794007800a003c006806301f2001c74b800b1369001e0048e81001e11e4003400d800a018c07b8b691d31002e0048e8100c6003c239847b1d3253cc003c02b1d39001600280730cf21bc40048e8103e63a0c00680071d12002c0368e8d004a547c743806f1d160954a8794d906c60b62037c063019e2962002c00d000e3a2400580091d02018c067800f1af6019496b8005007e198c743831f2549002e0048e8100c6033c0078d7b004a0054645808b011a022405b800300163a2c74b8e8300ee09541b6950f0ce2536490e869d0a0a04f434b95fd27b1001e03180cf00de3a3403883af2682018c067800f1af601dc0398003000d01c600680091d020054038800703e607ec7418e9d00e619c49678dcb063e0ea4957828880e7018c0048e8103da3a14a7980cf001e35ec712807f1d262984388400780de3a340048e8100c6033c0078d7b00ca1a1c39392d7242219c436a800700fe0a1420c842b1d2901c60048e8100c6033c0078d7b0116022405b8e8b1d06203c95e406f801a00247408063019e003c6bd80f31d0a07b495e8e8f063e0ef4036808b011223a2036c0091d02018c0798e8503da03dc74c80cf001e35ec032868725ae19c4020807f1d2610e4388400d80c6033c0078d7b00123a0474881f9001a58a4744400d801a003c6bd806d007e4a94743406d80123a0474881f9001e35ec0328063019e4b5c00680091d023a440368e8906422012036cc73001b3a440068e8900da022c3e5406d863e002474081f900c6033c0078d7b00ca1a1c39386bf25c601b40048e8103f2018c067800f1af6019401280151d3253cc07b8e851d1a4b441d883991d062e6c14d406d801e01c46bd400d80123a0474881f900c6033c00796291af50026012801502962cf4006806d1d2a009400a814b00c6033c0078d7b00de071474c80f9087208e403f86710a920022037c00d1d1a0b740078d7b00da3a54012801502960ce403180cf0f5a1962006c025002a052c006832f1d2100360368e95004a00540a58339063e01bc744800d0b422eba006c063019e003c6bd82e501e63a140f780f71d3210e4006406f804a005452b814a80db2db401280150296018c0078c8b00da53cc037406d804a00540a58063001e322c0368e8d01e601be0bf833706560f9a036c00f08fa018c1738b7501f1018e0368e9900c6050474a406d80c63a54039806c80c7018c05e806e80c703ec74480631d3207140078d7b01660b74567807d113507162d0889a80df018c74c80b301f63a2416e800f1af62b3c44d85a1087e197c74b85b91d1621bc3684063816603ec74482dd001e) (q (ReplayFast.packedGroup 6 0x3b36405913898ef202c63b4ec79016561a762c80b2a0d3b0640593629d7f202ca854ebd90164d8275dc80b28a93ade405945c9d47202c9df4e9f90164fe274ec80b24bd033640580cc806f202c01b4bb59016484a462c6030ca916162df82651189160e3a897328aff01bc5da457d8c1e122c18385830afe15f42c285e28b07183c24594670c4a1e6c3a587bb0b06578274dd3dd0ba6544a74ccb2f1ec53a5e277967e9d2b13645a14e938b4e282a5bcc4d916f13a468f791e309ee4172747c12113fe00126ebc37d1bad3a3615394e5001d3a2e31d8a0e815702acabd8f909d1313646004c1397ee0fe46094e879016126cb3d80368aef202c2bb4e8589aa529455f436d86da068a49fc80b1a660a9c00785f3050e24fa34ac6951b193a0e219912a9d0308ec1e64e758eee37aa738c5bd1bd539a61c192dc9cbf10cc8594e3f8ee6029a717c527293d38b676284e90bda3412713c37f2c8938961c4956e9c4711cc20f4e2189e61172709c6052465381e1c58fe5241d38160f08dbf03b937d61c282d09bd718f49234d559aaa4022679c30119e515fe2bf93dc9bcf16f4b7a4de583e208626f1c52b0abd37866aa90069bbf0aa41bb4ddd80be581a6ebd48d2925374e24992169ba317dc1b7825a9b9b283451d85a9147d1fae3f58e7b296a47e2451c25b0b751fae3f588a31ce1371e866863121ad323664683190bb617848114db78a5e12fa6d9c5b109da52ba54bcaa109b22a5a6d8d711137d36ae6d581b1035a3d626d5c00503563b224c6c97f12ee14dc4c64d2981223eea346c68d07e22c02586cd29161936a66d48f0501c63bb26d4c0d501ae45626d0cf0b036642826ced02521863cbca258fb29b370abc76748578862215a6cbd1ed23fa10b49034d89929e060c5db4d879366048465a4bcb957e2f5c26b8bca9b0b07b40fc90a48a0f021c0468eb687d3141c1f447c7808e1f1a6bec995130a14dc4bd4d7b830659526b9c37d06e1356e29584be9ab3131c26291729aab355426684c5238135568e184c7239d35262478bc287f7128402583fa8937126c6a44d53845e14b414a4d49893200da6a2c13903da3f440fd9034847f080c11f4d438ace08142af49ff9afe27fc2ce4d41869e187caba4d3f80b209e269ec23901f134ee31d863f176134de2de8ec6974332845d08d009a6b34d40f981ed03f240aa69acd3503d607d47e34d359f6e3ed2699c37d129b0a9c16a48c58c0214840909382849307e419088c5049124be2628c60925b24b4497894c9a57192c98d83d3046e5422694cb1b0a6e2c22691d54f0c49348690a921b21a9347631d94689a3707c40fd8fd29a33592c4e34d118a46147c4ae4d0f80aa1022686c51f2665342658584d91609341e1858ee8908b21140ee4d01807a036403b4845ab52069a3c0c08b05b61c9a0c7c51f07f21e040c742bf8232211415f84b899fb13042629002957716f42e08aba96d316a45b44cfb870a241267bc245114d1c1e1c58707199d33d60bb923701de03c48bb4cf38c224a2a676c5fb205d33ae39b8b8299cf0e341ae4ce581da4baa671c5a52d651a961c583070c221c0438c8323064a0ed41d992a301be0b743524ce18c961c643de83b516065832352d2f10d49337eace8dd899bb023c1694cdb876a4c7498a4cd78066008409b4ccb99961b0a1aec1830a3a0d72496c92f1259332e9718c60925f332c497895a99ab495c4ff492f872a24ba581c2151605334eb0693230d0933461c6863b0f56194c98185d52275333e1c58f9299970e341c5893c99934864a864cc787ea03ea662d1350d09276e4ed94808eeb0e2c18387751bb1330617282e3221132fe3398076997749d4b064cb783564d2265ad5490635133e2b8859b2966494a210c421099d0d6e7c9835b18c24afc3684cb18d5e1452099c12b026600da414c1eb10512cbe2de8b2e995f03d4a844cad83d658ba280c0410a0120be108882e84930b94124421f81c2087a451c437114532ae06d807e995308ec836477d8c761df22cac52128e50f0623983c084a7094c2ca41df85ee077a652c03b2d71328e2609622994306acb054c9f86965a32011c02f00450ba631182e8992f149ca3e41a7840e069a64ac0eb28a113d631f84f48bc717fc2f1419586fe0652647c5fb28d932362ff929e9917183ca144c7d8a423aea119c52d046531ee1c08fbc8efb18043be4c798b7e36c263bc52f22d9008e00d802285d3182c174426d870209b2639c5ad23a931c61ed83e50979093e13a8279049e5b42637c0e728a131ae2fd86011621319e073966498c7017493f482981a620a2630c1f32d55089611283d0988f0ac4b57468f80ce07e43474c0980b60f742024bff81aa596234bc36d018e4cd4878810b0d2d2fce10493628cff035433f45f98bda361a0a0c1410bf210f421a842f1cc105060a08bf3089211047354bf3a3ae113c72e4141828247625d7d5fb23392e9e29584e90abd1cce39982d8973740443154b758e060c8a5b6c2f70e6609b2367c4190d9d2da62b495c68cbf0e0c32f4b5b804e16ca5acd35302952d46acd93f3097108362968383299a083259ec4eb28e92cde2969266965f147ca204acf8bf63ee2565c52d2dfd2aae26e95ec94c30e2c7c981ab1f9129662fe85a90ad216f492095c694af14ac82049dba63a4d223adc6150916) (ReplayFast.packedGroup 6 0x3b324a0c0cd2da651e245fc2d11a7e0b52412ca0309b228023dcd6bd09711e7e46f84850b951e4e63184bc8eeb14dcb064707a84e5712380c5c1117d0a161ce82848da314847ee46a58a4214644c0466f825a00da2bfc63b2529129e2458121196a12921aec52312110d6e291851b12c10c9608e96ca860f01b450642bf8a321234b2d9312835f4d64581865280db01b40d789cd141e0afc18384d5064a0d6c5be8c0b06ba3ee4a5286f3094d0d6e192806d035e273450782bf060e27841ad852309aa17ec745835d076e3ee4a5286f30f5604742df882486bb28142fd8e8b0b7a33aa1adc3951f6e301428e895d180a59545fe432580da23da183d4810f361e643848307064a0e547c98fb9030615fc4ae432596fe2df419283b71e610c9629594810f36181c7458f0324c649245324307928238e42998a5712c50afe50789cd00da0afc39b89e10d5a344418383950c2217ec192835b0e021ef403e8bf086b716f476143259d16136419286f52ad22bba192c307072a18442fd87010f360c9419192cd06b61c3c19cc5bd0c890afe50789cd057e01b44e68a0f067252043cd86f516ee55a456a433992820afe1ca928e835f01b42d083390d4a283c0d782bf16fa135430889630cde14cc1ae927718061ef4a5286f5094f0474253466f860e184433787930e161c3c38187c300fa2fea337c1810306579460142bfa9022df43cd87990e123ee47c989630306300a0d7c6a50c2216842fd87b909aa19bc0d78bbb129e0afc299835d24ee2edc3de8e850dea0474aaa8ae2857f14ac74585610abe38042de8ceb176d06be18384d50a56184474582bf0da22d0410a85610a66594c93b85a70f7a1efc384870320523e4c19181af24c61e7a368c30709aa184438382150ac214ccb2992772b9654ec2d387bd0f7e037c70787090e06086481483230da21b0a383d57f24f213144af42bf8a56259438382150ac214cc15f835d180a124cb4d47078e0e3eec4ae466f8a563a2c5bf8b6b12821dd410a85610a6649dc2de85230cdd1dd65bf957f0eea14cc64b8f028f7352043dc879b0f3214cc3848b251f723e4c6c487b90a6614ac4ed4b258a562dac4edd0f709d6529a352c5a116922d1c592893116661a9490586a509aa182c2fd852b13b64d2410a85610a6616f4291865293b717ec38c85bd0a463b0a352c7b913b614cc10a8b450afb13ac2958560867301b419c857d0d4a1ab455f8e8b0b7a344457a4b418c224ef2368c6d50da11ab63568bf495eb17ec3dbc75f0f7a43523bace8b0b7a4d62352c3390b033a245fc457d86723a545a0433980da0ce42d0928f0bf63a2c5c18c1517f225a4290857d18010ce65a48b47164a24c45a0860b0a4216f419c457f872a52043cd870915e21d149e393df04c21604544406d940e08cc2bf89cd141e27841ca8a0900da13545658533140216f428f87b680db2804a40879b0e9601b45014581852e077a2bfc5a1168615fc352877515ea2ee418386110bf63a2c6058d2109aa04c4a3a94a509122bcc5bc85812ca52de6601853717f52bd6119857e8eeb15fc1198b7c8d4b08cc608457f940e2de42d08b431b761a943ba8bb3157e1844314879b0e9615fa3bac52d060e06a43ba8aed045e348426a85610a6654ecae5957f197658d406f82672b411dd629683070c2208bc69084d509b21584299965324ee54ec2d387bd0f7e1c24381835b28851a962968bf517762bd411786a50eea13542b085331976334cb1a95cb023a060415b8d5315191dd63089215198a47ccaaf879b0f4a060408e87090e3a354c7038a8c8d4b3a2c3528fbd09aa13642b085330ee91a9618385fb0a324584322923f0ebe49c438e870f1c0e1a925bccb4316fe2ddc2de8b791f7b1844745851f2a2536ee60a8bf90b7a36ec6004b43968e2d1411985bd16822d0c6ddce8b1b753ee61ca921926061e242998fb91f253eeeabf87070a663ee60c095e49f6f149c2498a5709d60afcb4d4581aa661604b1a4ceb830614746754fb5846a002a796c121251533ae3d593030f25083611a9547041a2b2a4aed17918091cde796895c8b431cdc2d08b32834f14b4117944703c24e440d381768b431cdc2d08b6a8e6f33ac1c5873716913ece2fe953c9f53181c295925c9f3b0dec81b4f9186021b4a7bcc52f291d3cfe1bf8f3e91d315a430685fb11d13d8e29188f69ebf170454647658eca13ea782cbb509713c0e4a0851d16f539ce29189629b233c146c8846108be3bfa6c8d19108ca3c0a34ac6951ce6117c2328d909e0b3c148d2846323253cde79b89b69e9b4cd40054f41a43a53d279fc1310a5e08bc27581e70ace5a9c6db4f399ed2101279bc265133d3cc65928a65278e2b52797c30b0689325ea698c96846714bc1198b3d026213ac1178db70ace158402d81191c093cb64b384d912bd08f611e80cc9a5303a4054480b901634a224dc80b093534ae4058d2a98c7202c6314133901604ca683c80b1a0d32be4058cae97e7202c5f9420d90160832454c80b11511c4640587108513202c144473590161cd2794c80b25cd3c86405963e9e3b202ca844f1790165c92151c80b05453c4640595b49ddf202ca3f404590160112774c80b2b913b76405944c832b202c0ca422b901608aa76cc80b21953b5e40593fa8617202c1854ed59016599a768c80b2b5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393e7a28e4f086611148df4f45a372394421c91b69cf73ad46e784331d66001473d81ad1e89049e07e81270ead39ae23d84751cd539fe222843922cd071eaf58dac828b05140e38f969cf73d542198f5688a3110c2288449088239ea228ce67089e47a2221c4512046110c2228e7ea04739dc22592069e67283447b9675141d3a0e29192629c9f394c2168e549c6f393c8d94bfd97fa57c2265c4cb180d370e71b8e10907f370c799883f1b8939be29592489ccb11947854e63988a3b649f34e37a23210e488e48039cca200c73747cd8f9a0c1a228d1ed23ca11447314bfd9ea62ff271ac0d3258d38568628edb056644226c9cd931c29386e81183cc9c2f45bc50d4e159c3638542168e169b27364c22284392251364e741912e9b1f00f401d80049b1b36346c9842d1b1d1fae71a842d1c6d1f363e687ea9e67111421990149d273824b234e4fac42393a6fcce931e652ebe5d78df92c323922834d0691c9210d47225069887a597a799ce4f235e10e48d14df9abd210b47214ded9bfa37b46fc4c038a46300a6dbc52312912bf657e89210a32247257ec5210a3a2bf246ac1311b6d1a963528c230a3a25ba3f8cf330fe2147446a4bd58c1a183c5ea4cb78d0a32dc98950658b7a2b3a82fc03b0311417626e90728797189c3cd879d0ef60f2a82bc4dd1d3141469c88e109e5b0c047965045a7fa3af4b7080cc95f730c426c8c4291a33ccc4684aed95da137426d8afa95db2bbc26c8aeca0874e44a1c82d89807146c49046ad98061ab26a4d6791a9141061bf82329b6f08bc296838503ce028459e84eb2b1636da81fc5c10a3e0fc47094e97884e0f9425b406d8c4601b26e6cb7f1b99311e0688c468537173c14d46eb81b21baa1b6c20906d93a362968e968a0f0df474644918112141a03ec61500f9041e0838490a0770b7492643cb8bfa0f2a81cc63b2a65031629180c4843b036410e4f17811e3c5a3b7c1f70edd190621f96968537190414d469185ce1a425cbc0df172d001e0f880068ccb29dc3324f11a4d63c4281ac63f247d2a5e54b8ab485471b841514ee9ab663ba2204c05f08112ffe0438bfe8b03160460fc4db09ba307a6a4cd49178140be11a852d173a042ca7a502b826214bc14a50278a4626420c9c0c70325409628f8a12a04705f47ee8c6c9d0b148c742501f8a46146c47e50198a46147c48e5011847605fa804c1212e65401e0758f309fcb183c3088b569fbb05fc084817c9fb7461c8c284611df9301698893a31659161e1c08c0503bd0f0e1e185869fab4dc46144fd393f2169c4fd4fd1acc228c239ac51f15fd08c60638231075a1cd27e4c5230a3e25ca7e3c51f26593f1628f852312dd24ce28f85231265209628f88249f7b148c49b4fbb8a4624027dbc52311dd3e4e28d8c4c9e6330141684f038a4204849854ecd9dae0f3a74dc0e705a92d165a294a49d2b148c4b44e5d8876394a3e6d0270f9a39742218e6a9d275b1c724843f23393a268cf843f1c951cbe0ff872e9d0b146c4c04e398c161942713c38f141d384e6478e9a9c1f0264700c1210009361e4ee91f3138d323e2ec84a2983b0e443284c0f8a4a32c22c1d2090242160c37d4c0389b6137460e4bfb97e2297a5fac05900ba079a4bac52d24b924fe31d8700904b148c47c47ffaa263a94647459fa7ca284a267c5c1135d11be292859e828f2fec5bf880d0b4a051c2958573099e11bc53a8793976a04cc864446f97f6169423785cb028e14ac14892690ac6159c29984d50fc62fd22cfc5410ac5133e00e83ff099e300a237cbfb0c462dfc013847d0b4a051c2958bf50c7611bc1f6859f25fe133a237c5fb1c1e23dc237899e899f16942b98605101a16642f885eb0f25051e3118b7f004e2fec2d28c0f17ea5754700860b099e172c67582610592051c1f6949b0a4a25d20a3cc0f0b4a2dfc675827117ea29d4147880d0b3217cc2f58eef104a4a3c0a395d6899f2fec607862316fe009c2d28a750c0a2034242946b04e24eec9758cbb24ae335476c893f099e033470987ff2d8125d64ba88259b0e209262dc22702e9303e5bf85a518b6303a707c5fb0b5626ac2378902981f16945bf8571181d380668885ab1b77148c4814d89890a4f5a6c3c5ab09b6288a6a9c121192d316e01a802104e6316a69fcf2b20d606b485f4c8f991e175430686fd062e2c7a675cb7f19a71694a354cbb8b4a503a583c5c1149525d665d848d091625d45834cc586960e840a4833e92eb1784246848b1b0e25d265dd485094532d691c896c995f17045454c978b822422639c5c1148d303e2cc93f10b352fee5fd8a0698173efc9434c05a7760b52601c80d0b4a167c2cd83ff1ddd30069cd85ca97fb0bd465781c497f716ac5194bf5981e283a5f8d4810f4a1c743cd8709071a1d149429326977714ac3038131045e13ac1198db70ace0dfca3d96a703cd0d9608e83648e0f0fc42e093dc86cb1c1c7134221844228f212ac25506c908862d38a40832708841c1852903262daa5dcc03505552dfe6398e9318e628225bcc17902fa2dde028922c852313ac11d829096db5bac50944bd82ea50dc25e4b6bab0653d25a2c4930a4e32c408585149687147c291851b12d52d06a7589bc9667031c2a44b2587022db2532c4db1441276e30384930bed25964d989ba92c30e8c066495d8f72) (ReplayFast.packedGroup 6 0x1d2c8b78af922822c2a6ccc38105ee228c136945118de354e06395509963106c6588cd30c2218943cd86f52ad21d2c47d914111ed32c631184dd0e6e334c3088f2c98a30484b2d9568984f3b0c56b44b19c2645bc582441b8962309c20d81130702334c47f89d50c220c04313879b0e1215c46228fc3114641b44f3829706c2060c1db8a28984f106c4df4c1da94617ec313879b0d972afc3af863f0c7a28a44f3837b2dad12c6669841b2b821b2ca518c1d159e1f1431e85db2516047425894a5145d12c6622863f0836044c30284b12b1e279a60ec41b157d2d162e1946a957f17044d346cba94643fc2eccacf138d106e089946b0b860a42189cacf2b6e18fc4f6426b8bb2128c613425f8c7618f46284115854e0cf2089c113188a097c4518cd3022a188c1a984d5218e3354ae18abf0b02336cb2982150a6659f40bf411582261354622825f11460e9c156946b0ae218142bd8623218e0d4c149826b294a2d149ce862113b6043418982a5183e170c08a426ba8d60a4c31183530226311412f88a3218e0e9c156857b0b8610a408a918723064e44a1c9437086a0b649b98f15140d044e20d862304be311445183a7055a0fb4ab18cd30af657040898cd506a60a4c312879b0e961b2c8c484f1097a015402d826a8d973f1c26895e106c509ae86c91151f0601241218e411dfa09ac06886ca897b495caef840309363d5a089c41b0c46097c62288a328d615c4ab18fc307fa124c2938353085218844ed8cb1096613ac60e8113022e57947aa8b33040a12f260ec5c3183932c61d39189233e0f0e1b185a108320f0a60ec8a3074e00dc1528c1f183a46248cf8e4b235610e42d04c1d8a4e124c65884b32116307260fd39128720b4a60ec175287e38acaf2441b988a097c45186230ae2181460e95df24ae0c4c20d4c1d988a0ff46cc8c4504be57044518cd3183e18943cc9219183a28da60fc25f054a31141fe85711f86558c3c94b098c960b62451d71f00b60b5a170c2e10d9921be58484db15e5133e291846c877f089c11c80cc84bf31141f68cd3077e097cae08623104a189c3cd86f50e96133c5678c1f1e65133e32190f721fe13746a98ed284bf0efc267825f188a0ffc1fe86230ae2558c66986051146413c4374c4fa9462b3c51b486fab820e1c5d1903729461f1212fc3bf04be133e26a94a50a4e31141ff83fd0ae2558c302864d070e04cc768886e84bf188c66995c10c4e1e6c3d287090e3a311430295630ae20ff41ff88a32af60d4c26790ff1e0e0a4c2b8886f04be0e9c1c8829727be313a1dfcc4507da334c1df95c10c4a1e6c3a590f11c2f20947098e1692cb190c4b250ff8b82265a4b2d0f72bc2259447d50f78b82268287acb6f1db2126c1b48514a1e30efc2e08997134241cc476506982fe05ec100814a877f558c62283fd07fe41a41df8ed1070e5b5a875c62113b541a662283ff07fa15c4ab18605077e228e2fa85ef1da2117445143bf8c4631141ff85712ac618141df904f90de3c1e5da904e895f50dc0768178877f188c62283530ae2181425783be991f323c3af43bf874e3114abd8f0723120efc04c892c895f12bc82741159c8244548c390d920d20452437c29310dd106e310841aa1cf577c7cb50d78a4623d27dec5c1122d3ee626e87f29b6f3a146db8fc51f723ef2869c60b0c761f14865c5bd2195313e1c88c4f2512277a867c0991539432e2e089a8989f0e44627899aa18f0d8c26d85a0a187089c176820f12a14306152833c987315c461c502d9c12170c0a04f4787e21d2278ac64b09d640b2485c905013226b2484c90b121a45044844287850e0682787c3f108323c5277bc29708ae4f9a765c5230a3626125c8c48d1721379e1fc8de69d6703dc2434e7f829605da71dcbb521911fae71d8e7f0fd530e620d859c982730e42544b35966a304a6cac5fd275d32fe7598f470009029605283990acd1b2e3658cbe9a4b5c7c02b82d69a3f3b2c77b8d951dc63aac7ca8f0e828700fc0a14c759a3e3a2c692843918e9106e1f0841aa17b148c52c4247848e4bea852c5bd214942e687a92830a212dbe01b845b0e212a562e88fa6868f0d1c290851d15290d1e4858519121d070e5b781c3068d42aea698b44a14b170455e4c578c7618f462b4e5f8bfa5bd26cfcd9f2c82111472f50a38f865432811c51f289d0cee19d80cc86e30dc41d5837104120dda7e3cfc920463f1a848d1b7087646ea845d3872c625794917507ba30e46042169182a0ef08045a846af8cb61aba6c1d51b1b05221e4438562a0eb474421891c097d303e40664b75833214a424c845b0a292dbe5d48be907162d92208cc9902de079a1b1c36308212ca630b865116ea1efa1b1c363072a2ca45b750718c7655b2613c63b0c7a309a6cbd0a706d5215e42b94e720e247a421a91dc90af215c6cb4b278b7a2c9a7afc5bd1ebd215e42b91e5086e4762838c441085e47e2837cbf70f162fe2836d71d05a12cd61f983f1185d2c9e2e08a9889a3134459a838d071e2c9a835c5f12e522ed2789d14d22ca0ac47895023871e24ca7d3c5fd24013e5e76c96c29eaf116c6074f458a863d127aac5490a213d165e891b09d270fc46144e619ff6461c190911c8f9b10043e6445188f61902226c78727a2110e228844308a6111c2268e609c133e9c704966d1d25)) (q (ReplayFast.packedGroup 6 0x16cc6e68193070654d411d87930822237c21585511daa56343e648df8706149411d953503263adc2b14793870614946bb864c8eab188c05286cd1b9a16cc3aa879310df1ab454385812ab22bb23c9c623014a16cc6e6823b0d061e4a3f9c091012a144a3d7c37b1d3a3b323c9d19921e642c48f68f1b0f9205ac0d98f9e8eab34a46c085ca8d9b02942004675acd22b3c51e466b8c4e1e6c6d885bd0dea2d7c9d18b14894713743354397a6e6237a12fc51f09ba0fc425140a588360292089cf3f046502ee1c482e70ce90296174825f19a6188c3aa826b0176029449887af10de189c3cd87a50dea1c2438e811309b62df465b896282272e4c65b89768177029408980bb2ac631141fe83ff05d2334c312879b0e121bd43aa826b055a15ec4df839717524c44989811d00921e4c4a9906d067a51443258493018e3d540c08ad128c60b8c366479386160a5c1529463176a00dc0c09374872f334c12f8c4501760ffc3aa826b014a26fc17486250f361c2437a82ad08521e4c3f9895320da0cf460f94510c96124c7e08705018e033c0fe853b1eaa0604a1f96d913ce4c44a31839719ed1fce66980bb188a044cab183fd07fe0c2c3aa826b05d218943cd8709014a26fc14b82a5176a00dc09993750302518c4f3479397261fcc4f940a581761d542958c4507fa0ffcab1879309d60a944a9833d014a55f23aac0bb28d6334c4a28755189d2516a358abf0eab14ac3aa433d8ae20cf23aad56309d61d52484c63d155d128e2fd84a30f3618942e795d889471d2c647426b9146311205dc62304d6570c25182e919a6097c13586270f4a1c743cd87090dea02ec62288a3178a2e246168aff196e25b2251c2e919a609ac313879b0e964cec05d825f19a6311445183ed2bc225144a784a30fe70e343c547e5ac1a2c0c9a444a392fa41cc585426b988a02ec66a92572ac651ac089826b09aa128c32587558b8612f61df856689473114ab186052aa6410c1df87e484d7097c62280bb11460fb42b882e919a6188c312879b0f321c243a5875509462d0c135922f0b760a5c3f9890889470ba466986250f361d2c622925707da02ec451956304be12f402d8953052e242428f84a2921327c44f18a1b19a62422251c4a3091216e46074953a8d617141694945928a24cc56c494f95ca24cc4a94909a11a26e23f9c4a30fe657842f08b91184230ea3f2c60502fe05dc1958337187109ae3f28d4904d62f045e18bc92ba22eca135c4a3094a29a409083f1129d02ee31180bb188a0fb466995c305d218943cd874b12ca385a05dc0bb0712334c13587050b0102ee62295df04be02ec1c385710c0a5b0caa9922e817712c46228cd52ac60ba405d864b04d613542b390c31d6d09ae412826a8963558c1df426b99a60ba4312879b0e9631141f6826b0962170470b44b1921226cc4d0426b948a12c205dc1130612311492b83ed28d61814aa9864d06e6170c28b96d31b2e135466986250f361d2c524826b02260c24a3385c1121202ec8398a9e81771e6c3a5890920e62a4c05d8d38949309aca338a458b822924af08a4a8d170e0c1a5868a8ccb53549aa95290cc9276e1a581c49263291460846cb846a14b41c18b6a821b04344ff4665a0fa0cfa208c16908210c4e11a852d205e3d02136c34b2ad5097e311802704da24c412f82e919a60bdc60e425f8c46009c0898931188a09b41fe956307fe1b2c1a584d5193e0c4c174825f10de334c3028ac71a56296c055958f0cca0f441c487052912276c3e24a4589b631024edcfbd1d5e4a2c1818ba88627124c29383130cca3d52365d46b0b8a188c622826d004e044c4ed83ff07fa15c4ab186050d960e0416c90c1158e31bc8358d0726851b2e08995630d96327c52d46cb988a15c417489db245e16ec3658a45052e24c466983d107121e2c312879b0e122c6c9ef89e68d9709b44988cd30c0a563c28b86250f3617ec36549dba8d617142b88c4504da0ff4ab1811307fe0c2c24989db0c120c4c293893119a60d2c64f8a5b1eaa0f440c083890f161894568c79b0e122c6ca7e8ba884db09b4498859e86270dec1ce94d505523c42136c1130c4609b43118027188a33544988a4524ae577c2b8956302261814311828f0626563c8738055198a5b1452dc23701990c4ea3585c50226291498d839d062509b6013826c8627188c0138c4507da334c1894931a8d6044c498834b14b524c6089860512ea09b41a5893094b7558c2e28a5b047b08a411e4a5bad0a03342428290926318144ba80ab0ae23114ab1946b24ae24c452d85c521ce015456883bb07422e3c0664ad184760f42563c38105b231bc1e9426d8ae23114302826d18de016caf89343267a0c9c19883e094b7563c9aa828504525b4a522c34b02250c4e412862b06261e6c3a5896492631714ab541138226106e31180268227334c20d89310226209449ccacf1435044e20d8931022631146cc90f692670484aa68edf0c4924c6499841b160e044c6698c4507da33546cc957b127213744988e0f14b524e6522879b0c4a17543068f03127129163a589b311e124ce583841b1266044c6228d99158e291426e85c11d4a2b42583ccd30c22384c313879b0e96106c6589019022631141f68d9918e649645834e13883632c480c861119a6384c26e8ed3959e2be2709c6250f36) (q (ReplayFast.packedGroup 6 0x1a143ba960d030221744c0433380da051c32185c1062600fc052920d06650c4e0a3803f001602944ab8bd314fa2bac2e88beb16e60c0c307928b0c4e160c08e879b178e1d9cabe90c917ba122427c406d80da029401f8a3080fb486437f807c80db0e84052803f11fa1704036828714a2297c55183131ebe16ac55c431399e60474abe8343214a14dc34d406d862601b4052822080db029401f85cd00da0e2a203c79b0f4a1bd4384871d196d01b62038fe52c264854532806c87172d5c356962b09b62d1a189c0a5007e17344888b67014a00fc7f286270f361c2437a891312320e2c667908703560c4a48ccb9509b63052489cfe51226189a488c52b014a101c66d9653042a2952356c7a50e3a1e6c38486f5159a32dc59643a1814a00fc1d08fd5162a261c8398c288743029401f86430b8223f448485cd12223f941d086ad15f618a4489c79b0dea1c245d58a6106251ab620386ad251d08766188afb043924461be804c86670ccc56f43a1959a0e845964909807e02944888b2714a21b4455148fd8016029401f89f88f971f2c4a9863d023a21bea528c548f530c241ae4669959e30c44b28b1c8b9b00fc0528900809b104c2e6804d2aa517362e6971f0be600843aa45d987f212a22e8c3090b9b0b5c9e9886f08250d769e9940b08250d6e1738668807f173401f85bd028e0d6c29188250ba25b741ae813b050e244a1aec5cd028e5b741f9835d0c0e145ca3d45d18a4616f42e8813b124d17461f9891a86b7173401f814706b617442e681470b7a0a1c1e583ed12a6047471796dd159e24244cb435b9232173201fc5d90b9a051c2de88fd007e148c28d851f1272250c474835b130616f44a185230b9a051c05290ab09aa18ac3cd87990ef648642c48907071a1ea21adc52307da0fcc1ad939f1c5e135408e95dd12bd250e29188f292733f249068942807f16f40a38acf0796254c1f6811d123238bc5d1803e923316f40a383cb07f224e22ecc8fd0b9a16f40a389190bb2148c906892a8bb316f40a385d8932f5b7456792a10f8925b61fc89b892332464b3a8ae091fb002c2e689df0c7e051c86b85bd17aa1f122e6c00b0b7a17342d689ef1ec62734507863b15e917364b68997104a528c291851b11e223f430885cd2c9d265e2de8acf07960fcc5a48e8b0f9525b67db85d18b7a0f2c1f98ed2879717ec1e585d10b9e54f2488c5c11221249e291892692cb04844a9cced0b9e176c945494f89d64e7c94b8d828d5f36f435741af8c7606ba4a0c091128125162fe92b292670e34670410780ce041a3b2c51d0ec923b6292856691bf0384595458785ee161a2c1c5210b05129e29084a68fe71fcc74346978d2e0db2437c0e91e2d1e4e2198d648d970c0418189c8874324dc5a7858316ad0cce4a48b8b172a1364499400b99d6002a01fd4e90f89002e01f800b146d00fe01f8333046a0e0417b934307421e4a199c33300161b2c01f87351f9227b44838a1b0b06289a19dd547067519d628f886e801700fc0058674850f0a9cb8f88a31a4a00740108e2f0eaa17cc14394928eab117400746758eaa19d4a518ace8ceb16f43658755262a1e6c38480a5066600fc0ef829711be0d2c33a48df83be0a5c0e2838927be27a2437c5bd28bd1d5601f823b0eaa4d0a199c333138d1f361a582848d9700fc17b841286670ccc36587af8b4e270a3c9d6890a5a0e047348fb508260b4498783ad28de5bc2365c03f06661b2c005c2f700161d561c4870487430e8482246cb8d96248c83246cb8d961cd63038e6e8d970bdc1c0826d20320bdc0528413262a1e6c2fd85bd184e26d4036468b85ee1a2a33acb5f20522e92199c0a5138100fe01f867506661b2c0a396dd135d1b2e19989c68cd70a6c54a87c4866719d401f866b0d960294ab38735028e0cca39ac1471f5255642de967511d91b2e335803f0cea265c3659567028e4c543cd863b0ea91b2e3358fa9007e19d44cb8147262a1e6c31d8e8311dd19ae01f8147262a1e6c31d8675014a19acaac90cb0d9519ae4cb866b028e4c543cd87350c76498a335c1470cd519d60528a3d007e1e4cab386748f27029401f8793028e182c31d85c11f761f1233ac147014a19d23c9c6230b662a3455c8147154610ac20c834b23451d5649192628d9b555cb00466ba19618ec98a879b0e9619ac1c1852d0cea1b2caac89b9165e01bcb72864c8d97265c4d0851f28bd19d650a851f21a519ae41290d28c4b380c21990dc88230fe42c8403f814a188c6e680a5007e10444d78a3d2dba271a208d3150f361dec51889a72ab2270c5b489b68667528c869403f814a00fc51e8a4113ba271cb258f90862747c458e4193a52e059c25f403f807e029486593150f3213ac0c98f9d21a636dc6dd930d0a461f220c9c131041a064c654403f814a00fc7e8803f2b820294189866b244219d46d8859129962c5c62e93150f36556419984a115350c4e01f95c1014a18943cd86f513aa409486989af147a4ea44e3400b845a002a10ec99112662c720d3c3f31d25064e64c8167173900fe3aa83832a6a08ec0c9803f09aa2cdc56584850d96082c3d783132822069a01fc623014a1d542d98dcd0a5a0e0c0d4823b0d9a0ebc3c984110d0643cc8588e67007e08723c9c383166e2b2c6bb923083271d5431180a51b9a21bc31180a50a4a) (ReplayFast.packedGroup 6 0xf7418f84270c1217bc24380f701e203ac06792df04c20fb423e846b0966091c13982ad27a64d0ca1f8d9d028e271452189fd039e27aa139c66d04e6449c772910b210a387c16f803b03660ac433f4273863e0bcc12082728cdb45fc77c814712150bce16e82830daa4b3c376867105e619b472c83b11bf5091e7bb80051f02091c7b9446babca0604293849304c2115c4ae94a504de04744a78939148e267c235831c927339f426d8a34825f503c1ee86050ae251ac91785af0926193caf28117084e060424380f701e203ac067852725be3efc1f6847d29ba18849e685b9127213b44ae94a5006209bc08e81c9025e253c6aa89d5146e0e3c4fb493987da13b4af294dd0302149c249895d294a09bc08e81c90d33253c49c89490d3229424b2c96522e1294673684c51b89252689884c51fc51a664a48f0d0d323a9a49cc4c1099a347c7f58fe71b924e247f84641927225e46608451234642848a591b522be11ec0f887fd2555114666084511c9a44848d08f09007650aa228ccc10c8238c48ab8451221d1906528847b12923b6c3208d8a94a3451497d8f0092f3462c720918322a644548c6847b12f1045e2fb923d022e3c82327c09514a23adc2a4446b8df21bcc39e921908d6193ca444a479d162bdc48d8a470bf6031203fc0d900fd2946a07922f0a823efa161c9fd13d60e34521425d85860974139490fa6860e0448740298b6200a2525c24320765be2522ce471c9a13dc6ea466b828e19aa4efca4513be2d6a524c4271c1129164ef9501001a2914a078274948b009c20049df84ea16c4a80800d281e0cbc94c49c9a14e152a4d9c265281926863009382932f04c4820822f288d260e09896d48b031604634478181aa1e024bcc0db05ba1902273c69d0e46133423d84e7078925966ac8ff309823fb2444ccfd1aa90e461c8888892bf4e4caa9845c92af1ebc3298fb3145614dc51047f38bfa1fca4a9c9151259253e47d8e191345252647f8099134d244e6e7891308723ad24a1c61f0c6d24e6032806b1c89249e213919e8c4b189486d4925a23211ec8904923828e1c1248ccf891f0a10b47c34707ad3e1c1a48bcbcd17da2f644ad8bbf29763c3a383ca0d143228944d6848b0e0d245665f8eb5085a244e6d590311b563ae47a44911997e12042178eb4900739e44018439088a476a3e3d021217e3cac69f91eb1a8a1f1a2bac57504de1672487ce9b1e61243620c8f469213148480448fd8ae222ac99e859d00663e5a437c90f121a14dc48b485d896605f2425c05302ba3cba3f9c5ff0c022c023f8c12114311f9654e812112291f2e31d863f14e11ebe30986151445095630f860304aa0cfa3c9c52f026a3774b6547798bfa147c6f347138b7e1c4a142c309073a5c64142477586124f4a389c2651f4d178e24586190bc51ab62fe92f8895f0a94356417b895e05ea0a4c14918b51b460498cdc8d5b14a40cb87f28bcf1e4c6b744f9806a3ff2118c4f90329027e2bd807d07061a6caae82f70c46002c04f8231067716ccb0f423184620a9cb43409f9b460e0caae852d046a1dcc5fa85e70e262c9401a82a5013e1c4419d845c8d3715ec2e84669adba299a2e8c27500150a4611d8a57129e0a422e6c3ed0b1913e61548ee880fb15ec03e43a187ea3ee21c5c63b062718f45174287a99633243bc407d80fa0c4c14385ad0a4616f401f82610bf62734110863b26b50c4e3d7828780fa148c2de803f04c219aa10eced9001d01f603e89068177248c3e2407d80fa16b447b407d807e09842de93150f361dec2c883f323ee246a036c5372caa06acabf403f814a00fc03e806d292202ec0a3821d0c1e0c4c3e240bb80fa23f410e8287014a00fca48806d16be0c0405d8c58862718ec01f80a518b10a1e052803f00fa2c5210ec0a5007e30f403ec03f014a0874813803f014a087429188fd00fa051c4bc860f0c4e3f141c586070fe23a141899552843b029401f807d028e01b4567821d050e183c3e2863d163a254c368811d159e19a4aa5886e850f051c5678c42843b051c567899080fb01f414380a5007e08742e686d10a4601b45b38221014a00fc334954b0f950a1e27c821d80fa148c052803f11fa01b431d821d050e565431d8af5168d0a1e31d8af516ad087631d8af5159901f6052803f11fa249449b8979043a409c052803f1d0a3f14180838f2afa04747ec955500fa1bca10ec03f014a24dc180897900da264405dc5fb0c763a941c7807d0f5501b603685c1007e002c052821d074217445f58309028e00fc05290a5050e104c9e98fd501751746052800b007e051c1848be3262a1e9438e835d007e029455843a1814a00fc036821d0016051c5f183a118b1173601f80a5188513e601f80a516390e8698a8987162a101c5d2421d80da029410e85d1214a01b40a393150f32486410e85c1007e02942e8884b1546242481b83132b020d0a189c4eb0a56124c89f939f0f724f3c87a421d814a00fc03683131756051c321803f014a08744c88b1d18860c0c307928b0c4e04743cd957d21921c243b38c55091217c40c184fb06c20cce22b82970b7508760a38643007e029410e43138c1601b40a386270f4a1c743cc92190c86170418983330a560e8427587e48743029401f8b951f8214dc5cf84eb21550e2e3cc92190f361c2449289791292)))) (q (q (ReplayFast.packedGroup 6 0x199217dc34b06f6526c184871526aa0e7498d83cd05f607fc066464f846e1f32320c2111d810d3632294570f890a1630f834d050a4a02135c65704d518ae30b83232d461e22179c2f3038916d61c685a70e09077e1bd82a705ee077c69988bf1b4613e402c92552b621c42235c1472ab111461c4835b117d0c362358c1885c703b4a1b41fd83fa045c2d882a3814a2832141c71d0dfa1c3c65b41fd822e16c401385a5012a0a0c1518af715f2182c0fe891b0a463a2c63987c48547045c2d88a0d0c020a0c08b859704c23a2c2d880270b4a0c2c3cd86f508a2093418e811d061a38bc68883350ebe0484171424d822e16c4013860504de0df41479553054656b41264451822e1694185879b050616c401380951ce6114419a81fd84e209bc9e9828f1da2116c0fe4451822e16c40138e730dea1804141859704c23a2c3af8317063a0bfc08e812127a60c3471782e38b822a12141c9e10506098408b85b10b4a4c4437e87a506162832141c1170b62009c2d28af715f2246c2918acf18e61714171811715f216c457b85a5262a1e6490c82831c710cae57c9311170507f608b85c303f90c2e313931508a107f608b830d0b8a0254126827106160bfc2d880270546165c171832b03f90e1e22a891512b10cae29982e32b5a4e742d285b906563f0429982610a864dcc2a593bb2da2350c26a84eb0c561e6c37a874b062e5ac42da95ed16250caead682610a864dcc2a5938b27764bac798820f070e5b4467d833f177a350c0b5891485c716e448741fdab5a0ab49ce85a505c6033c0fe832a8bef17dc5de432b84c20cac2c385f70c5f11545d745f7980e306457b89671702060c7d744559c9e05043f5817108a9161e5ef8bef177a2f5c29b8802870f0e1c72787eb08ab0ec46cf43879832161c57b432b99ca22dc1c3832b02e6059c2b295a317a2570c8bd87c6870f0cfc0a7815d2b461594ae18f4483fb56b417f8261055a4e7422a838703fa339445b85f7067e053c0ae89150aca26322fbc26102e6059c2b289112b462c3465a903283fb0bfc5d78d931c9e05043f5832b00d20b940fe84d502e220fc3158d9f1f2a1e6c1d88e6b0dea4ab418b885488ab09849ce82e90b723f0422a8ce5116e5b442b189310c4e1e6c3cc86f5062e31042da86cf163d0b8e9ce85a5012a4eec97582e30b723cc22dacaf115f22b8c56a8ce7123511ae1c68b8085c756b4130864b019a0b8c2358bd11006306457b8bbd0b0f2e0427fcab7039d11ae113856285c70bfc13082e905c611564018fc125d22be2228c60d182d0b8e171838785d2189c3cd86f5062e2bc4577853715f10b8e17f8261175e050426a816b02e218ac73d879b0dea0c5c490892b0a6e247a15dc4eb1bc5093615d82e304990cd664b8acf12d10b8e08b85b1066a0d4c17982e2866b0ab408b82bb0b2e16c4013939d038a0e1c97593bb054217141c88334870f071408b85b1004e1814063845d00660cdcb93862127250cde1be82a724750cd68c09115230639048a9804105ba10ccaed42f386a608dc9a142e3822e16c401385b90b0d0b262d8802705460aee9178c448547093422e80330342069406393bb05430df415385c505a9093694d845c822f422422e8117049a172a141cbad15c509361268571296509361418261049a141428680290f9e0b9c8448117012a115c302948305423b4497282a32b1e3bbc2cc85f72872109c30483ed290e0b2425c84d505c60bcc27683351bf218a41a9879b0f42051c3728731163618ec15d8a4e866b2c643178df885e7135430486011bf218bc1a982f31316317c49f8ab485e7051c31490330f361e842ef85db0dca1cc415d8ab319162a8215dc5c11d421ffc15d897708aa2622171c2e30c02258c5458e8b0e010b8e2768a4685930474259878715e639cc7458601063a1bf4657864485430a0c12685050a1a181415085b50b324e6c16494bf282e0f1ca1f885d02e90b2616483872756009a150c24d0a0a526a141c5b50b3509362b8824d2bca52ca13dce4123163bf48c3905f231109361f484ff28d61814a4d85b50592547c126820f0506505c19f827b0bee0064310428389fe51aca4d82c9258a0932139ced106f109362a48029822e16d42cc922f0b7252cc2e58095005203cc454880b2bc900a62e5859b012a1814aa982c90a4a158c2a0850b00523a74013838704f60de208bc571281e193c91781170a4a12142d795e50e5e3ca2123d1251cae47048e791d125b2458a097c13926f60f3c1c88eb111ea241c478914911dd045ea07946b245e193c2b886050b5e4b7c24384932bca03c408b812f049a3c840858111254a0cd40ba412fa8d6193ca07922f0ae216bc09786050926579408b861f07ba009c21386090302121c07b80f101d6033c96f8fbf04c20fb423e82470b720bcc26a84b305063c84088819d067e0d2c139814713ce348c4df4283863e187c018824104de067c1aa8641066e269c141814714690a0e78982831df642548ba961b010e11ec171428385be0a0c33886e91bd237f46c7807685071b6c96782a105064432179d5e50302149c249895d294a0904137811d129e1a6419b897908a2468c26091b285c7450c7fa82e31f61091e2dc824684e7271452189fd1f5e27aa123c12f0c0a15c4a07946b245e16bc249864f2bca045c30f802700c2) (q (ReplayFast.packedGroup 6 0x44476d423981d644742348edb047214fe2329116847308e4076907901de443c2348edb010e03ac88e8277223211cc0358007019e0154230911b07ba48bc344840309e640f425981eb1ece3284351885d018108e6003846904724e1c83c42399db63844075911d04721b0c23291170a7b20a4230903d08eb232c88d4469833e03940748e11221e32ac14ec0eb223a09dc88c8473033e033ca09427781d64474214911708be1f12088c0eb08ca4472079c4611db5001e075911d22421d0488c80071db609dc83c886901e6443c0768e1101d6447423a819f08ca16e488b91090222050e0a186de82230ac416d806b053a538412090c51e42050c3c081f703f640f40888fde88cf05347ef4277810e01ac075911d033e237c075911d04ee3844077910f05b644242dc886884ef07c4075911d08ea34b469882390ee21184233846908ca446c88b922f0b7213cc660853f2cd614f211cc19f02874c1c65240078e8244648908007223603ac88e912108be445c88d808d01ce41e4074910f00d603ac88e819f028608e4884414380b60394075911d0e86050c16282770b2e306a0a1ce11028643123a1c67b0e8e1d0a003c0eb223a11d40cf80cf000e120a3a1c19f01d6447423a80cf0905001e073907901ca3844075911d033e033c44480068e831d043a1911b0ffe3b6c444c0e911111ffe89087410e86446c3ff8e1101de2226887885d85b61c423ffc0eb223a11d40cf80cf2826067c652474381d6447422f87fe8e8303ac88e912108ea217476d80e501d2039c88788891c2241e4075911d033e033c003c0650e861d049838007000601e2444c19f01d62a0c88e486988c2446a42ec0eb223a20be23087c5a73a446a0cfc0eb223a067c36dd11f088210d43e2419f833e1b6c3ffc429222d1f7e0d992c125451b6e075911d088a3844072867d88ca3b6a21bc45f2235067e075911d1b8644642168437222e448c077910f01d64474076907901ca3b6c0cf867d0db601543ef47e582ba3f7a3efc0eb223a118488d83dd0b721014884859729c243120cfc05508c2446c1ee819f080612cc7b3419f880a1b1c2cb90c481d703ac0788edb1c221f7c07887e5033d1fe622587cc8fcb38442159119087e1f362e191228f8f112421e87c5a22e1c562149118833f067c38a47898cb640f2388c5b92211067e388867325fa19c436d80f11c2203d483c80eb1db603dc88780c70b72442416d8c47056206a40d6829f207a0d547ee819e8e2b446c38a872f8856446238ac711223e19c439180c72c1e130464391208e2303d483c80eb1db6033c38a872f1ece1c443c4911b08521e7e23191168f13033c0758edb01ea41e438a872f1ece4e74388472f8cee1b140d982188e2b07c40f79121105e4452388d1190cee1b140788e1100ca03d483c80eb1db603dc88780cf0e2211dc492911b0aa220bc3e79115207a0ec4a0d47118ce2021c5cb9115105e4484380c4e702a63f7a2eed39d0bb3118c88d458f8e82231a2afc1991bad12be1c282d905a20284257444da4121bcc936930328b63bdca3143c98a565b521b5c5ff19190afe17b838105ea3b5c075894c833b06745b7423985b6237a0dec6011d8506de2cb840082af389c4e6409782ae17142af852d012e00fc2b283bf0c96024c00d80952ab64ed20abc55f02ae14b404b803f0aca503c0de41578aca157c2968097007e378c0308403005e0efa04bcde30aca08e404b8ce5036e055c2d881bda6620efa0abc56502ae172c1e48638836f06dc20084290b2e1e1a0abc55f0c9615943cf85cb0c6618e40ab85ef0c3e10ac50195bf06d60dc41d58788836f10ac8164097836e378c04b857b166a2b7411c82610abe149429685170aca0afc38885bd17ee309473a81bc857f16f4a5c82bf0bb2177498b858e857f2fdca0481bd96d230ca04bc097036f21a438a40979bc608e4130855f0a4a14b428b8565057e06dc04b844d02420fc44b34097836e0fb411c82610abe149429685171bc6159410a870112e22fdc18e86fb0d7606f404b8ce5205a109c9288cd702891c0638088ad0e2b0efc2b2470187e206de11c855f0a4a14b428b8de3036e30944c281210e021d4c60941b79bc608e42af852d0aca06dc226871182421fe41df444d91760efa0dbc2610a5a145c10a87010ea62cc44b88bf7036e0c745c686fb0d7606f404b90cf04e23394150844c8e0309847a842bf966a263c6298c2f091a048479242398aca1c4411c82bf10d20efa15fc5651bc6157c296871104722cd42928215143224145168121057e123471e89eb012e0b5c48542398abe192c2b282390b9618e4380951884f7404c57c42398e5e280c2af872f0b4a149428b8de304720e2474587f30d0628245078a0b0b7a15a44ab42398aca157c397864b047208ec9a985a12b660efa11cc56508561c54398820116b200742af852d0aca08e40ab92d304f51c5638a85648f131684398c8891bc11cbe2b2842b1bc610040a0871581da48dc1b5801b01991c46a588de30abe14b4325856528d617146228c6f19aa0b644e28a19120a242c7004701aa8a0efa367c4c10d9d1bb601e889e8d9f10bc65187290ec2139234cce21031519fe27985428cdb1f9452946658c7632744ca80991585197e11b880a8c9f0e7432f83090e2a4d54332819b0c9e0332332c39d0696) (ReplayFast.packedGroup 6 0xd5414c845d177244220a7c03b1ece03fc23d84c10ede13cc9179117029b328c39293c8827f3f7c088c0fd0789043e26084cd0fca447a084c4610806016c76d40e980763d9c107820504163f7c83c903d03561b72023c437223900ee0749119084e03a488c803b027e011c0b283e5298a335a079c45f2239010602087f481d300ec88b813f223e011c0b2842f01d2127c29584b7021e03cc7ef84c72d221d74391869d09ce583c63091210f12446a079c0e9007604fc9cf9117223e10bc0238003029a41f483c903d029e384402080d900f219dc362882903a103a601d9117008e000ca028edb0bb2000c02394051db603a488e840d027e447c0b281091fbe131c07989250aaa41e408596e32079042e6658828821304fc88f803b222e10bc023814f1c223294338872319464484b0283e881e7011c09f911f0076445c21784c727ea1ca4921876118c2139481e803f021635fa074c03b01d2445a01dc13f223e011c0b280030852446401d911d192a3b6c079911b021204447088ca5047219dc26084c70d8a44847ef8555041e41e4414903d01220332084c429223200ec88e813f223e10f403840f3807644742149119027e447c94b8e11087a04fc01d911d252e38440238c951db610a488c805f223e329433886770d3a1b143b080f3093e04dc084810b1fbe40f42638c6081e704fc88f80472d22137c7ef84c102120534890865b02c100ee21480f30075058681e882920f103ce023800302c20f7488d945101e5058624f9119037e384409f911f086a058423a8eda837f446409f911f086a1b7c501413f827e06fc9a39116837f058476d85d9273a04fa0b0c003008e501209fc13f223a03a488b84b301d2445c01dc04700065144888803b1db504fe023813f222e12cc66a413f82ca157483c8551224205a470880d9223210cc02080790e0219c2074c1d9008f34bc0b280471db6000c02b8e3e80e34a5c70840478352011c88b813f1c2203a483c8071223a05840688ca5053a19dc89086c51bc901c60df903d039203a483c813f1c22011c88b81650a5a09dc88f84b300e109de04880d10352000c2149119087a3294339867725fa1b1410c8e1d03de448488a8bf31d3e08d68848c47221d06fe0749079027e3844023911710521b0c98392e3194a05840df911f044710f438a41bf82ca12cc2a891112242054c1ed8fdf223204141e241618852370a074c13f008e445c0d48165037e088c11a903d08ce07cc0b085550aba448488f892f0d3e1aacb5484f309ee03a20b0ce1101a20194043911d02c2050c23984710f8a44620b0d11d1c2219c42308ca522364e746e1414383e61a74354868725a253c41c9831f06aa0e9488a413f808e445c088c00302d2053c0b0846880e3526c2004047808e034406981111c21011e0b28071223e04fc7ef8169008e06a47088465223a157483c81ed0dba38cc361930725da448c2e48143221d04fe09f807180e23f7c13b858f07d340f42248ca50cee1b14414814d20f109de0388fdf0006081c231827680e301c426385dd223101c60b281a9083e1ca41f4911908c6446c92884f30a7a40f40f980708a7b49440b28d2f0392554a20fc1a924861b1463086dd207a06fc83c43e987ae10bc02392b51946107cb07911d224202f488d855520f238cc2e3910f05621c421accd2f0c9904fe0a9911e80271c8c34e841f002604fa14ecca50cee1b1429e41d980060d620e8d4051db50596001848703a2000c0b29405222e19f488e41d183a2059488b829d223a076433e429d83a20a740ecc1d903b64f3214ec165222e3b6c00184631f7e09de794911a83a307441f484f083a3447c1f495c3000609dc0e893852a36152213bd1210c46447c0b291170d9e1cba0b2c00300be1a2488c8165223e0a7489084c104ed0a760b283e9223e570c3449119053a447421a8a030dbe131c7ef814d1286360a14ec549270a083c5bc416582d238441f4816520f2054c7ef84f10d124464200829d223a1bac26691210b62006213bca03087a09da344c3e900be4f42234d43702f90fa6234911908520fa22c7c14f1c2111a6234911f053a447421a8a030982131c8908fdf041e152223acca50cee1b1423a84c1098e44847ef814d20f220a481e84610d12446a23acca50cee1d8426f446989660fa688b829d223a000c0988359a80a19f21abc4631db50a7eb8284e2853b000c2434277a46e384211cc43d0359087e21e84c7035b4dac652419f8b8e443a0a1c2ad05620ad488489df218904460b0907880f738440448d2f2bfa0f1c88a910f05be01ea075c1591fbd01fe1ab807e81d348bc88d403b88c20f7488d4007995a40f2001c0eb223a09dc88c847300763b6c11c911f035a3844073907901d2443c003819f053a1fd40018111222a4dcc4768014822301945cb858e8077001c075911d08c2446c232911707ba1a2481e922f07d20494061803b20f23b1488781ad1c22067c2dc910905b60ac40888143053d0446697835506b24454afe90b8807706b4708803b000e067c075911d0fea19dc3628829207a044488b846108e906b6075911d01ca3b6c29f871501ca3b6c07690790472447c00380eb223a11a488b846122360f74917868909e640f40d681eb043e32840c58f67020a1a8a10fc6b10e8e087a36fc4c70d47053c7ef446981ca))) (q (ReplayFast.packedGroup 6 0x128444c407fa24201c488a81ef00ee446c046803b1ece000c34386bf00fe3b6c047809b035640f4074c20b0199026e0f780772236023434386bf02ca197488785c7223901fe0f7803b1ece06cc06b8165033d0106032844901b24aa40204071808e085401d817f00e2445c8908077223623741ab407180fe01c4023911f0446036401d8f67007a448410880031d821fd433992fd01d23b6c0d9809b05623852074c003011e3a8a03fc047223e00ec7b3911d00fe1bb4708407f81ae0342023d12100fe011c07480d701a2370a07fcde9172e1ba2074d12100063dd2068d3911db5011e89080031eea00ec7b39121008e384401e80d900f219c4354869d00ee446c03f911908ee01ac04680d71db603a47ef80fd03da04f434380d10416084481e911507264e52074d12101ae3b6c10780d1811e02be00180cc808f103402340a981a603648288eda808f000c0238487222e01dc88d855101e5011e88b8077008d01fe03b911b000610a488b8f7501e501de9ce807f1db6034483c80d7029e01da03fc1bf00fe01dc69780a91c2222dc64c8385015e153432640af8152384464c88b7035202bc88e847300d601fc068907901c200ec7b387cf207a0a5407f85290a8a084488a8e290e2102a6057911d0152445cb7986770d8a01fc068907901c2025400180e9019901fe0689079015e447407080a9222e44840f88125043206a445b8e11088a01fa092c1bf0152445c36193072de638449799121021e0f02075c8b70ee63262068c077113644740df807701d601dc09280a9222e034470896f30ce21a7400183c505124482092c03b1ece03f407540d182de01da05ec3c5099a1a9c39693f4815302a476d80d7015f01dc9ce83e88153016c00192d328620f74b6f840280ef00ec05e8edb00ee013c05780a9086e445a054c0d1035202bc1f18127207a02a489081f700763d9c07f911f27921a4c354869881a302f476d8077009e000c96940af817a3b6c03b804f00064b4c0549121223e446403b803b1ece049c81e80ff0352053414c40778152448405e8edb223e115c6978e1100ee06c406d80d9223a443c83c939d27ee446421e9325098200ec7b38c95007e445c250829f194502a601d8f67024e40f407f80bd1db6447c0018125222e034405480a7193206a40108e112792116422e8693015e13cc9f140d180763d9c0929117024e40f405e8edb223e000c0688021009e117470884f3089232b4144907881a302f476d800325a6034483c81d7070a0d62092c0bd1db6000c6979431024a48a4a2841c181fe06ac7b593948147007418894930145049e09391210a16082c2a54127824e447405e8edb223e07240ec81c120f207c407082190d921d1c20f8dee83b302f476d8457024e447445b81b0839302f476d8457024e44740d881a9116d06c670880dd00ed049e05e8edb08ae000c6978127224206c428281c9035222dc6c08e1100ee036c06c910f20f20f1c16692331de107260d8850d1a5e02f476d81272242447c13b826903fe22dc64a90791c22140488b41b19a5e02f476d81272242447c01d8f67245e494422e911722320f540c4c4a1085e1962093c50b041657cc0e692310a8d02f605e907903b24484068d11f0392083c13b40bda23e025401d8f67017a3844068939d223210f46528127207a06c422c81f503a2445a093c0bd08ae0624890850b271a035a05ed39d00760a6488c911f02aa3f7c217911907ae00ec7b384a100d6010c043800301fa131c23a9121040a120cad38423017a1d5c09386611d821a7c353830522121c843b1824507f61b4c2714483894216da23ad62d248a328a238c50b0cb600cc22e41d988ae062401d8f67223e034c0f881b304320764361911725e611d20c4ce1101a201de88f911b00763d9c708803d00ee062488e400780763d9c1008207000e41e203bd11f00763d9c708803d00ee19c43918471222e11d665181be88e300ec91794a50b8618d2234d36b00f10ac606b82b100e1119e24384658a561002158c0d70f6a067c156806105624cdc884443787ba50bc928441f886a06fa06bd11d0a7e035c206c003286d035e88e80d71c221034652867b08c21d1c88d939d223211cc241440da23a20bc6e143e9829e08d644d907883eb00ec7b381b101fe19c433986a925fa062c01d8f670362000c0fa91151d8e3afc11a43e59fbe0a7410a879f1fbe00ec2148179223257d4a29429d83da00ec7b3816181a61f7a0a7d119000634bc0a7829d1c2257d4243912102c23b6c02780a70ee622da14ec14f223200ec7b3800300ea036414e86710cee1b141f281a903663b6caf98c950a1655e489084e71fbe081c79443e58006121c2a8821903e2448214ec03b1a023d9a0a7d119042a00ec7b3903d01fe06ac0f5814f1c2200f406c829d0d861b0498386ab00f2062c0e89578853b085488c814f1c22036401d8f67207a07ac0d58218829f40f401d80032bea121c8908557029e3b6c0278e0525a50a660ec911684ef000c79441d987ba015482c41d189e648ba0e4c215007613540bc41bfa73a44620b2c0df26dd05860018161101641e20b0c03b1ece000c0f880d3036608643618f2925c6081c7ef84cd0ead053e01d8f670086021c23d806b01fe07dc0d8814f223e157483c80d3105238cc96186c1055a1aac0c5939509e6) (q (ReplayFast.packedGroup 6 0x20fc7ca83211b1a021c0708fe11c6a086c7ae89170d86004408288190daa0a2c6ed841d17ad0386302958f105502f601485b1015e035c06e8551004e154cab180a5017a02ac07c80cd0a82315c7658fe10e0d02f605e80d701ba15442a98fe10c0a51ec2b8859d005216c42a880270aa64cf492b8cd5110e05241ef8f570a9502f62b8859d014a00a42d880d701ba154401385530c0a19342158fe102d622ac92b8e63017a51ec1638cfb0d5e244a05ec0d701ba154c2a88fe1115615c42ce92571cc605ac01485b1004e14cc302864d09aa10ac05588fd06ce0da4a1289130c1202f206ec0292ac6170c06cc3bf0ac5035e258802901ae170c2b340d78a56149429680290856170c04b854b041e05dc66a902c805302bc2b895630c0a51ac2cc85cb090a033406b8975047a02a4014864b0a560f3c66a92eb27ae155c0bb4029a8d61814326802924a5035e05795630b96121406681e90ae21664a3582610856036432585170a5a149429585570ab6153ca28922f2a3e4bac070849101c633540bb8d8901e6003c1b982ff0612037475882470e6e035c229843d238903760848581156e03746e78eb5087a280c13d84c122ba0c5a06ec73717960e3c06e893a82131204084893d125647cc4ca4109821224a44ac9633127504263f18ea50b8221ba079d46b2ac603341308b71025d038e24286330bde187c66a8a73090a36241b9812e81c315c42cc9257034a003c60d40dd89b624d206cc57128d61814326802904ba16ea06bce5d1cb500a605795630b96121406685710b3200a42d7922f1d46082443240af8b8a02bc2b895630b3200a42d785c71d7e3f82068cb8528d502f6052859d147e34344bd897107da01e43a440b183061132057c5c528d615c42dd82bd183502a61cf95bc8067007401992ff2679026e51f8a2508322832049c9b1133209944eb408f9a3228f203fc50d242d01ee2b8800f04de09c4b90845b006d01e64bd841912cd01de090898680e348dc00e8051009f31b40bc404781420b52020c38d124500f6294855e80770e3cac8402fa9961e0c37e83170bb6162a009c52d007d001e365831880075aec8c640018026447400084270042001c88b80772236000c697846300823b6a009c077223655cc003c4290003001c83c800102aa001c83c8e110026446421e802f223d004e01d801300ee446c88c800720f234bc0d693251db500ee00980012232001c83c8077223600ec7b38047223a05547088dc3007a037423440478026001c83c800100ee446c88c803b1ece000c0aa8e1102b2447c11c843d1db6583c64a8729222e1d8425084e3277600fa009c00720f200041009119008e447c26091210a924464023911f09824484009800720f2155488e800720f201dc88d845f222e11846378eda808f001c83c802f82b20002009c00720f200040ac9119223e1304890800720f208bc000800720f208042a4400180763d9c7ef80fd00ee446c88c8477000e41e40018001223a00bc88b84631db6004cabc80bd29de4482009c03b1ece03f403b911b08ee001c83c804f116e319c0b781a9207a447c0f9842f098e4f240098692805f3f7c000911d2232001c83c8003005e3b6ca77912103f6001c83c80471c2205bc88f84c700763d9c03b911b0eae1a9c396960f08761f32023c0772236011c10f911e808f001c11a402f9fbe000488e800720f234bc9928c94800300ec7b380fd00ee446c88c83d900d6001c83c808d0006118422f8edb222e016c637943118ce06a40eb903d03e600bc06e80e31c22443c0b782c10596447c88490c5098e00041228660805f07cc01d8f6701fa001c83c8077223600bc34f86ab031613dc89082051d7500be0f9847d00763d9c07e80772236446423b806b000e41e40468757078a131c890911f040a05bc7088dc3007a01e403d81430ce1001e01d8f670006011c0f88007223a035c0708edb00e2445ca2881a904321b0c971807f223200bc09f407f800e447406b8edb00e2445c001945100b6029c1c2807722360f6c0848a6d080900be003911d223200bc6e18435012500be03b911b07b24c1c9798007223a038401d8f671c4600bc1cd8e1080e301dc88d800701e5010624392d31b7e5842003c00700763d9c0389117009601dc88d804708f207c4046807f1db6023c0208e1100ca1c9c9838079085655e2047c0d920a101fe038911700ee1762020c04100ee446c9c88edb02ba0f92020d11f00ee446c0468071222e011c23c81f1000e010470880031a5e118c24380eb1db5001e001807f000e38440178f4f223100be0878046800f01c488b87f900e201d401d9117008e0854001808f2232109c01780cd000e05d2047c03b1ece012c05880790ce2139c047400780ee446c1039639000d01fe03f808f9fbe023c0cf409382ba447a047c00305be0b6c88a910901264f5a03fc03b1ece4a8c03f8e11053a034203fd2430cee02c4038911725da1f32038c215007601c494b817480e34a5c038903d040e024405740719c2200ec7b380772236011c27b8ba0808f01dc88d804708ee1cba023c04700e201fc36d911c80ff011c88f80710f8e384403f9297222d01fe023911f00e210bc397407180e244540239121042a00ec00180a9011e01fc6608ec1041e05e2047c04700d6446488f803b1ece10a421391172b46) (ReplayFast.packedGroup 6 0x28240088a06800728340a389cd274647cc37986f50dfe1c646e685a5141a051c06289ef19a6055c26a8a0d139a1844062835313de57dcae983b5027209fc10a800302fa5a0497540c5941a26dc0058261018a278498886f32432053c0a389cd0c22283c1ca8650829f26dcb498a0e829b17ec1a640c5829a2824506800b04c217ec745814f197615c41f6806102be23dc062899f04de5c8410e415f829a009c504414f941a26dc00582610c9e5c4c4e6414d941a26dc0058261013e051c50796930c9e2782001d18d1976282c21480028293051c98a414383be4df209fcda3034104be09289bf025e29d42b8940f28d6098409e89e726221bcc981813f0b76070c8a3413fa8d629d4a07813d074e045a09ec571001e5c84790412f937e16942d8812f0aea28d4ab18571188a0984138971316c21834313879b0dea0c5c17f9699054e003ca49819d059104be2d88597024f029451a4125824a049c2d88a34824f0bd47a98fbf25be4d0c15f83ac824b04944df800b04c227542d29712824b188c17b8f532c3e0bcc15f92a6818b02fc19980c4821f18f4322870f19a244eca4e85390496229a084c07b04d50416130803e81e73e243188faa81d3350450940e3a52613b41a8817b0bda12ea070cd71086635aa06ec265206903667b494c2817b4e7c2a540af8c9e027a054ca53153a19b41b5409b8b62009a04cc12106d5025e26687de80f30fc4501406987e219e2019c4c523fd00a630995908023558c0578011006601640298029096201a42378be880d315c4008803300c2170c2cc4029aac60efc2b88011006601842cc8021015e11742e1802900d20cbc01385a52a3e014c02e80590856558c07c80cd017a01e42b285630a2e14ac04b87eb1b26367c5d7815f06a620fc18f87a70d29025e0718a0280f315c42cc85c301f2009c2d295630a6603a47518fc100f22a4474a80e080f31fac6cf89151c9e0ec44ad40698ae2004401980610b320cbc01380af00a6017402c8029004210acab184b10b8603e4066846f08ba02f48f08a0d175e0d4c4b0806901d20e1a034c0270ac6161c295862f013100ceab183bf015e15c42158011065e02942ce8055168a009c48283ff1a1a016c02f80292ac603e403480e90ac6149406e40298052004413885710b36170c019406981363ad2019c01104e202bc2b8859d00b60b64325956301b100a6057801104e215c42ce805b014a0cbc16c8cfb0c9601540108fc3222209ac2cd86050ee6007421595630d5e00a410285c3122601a2014c0cd1d6e34f2008c0af0ae210ac30280290b620044075922d246e031c07680271fc200cc05482a100f24dcc292955311da49240b9816902ba4a0c04b859d267a495c1ef8f56812f165ca8f925312320cfc2388eaf125a41ea03cc5b1004e025c2b1817302d2057432585252da254bc16c83a9034616e4a948597067e254c7ed4033802200a491b80ed245a3f842d880270c0a03ac2d2842b01e600cc052859705d2029499c93371122149447693e70ac613542388533103224547e4897d132624344b940338052004491b80ed245a00cc9b988ed02e63f842d880271a1a181407586650e0d00ce0088029246e03b49168fe10ae216c4013803313fe28fc063860501d6025c2b1894109aa05cc29285e912e225ec4ca80791afa1d6a079c011005248dc076922d1fc216c4013860501d615c40798099951e259c04c8bf700663a3c57b40f3805216c4008922d140648dc0768fe1004e34442d280e381c60386070833481c72a4454388190a6614dc2b1852515110386185879d0bf63a2c06bc523234d004606b8011005216c42b880e103fa16ec99b82a281c3035c01485b1015e038401380ab0022558c07183bf0ac6149499c82a281c734f475140e18b8600a206bc0110052170c054c6050ee6280c01485b10b4a558c034826101ae038411e93431cde0e2405480e30e0a25a45c18bf90b062be2071c96717022bdc3cb8c06815302bcab1823d26860e243028e6f00d209843b98a030b6216941de80a905fe152c04b84d520de038c3c58967094e2bda071c969094e2be2070c0d7005201a413080af0c0a1dcc50185b10b4a15c4070800f1a660ef412692d306125a02070c5f706161e6c3cc86f524320cac71c95810b422edc0208b7a81af00a4034826f2ac61814292955300f6126c9249253217207f2034c6050ee6280c2d880a504d628fc4b38b81183201a4292924915ee2ef4141830d214501a629184ca802300a42d880af0ae2035c008864b0a2e14b4292852b0ab201a4052859d01c209ac16c945101c60f3c13692a681c724145128a2d14860b0c6bd89ea81c3029406ecc570e0d01a605780d70022155c01485590a9a1494325842b0b2e1fac6cf88032db607c40349338817b02a44154069815e10ac2cb87eb2a3e364c16e82ad017a0ebc03440bd855a02bca8f842b0b2e364c3f585b10c0a2ebc0b5835302be0c7c41f87a7038e03f4a258f5d1b1a11541628331064e257c9f3401181ae135401485b1015e10ac302864d01ba15442a98027017a165ca8f87eb1b26367cb6d82dd00220ab4a3d838124a64a0c5d7847102be115469a806984361bbc1784011815e10ac2cb87eb2a3e364c16e80692db6367c2d880270a661694ab180ab01f23a8c0668e4f03d2082c2a0820f0762))))) (q (q (q (ReplayFast.packedGroup 6 0x51ec43d88551b721c3435d8595112652f408e8523037503a631d80bf039a03a41be8109043a236c2de87ed0a4617f4044808d010e1e54322873d0d7a11b40dd83ed07f204747178a12843b14949e640e98c76073407487db13ce0044445887f217a209a074c0890116527438686bb0e161ddc074870b0eee0874111885881d3073407487ed00221fbc11187e081d302fc04480870b2a08f400880e9025d08f640d80bf039a13bc8558810843b218c09dc011137d02fe47088eb0c76004447285fd039a1fdc04588670276213413280be8277219c09d88b90c0e087446b8525002223940e687f70112022ca3d888d0a4634da09dc21d11ae23ac31d801111ca07343fb8089010e219c63e813b0b7e213210ec1cd0fee022404384f30a3a08f43b686bd037606e408e8215048a087445c42458a563f8427583c92192325491785611b7a124211ec089011a2324247823b8a3613ea0e6c82d039a206a10dc21b10d508e6a2d88b4846b36e443541cd8e56083c0e68800844b333c42841cd89de0734856422396d2209a0e6c37f26a608cc6ff8533044a088c440887f1106135c0e642258112022c41c8841106e20d430e835f109d07361bf887f1106022404388270856106478f81cd20c1088e044808b1fde0994008881e841f083c416821f89de013a10ec59510cd086ea4a8db8841f083c044808d11c2233c02788c1091e086c4df84ed204a13ec9be876d13ce1c3c6dc421b9182123c044808d0a2e13ec4df876d0e1e36e44f388e3050a21dc4608617009e1354044808d091e14dc27e87690eb2134c4528419104d083e044808711c2180c02789bf09da23044528a13297e1fb42ca926f228108362dc8eea834b06642948089011a022cac78ce90b7233c209dc089010e165463e86b3260636e444685bd0212239206ec07d01ba181c29792290b7a018c54583f302762aca06eca1307f240942de929d181a16b40d240bb8b5a000a037c60f00de1364a4240638176018c62e40bb80c616fca108b1a80c7018c00582ad016715ec13a406380c611ac1078ae880c7018c4f3820d041e0374a88849301762ba413280b30e89037610780630b7e086c10e80dd1589087631d952b137d086e31d8b232a562b4a107c063041e279c2df80dd137d083e1068063041e169c10d821d294a3e4a10ec20d026202ea10dc4d513ce2fc44df40bb80fa11ac4df40638c1618ec2df806300fa051c23580ba80c7083401180630b7e083c0a385a7137e09947c98d1d16c1083eaac89be80c70dfc2498b750332018c3c98ed083430684717420da04a16fc1068be128c226fa106d0250b7e188c10695cf1d49083631d90250b7e11aca958b4d1d4907ce0f989be840b14bc30383b705ee563c1024207825605da102c8b11e99080601a8579054a0d020fed15723060ec484d41c5997219320bfc4bf00aa3c120a1c4930a95038e36693a881471e1c2148442809f0d44027407185b2014c127404f814618e42d8804f00e228c2027c63700e218e4071804f250255c42d881430b4a27541809531134e0c6c2df953882870714af8814304060eb20aac517096e4092071c0711465028e4df8071a50208ec0518d83018a4a0403840a3847618e42b085650b9254ba027c11d01c607f4100804f1d02284a027c20103fa04740aa8813040a06a4940820702f205fc1e9804f29ba03bc05185e8840f204c11b8ed6840b4a049538f1d250253440bc420183fa18e432582010776031450942018b8a204c1e8822514b505560aa81fd023a038c47c41fd83fa0474940823b20220314038c52504ae54bc1cb807082ab4a040aa41fd937e048494088ff02ab0e0c116963d1c360f4c077807081c718e42d886370bda12ec7c684b90c964a04071906902aa013e940804f079907ee26d8c4283ef190c8fb41f5a95628220f9d31313cd07a6063943683b31bf4b8641d7a622279a0e4d4fd03564c4a0e3c5690e2506fe2ea81b1828e189a0d6c601065a40d432282e704c21c3c8a382d0834b13745cd419fa812067a0d1ca13146228dc30a902500063fa4b4e874f146616943c284190ad2168a0d0c37f0a5e06646eb96088213558c084416583de0592023c385008d067e2df89b2833b146459841938a5e260a0c5c8d1204905f626e903e82f705cc0c9414f8a423142062c4ef26a6159c2b08d83245a2de400e8e2a80db0d44277820c8007281c50789b700da000c9a98dff139a14cc8568383070a27bc4cf963504ca0312036ca07141e053c4f788f700064d4c4e689b700da28040afd56902af1bcc90c90d480db26dc0a789ef00064d4c0ab89cd09de283c295806d0dee555410a86f30ac24864aa1406d80064d4c4e6814f13de055c2778a0f11ee0474a528a0514061474036414f8006053c2778a06829f26dc50780031d164a044e683010c2e0d4431c8a03141616942d88a09140e08ec0a795f11e6e1ab4245848f14020a44502414f802216f450440c580222822001ca0d000609840528a091e6e28340018261014a28242de8a0f007e03144f785fb029e05243cc87a50f3a486438e815f13c258349938deb0a660b9c2578a0482bf28340018261141e03140a781490f4a1c743d489ee829f28340018261014a283c30580c513de055c18384131b9a0d6a001c003136d04e6184807b0779000e50680032e1e) (ReplayFast.packedGroup 6 0x4b44088261015a029404680890ece516c130873b0e1202b42fd803f021e147c42481cd11a617041bf852903321d7c632864c8273029c37a80ad10664e8c18b81bf106904d642993a310d9022e38486f50112022c2ea8361062e214a096c0e9014e04b4056884700c6236c05282610dea1b944df88270c1a4e8c0d88234825b02b4008812d1412230c26d962a825b02b405f807c81d3181c0538709015a03a409a8655025a073209ac0a711b602b4096d2cd104d03a620d80ac81cf02b406e820e814f04b407380a701d2181c37280ad010e022c41989bf0caa004443185bf020a0ae2096c0e7014e03a44df811586fa40da073c0a7027102be3848db9100d029e3848db9100e03a43b386f50dca045405380af04c20c7418b811d0bc238bc0d28089011a08ec42140af814e045405680e90f3a1d9c37a86e50bf6021c04580a5007e14bc87480af041a31e47388842815f0dfc0428e2f03322dd409a812d1da2377c01b40a7822a02b4074860707da029c052803f015e4a7441340af8caa236a053c3ed0dea1b94042826104a6018418e93a3023a087410d83fd046a02bc05393b701ce14bc1bf88af2c1208c434b8340815f02b40a38597015d08d60d28834843b02b437a83170bbe4e8c372877b010e022c63c858d028e20d210dc1a510910456074837d2dae02ac05680e90f4a1c7437a821b04c20d7401f85f505fe17cc18c81150649086e37a81b50f3a1d9c18b93a30bc2083405685fb2e1e16f40a38deb10e90836044808d0476234a0dac26b04c20c5c17f8109077904e638480ab0112022c10d40e98f4a1c7405685fb01d206d428f8139041a029442485c10ebe18ec473420d811a02243b3945b0e121bd437286b50156021c13081a5108620cc9d18db90b2a0c7441a883706ca1f5209cc08d01121d9c0da945b0e1206ec1308138837702b4052803f11a600f40e641398e121bd435a8139041a4e8c6dc81bb10f2195c436420d8ece1c2405580850116218c42880b9241e01ec4294139841a1c2405580850112022c43181390437214ca4e886a841b06d404680890ece516c38486b5010e36e42ca820d11a6073401e87ee841b02b431180850272009c3ed41b58e121bd437280ad010a22d40528261034a20f442d93a31b7221c409c8880834b021c04587b281d31cec0878810816b02b4308860f10e502ae05580ad016a02fe0a48830816b02d405bc011103502d60568809013e207a057c08d010e022c1068f22815720243cd80ab016a1c240578607076e149c05b958f039902de38486e5010e022c05f80b6815f1c2435a80e9015e06944408db910b5069639d810f811a021c2de94a0815f02bc05640e98112021c43181cd116a16540d287ee816b1e6c3b380ad0112023405a80e90c9e027c11c88d2816b1e6c38481b504c21bd4ab3821b0c9e073405a9037021e279a10dc0ad013e083e43c93a310c507364318db9111503a63b387090112023405c81cd1b7203a205ac0ad028e1c24372808701160e0405b8c790b7e21ac05a8ace839b1d9c38488811b7202e20dac00b015902ae0da82fb015604243cd87670c0a563c28b820f015a029413081cc841f02240468daf10c107363b386f5011202349d1887521c213ea055c571015a188c01386052b1e0224043808b015607341f5820f06821414756420f8b7207360568623004e02ac9f38491261e306c2e2865f2b7906ee04480870fb2165443841b5836a06e600889e6836b0044087c79b0e1236e44df40e9a8b6221205cc089011a216ca2d8860816f02b405788371b7220ca056c0ad041e2022056c0ad0ffa021c04580b901d2085440d80b70d721b9c008881f017f31e440040b7900a02dc0448087017e20442ca8800817f02fc27780b7039a0224043852b0ac214cc400810f102e091428e94e2821f52f408e8cdf106103a605b80bf0112021c07481b9036a206c28e8521023a205ca5e881081d302e440286b724c203a413093a3100103a635b92610172201405b80bf100255a49d488111b66207a05cc0bf27de02e44008265103d02e640080ad017209d405f80b7015a073404680871a820d3c68b90df1d9e4e7460486670c4a22742c28a0881734fbc05f40b7839a1f4a05ac8610a3a1f5a056c0e9039a02240468087015a23643fd80b5117a516c3b686bd048d02d605688e3039a1fec07488d90a3a02240468087119a123c27d87650eda085435e81bb023a0912056c0ad01d2086c467851d041e225c04480b513ce0e34b2a88c0816b02b40748089119e023405a84fd118102d605f80ad043603a4467851d137e18046da876b0f6202d42de88da816b0a9c2b887550b6242249f340ad802203a440b80bf043603a46da860304960874461851d055a02b405a80b70172022404680870bfa16f411e87b1021e1cfc11a846d0c9a0fcc295889c8497022428e927a846b0df4441421d841e225210dc1cd0fda08743b5821b0469087607481cd043a1fa211ac1cd0fb2083c3ee87c121a90876044808d09fa1f9a10dd353017d03a607488e3043603a4447837d043a02fa10dc0e9039a1fec07480bf046a238ca5e811d043508d60748089010e22f411a870d0d76091e2ca886a846b03a411a423d811a021c2de83f928661cf426742238bfa0ce2074c0bf0c0607341078089010e03a43ee88970a4a)) (q (ReplayFast.packedGroup 6 0x51c4ed839d13ce0414b4941a7834e26fc0538285009e13540d380ab000625fc50989e7025e331c62541a7a6a6029e0d380a7038b01f451541a7834e029e0538a2c834f069c01f826100220714b8980030b5631320e2c01116b9069e0538b1100fa04ec58740a7809e13bc0559025000626fc4bf8b5d1426029c61b40e180ca193206ac31f00fa00fc13080d515d63f4cb8940d581aa0c7c03e803f04c22c74110971281ab0e3c5bf870480cb069c03280e102ce093c00181c5047a48b40ad9391007205b40f38d13192633346598cf901aa09740d995a083cf19240d3806502ce08f49c8864702da079c12782d90c0a180c01f90fc834f000c0e28065034e353c1238d4d085e4a5c6a5424780ca069c13e8d4e834f000c0e28435088235340d38d4a838b019407080f12732019411e86470c0a19249c8923705b201440e2817302da091c6938ca704a6342a0e2c23d0c920b6403286470c0a354468a81c5193605bc67f825383ce5c2a123c06502e6091a127d70700c9091e0b38cc2834f01943028607271d01d6220800280cb10ac0328003048e1124127406580ea321403286070c0610ac64080030d4231fc2168253190501d6215800300ca1814303840100ea093c22284331ada15440d3424f80061814303840100ea0194301824f04a7154427840658c0a181c123800300ca10ac20080758bce112421e8d5c80cb1814303840101c2094c12b824700ca1814303868280cb180c30384f100ea019423c939d1ac101960b88d0300ea121411e8d4700ca170c6b5880d001e355c066820919de4e746b084f7174205ac65e40758006170c03a4257848e038412b85c31af1095e00186050c0e112c12b425d89ae5b9212bc4011ad1094e12386050c0e10040018d4b086610ac6a6424781c210ac30286070006100412385c31911093e6ae8d63087231fa126c4390005038611e80e10b95092e2278002848b03d4763423d848a1814301842b0b6635c42e3823c81c3181430185b280eb01d40708247848e10946404247886210fc63f42458c0a180c6e6423d800618143038d75085a21f211dc16902de4e442f442398506088a11ac5fd0f6d0266290809883bf077cac7413d821229d4135813d281d08c61878dde844b1374509421d868e2bf4b6e86a4843715bc2b68cd9002d02060b98080842f510c70382e11e9504062b4810081133b9c0448d9b1dd9083e9c8939b2da1002e6d1800a841b167c2d2820d19c6279a106d0251236247448f83f1094507960088a34825f16c4097969d03ca00449f38571022e083402781b1ad0206c2106c4ed296507962dc8c1a83af172c80382d4825f00449f7812e824f05cc4254109824e04940eb865702120a84b9093bb018e0cda0ebc5b1024a049c13085a5002226fc4f381cd0dfa1e94b4a8a3f17ce317c30981ce839b075c4df4127802216c4093412585ee04947a983810c0a19341a58d2a824b004409241299ea60bd47df8128837f15c415394b327cd04360a3810c83770dfc11841b5a4e217843a640b783de0b7c0b286c5016d06c617e961e834b031c962961e83133ad46e78481029b10f4001414986fe0664457852903c904fe09c879b028e17ec3af8acf062504e60a3968b036104d60888b8a825b09d401f41299dba0bd2088c66915ad04360a685cf0bb64ba207fc6050219003e00780fe821f003c3304107801e04a2074c00f0d1d039e007810681a7003c98240c1801e198a05fc00f1f6102e600792e0816f003c0604017801e005a05ac0c3286d02be00885b2815b26fc9ed89e6815713b40274071a72201c2053d5690242419a04bc6270f361bd4988894701162e1a046c13f26a9022e090831d051a3d0a044cee70d220acc8664081811202040789391273a46a2040d1a3011203c48d780812366021e21a80028103022404080ed214203bc8af80cf27223c2c0ae81691ffe3e2c0f6808b236a0234043944b075e0ec418f8dcb231902368af8f0b055a0ad48a5933721c9022e0f6809681134e44785923725d650dc02890e523323e2c04491b51e9e468c04586810d8602348d9815d02de346c8508da101a61b1c6f8821722be0ab49a6408d87ae0622044d2370042022421391a2811350dc8cc8089235e0234050c42f00050236afa91b281174bcc9718ca3236605740888ffe811350dc8cc93911cc9021e9c881691e1653fc3e88f8a810b1fc44e2407b8bfe4faa01dc417083a280a007c0ad001e1e6c05f8805001e1ef405590d51061003e05380ad017e01ec130812d010a0b5c2098139014e02b401f80a1016a18a426a80ab075e00f410082e706fa0a9c1b885f3001e31dc438803b1179021638480ab01120214057822510a502160538709015a06c4307885f1b72220a03dc0a7015a021403d812d0dea0df4043808b011a21440da903701cd023637a807b010e022c09680a7015a18449d186270b4a03a403e88630ae204242b987548117216c9d18870810f029c37a80ad029206c4a1e886a810b021438486f50156022409a8ccf1b722142042c08b036101ee09c812d0e761ad40428089010e023405b803d00f6043c43185950fdd02de39d8709016e043c0e6408d811a02243b3945b093e029c37a80ad017223649d1814910e904e604680890ece516c096873b0e12043c0dd412d8dca04b40d28138825b) (q (ReplayFast.packedGroup 6 0x64a0fac0030b5a1844313879b0dea55545828d091d3104d609a80d580ca035209ac5ad026a07860c985ad0b7a097a0c9cac916a6556452e413581ba01f411785ad0c22189c3cd87990f4a1dec38486ff0e3a16f41f9929d2b8e16442ef81e1032601b4ae284d1026a0ecc19188a1241d07862d6905683ab4c9c1578c20832716b41f9851b079505f603685fb1ce1046601e80dd00fa0464175817c802f075400b417d800600f400589f109ba05f42d68e9882fb182c3088b3e8233000c01e85ad001601b404f89f109ba0e843a887a32b0a53ec59f409f807a01f4098809e81af019401e80d580fa1dcc06e409f807a037403e852d09d62cf44cb822f03264104a9a88d50be2302402d96a703c216ec71d85650552046201ec00b007a2f8c005803d01ae2cea01ec00b007a000c04f80d502fa2c740fd80650a5e184410091f31fb21e6c3cc87a500921c2437f871d042e523c5d5417d813e05f40fa8d2082fb027c00580d781aa2eec01e409f82fa00f42fd800316ce297c31d809f16ae136cb15879d16be14ac10280d7126d0816032948e813f2b34596809f17e105f6005803d000605f406a8937159a2d9c1028b2d080e027ca40420580ca0df406a94c716bd05f6b6f803d8016000c01e80d5126e2b3482e8b4e807b08144f88beb09ba00f4210928e807b1374100879b0e9600f40be8a7c840b08145668b1d16020e3c26e928e840b0814111837f046608043cd874b046a2d3c0be8a5e846b1d2c6908c3102fa2af2119c0652c220892111c065040a088c26a84dd044a2d3c6188a99171614b4117823312661932119c52d0dea1c24602920f055e5a3c2b0422384021e6c3cc87a50dea1c2437f871d180a47c4024822316ce2fec59642238c22085c6908baa840b0e141028421044608043cd87990f4a1bd438492190e3a30141d9826105ce0b4414b93df165a43545d5422380ca088a102c065040a088e3b98224840b08043cd8799243200f45a790d5186100f63a5803d04450806a408348813f136c5ab406989d6430c1e4400b8ba208cc04f8069001600fc1308b5f04025c4a005c09f147a000c034800b040a089411a4205845a0814815423580ca000c03494810f361d2ca5f8223142501a6032968900ca0e04119809f00061cd43269553002601b413082350c1601a4af7896e80d301941c0864d0026098439a8233013e188c0018069169e3734b894235932230c4034c4dd00d108ce04f89c084472aac0364221814a4bac0788c008403188c00185ab146602ee0088dcc814f38dc744843b08a63912045c391146a4a3c6c3406d814e27d403680bb011602ac509408b80060fc424f80bb01160e0c116835107a6088420082f704ea28ac5a090da80db02ec036808a820b2ebc00140a7937a08040538105145e2d04b1942018446145c1004223945e029c10e85bd0209087631d86010f6d080605d840b0115029e05d89d326a6029a0fbd3ab0bea410411989c91bfd068e04b93a8820b068c05dca2f011602ec0138a2a817701945168105011603743b989a5137a28b405d96dc820b28b40fb8201043a041453c804114d504165168139043a022c0138223020a1e6c31d846b0dae498a10ec065011604141008a2d02721e6c31d85fb0caa409401383430ebd041610e8105040207dc516823514f211ac5734235945a0414100823514d616d45564235945a022c0828bbb00c504160828a2d02720874111c79b0dea07dc5ee8b9f161e4c44181811a843b01947bc808a84030194100942d0115080603281f701161dcc5ed821d020a28b409c879b0c76088c1008adb0cea2e1a100c20101160e1451681470c160a9c228877484470194045877318950876516804100ca022c0fb877317b507de10e8a2d03ee027c345808a843b28b434d81f7820a01940458c4b2d12174451641df80ca077a0eccd9503b2088a0e2d4350bbe04fc6ca41a780ca195209fc3f300050416013808a812f0e3c37986f524321c645538dd8811728a40088a2b1452025c082808b145a4d4c4e98a2f0716407c11a41058116041451485bd048d041609785bd145502361fa80028117069c0e2808d02720414517824f080e08843d2871d028e022c35281f7043a5c8c13087a88117071409f824f044207140a381a7020a00fc130808b0b7a308a127c221038a04e43cd81a7020a28bc31d89810cea25aa046c1390f361d2c0d38105011a25544f88909179d071651480110389069e514824f020a2bf40f3807c820b28a4082807d0272051c3cd803f04c2069c60185bd0cd5069e37a877b2c4e0c5c08e85df0b9a0f2208dc7a50e3a1e6c3849349264e046c61041059452093c51481a714520044514852b00ca071409c879b0dea28a401f852304c20434988834328f60412127c011161d091e0088c52847b0194a3d4221802228a20d3c0111301068e0978a2a814f350409781a31439025e4fa808d812e029c0d38a2d02721e744bf8a2f18d618ec04680d7155104160088b9e812f025c04681a7145a029c5178011134a11ac5154097811a029c0d38a2d027228bc31d879d18d6248406b8a4c811b029c04b810526aa069c516803f18f607fc008808c812f025c0928b0f034e28b40538c0303cf16f409f4097834e28b4082803f04c228bc30580a7028e1cd404b4105937e029c0d38a2d145e) (ReplayFast.packedGroup 6 0x96078863902ce4a5c31985ed097609b413e801b042204bc1c88025118a000c97586830832053c8778d5f05120962012c21104da0e441c480f10c72059c94b86330bda12ec2f585ef0036055401283910712056c097820b227a0dcc07081910a62066c066420ba1960e441c4816d04165ca4066420b8fe6084c0c08369033616ec036838b08ae123c91384fa804b17bc2f685490a860094105864b06f216e428a428b93e6289c1c789d0832302440c880cc829f286c4ee814f138d0a261c788f1217a275a13fc27f23a2471421791bc84db006c078804f02e6000c91b92eb272213bc00f826d010204bc2e382ab011228cc2d489a884db013c0b9816f06f6171c1e9401b8b8603c491b92eb2722006c2e3826c84ff4244223907484db2c2406680191f7e13bc176422980060d8c1e184d10a6a1082108c5c32d3908061fa80e283bf426c31890b483af215c00140a38146000a0d8c9bf0db2279a026c23506fa06c40369037002202bc0eb83a3041208441a9804d04da1004100404d86fa06c40d3801108ba13e402641d7815e0df40d881a700220cdc6d1804c825316f413d412585a637d445b40af825202bc1c08129036201b409a82370006049413d8f5305ee0bd40eb848504da10040668229079e0db432085b904ee16a47484129824a3d4c0ef85b307020bdc5fe961f02520d2c6a94237846e04941a585b317f908de1c0903705ee049411b85b30b9508de11b8f53024a077c7df83ac846f4d0c11b82f7024a0cea005c00b185509ee0058a3a83cb002c0f2408580160212054c00b015109de0058a3e84e7002c87e427180160b0a137c00b2a3909b60058b3484d7002c69d426980162aea12fc00b19f50976005951684b7002c270425780162e62129c00b187d09460058be6849f002c48242478016262a11ac00b146908ce0058a42845f002c54e420580162ad20f3c00b150106860058ac2832f002c5b1419380162ec20bec00b189105260058c5e828f002c61a4139801629ba098c00b171904b60058b20824f002c4ac411b8016252a08ac00b1329044e0058aa48223002c512410d801626b206ec00b1389035600589fc816f002c50c40b38b52000a056c00b00220fe451d40a5aa3e049a03ec19700d901be249806c80c7037c05b403f9492000a01ece2500d9002e0058063002200f44df81390f361bd401f826100060c5c2ea85df1466287c09c87a10f0a051c20c85a28017018c00589011462270401e81390f361bd401f826104ea0c74988812113d2045450a4063807a002c031841b138201bc4fc800b02721e6c37a81a713d24c44181811b147901be20d8063026a1742031c063134e002c518803d137e04e43cd86f5014a09842e081cd063a043408e81492c99018e0058a31007a04e43cd86f5014a098432b81cc8017002c06a807d007e018c037407d82721e6c3bd8147015901be00580d5001601f409a806f04c2051c14d81390f3617ec2de970f03cd01f60a381390f361dec03782610466284a037c131001600fc1c2819280c75b7c005c69b00150106287806c80275794036400b80fa010400989e70082018c00987cb00de02cc09c800b022226fa020c0b30272051c005801300821eb43e580dd1336044637a857b0bf60c0c988811b214a04444748ac082234294117875e81bb0374005c57b0f3604e400540dd808216f42bd800b0026051cb6e87cb14c619d44f888e914fd01be0318a7a8083044c2de806f008227c44da800280df2c140378b0a80830104059c57b001501060098147159e147c020811080fb01f409c879b0ef6051c01f80ad84c216f409f85908027004c2bd812c802702cc009837f015a15ec06e8063204a051c54f8b27159d04c609c879d02f902ce08980dd02721e7409881a102f9004e24f85fb002601f40a381390f3600fc130829b016616f40f3d0190ebd02ce01f826100fa051cb87401381660814009852900da037424f902509e6079a119c5bd082108be28f8a9e844b135c0014223811609e2110d5c500d9085e30087aa817b13bc2958ba71a8602f20a7c907029e122c513420d87e2000a100d197232213dc82441fb825e1002080c48f0c3204020a0c141000507d62328566833f09940cf406580ca3ce206cc06501b10786032922881d7019407541bf80ca0f9a0d8c0652aa5064e03295ba82e301944ba413580ca1dca08cc06518c5045e0328f6881af019412d40d180ca4c92056c0652c21029e032958e813f01941f0408b80ca48f203fc1c3015900f60058623007a000c0088225014a01fc03081b708064a6c1308011024a06fc045407f80ca188c005803d0c42004427880a5281e042494d8427004e4edc44882612ac6000c816805319ca48dcab09337018e17d49f3807f12222054139820c807b002c3118003007a009c04f8571014a4a6c21380a72b2e1e3499b825121d60d02053c065276e165c94d8571002238bc1a0882b266e014c2e18141175e0d4c0b8958f0c42150c25688031ba2244c4c6409f801600f40528065002215c4a078c1b01a2045c99b833d0a4e027c1dc958f254e587a04fcc1b022e00440d8403d80160044311812502120d4ca07946b027a0984214808b0016000c26a8221014d002e04f8119000600f42d6800b026a047406b819303ea07820c9c5ad262a1e6490c89b521aa)))) (q (q (ReplayFast.packedGroup 6 0x4542de8084809b020413580a704f608e403d825f0b7a06b2011c0dd04f601f4132804d0046020413482330c76071203ec04d004609a413d81a104de01f2053c01101a9026e30a92770a6614dc00940858c8a1c3c3c7926103924d6203ec63b0102071203dc07b04d2044431d808104f617f40059161040201bcb1b80dc80f718ec1348011010209ec2fe800b03ce044c9ac8615042a194c10285330af9011672591950546467a020c13f1cbd00460f28010804f01bc02040119b9a0044005823704d10046005823704e609dc13d85692ace029c0408fa68017037400580af046618ec0138235002201a41398171038d002e06e80d500f6011403e800b15ba009c812863f0f564c0c0de8719060640d4042814703aa08ba042d025004e40d456e863f0f621d443d59303037a1c6418180852bc22a5c0ea8148810b05f40ea8112808b01ec0428045015a279a042c07b0016009c05b8099048d01f603d8197004e035403d9025009a09ac03e838504e206b203ec07d010a035203eca1300f702dc06e80110016009c03e86fd0152026c31d807a815318fc03d407d84660354054863f06aa002c56e8027071a046c040875f042e1ec4322871926061d443428181024e048403e8108824f12a40ce84890ba607dcb21806c8237004413d863f03524c44132807b02130c0c38e870f26924c9c3428c2101be07ac16d82ef0dde0862054c01104f6002c013809b0152011401181e10272004431d827b04ca030e28f81d8815318ec040800b004e02640ec811b04ca0134054409b832602640118114801702dc00583ed0186026ca0740ad86fe0422005c0b7015a002a03ec115023601f418181d4815b02b405b400b937e052431d8081004e002cae181b4810b009c04080dd211e013413580dd0102009c0428121071a097c0d64109a936008a013c02704d200442e08204804f009c2de827b0022065a013c19902520984013864302120044a07813b07da0c0c18b86fb0ea2094c5098121049d009e0578027033602c4093419b833606660cc8128833709840cd811509fe04ea0cdc0270163082c0f04027809a009c2de81b904f5009e01385bd04f600445094027827616f413d80b10022009c1234199821251aa0cbc04d13cd050e252954903e501f6988807d063904f60a690b2826b37b46fb80871be504b61618a45049a468482584f723350336511853718b902760968f84809b013409e813506fa0a9c2838375032e02740a1819a813b1b840668ebd013a34ca0cbc2a706fa0b4416b82f901c209b496980211c4102761538d7306220df41ba8507018e0274948827d1da102160428146832b46041519182814f18f41358201014d062e0ff9290826336b47d6829f1f410436483898711e20afc47a40c98496391203ec11b024204c2022c0270a5a0944105852d0a5e2b740648045021a279c1c6807c821b08cc28b8ab70ca5009e2de802704f50326296825d041501f60a396c9041a2f92022c0270047011409a827b0bfa16fc0d3807d004618f432286fd04e626fc0a483170baa097483840c387f209ea03ec07d2049025604a827e80fb04d428d818b06fe066403787930a5e0dfc0cc8197046219bc9d64045826a0432011c199041601f404a80c30192008c1448171008901f60d3820b032e0dfc118822b03c60654768803706ee01f45998640832f084413e827e826b04d4162865704f616f428d80af009a1dd40cb80dc858b06641bf804d054e0dd2161c2c323490a260cc820b0511065e0a48251043a065a127c48b0951071e04089a0804b15a401281c6825b36941518f86810b04b4090811480d301a40b8821f010a093a0a1c4f91c4101a608e8a57219201a40a142c3a35a13dc82642c18156302a020c201008102ee05d81e51b990afe47794a3057b16f410e40bb81760ae615c80b314650ae60978a30856701bc10084b88177169405d883b1c5a058c159857c856b276405989d68567169400c425d84ba0522001c41500050ac62078002855f0fbc00142ab885a000a152c47f00050a8e219800285431114001429f887e000a14ec44900050a6e21d80028533112c001429587ee000a148c44700050a36279849c80db144403642898a2601b213fc51500d9066e0cd806c84fb116c036426d8a0a01b2109c50300d906660cc806c84231264036420b8a5201b2100c52700d907de292806c838304bc9e741ab85d607da034c52b00d1043e033810e83232964001413b8b7a04ec13d40818a46093a012c6432951006e2e1812f0422006c1368025010218cc304863902ce4a5c2f684bb13f6290451c89d913561fcc50b838f0b7e055628f857e810313bc5194025825e009404084ef01d7000c2d48a30804b0844078801b252e04bc31986390bda059c25d8025000618e40b380eb25d605544d18a11144208044dd415581262d2c7b290f30942441a075c5a914410096012804b8832000a019d1d1098e402a012c025042218e40ad826d04fa012c8e291fd2036372c019404b81e204bc94b821104fa09b4149863902b6059c01285c7003620340aa873112ca0e9c78e8355019a082402580eb118a000c75a85a91201012e02591fb22623e8c85a901720c20b7406f81ab25b614ec51b404b84ea012c2628db11fad012e7d290b723b6418c250804b03810556751827f0005) (q (ReplayFast.packedGroup 6 0x42ec80e84ab052a578a05ec04100fe00140b3816b031e001403f80ff02c605ac00885671462059c05185a500fa05441f69651017a4984003831d2aaa08f404940bd8022159c3df80bd047a269a05ec0790f5e020c0088567027e032c0a1900502fa49da02ec07f000a059c0a0805d025602f40c8405d80fe00140b3814101fe010404181310d064e7402e819199ae109a0c7c083028101761bf80e10416072c33f805c8263032c0c781312371063e065811523920a7472a41158222023408a4143819647d40a191c882fb131450f405d80ba479a027c04f047d05ce02789f680a3013c0284171809e4ec2005c1df0015053e027828a829307040054147809e08a209ac13500150516b4e800a817b02f40054143809e0f0a062c0c5001500ae027802a827f013c1c8413bab9a002a09cc255001504c602781c2825f013c1b1412b9d1a002a094ce2d0015049e6e3800a8237013c1d44115809e1082089c04f04b1044602784d0821b013c9ea410b809e5a02084c04f2bfd040631c800a81ff0d3c00540fb8c66002a079c62d001503ae30f800a81bb013c4e540d5809e27e2066c04f13e1032e02783a68187013c1d240bf809e0eaa05bc04f05f902be02789fa815b18c400540ab8c6e002a053c04f1339027e0278b38807713a40054005801601fc04f8fad0c6203cc05380ab1f4205346d682e3272250dc0ad8f59000a031c79d84c70076004415984b90e72125c948810b1e9100ee005807f013e3eb407980ab1f4205346d680a702b63cec1718f5903da4e44002834f28723df403582931ede0b740db8f61149600ec5ff40ab8852029e0058f99013e3eb4079829d1b5a4e440508fa1273a051204fc0a7013d02a60478400813f169403f8fa102620a6c04f40a780fe10a47cc8299052236b404fc1731f55026602789f280ff002c097807e812b26ec5108265134501fe005809509da01fa04ac42b235646740a68e492722002c02791ab029a39240509193287245646d4812f0c6e3e34a1b82e30c3e031c84e81f52d020a4c2a4814b230e46b47fd8e6105be11ec26280be8123441c706814d21f5023e276800a80f328dc0208a3d0122286c1fc8079010a10046b38225144d01e60208a3d0b7a271c03c852d03c2023c09f80910186286a048c00b008228f42de89c7035601e2042c4ef001501e6005890700f2024450d83f909de04840a78f030c3e177c31985a5031d01e64838079010a286a03cc00b09aa241c2918d4113ba2904513852b00f201bc15994c5023a0fb4847819f13da08f44d74091801635044ee84e9144e241c048811d056601e452040918a465554afc86f90bae1dfc09f80bb0b1102162de83f90131020e00884291d2d01f64df8019801613a400c80bd00fa531200cc00b025e14ac2748821097a020c2e180190015020e005852b09d215846f180832192058c2e194ce8107002c03ec5ed0b8618ca034c069143501e631e851d020101a64dc8065009e27c403485bd104a0872034c9cf00164d4c5094065801604bc50a405f809e0e244f885e50eea273a027c00b06a2002c10f804f144e18ec02f8a23204a04bc0c88a20809f002c03c805f043e4094032804f09aa01a404140798016017c10f9025009e135403c8069142627542458285028501e6005805f00fa019402784d511f628444e8828513ca01e407d4083a802284a03bc077142501a6034807d00ca017c5b6401b8036002a040c59301fd01fe2008683232501f6005822d2be2087c097805f08021a0c03dc27500e336c486d4065801604bc005806500be087c812804f09aa26ec4dc89c12bc21d3c3bf89c30166203a032c05f12da1a32030c53712ed017e055800a80bb477c27b905a80b70ae4005405580aa016c729829d2381016e05082a31cad01568dd8e51029a46da026c225143d00760fd800a8023002c00886330bda017400e804d025e18e4297852b009e10ac9e7805b04f2028c605805480bb002c00886330c3e17bc100852f0a56192c027805d0856069402d95ff014653749488c0b040d017600580110c66187c02783a7025e09d4100852b1b6219fc2158057019a0e4407590ec80b7002c00d80cb03ad004629585a50402145c005812f146628c431e801080af002c87c9105029a021c705801b22010156005812f009a00746a08055192a59c42e588a30c5a019202ac00b1a820074026864b20da14ac09784b5009e0154316904308521014032809f06de062408640558016192c16c8d41025e013425a852b1f1a50e40bb80a31f7e052a026c4b7298a12ecad2801d009a01041cc864b1d661cca028c9c313b229044fd82bd1471013625b94c50976569402a8051001618dc30f85ef04020984027804d25d6083c063968102560a5c94895ab00fd014602884ba80ab12dc325801d00aa17ac2ce804d010601c202ac00b097618dc028c167009b10ac0a0401d8f72008400e84bb00a2109c026401d80161ee4297852b003a12d402d806100aa2c2402b82c11f7e1724319861f1cfd015e03087b900b62c2402a85c501450136010805f00ba015c0a08b090b9200fa020c12f00170794005402381220252005c00b046900462de80408017008c008827100162eec011800b0a56029c13d85fd01020374026819304ae18542de84eb035d0136011808104d6029c13d85fd009a) (ReplayFast.packedGroup 6 0x4075815d272200241848329037e0d14a94828f2b2603c407782d300fe002c04795df008201ec6d882ab21b90026000800b02ba04e4086800b090e003c9c8800102ba50dc91b801f00820a3c2fc8169011e04ec08d8009041208ec00d85c5024a16e46c8401b800203ac0b8807b01ae0224459400f808200c4000800b09f203ac99880a5011e52dc2138105028a003c0a9809d02b200842e4801b00ee2c52010c00b000213e40758da3011e088c9bb828d2d5a008413a823d06fa084ca0f40318016023c2bd84f9000203ac99880a5296e109c08285c30289008608684868037016413a8385008e0a9c422400f8002002c27c80eb266202940a285c91b4609d400d817501ea003c0458223051e0cfc1228047009d003e0078000803700040758119001f547c2fc400780c225f2000c007001e000400594dd02b2054c0ae8221019604fc72090471f062e8484b400f8016021433f800129ba05640a9815d085601040ee93a7020a302409640018042001c00d8041000200c401a800f0d0601c2007c00d019604fc215800e806b0104054800a806301040d482ad2dbe078420086831c8600c40ed80348063390c0d4850902ea034477f40018036001c0108041052600040d4827509f20ab4b6f81e126be1a0c1058e431fee00c49fb80358a123bfa018ce4322aa0b7406d82ef0de200c47df84271c4202fc007918f232211dc0744031884e0412010c00b011e006c0b780410802284c01080ef021628c41fc803502e50086005808f0036001c0b793910082100450981a925d648dc01c8a3107f23fdc84c8eff21b607b4b2b8e32800f002c047804100360084812800b09aa01a4518808d09561d4c38e86fd137e4c2c79380072aaa0bfc130809306ba0372010c01b00d223fc09089be80370214005400f832a3902005c01b0016003a00dc0210b920402005c031004202ac2f6842b00c600dc01f804b0082006c242800b08ce10042b080e10972074c6dd8050807f01e404c8043004210ac031804100361214005846713a2268c4dd81a3144100de021842b006e010413a809521b900de010842b2342467c05585ed00c601e4262803f0a6e3fe42ad94dd00d900c601085550a9e0312010c04100fe00c401080ab0bda010c01b807500c601e4089806b0d0610048ca808700cd0086010800e806f4bacaa0929b25fe014c001803680eb438c043807521ba10a486d406b8022378c25c84b70ace14cc08e83ed042a55fc4d8899913b2067c4eb4045802212e2021c043003601fc0228021804203bca1c808700ea01aa022c041013e0114007409fa5d6014c0018278808b006c9c886d1161212f2005c00b008901ae91b871f231d018e07580aa801f010c007801b00fe018c043807500cf10ac8c74063801e010c00d807f010e02ac075943708520b8c08581fd02e5010e08080310b8601fa007c101015603ac010915b0b8610ac03f919f08e600c403582ab232a50dc171810b213e003c8c440218202172403f803101de50e491b919500420aac493403f8a6614dc0fb8560806b46048aa83b1213100c601a8031085203248cf4035806a01d41258e42806b46541508e4a8063021c1268e4a805b004483b400b8016391414e918e801702840a68e42800b002c002824b010e394a005ce55237e05348e440059cae09348e04003848200d4018802d003e031c06780a3007e03c407780e50082172c21380c302160a4c031816702b6027c6878111017a3b440338003000a010c005409f807e018c0b38011029212fa031c041015617b40318011279e12da031c03f01e2028c01880c70186052c0bc810b006a109c0208d0f022a00c400f81370216018a021c075010e010a033c5670c965b4c0844043871200c400f8131137e018c09b82930085018e01a802d003e06ea021ca130086019c7bd80631ed9019e0f7816102425bdc77986e302c9010eaef900c8017002c79e8eab202e03e47f8400b80ce002c8898f711dc603dc898400b83de0b94190800b1f460a94083400b86420b940f782ab08e604ac07480d3020e06dc958804b1e6a5bec7bf4005800a002c8498f5b1f9e420c23982df03f203f419080c0800b021c0988fcb049241fa001c03f01ca03c405180cf0482001400190bb1f9a420476490b30262361407e82e5008602e4158810e800700fc07280ef01e2000c7708ef51d52018e19083b1013d000e01f80f1000a007c05181b3025e04c48fa8cf5000601ac0314131844a284a097c043036607bc01f80ef01e20904aef812f2dee03f408792e3055e1b0c0b29168825f407480a80a1201d04560a380bc822302f4088811502560894097412ba3ca3e6c8ec916b215e3c6407cc06b01ef11cc0d98062817b02f48e091c9055646ea05ec0bd237e02848dc40bd80ea021c8db403f817a0aa400f802d006215dc07b803f006a109c05180410b76170c0a08c0901f103de01a842701ee05240a0403f808200d49e7803e817b02f4061c0eb01fe02aa05ec0c7018600d42138149017903b62d281350496093400540bd827e0152051c035084e010407a80ed279e0502040c537146d01766fb813d21750136002807f02d6059c05e804d014603cc02e8cd701021022026c0bd0256284c026812b00fe03fc4ea89bf2aaa1bec3a880bd142640940d4800502d6058c0a881671cee))) (q (ReplayFast.packedGroup 5 0x4c00680370022010411e82750106007415984bf001619fc6d880570102006c0bb8b51018e0b3c0c48006803700dc00e80210b8600740a78004802700dc0098035044e0acc64885c30575004e2e18fe08007023c008804302fe12fc00194368003007409f80cb0026000451180230082006a011c49f0a5600ec01680830052155401140298076013a011c035056612fc68281d1005200cc01f80228067471c8e784f720a500a60ff8a768047096c3ae869d004605348e190032c5a3e3a011ce591b8258b46d340018082008c00980cb144610ac00d803b000201545bb80bb00ba396c8e8814d2389000601d852b0ac204a425f8d0520024a5c000401b8132279c5aa8c41137e30f4b2e80292a1a4ef40e787c30506006a011c0131fc2287a009c0130196008c047801101f617b425c8083017600ca011c0cb006e00e40088023096e12fc2fa81bf00a9008e0238429006e004401c80cb0096045c028806f00460acc0a4813280a319fc0408e59239e05348e14047819614ac01d80510ac2014c02c80bb008e0174682900112a1017601c804101b1011e01d812900674714023803280b300ec06580531ab601565bb805480a700ec2148427092a5312028c03b0aaa00b404187308027004c065808f009f020c01f800480273f844df8fe113ce032c24f9699009e023c009805100a6060c0c28187146e14dc04d90a923961ef437a81cd03e6012438b865c80a7414c82a94fd0a6e130c262870b24ca2d92028c0111fc20604a6e81b10e620474638842680273f8400982b3030204740d8404f8cfe14cc03c861524ee1ef437a81f3023a013a004c9c3015e26ac2df93a9043a145c0048a32809f023c159402b811a02cc2b482250916178c3218944800300ac000404b82f60002023c1510001010e0b38000807f05b4000403981e6000201bc0ad000100d60b180008063434404381268043080c05f401f81da017200ec0ff0001006e2b4801b04c6099c06f81f10602185c300863b21aa1ef43df86f50f221c0caaa949901ce1b0c36e401b8ad20e3c18086170c0258d46ec862b2a7640e4abf826304ca099c00d400f8ad20e3c180861704ce0994131860104c21f2400795cb1bb218aca9d90392afe006e3de828103da037c37a955501ce5b3a007c569071e006c00783b280370c0430b86010c761c6438d87910e06526426488fa801f0e3c18086170c020b9c20988f321aa2ca49de87bd050207c437a87090f7613d403981032aa9002e000808f002212e424b84bf056603fca6e818b1ba607a40bb4009810a025a000c00b010a00040a285c300160024047842b003a0412004c00f0016) (q (ReplayFast.packedGroup 4 0x58cc92d80090246047c16e87bd0162000c28c848d0ad60c52007c00d003a003a000c001142d003e000800700d2002c03c890302be2762006c0af000f001c007800b002201e4020800d003a275a006c041103a035415690d52c661ef437a95692aaa2404024811f0162086c246800c800f01e4007800b0c02184c008804101aa26a400e89d7000e55dcb1982b702a900460008065001f000400780cd00f2184c005860100d216f400896770162146c2bf821d00bd00460008069019a184cb1981cf139e278c18480b30b7a00bc143851b0079003e03c863b001e15ec00e82b50ef1003e2b4857b001602cc04680e3002201e404c89a3001a58cc24680050162048400740118c36002c180802b0c7601e2006c77d2ce5002e00080411372270403c863b137608942459022800f03541c789d6800b055caaa40038486005a000c019000a0004047804300890006001800100820034003823d0015003604780828017023c02d8db104ea0242003c08f0021001600185ed011e03ea001c037002200140218003016a12fa002c037002201042d28001047a020c13a8013000e047401a800b00de12dc0068015031a2ccc00f8005009a02dc6d8803118ea0ec408e8a3100fa029c01280ae801b5324013400b84ea00dc33f8db100ae020450f40078002) (ReplayFast.packedGroup 1 0x104003800100f2001c51c800f001a023431d801d0016001c4ec88230602001430b957721aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37896 : (runProg 6 (evenMask 217) (s37896,get4 s37896 0) p37896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h100 h102 h107 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7257,(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R (R (R Z5128 u20 20) u84 84) u100 100),Z7837,(R u71 Z736 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6795,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z178 76),Z4383,Z7418,(R u76 Z178 76)⟩,⟨Z935,Z5245,Z935,Z935⟩,⟨(R u38 Z2043 38),Z6002,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4915 u20 20) u84 84),Z7558,(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5376 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z6314,Z2325,Z2325⟩,⟨Z3574,(R Z6994 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z599,Z5030,(R Z7733 u28 28),Z599⟩,⟨(R u126 Z1541 126),(R Z5530 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2564,Z6716,Z2564,Z2564⟩,⟨Z3782,Z7125,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4168 u20 20) u84 84),Z7287,(R u65 Z23 65)⟩,⟨Z787,(R (R (R Z5159 u20 20) u84 84) u107 107),Z787,Z787⟩,⟨Z1788,(R Z5761 u48 48),Z1788,Z1788⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),Z6816,(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩⟩,⟨⟨Z290,(R Z4482 u100 100),(R Z7451 u28 28),Z290⟩,⟨(R Z1049 u53 53),(R (R Z5278 u48 48) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨Z3425,Z6902,Z3425,Z3425⟩⟩,⟨⟨Z459,(R Z4944 u90 90),(R Z7594 u28 28),Z459⟩,⟨Z1358,(R (R Z5417 u90 90) u127 127),Z1358,Z1358⟩,⟨(R u62 Z2367 62),Z6378,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3633,Z7020,Z3633,Z3633⟩⟩,⟨⟨Z647,(R (R Z5063 u20 20) u84 84),(R Z7751 u28 28),Z647⟩,⟨Z1585,Z5564,Z1585,Z1585⟩,⟨Z2623,Z6735,Z2623,Z2623⟩,⟨Z3862,Z7153,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u107 107),Z7328,(R u1 Z39 1)⟩,⟨Z811,(R (R (R (R Z5186 u20 20) u84 84) u115 115) u127 127),Z811,Z811⟩,⟨Z1829,(R (R (R Z5801 u48 48) u107 107) u127 127),Z1829,Z1829⟩,⟨(R u62 Z3181 62),(R Z6839 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4595 u48 48) u107 107),Z7484,(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5306 u115 115) u127 127),Z1105,Z1105⟩,⟨Z2194,Z6150,Z2194,Z2194⟩,⟨Z3470,(R Z6936 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z518 u12 12),(R Z4967 u100 100),Z7639,(R Z518 u12 12)⟩,⟨Z1389,(R Z5444 u100 100),Z1389,Z1389⟩,⟨Z2431,Z6474,Z2431,Z2431⟩,⟨Z3689,(R Z7058 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z680,(R (R (R Z5082 u20 20) u84 84) u90 90),Z7778,Z680⟩,⟨Z1640,(R Z5608 u107 107),Z1640,Z1640⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6755,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3885,Z7188,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4283 u90 90),Z7379,(R u65 Z71 65)⟩,⟨Z864,(R Z5221 u127 127),Z864,Z864⟩,⟨(R u38 Z1928 38),(R (R Z5868 u115 115) u127 127),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3323,Z6858,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),(R Z4667 u48 48),(R Z7526 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5339 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2265 u12 12) u48 48),Z6226,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3522,Z6966,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z583 76),(R Z4994 u100 100),Z7698,(R u76 Z583 76)⟩,⟨(R Z1472 u30 30),(R (R Z5489 u48 48) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2503 u128 128),Z6606,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3729,Z7090,Z3729,Z3729⟩⟩,⟨⟨Z701,(R (R (R Z5103 u20 20) u84 84) u100 100),Z7804,Z701⟩,⟨(R u65 Z1695 65),(R Z5631 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4075 u100 100),Z7218,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4139 u20 20) u84 84),Z7262,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5132 u20 20) u84 84) u100 100),Z7849,(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),(R (R Z5686 u100 100) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z3018,Z6801,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4395 u48 48),(R Z7434 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),(R Z5250 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R Z4925 u100 100),(R Z7568 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,Z6330,Z2334,Z2334⟩,⟨Z3591,(R Z6998 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z620,(R (R Z5037 u48 48) u115 115),(R Z7737 u28 28),Z620⟩,⟨Z1553,(R Z5544 u48 48),Z1553,Z1553⟩,⟨Z2581,Z6720,Z2581,Z2581⟩,⟨Z3800,(R Z7132 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4172 u20 20) u84 84) u115 115),(R Z7297 u28 28),(R u65 Z27 65)⟩,⟨Z794,(R (R (R Z5165 u20 20) u48 48) u84 84),Z794,Z794⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z5768 u48 48),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6823,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4494 u100 100) u115 115),Z7458,(R Z297 u102 102)⟩,⟨(R u117 Z1067 117),(R Z5285 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2161,Z6090,Z2161,Z2161⟩,⟨Z3441,Z6912,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z467 76),(R Z4950 u90 90),Z7605,(R u76 Z467 76)⟩,⟨Z1369,(R Z5422 u107 107),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z6390,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z7029,Z3647,Z3647⟩⟩,⟨⟨Z652,(R (R Z5067 u20 20) u84 84),(R Z7757 u28 28),Z652⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5571 u48 48) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2669,Z6740,Z2669,Z2669⟩,⟨Z3868,Z7158,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R Z7354 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R Z5198 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R (R Z5816 u107 107) u127 127),Z1833,Z1833⟩,⟨(R u126 Z3206 126),(R Z6843 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4615 u107 107),(R Z7502 u28 28),(R u71 Z324 71)⟩,⟨Z1113,(R Z5317 u90 90),Z1113,Z1113⟩,⟨Z2202,Z6170,Z2202,Z2202⟩,⟨Z3475,Z6941,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z525 76),Z4973,(R Z7649 u28 28),(R u76 Z525 76)⟩,⟨Z1393,(R (R Z5453 u100 100) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6534 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3707,Z7063,Z3707,Z3707⟩⟩,⟨⟨Z684,(R (R Z5088 u20 20) u84 84),Z7787,Z684⟩,⟨Z1649,(R Z5612 u115 115),Z1649,Z1649⟩,⟨(R u120 Z2923 120),Z6760,(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨Z3923,Z7194,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u90 90),Z7390,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R Z5226 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1940 38),Z5957,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),(R Z4702 u115 115),Z7532,(R u71 Z363 71)⟩,⟨Z1184,(R (R Z5345 u48 48) u90 90),Z1184,Z1184⟩,⟨Z2280,Z6246,Z2280,Z2280⟩,⟨Z3545,Z6978,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5001 u100 100) u127 127),Z7707,(R u76 Z587 76)⟩,⟨Z1481,(R (R Z5502 u115 115) u127 127),Z1481,Z1481⟩,⟨(R u57 Z2509 57),Z6618,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7098,Z3737,Z3737⟩⟩,⟨⟨Z705,(R (R Z5109 u20 20) u84 84),Z7810,Z705⟩,⟨(R u65 Z1703 65),(R (R Z5637 u48 48) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2953 121),Z6781,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4091,Z7224,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4151 u20 20) u84 84),Z7268,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,(R (R (R Z5692 u48 48) u100 100) u127 127),Z1767,Z1767⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),Z7439,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5257 u100 100) u127 127),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u57 Z2097 57),Z6042,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),Z4931,Z7583,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5395 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u125 125),Z6357,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3610,Z7006,Z3610,Z3610⟩⟩,⟨⟨Z628,(R Z5046 u127 127),(R Z7742 u28 28),Z628⟩,⟨Z1562,(R Z5551 u107 107),Z1562,Z1562⟩,⟨Z2586,Z6725,Z2586,Z2586⟩,⟨Z3835,Z7141,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7302,(R u65 Z31 65)⟩,⟨Z798,(R (R (R Z5172 u20 20) u48 48) u84 84),Z798,Z798⟩,⟨Z1821,(R Z5778 u127 127),Z1821,Z1821⟩,⟨Z3117,(R Z6829 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z305 7),(R Z4554 u107 107),Z7466,(R u7 Z305 7)⟩,⟨Z1079,(R Z5292 u48 48),Z1079,Z1079⟩,⟨Z2173,Z6110,Z2173,Z2173⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z479 76),(R Z4954 u100 100),Z7614,(R u76 Z479 76)⟩,⟨Z1374,(R Z5430 u127 127),Z1374,Z1374⟩,⟨(R Z2396 u102 102),(R Z6411 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3656,Z7037,Z3656,Z3656⟩⟩,⟨⟨Z657,(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z7763 u28 28),Z657⟩,⟨Z1614,(R Z5586 u127 127),Z1614,Z1614⟩,⟨(R u120 Z2703 120),Z6745,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3876,Z7168,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4255 u90 90),Z7363,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5202 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R (R Z5822 u48 48) u127 127),Z1837,Z1837⟩,⟨(R (R Z3233 u55 55) u64 64),Z6848,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4624 u48 48),Z7515,(R u7 Z335 7)⟩,⟨(R Z1124 u118 118),(R (R Z5326 u90 90) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2209,Z6186,Z2209,Z2209⟩,⟨Z3498,Z6950,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z575 76),Z4981,Z7671,(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5468 u115 115),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2485,(R Z6554 u28 28),Z2485,Z2485⟩,⟨Z3713,(R Z7072 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z689,(R (R (R Z5093 u20 20) u84 84) u107 107),Z7792,Z689⟩,⟨(R Z1657 u128 128),(R (R Z5618 u48 48) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2939 57),Z6766,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4050 u20 20) u84 84),Z7199,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4331,Z7404,(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5234 u127 127),Z909,Z909⟩,⟨(R u7 Z1981 7),Z5970,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3351,Z6867,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4906 u20 20) u84 84),Z7541,(R u71 Z367 71)⟩,⟨(R Z1206 u56 56),(R (R Z5355 u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6270,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3550,Z6984,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z591 76),Z5019,Z7714,(R u76 Z591 76)⟩,⟨(R Z1495 u125 125),(R Z5514 u48 48),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3753,Z7103,Z3753,Z3753⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5117 u20 20) u84 84),Z7819,(R u7 Z714 7)⟩,⟨(R u38 Z1723 38),(R (R Z5663 u100 100) u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2961 121),Z6785,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4100,Z7244,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4162 u20 20) u48 48) u84 84),Z7275,(R u65 Z19 65)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R Z5155 u20 20) u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1773,(R (R Z5707 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4473 u100 100),(R Z7445 u28 28),(R u38 Z267 38)⟩,⟨Z1025,Z5271,Z1025,Z1025⟩,⟨(R u121 Z2126 121),Z6057,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3417,Z6896,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z431 65),(R Z4938 u90 90),(R Z7590 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5401 u48 48) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6366,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3615,Z7012,Z3615,Z3615⟩⟩,⟨⟨Z635,(R (R Z5058 u20 20) u84 84),(R Z7746 u28 28),Z635⟩,⟨Z1574,(R Z5557 u107 107),Z1574,Z1574⟩,⟨(R Z2607 u118 118),Z6731,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3858,Z7147,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,Z4203,Z7316,Z35⟩,⟨(R u76 Z802 76),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1825,(R Z5794 u107 107),Z1825,Z1825⟩,⟨(R Z3123 u128 128),Z6833,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4583,Z7472,(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R Z5298 u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2185,(R Z6130 u28 28),Z2185,Z2185⟩,⟨Z3455,Z6927,Z3455,Z3455⟩⟩,⟨⟨Z493,(R Z4961 u115 115),Z7627,Z493⟩,⟨Z1379,(R Z5436 u48 48),Z1379,Z1379⟩,⟨Z2415,Z6438,Z2415,Z2415⟩,⟨Z3670,Z7046,Z3670,Z3670⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5078 u20 20) u84 84) u90 90),Z7771,(R Z676 u30 30)⟩,⟨Z1634,(R (R Z5591 u48 48) u100 100),Z1634,Z1634⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6750,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,⟨Z3880,Z7181,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4267 u90 90) u100 100),Z7370,(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z5209,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),(R (R Z5842 u48 48) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3318,Z6853,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z4647 u127 127),(R Z7522 u28 28),(R u7 Z339 7)⟩,⟨(R Z1128 u118 118),(R (R Z5331 u90 90) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2245,Z6206,Z2245,Z2245⟩,⟨Z3505,Z6960,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z579 76),Z4989,(R Z7692 u28 28),(R u76 Z579 76)⟩,⟨Z1461,(R (R Z5476 u107 107) u115 115),Z1461,Z1461⟩,⟨Z2493,Z6586,Z2493,Z2493⟩,⟨Z3719,Z7077,Z3719,Z3719⟩⟩,⟨⟨Z695,(R (R (R Z5097 u20 20) u84 84) u115 115),Z7799,Z695⟩,⟨(R u1 Z1672 1),(R (R Z5624 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2943 57),Z6771,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4063,Z7210,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4347,(R Z7413 u28 28),(R Z163 u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z5239,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩,⟨⟨Z386,(R (R Z4911 u20 20) u84 84),Z7549,Z386⟩,⟨(R u120 Z1224 120),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2318,Z6294,Z2318,Z2318⟩,⟨Z3568,Z6989,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z595 76),(R Z5023 u107 107),Z7725,(R u76 Z595 76)⟩,⟨(R Z1499 u125 125),(R (R Z5523 u100 100) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6702,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3775,Z7120,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u20 20) u84 84),Z7825,(R u7 Z722 7)⟩,⟨(R u38 Z1729 38),(R (R Z5671 u100 100) u127 127),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2965,Z6789,Z2965,Z2965⟩,⟨Z4116,(R Z7250 u28 28),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4130 u20 20) u84 84),Z7258,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z7838,(R u71 Z739 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5680 u48 48) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4387 u107 107),Z7419,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z938 u20 20),(R Z5246 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6010,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4916 u20 20) u84 84) u115 115),Z7559,(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5380 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2328,Z6318,Z2328,Z2328⟩,⟨Z3575,(R Z6995 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z609,(R Z5031 u115 115),(R Z7734 u28 28),Z609⟩,⟨(R u126 Z1542 126),(R (R Z5531 u100 100) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2566,Z6717,Z2566,Z2566⟩,⟨Z3783,(R Z7128 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4169 u20 20) u84 84) u115 115),Z7288,(R u65 Z24 65)⟩,⟨Z788,(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),Z788,Z788⟩,⟨Z1789,Z5762,Z1789,Z1789⟩,⟨Z3071,Z6818,Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R Z4486 u48 48) u100 100),Z7454,Z294⟩,⟨Z1054,(R Z5279 u107 107),Z1054,Z1054⟩,⟨Z2157,Z6078,Z2157,Z2157⟩,⟨Z3427,Z6906,Z3427,Z3427⟩⟩,⟨⟨Z460,(R (R Z4945 u48 48) u90 90),(R Z7595 u28 28),Z460⟩,⟨(R Z1363 u28 28),Z5418,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6382,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3642,Z7025,Z3642,Z3642⟩⟩,⟨⟨Z649,(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7752 u28 28),Z649⟩,⟨Z1591,(R Z5565 u127 127),Z1591,Z1591⟩,⟨(R Z2634 u55 55),Z6737,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3863,Z7154,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4223,Z7346,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R (R Z5806 u107 107) u127 127),Z1830,Z1830⟩,⟨(R u62 Z3191 62),(R Z6840 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4599 u107 107),Z7486,(R u71 Z318 71)⟩,⟨Z1107,(R Z5312 u127 127),Z1107,Z1107⟩,⟨Z2195,Z6154,Z2195,Z2195⟩,⟨Z3471,Z6937,Z3471,Z3471⟩⟩,⟨⟨Z519,Z4969,Z7641,Z519⟩,⟨Z1390,(R (R Z5445 u100 100) u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6478,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3691,Z7059,Z3691,Z3691⟩⟩,⟨⟨Z681,(R (R (R (R Z5083 u20 20) u84 84) u90 90) u115 115),Z7779,Z681⟩,⟨Z1643,Z5609,Z1643,Z1643⟩,⟨(R u120 (R u119 Z2910 119) 120),Z6756,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,⟨Z3886,Z7189,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4291 u90 90),Z7380,Z88⟩,⟨Z873,Z5222,Z873,Z873⟩,⟨(R u38 Z1931 38),Z5883,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3324,Z6859,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4671 u48 48) u127 127),(R Z7527 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2266 u12 12),Z6234,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3524,Z6967,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4995 u48 48) u100 100),Z7701,(R u76 Z584 76)⟩,⟨Z1475,(R Z5492 u48 48),Z1475,Z1475⟩,⟨(R Z2504 u128 128),Z6610,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3732,Z7091,Z3732,Z3732⟩⟩,⟨⟨Z702,(R (R Z5105 u20 20) u84 84),Z7806,Z702⟩,⟨(R u65 Z1698 65),(R Z5632 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2948 57),Z6777,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4082,Z7220,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7263,(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R (R (R (R Z5133 u20 20) u84 84) u100 100) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5687 u48 48) u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z3019 57),Z6803,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,Z7435,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5251 u48 48) u100 100),Z943,Z943⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),Z4927,Z7575,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z6334,Z2336,Z2336⟩,⟨Z3593,(R Z6999 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z621,(R Z5040 u48 48),(R Z7738 u28 28),Z621⟩,⟨Z1554,Z5545,Z1554,Z1554⟩,⟨Z2582,(R Z6721 u28 28),Z2582,Z2582⟩,⟨Z3823,(R Z7135 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u20 20) u84 84),Z7298,(R u65 Z28 65)⟩,⟨(R u76 Z795 76),(R (R Z5166 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R Z5772 u48 48),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6824,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4506 u100 100),Z7461,(R Z298 u102 102)⟩,⟨(R Z1070 u87 87),Z5286,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨Z3443,Z6913,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4951 u90 90) u127 127),Z7607,(R u76 Z470 76)⟩,⟨Z1370,(R Z5424 u48 48),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z6394,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7031,Z3649,Z3649⟩⟩,⟨⟨Z653,(R (R (R Z5068 u20 20) u84 84) u115 115),(R Z7759 u28 28),Z653⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5576 u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2674,Z6741,Z2674,Z2674⟩,⟨Z3873,Z7163,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R Z7355 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z828 1),(R (R Z5199 u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1834,(R Z5817 u48 48),Z1834,Z1834⟩,⟨(R u126 Z3209 126),(R Z6844 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4618 u107 107) u127 127),Z7508,(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5320 u48 48) u90 90),Z1114,Z1114⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨Z3489,Z6942,Z3489,Z3489⟩⟩,⟨⟨(R Z545 u107 107),Z4977,(R Z7650 u28 28),(R Z545 u107 107)⟩,⟨(R u76 Z1426 76),(R Z5464 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6538 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3708,Z7064,Z3708,Z3708⟩⟩,⟨⟨Z685,(R (R Z5089 u20 20) u84 84),Z7788,Z685⟩,⟨(R Z1654 u128 128),Z5615,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6761,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,⟨Z3935,Z7195,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4311 u90 90) u127 127),Z7392,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z5227,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1945 38),Z5958,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z3337,Z6864,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R Z4731 u127 127),Z7535,(R u71 Z364 71)⟩,⟨Z1196,(R Z5346 u90 90),Z1196,Z1196⟩,⟨(R u76 Z2281 76),(R Z6254 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z6980,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z588 76),Z5013,Z7708,(R u76 Z588 76)⟩,⟨Z1484,(R Z5509 u100 100),Z1484,Z1484⟩,⟨(R u57 Z2515 57),Z6622,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3739,Z7099,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u20 20) u84 84),Z7812,(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5642 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2955 121),Z6782,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4094 u48 48),Z7234,(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4152 u20 20) u84 84),Z7269,(R u1 Z16 1)⟩,⟨Z754,(R (R (R Z5150 u20 20) u48 48) u84 84),Z754,Z754⟩,⟨Z1768,(R Z5696 u100 100),Z1768,Z1768⟩,⟨(R u57 Z3029 57),Z6809,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4431,Z7440,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5268 u107 107),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),(R Z4932 u115 115),Z7584,(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R (R Z5396 u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2345 u125 125),Z6358,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3611,Z7007,Z3611,Z3611⟩⟩,⟨⟨Z629,(R (R Z5050 u115 115) u127 127),(R Z7743 u28 28),Z629⟩,⟨Z1564,(R (R Z5552 u48 48) u107 107),Z1564,Z1564⟩,⟨Z2589,Z6726,Z2589,Z2589⟩,⟨Z3837,Z7143,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4191 u90 90),Z7303,(R u65 Z32 65)⟩,⟨Z799,(R (R (R (R Z5173 u20 20) u48 48) u84 84) u115 115),Z799,Z799⟩,⟨Z1822,(R Z5781 u115 115),Z1822,Z1822⟩,⟨(R Z3118 u128 128),Z6830,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4566,Z7469,(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5293 u48 48) u115 115),Z1082,Z1082⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨Z3451,Z6924,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z481 76),Z4956,Z7616,(R u76 Z481 76)⟩,⟨Z1375,(R Z5431 u100 100),Z1375,Z1375⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3663,Z7038,Z3663,Z3663⟩⟩,⟨⟨Z663,(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z7764 u28 28),Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5588 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u115 115),Z6746,(R (R (R Z2716 u84 84) u100 100) u115 115),(R (R (R Z2716 u84 84) u100 100) u115 115)⟩,⟨Z3877,Z7170,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4259 u90 90),Z7366,(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z5206 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5826,Z1838,Z1838⟩,⟨(R Z3234 u64 64),Z6849,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4627,Z7516,(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R Z5327 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2210,(R Z6194 u28 28),Z2210,Z2210⟩,⟨Z3500,Z6954,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z576 76),(R Z4982 u107 107),(R Z7688 u28 28),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5472 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,(R Z6558 u28 28),Z2487,Z2487⟩,⟨Z3715,Z7073,Z3715,Z3715⟩⟩,⟨⟨Z690,(R (R Z5094 u20 20) u84 84),Z7794,Z690⟩,⟨(R Z1658 u128 128),(R Z5619 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2940 57),Z6768,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7200,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4335 u107 107),Z7406,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5235 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5974,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4907 u20 20) u84 84),Z7544,(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5356 u48 48) u90 90) u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2295,Z6274,Z2295,Z2295⟩,⟨Z3563,Z6985,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z592 76),(R Z5020 u127 127),Z7715,(R u76 Z592 76)⟩,⟨(R Z1496 u125 125),Z5515,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2541 121),Z6654,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,Z7104,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5118 u20 20) u84 84) u107 107),Z7821,(R u7 Z716 7)⟩,⟨(R u38 Z1724 38),(R (R Z5665 u48 48) u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2962 121),Z6786,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4102 u115 115),Z7245,(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4163 u20 20) u48 48) u84 84),Z7276,(R u65 Z20 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1779,(R (R Z5754 u48 48) u107 107),Z1779,Z1779⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,(R Z4474 u100 100),(R Z7446 u28 28),Z268⟩,⟨Z1044,(R Z5272 u115 115),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z6062 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3418,Z6897,Z3418,Z3418⟩⟩,⟨⟨Z436,(R (R Z4940 u90 90) u100 100),(R Z7591 u28 28),Z436⟩,⟨(R Z1312 u28 28),(R (R (R Z5402 u48 48) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6370,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3616,Z7014,Z3616,Z3616⟩⟩,⟨⟨Z641,(R (R Z5059 u20 20) u84 84),(R Z7748 u28 28),Z641⟩,⟨Z1579,(R (R Z5558 u107 107) u127 127),Z1579,Z1579⟩,⟨(R Z2608 u118 118),Z6732,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3859,Z7148,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4206 u100 100),Z7321,(R u1 Z36 1)⟩,⟨(R u76 Z803 76),(R (R Z5181 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1826,(R (R Z5795 u107 107) u127 127),Z1826,Z1826⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6834,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4584,Z7479,(R u7 Z314 7)⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨Z3456,Z6928,Z3456,Z3456⟩⟩,⟨⟨Z512,Z4964,Z7628,Z512⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨Z2418,(R Z6454 u28 28),Z2418,Z2418⟩,⟨Z3672,Z7048,Z3672,Z3672⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z7772,(R Z677 u30 30)⟩,⟨Z1635,(R Z5592 u100 100),Z1635,Z1635⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6751,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3881,Z7183,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4275 u90 90),Z7372,(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z5210 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R (R Z5845 u48 48) u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3319,Z6854,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4651 u48 48),(R Z7523 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5332 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z6210,Z2250,Z2250⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z580 76),(R Z4990 u127 127),(R Z7693 u28 28),(R u76 Z580 76)⟩,⟨(R Z1469 u30 30),(R (R Z5480 u107 107) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2495,Z6589,Z2495,Z2495⟩,⟨Z3722,Z7078,Z3722,Z3722⟩⟩,⟨⟨Z696,(R (R Z5100 u20 20) u84 84),Z7800,Z696⟩,⟨(R u65 Z1689 65),(R Z5625 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2944 57),Z6772,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4067,Z7211,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4371,Z7414,(R Z164 u20 20)⟩,⟨(R Z915 u90 90),(R Z5240 u48 48),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩,⟨⟨Z387,(R (R (R Z4912 u20 20) u84 84) u107 107),Z7550,Z387⟩,⟨(R u120 Z1228 120),(R (R Z5373 u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z6298,Z2320,Z2320⟩,⟨Z3569,Z6990,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z596 76),(R Z5027 u107 107),Z7727,(R u76 Z596 76)⟩,⟨(R u126 Z1530 126),(R Z5524 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,⟨Z3776,Z7121,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5122 u20 20) u84 84) u115 115),Z7827,(R u7 Z723 7)⟩,⟨Z1736,(R (R (R Z5673 u48 48) u100 100) u107 107),Z1736,Z1736⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6790,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4119 u127 127),(R Z7252 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4131 u20 20) u84 84),Z7260,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5130 u20 20) u84 84) u100 100),Z7843,(R u71 Z740 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5681 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,Z4391,Z7420,Z194⟩,⟨(R Z940 u20 20),(R Z5248 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u120 Z2076 120),Z6014,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4919 u20 20) u84 84),Z7561,(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R Z5381 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,Z6322,Z2330,Z2330⟩,⟨Z3579,(R Z6996 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z615,Z5034,(R Z7735 u28 28),Z615⟩,⟨(R u126 Z1546 126),(R Z5542 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2572,Z6718,Z2572,Z2572⟩,⟨Z3784,(R Z7129 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4170 u20 20) u84 84) u115 115),Z7290,(R u65 Z25 65)⟩,⟨(R u76 Z790 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z5766,Z1791,Z1791⟩,⟨(R Z3092 u64 64),Z6821,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4487 u48 48) u100 100),Z7456,(R Z295 u102 102)⟩,⟨(R u117 Z1056 117),(R Z5283 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2159,Z6082,Z2159,Z2159⟩,⟨Z3428,Z6909,Z3428,Z3428⟩⟩,⟨⟨(R Z462 u12 12),(R Z4946 u90 90),Z7601,(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5419 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6383,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3644,Z7027,Z3644,Z3644⟩⟩,⟨⟨Z650,(R (R Z5065 u20 20) u84 84),(R Z7754 u28 28),Z650⟩,⟨(R Z1600 u87 87),(R Z5566 u48 48),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2666,(R Z6738 u28 28),Z2666,Z2666⟩,⟨Z3864,Z7155,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4226 u48 48),Z7347,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z5193 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R Z5809 u107 107) u115 115),Z1831,Z1831⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6841 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4602 u107 107) u115 115),(R Z7491 u28 28),(R u71 Z319 71)⟩,⟨Z1108,(R Z5314 u90 90),Z1108,Z1108⟩,⟨Z2196,Z6158,Z2196,Z2196⟩,⟨Z3472,Z6938,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z520 76),(R Z4970 u107 107),(R Z7645 u28 28),(R u76 Z520 76)⟩,⟨Z1391,(R (R Z5447 u48 48) u100 100),Z1391,Z1391⟩,⟨(R (R Z2449 u103 103) u107 107),Z6486,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3692,Z7060,Z3692,Z3692⟩⟩,⟨⟨Z682,(R (R (R Z5086 u20 20) u84 84) u90 90),Z7780,Z682⟩,⟨Z1644,(R Z5610 u48 48),Z1644,Z1644⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6757,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7191,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4294 u90 90) u115 115),Z7381,(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z5223 u100 100),Z882,Z882⟩,⟨(R u38 Z1937 38),Z5891,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3325,Z6860,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),Z4687,(R Z7529 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6238,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3528,Z6968,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z585 76),(R Z4996 u100 100),Z7703,(R u76 Z585 76)⟩,⟨Z1476,(R (R Z5493 u48 48) u127 127),Z1476,Z1476⟩,⟨(R Z2505 u128 128),Z6614,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3733,Z7093,Z3733,Z3733⟩⟩,⟨⟨Z703,(R (R (R Z5106 u20 20) u84 84) u107 107),Z7808,Z703⟩,⟨(R u65 Z1700 65),(R (R Z5633 u48 48) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2949 121),Z6779,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4086 u107 107),Z7222,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7265,(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R (R Z5688 u48 48) u100 100) u115 115),Z1765,Z1765⟩,⟨(R u57 Z3020 57),Z6804,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4415,Z7436,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5252 u100 100),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6034,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R Z4928 u107 107),Z7576,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5390 u48 48) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6350,Z2339,Z2339⟩,⟨Z3595,Z7002,Z3595,Z3595⟩⟩,⟨⟨Z623,(R (R Z5041 u48 48) u127 127),(R Z7739 u28 28),Z623⟩,⟨Z1557,Z5549,Z1557,Z1557⟩,⟨Z2584,Z6723,Z2584,Z2584⟩,⟨Z3830,Z7137,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4183 u20 20) u84 84),Z7299,(R u65 Z29 65)⟩,⟨(R u76 Z796 76),(R (R Z5170 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1819,(R (R Z5773 u48 48) u127 127),Z1819,Z1819⟩,⟨Z3106,Z6825,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z302 7),(R Z4508 u100 100),Z7463,(R u7 Z302 7)⟩,⟨Z1076,(R Z5287 u115 115),Z1076,Z1076⟩,⟨Z2163,Z6102,Z2163,Z2163⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩,⟨⟨Z473,Z4952,Z7609,Z473⟩,⟨Z1372,Z5425,Z1372,Z1372⟩,⟨(R u126 Z2390 126),(R Z6409 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,Z7032,Z3651,Z3651⟩⟩,⟨⟨Z654,(R (R Z5071 u20 20) u84 84),(R Z7760 u28 28),Z654⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5579 u115 115),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2680,Z6743,Z2680,Z2680⟩,⟨Z3874,Z7165,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,(R Z7357 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z5200 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R (R Z5818 u48 48) u115 115),Z1835,Z1835⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6845 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4619 u107 107) u127 127),(R Z7512 u28 28),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1116,(R Z5321 u90 90),Z1116,Z1116⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨Z3491,Z6948,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z573 76),(R Z4978 u127 127),Z7658,(R u76 Z573 76)⟩,⟨Z1427,(R Z5466 u48 48),Z1427,Z1427⟩,⟨Z2481,(R Z6542 u28 28),Z2481,Z2481⟩,⟨Z3710,Z7068,Z3710,Z3710⟩⟩,⟨⟨Z686,(R (R (R Z5090 u20 20) u84 84) u100 100),Z7789,Z686⟩,⟨(R Z1655 u128 128),(R Z5616 u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2937 57),Z6762,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z3939 u107 107),Z7197,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4315,Z7402,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),(R Z5228 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1949 38),Z5962,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4904 u20 20) u84 84),Z7537,(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R (R Z5353 u90 90) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2284 76),Z6258,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,(R Z6982 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z589 76),(R Z5014 u48 48),Z7709,(R u76 Z589 76)⟩,⟨Z1487,Z5511,Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z6634,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3741,Z7100,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5114 u20 20) u84 84) u127 127),Z7813,(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5646 u115 115) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R Z6783 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4095 u48 48),Z7241,(R Z4095 u48 48),(R Z4095 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7273,(R u1 Z17 1)⟩,⟨Z758,(R (R Z5151 u20 20) u84 84),Z758,Z758⟩,⟨Z1770,(R (R Z5697 u100 100) u127 127),Z1770,Z1770⟩,⟨(R u57 Z3030 57),Z6810,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4435 u107 107),Z7442,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z969 u87 87) u115 115),Z5269,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u121 Z2117 121),Z6050,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R Z7588 u28 28),(R u65 Z428 65)⟩,⟨Z1296,(R (R Z5397 u48 48) u90 90),Z1296,Z1296⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3613,Z7009,Z3613,Z3613⟩⟩,⟨⟨Z631,(R Z5056 u127 127),(R Z7744 u28 28),Z631⟩,⟨Z1566,(R Z5553 u107 107),Z1566,Z1566⟩,⟨Z2596,Z6727,Z2596,Z2596⟩,⟨Z3840,Z7145,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4195,Z7304,(R u65 Z33 65)⟩,⟨Z800,(R (R (R Z5176 u20 20) u48 48) u84 84),Z800,Z800⟩,⟨Z1823,(R Z5788 u127 127),Z1823,Z1823⟩,⟨(R Z3119 u128 128),Z6831,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z307 7),Z4567,Z7470,(R u7 Z307 7)⟩,⟨Z1088,(R Z5296 u48 48),Z1088,Z1088⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨Z3452,Z6925,Z3452,Z3452⟩⟩,⟨⟨Z484,(R Z4957 u107 107),Z7623,Z484⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨Z2412,Z6430,Z2412,Z2412⟩,⟨Z3665,Z7039,Z3665,Z3665⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7766 u28 28),(R Z673 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5589 u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6748,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,⟨Z3878,Z7173,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),Z7367,(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R Z5207 u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,(R Z5827 u127 127),Z1839,Z1839⟩,⟨(R (R Z3235 u55 55) u64 64),Z6851,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4628,Z7517,(R u7 Z337 7)⟩,⟨(R Z1126 u118 118),(R (R Z5328 u90 90) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨Z3501,Z6955,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z577 76),Z4983,(R Z7689 u28 28),(R u76 Z577 76)⟩,⟨Z1447,(R (R Z5474 u48 48) u107 107),Z1447,Z1447⟩,⟨Z2489,(R Z6562 u28 28),Z2489,Z2489⟩,⟨Z3716,Z7074,Z3716,Z3716⟩⟩,⟨⟨Z692,(R (R (R Z5095 u20 20) u48 48) u84 84),Z7797,Z692⟩,⟨Z1659,(R (R Z5620 u107 107) u115 115),Z1659,Z1659⟩,⟨(R u57 Z2941 57),(R Z6769 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4055,Z7206,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z141,Z4339,Z7407,Z141⟩,⟨(R (R Z912 u84 84) u90 90),Z5237,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z5975,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3353,Z6872,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4908 u20 20) u84 84),Z7547,(R u71 Z369 71)⟩,⟨Z1222,(R (R Z5357 u90 90) u100 100),Z1222,Z1222⟩,⟨Z2308,Z6278,Z2308,Z2308⟩,⟨Z3564,Z6987,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z593 76),(R Z5021 u107 107),Z7716,(R u76 Z593 76)⟩,⟨(R Z1497 u125 125),(R Z5516 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2542 121),Z6682,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,Z7113,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u20 20) u84 84),Z7823,(R u7 Z719 7)⟩,⟨Z1726,(R Z5666 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2963 121),Z6787,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4114,Z7246,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4165 u20 20) u84 84),Z7283,(R u65 Z21 65)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1782,(R Z5755 u107 107),Z1782,Z1782⟩,⟨(R u57 Z3034 57),Z6814,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z285,(R Z4475 u100 100),(R Z7448 u28 28),Z285⟩,⟨(R Z1046 u53 53),Z5275,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2131 u107 107),(R Z6063 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩,⟨⟨Z440,(R Z4942 u90 90),(R Z7592 u28 28),Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5407 u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6374,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3619,Z7017,Z3619,Z3619⟩⟩,⟨⟨Z644,(R (R Z5060 u20 20) u84 84),(R Z7749 u28 28),Z644⟩,⟨Z1580,(R Z5559 u48 48),Z1580,Z1580⟩,⟨(R Z2611 u118 118),Z6733,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3860,Z7149,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4215,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨Z804,(R (R (R Z5182 u20 20) u84 84) u127 127),Z804,Z804⟩,⟨Z1827,(R (R Z5796 u48 48) u107 107),Z1827,Z1827⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6835,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4587 u127 127),Z7481,(R u7 Z315 7)⟩,⟨Z1103,(R Z5302 u127 127),Z1103,Z1103⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3458,Z6932,Z3458,Z3458⟩⟩,⟨⟨(R Z514 u12 12),(R Z4965 u127 127),(R Z7633 u28 28),(R Z514 u12 12)⟩,⟨Z1386,(R Z5438 u115 115),Z1386,Z1386⟩,⟨(R Z2423 u48 48),Z6462,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3675,Z7049,Z3675,Z3675⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5080 u20 20) u84 84) u90 90),Z7774,(R Z678 u30 30)⟩,⟨Z1637,(R Z5596 u100 100),Z1637,Z1637⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6753,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3882,Z7184,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4278 u90 90) u107 107),Z7375,(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z5212,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z5846 u48 48) u115 115) u127 127),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3321,Z6856,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4654 u48 48) u115 115),(R Z7524 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5333 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,⟨Z3519,Z6962,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),(R Z4992 u100 100),(R Z7694 u28 28),(R u76 Z581 76)⟩,⟨(R Z1470 u30 30),(R Z5481 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2498,Z6602,Z2498,Z2498⟩,⟨Z3725,Z7086,Z3725,Z3725⟩⟩,⟨⟨Z699,(R (R (R Z5101 u20 20) u84 84) u127 127),Z7801,Z699⟩,⟨(R u65 Z1692 65),Z5626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),Z6773,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4071,Z7212,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4374 u100 100),Z7415,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z916 u84 84) u90 90),Z5241,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4913 u20 20) u84 84),Z7555,(R u1 Z389 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5374 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2321,Z6302,Z2321,Z2321⟩,⟨Z3570,(R Z6992 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5028 u107 107) u127 127),Z7728,(R u76 Z597 76)⟩,⟨(R u126 Z1535 126),(R (R Z5525 u48 48) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2561,Z6714,Z2561,Z2561⟩,⟨Z3778,Z7123,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5125 u20 20) u84 84),Z7828,(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5674 u100 100) u107 107),Z1746,Z1746⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6791,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7253 u28 28),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4135 u20 20) u84 84),Z7261,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u100 100),Z7844,(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R Z5685 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6800,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4393 u48 48),Z7427,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5249 u100 100) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6018,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4920 u20 20) u84 84) u127 127),Z7562,(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨Z3589,(R Z6997 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z618,(R Z5036 u48 48),(R Z7736 u28 28),Z618⟩,⟨(R Z1547 u90 90),Z5543,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2576,Z6719,Z2576,Z2576⟩,⟨Z3789,(R Z7130 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4171 u20 20) u84 84) u115 115),Z7293,(R u65 Z26 65)⟩,⟨(R u76 Z791 76),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5767 u127 127),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6822,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4490 u100 100),Z7457,(R Z296 u102 102)⟩,⟨(R u117 Z1058 117),(R (R Z5284 u107 107) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2160,Z6086,Z2160,Z2160⟩,⟨Z3430,Z6910,Z3430,Z3430⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4947 u90 90) u115 115),Z7602,(R Z464 u12 12)⟩,⟨Z1368,Z5421,Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z6386,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3645,Z7028,Z3645,Z3645⟩⟩,⟨⟨Z651,(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z7755 u28 28),Z651⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5570 u48 48),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2668,Z6739,Z2668,Z2668⟩,⟨Z3866,Z7156,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4227 u48 48),(R Z7353 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z5196 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R (R Z5810 u107 107) u115 115) u127 127),Z1832,Z1832⟩,⟨(R u126 Z3205 126),(R Z6842 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4614 u107 107),Z7497,(R u71 Z320 71)⟩,⟨Z1110,(R (R Z5315 u90 90) u100 100),Z1110,Z1110⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨Z3473,Z6939,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z522 76),Z4971,(R Z7648 u28 28),(R u76 Z522 76)⟩,⟨Z1392,(R Z5448 u100 100),Z1392,Z1392⟩,⟨(R (R Z2451 u103 103) u127 127),Z6502,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3696,Z7061,Z3696,Z3696⟩⟩,⟨⟨Z683,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z7783,Z683⟩,⟨Z1646,Z5611,Z1646,Z1646⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6759,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,⟨Z3915,Z7193,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u90 90),Z7388,(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z5225,Z884,Z884⟩,⟨(R u38 Z1939 38),Z5954,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3326,Z6861,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R Z4691 u127 127),Z7531,(R u71 Z362 71)⟩,⟨Z1182,(R Z5344 u90 90),Z1182,Z1182⟩,⟨(R (R Z2268 u12 12) u48 48),Z6242,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3531,(R Z6972 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z586 76),(R Z5000 u100 100),Z7705,(R u76 Z586 76)⟩,⟨Z1478,(R Z5498 u127 127),Z1478,Z1478⟩,⟨(R Z2506 u128 128),Z6615,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3735,(R Z7097 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z704,(R (R (R Z5108 u20 20) u48 48) u84 84),Z7809,Z704⟩,⟨(R u65 Z1701 65),(R Z5636 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2952 121),Z6780,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4087 u107 107),Z7223,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4150 u20 20) u84 84),Z7267,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,(R (R Z5691 u48 48) u100 100),Z1766,Z1766⟩,⟨(R u57 Z3021 57),Z6807,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4419 u127 127),Z7437,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z5256 u100 100),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u57 Z2095 57),Z6038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z6891 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5391 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u125 125),Z6354,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3596,Z7005,Z3596,Z3596⟩⟩,⟨⟨Z625,Z5045,(R Z7741 u28 28),Z625⟩,⟨Z1560,(R Z5550 u127 127),Z1560,Z1560⟩,⟨Z2585,Z6724,Z2585,Z2585⟩,⟨Z3833,Z7138,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7300,(R u65 Z30 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1820,Z5777,Z1820,Z1820⟩,⟨Z3107,Z6827,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4510 u100 100) u127 127),Z7464,(R u7 Z304 7)⟩,⟨Z1077,(R Z5291 u127 127),Z1077,Z1077⟩,⟨Z2164,Z6106,Z2164,Z2164⟩,⟨Z3446,(R Z6922 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z477 76),Z4953,Z7613,(R u76 Z477 76)⟩,⟨Z1373,(R Z5426 u115 115),Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R Z6410 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3654,Z7034,Z3654,Z3654⟩⟩,⟨⟨Z656,(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z7761 u28 28),Z656⟩,⟨Z1606,(R (R Z5580 u115 115) u127 127),Z1606,Z1606⟩,⟨(R (R Z2692 u20 20) u56 56),Z6744,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3875,Z7167,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4251 u127 127),(R Z7359 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R Z5201 u48 48) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5821 u48 48),Z1836,Z1836⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6846 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z334,(R Z4623 u48 48),Z7514,Z334⟩,⟨Z1119,(R (R Z5322 u90 90) u115 115),Z1119,Z1119⟩,⟨Z2208,Z6182,Z2208,Z2208⟩,⟨Z3495,(R Z6949 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z574 76),(R Z4979 u100 100),Z7668,(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),Z5467,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2482,(R Z6550 u28 28),Z2482,Z2482⟩,⟨Z3712,Z7069,Z3712,Z3712⟩⟩,⟨⟨Z687,(R (R Z5092 u20 20) u84 84),Z7791,Z687⟩,⟨(R Z1656 u128 128),(R Z5617 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2938 57),Z6764,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3947 u48 48),Z7198,(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4322 u100 100),Z7403,(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5233,Z897,Z897⟩,⟨(R u38 Z1950 38),Z5966,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4905 u20 20) u84 84) u90 90),Z7539,(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u76 Z2287 76),Z6262,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3548,Z6983,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z590 76),Z5015,Z7713,(R u76 Z590 76)⟩,⟨Z1490,(R Z5512 u107 107),Z1490,Z1490⟩,⟨(R u57 Z2522 57),Z6638,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3752,Z7102,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5115 u20 20) u84 84) u100 100),Z7815,(R u7 Z713 7)⟩,⟨(R u38 Z1713 38),(R Z5652 u127 127),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2957 121),Z6784,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4099,Z7243,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4159 u20 20) u84 84),Z7274,(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R (R (R Z5152 u20 20) u84 84) u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1771,Z1771⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4443 u48 48),(R Z7444 u28 28),Z247⟩,⟨Z1023,(R Z5270 u48 48),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R Z4936 u127 127),(R Z7589 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5398 u48 48) u90 90) u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2348,(R Z6363 u28 28),Z2348,Z2348⟩,⟨Z3614,Z7011,Z3614,Z3614⟩⟩,⟨⟨Z632,(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z7745 u28 28),Z632⟩,⟨Z1568,(R (R Z5554 u107 107) u115 115),Z1568,Z1568⟩,⟨Z2602,Z6729,Z2602,Z2602⟩,⟨Z3854,Z7146,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,Z7311,(R u65 Z34 65)⟩,⟨(R u76 Z801 76),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1824,(R (R Z5789 u48 48) u107 107),Z1824,Z1824⟩,⟨(R Z3120 u128 128),Z6832,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4570 u115 115),Z7471,(R u7 Z308 7)⟩,⟨Z1089,(R (R Z5297 u48 48) u127 127),Z1089,Z1089⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨Z3454,Z6926,Z3454,Z3454⟩⟩,⟨⟨(R Z491 u90 90),Z4960,Z7625,(R Z491 u90 90)⟩,⟨Z1377,(R Z5434 u107 107),Z1377,Z1377⟩,⟨Z2413,Z6434,Z2413,Z2413⟩,⟨Z3666,Z7045,Z3666,Z3666⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z7769,(R Z675 u30 30)⟩,⟨Z1633,(R Z5590 u100 100),Z1633,Z1633⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6749,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,⟨Z3879,Z7179,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u90 90) u100 100),Z7368,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z5208,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5837 u127 127),Z1871,Z1871⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z4643,Z7518,(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R Z5330 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2244,Z6202,Z2244,Z2244⟩,⟨Z3503,Z6957,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z578 76),Z4985,(R Z7690 u28 28),(R u76 Z578 76)⟩,⟨Z1458,(R Z5475 u107 107),Z1458,Z1458⟩,⟨Z2491,Z6570,Z2491,Z2491⟩,⟨Z3718,Z7075,Z3718,Z3718⟩⟩,⟨⟨Z693,(R (R Z5096 u20 20) u84 84),Z7798,Z693⟩,⟨(R u1 Z1663 1),(R Z5623 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2942 57),Z6770,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4059 u90 90),Z7208,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4343 u48 48),Z7412,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z913 u84 84),(R Z5238 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4909 u20 20) u84 84) u100 100),Z7548,(R u71 Z370 71)⟩,⟨(R u120 Z1223 120),(R (R Z5361 u90 90) u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,Z6286,Z2310,Z2310⟩,⟨Z3566,Z6988,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5022 u48 48) u107 107),Z7723,(R u76 Z594 76)⟩,⟨(R Z1498 u125 125),(R Z5522 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6694,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3763,Z7115,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5120 u20 20) u48 48) u84 84),Z7824,(R u7 Z720 7)⟩,⟨Z1727,(R Z5670 u100 100),Z1727,Z1727⟩,⟨(R (R u121 Z2964 121) u125 125),Z6788,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z4115,(R Z7249 u28 28),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4167 u20 20) u84 84),Z7285,(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,(R (R Z5760 u107 107) u127 127),Z1787,Z1787⟩,⟨(R u121 Z3048 121),Z6815,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R (R Z4478 u100 100) u107 107),(R Z7449 u28 28),Z287⟩,⟨(R Z1047 u53 53),(R Z5276 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩,⟨⟨Z450,(R (R Z4943 u90 90) u107 107),(R Z7593 u28 28),Z450⟩,⟨Z1341,(R (R (R Z5411 u90 90) u115 115) u127 127),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6375,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3620,Z7018,Z3620,Z3620⟩⟩,⟨⟨Z646,(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z7750 u28 28),Z646⟩,⟨Z1582,Z5560,Z1582,Z1582⟩,⟨(R Z2612 u118 118),Z6734,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3861,Z7150,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4218 u107 107),Z7323,(R u1 Z38 1)⟩,⟨Z808,(R (R (R Z5185 u20 20) u84 84) u115 115),Z808,Z808⟩,⟨Z1828,(R (R Z5800 u48 48) u107 107),Z1828,Z1828⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6837,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4594 u48 48) u107 107),Z7483,(R u7 Z316 7)⟩,⟨Z1104,(R Z5305 u115 115),Z1104,Z1104⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z3469,Z6935,Z3469,Z3469⟩⟩,⟨⟨(R Z515 u12 12),Z4966,Z7636,(R Z515 u12 12)⟩,⟨Z1388,(R Z5442 u127 127),Z1388,Z1388⟩,⟨(R Z2425 u48 48),Z6466,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩,⟨⟨Z679,(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),Z7777,Z679⟩,⟨Z1638,(R (R Z5597 u100 100) u127 127),Z1638,Z1638⟩,⟨(R u62 Z2790 62),(R Z6754 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3883,Z7185,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4279 u90 90) u107 107),Z7378,(R u65 Z70 65)⟩,⟨Z859,Z5216,Z859,Z859⟩,⟨(R u38 Z1925 38),(R (R Z5852 u48 48) u127 127),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),(R Z4666 u48 48),(R Z7525 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5334 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6222,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3521,Z6963,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4993 u100 100) u107 107),(R Z7695 u28 28),(R u76 Z582 76)⟩,⟨(R Z1471 u30 30),(R Z5488 u48 48),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2501 u128 128),Z6603,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3727,Z7088,Z3727,Z3727⟩⟩,⟨⟨Z700,(R (R Z5102 u20 20) u84 84),Z7803,Z700⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),Z6774,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4074 u100 100),(R Z7217 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4375 u100 100),Z7416,(R (R Z166 u12 12) u20 20)⟩,⟨Z917,(R Z5242 u115 115),Z917,Z917⟩,⟨(R u38 Z2031 38),Z5998,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3373,Z6879,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4914 u20 20) u48 48) u84 84),Z7557,(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5375 u48 48) u90 90),Z1235,Z1235⟩,⟨Z2323,(R Z6310 u28 28),Z2323,Z2323⟩,⟨Z3572,(R Z6993 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z598 76),(R Z5029 u48 48),Z7730,(R u76 Z598 76)⟩,⟨(R u126 Z1536 126),(R Z5526 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2563,Z6715,Z2563,Z2563⟩,⟨Z3780,Z7124,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5126 u20 20) u84 84) u127 127),Z7830,(R u71 Z733 71)⟩,⟨Z1758,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1758,Z1758⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6794,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7255 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37896 ok37896)
