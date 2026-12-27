import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s24200 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (node (lf 136352328261814) (lf 1035930175722520634) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407277777063) (lf 1103512766159634536) (lf 131407277777063) (lf 131407277777063)) (lf 3539277)) (node (node (lf 117108525670547) (lf 954873077803057192) (lf 117108525670547) (lf 117108525670547)) (node (lf 112713432342723) (lf 1053958868151599188) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449960551) (lf 1071964470836232200) (lf 7449960551) (lf 7449960551)) (lf 112155286503435)) (node (node (lf 11208532131) (lf 7527172396562072010796) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 8255045644) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 81369229557780) (lf 136904835801273) (lf 136904835801273)) (lf 981901273039798283)) (node (node (lf 59926672416805) (lf 14630469684) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 1044925280483409956) (lf 3293463) (lf 3293463)) (lf 954865381221548056))) (node (node (node (lf 872488965) (lf 1116978477548732444) (lf 872488965) (lf 872488965)) (node (lf 9224218816401005428890) (lf 8634085138372831739968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258185) (lf 882786895388639240) (lf 7047258185) (lf 7047258185)) (lf 3277151)) (node (node (lf 48929945329673) (lf 1053958868151468072) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 15033204832) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 101165136265228) (lf 974947) (lf 974947)) (lf 94560953106443)) (node (node (lf 88255274378863047984037892) (lf 1008900881242652716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 882786899080019988) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 972858889278717972) (lf 2056429) (lf 2056429)) (lf 128649974808587)) (node (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 12349038640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 93463857463338) (lf 3260711) (lf 3260711)) (lf 13690830872))) (node (node (node (lf 9740205143286557491204) (lf 1116987273641295912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12886466746) (lf 116561655005256) (lf 12886466746) (lf 12886466746)) (node (lf 1925227) (lf 90163174998024) (lf 1925227) (lf 1925227)) (lf 3441003)) (node (node (lf 119859250946194) (lf 1117019159478976552) (lf 119859250946194) (lf 119859250946194)) (node (lf 58829979639883) (lf 81372115009544) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 127550328537100) (lf 2023603) (lf 2023603)) (lf 11543085067)) (node (node (lf 15436529831) (lf 981884780365135924) (lf 15436529831) (lf 15436529831)) (node (lf 9003002017000365523092) (lf 137998776008726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 882787995705966614) (lf 17248821441) (lf 17248821441)) (lf 10469212184)) (node (node (lf 3557187603) (lf 8265123229802647207990) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 16845832272) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 104465953325118) (lf 3391797) (lf 3391797)) (lf 16643981336))) (node (node (node (lf 10403094675) (lf 1035927976698888232) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 119860458373196) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 107756703318024) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 4228112411) (lf 8043600165833586163756) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 134705744510984) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 693635709696950292) (lf 8121147447) (lf 8121147447)) (lf 1053944574500093963)) (node (node (lf 90068884532267570048622602) (lf 954873077803057204) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526963769417) (lf 1130522264061280282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217)) (lf 11543085080)) (node (node (lf 11437512784544503578662) (lf 864793389747929146) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772442787) (lf 138002265931850) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8781623064364780814404) (lf 3350935) (lf 3350935)) (lf 900805692213329948)))) (node (node (node (node (lf 286739) (lf 8486421093999130017820) (lf 286739) (lf 286739)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 15504007335) (lf 12348129288) (lf 15504007335) (lf 15504007335)) (lf 3473749)) (node (node (lf 116558232961156) (lf 13422362664) (lf 116558232961156) (lf 116558232961156)) (node (lf 112713432342661) (lf 126458065109076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1958118) (lf 122052099571720) (lf 1958118) (lf 1958118)) (lf 6711083019)) (node (node (lf 11476983971) (lf 918828888695078956) (lf 11476983971) (lf 11476983971)) (node (lf 5436448841) (lf 138004682096652) (lf 5436448841) (lf 5436448841)) (node (lf 9187586568371679461560) (lf 882806691967041556) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117009263874179083)) (node (node (lf 11068532859376786292748) (lf 15033172020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12765696389844703002650) (lf 1103509463195516966) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375389) (lf 972868784883105830) (lf 3375389) (lf 3375389)) (lf 954868679756480536))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 12685107357) (lf 1116998268758032448) (lf 12685107357) (lf 12685107357)) (node (lf 57731139051561) (lf 1071938082556772360) (lf 57731139051561) (lf 57731139051561)) (lf 3490145)) (node (node (lf 50031738724379) (lf 119853479051304) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 1117019159478976612) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007699) (lf 738675003700232204) (lf 1007699) (lf 1007699)) (lf 128649974317067)) (node (node (lf 94569074278532) (lf 1035922479141126188) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 134700107169812) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 7969687076654419230742) (lf 2105581) (lf 2105581)) (lf 15704342539)) (node (node (lf 7449468971) (lf 8265042165009354391606) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 138002265882672) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 122058139484208) (lf 3195179) (lf 3195179)) (lf 14227767320))) (node (node (node (lf 352267) (lf 112155286732840) (lf 352267) (lf 352267)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609002) (lf 90165322481672) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391)) (node (node (lf 156132597514260) (lf 16643981352) (lf 156132597514260) (lf 156132597514260)) (node (lf 129206375243971) (lf 137999044263944) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 130854232637452) (lf 1859795) (lf 1859795)) (lf 119852807651339)) (node (node (lf 26940786663433) (lf 954865381221548084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777815) (lf 1130525562327777302) (lf 1777815) (lf 1777815)) (node (lf 3227907) (lf 1044917583902015510) (lf 3227907) (lf 3227907)) (lf 116553870016536)) (node (node (lf 12282388627) (lf 8634085132875273601078) (lf 12282388627) (lf 12282388627)) (node (lf 193520556769360) (lf 138004682702958) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522869) (lf 1071964475802632260) (lf 3522869) (lf 3522869)) (lf 918820090991149084))) (node (node (node (lf 12013723795) (lf 102261292744744) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 1035940071327170636) (lf 1663171) (lf 1663171)) (node (lf 7315742765) (lf 104465953177608) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 12249124497688531386380) (lf 137998775795724) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16712130743) (lf 828752501322055700) (lf 16712130743) (lf 16712130743)) (lf 954868679756480523)) (node (node (lf 129205167038635) (lf 1035940071326974004) (lf 129205167038635) (lf 129205167038635)) (node (lf 12691900403601361141784) (lf 1103473179177041956) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293453) (lf 765702101975515172) (lf 3293453) (lf 3293453)) (lf 116553870114840)) (node (node (lf 105015777091735) (lf 105565599039546) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280612) (lf 1130534361910591562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 1071975465952673872) (lf 3473729) (lf 3473729)) (lf 1116978477548339228)))) (node (node (node (node (lf 1204357) (lf 954848889621086236) (lf 1204357) (lf 1204357)) (node (lf 11585104751532957909018) (lf 8265060184905422045248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1908841) (lf 127550328242184) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 10256524826167014998022) (lf 112156897542184) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 918844288368394372) (lf 1053962166686482522) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449747505) (lf 1071984262045827080) (lf 7449747505) (lf 7449747505)) (lf 900805692213133323)) (node (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1130493676355878932) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1044936278552674324) (lf 1007707) (lf 1007707)) (lf 119853479051275)) (node (node (lf 103365704237220) (lf 819252) (lf 103365704237220) (lf 103365704237220)) (node (lf 121510733439131) (lf 138000118186026) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 972878685722574886) (lf 3490077) (lf 3490077)) (lf 1008916274136809496))) (node (node (node (lf 11074183301) (lf 864785690750451752) (lf 11074183301) (lf 11074183301)) (node (lf 864795044787617948) (lf 128655746220096) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66527500509225) (lf 101165136265224) (lf 66527500509225) (lf 66527500509225)) (lf 3424613)) (node (node (lf 102814874558611) (lf 123152013983784) (lf 102814874558611) (lf 102814874558611)) (node (lf 57730333745161) (lf 16643981412) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 90165322481676) (lf 679987) (lf 679987)) (lf 864785690750451723)) (node (node (lf 56628540137507) (lf 9150620983040286703660) (lf 56628540137507) (lf 56628540137507)) (node (lf 12544308434414017740820) (lf 1103509461987557396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 7969741119849947774998) (lf 2007261) (lf 2007261)) (lf 819740897712504856)) (node (node (lf 35737416605737) (lf 8265060179407863906358) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804045) (lf 138003205521456) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 107757508788272) (lf 3440941) (lf 3440941)) (lf 123152013983768))) (node (node (node (lf 9887797112474035109892) (lf 136347495333928) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106115691421881) (lf 9150620998433449492552) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307900137643) (lf 91262686642184) (lf 130307900137643) (lf 130307900137643)) (lf 3482023)) (node (node (lf 10537361557) (lf 918828887084269612) (lf 10537361557) (lf 10537361557)) (node (lf 128656552321218) (lf 16442064904) (lf 128656552321218) (lf 128656552321218)) (node (lf 991349) (lf 127550328799244) (lf 991349) (lf 991349)) (lf 954863182198259723)) (node (node (lf 57727649128485) (lf 1053944574500094004) (lf 57727649128485) (lf 57727649128485)) (node (lf 1108007568621060246) (lf 765696607303057434) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3482023) (lf 972862187813339162) (lf 3482023) (lf 3482023)) (lf 94561490010136)) (node (node (lf 1387172460461703204) (lf 1053942375477182518) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913040483) (lf 1130525565012131902) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 1044953873154637912) (lf 3391803) (lf 3391803)) (lf 1035913683047612444))) (node (node (node (lf 1220629) (lf 918839882200645672) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 8634112166567665778764) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 122058139484168) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 1843393) (lf 9150422824656682041388) (lf 1843393) (lf 1843393)) (node (lf 1062970472097464516) (lf 137999849668620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 8560027921910960783380) (lf 2039929) (lf 2039929)) (lf 954873077803057163)) (node (node (lf 128655344107691) (lf 1008922871206674484) (lf 128655344107691) (lf 128655344107691)) (node (lf 15101272265) (lf 134701180911652) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 972867685371478052) (lf 3260687) (lf 3260687)) (lf 128649974415384)) (node (node (lf 9076653869361651925158) (lf 9150503897146556252218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 127551201411152) (lf 1892455) (lf 1892455)) (lf 3178821) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 119857237147676) (lf 1597587) (lf 1597587)) (node (lf 102816351084699) (lf 112163071557696) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121032807) (lf 747678904554258440) (lf 8121032807) (lf 8121032807)) (lf 3440987)) (node (node (lf 12215050386) (lf 981901273039798312) (lf 12215050386) (lf 12215050386)) (node (lf 1646787) (lf 128657491050586) (lf 1646787) (lf 1646787)) (node (lf 1657385143260479568) (lf 81369229328396) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 1008892084880637963)) (node (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698586323) (lf 134700106907668) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 882786896194338836) (lf 2056379) (lf 2056379)) (lf 123152013983755)) (node (node (lf 1062952877763674276) (lf 16643981364) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120410684874907) (lf 1130522265135022122) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309861) (lf 7969876236634862157862) (lf 3309861) (lf 3309861)) (lf 954875276826345496))) (node (node (node (lf 188423) (lf 1008900880973791272) (lf 188423) (lf 188423)) (node (lf 11732417495893935570990) (lf 918844281857867848) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15638249672) (lf 882790193923571720) (lf 15638249672) (lf 15638249672)) (lf 3359079)) (node (node (lf 102265051635858) (lf 126450683117608) (lf 102265051635858) (lf 102265051635858)) (node (lf 15638012101) (lf 137998776573974) (lf 15638012101) (lf 15638012101)) (node (lf 2007251) (lf 909820588183601164) (lf 2007251) (lf 2007251)) (lf 1008900880973791243)) (node (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510330671253) (lf 1130488178931875862) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 101165136740374) (lf 1810621) (lf 1810621)) (lf 981870486713761816)) (node (node (lf 11215908654132681343016) (lf 8265096208204882935862) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1576312652513787934) (lf 138004682096688) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178801) (lf 1044953867785797680) (lf 3178801) (lf 3178801)) (lf 136347495727128))) (node (node (node (lf 1543675923) (lf 954863182198259752) (lf 1543675923) (lf 1543675923)) (node (lf 12953559225) (lf 136352864600136) (lf 12953559225) (lf 12953559225)) (node (lf 9224444023324234498250) (lf 972868784883023880) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408249)) (node (node (lf 12684861589) (lf 94564711301164) (lf 12684861589) (lf 12684861589)) (node (lf 1679437) (lf 134702925594632) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 828744804740546580) (lf 2040053) (lf 2040053)) (lf 900822184887795723)) (node (node (lf 1400875) (lf 954868679756480564) (lf 1400875) (lf 1400875)) (node (lf 53332287332377) (lf 1130507970409906202) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 8560172040397571784730) (lf 3211529) (lf 3211529)) (lf 1008900880973791256)) (node (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 107760394567748) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 8560199085085080240196) (lf 3522875) (lf 3522875)) (lf 7822194192156302082076))) (node (node (node (lf 29138736029701) (lf 1053947873035026472) (lf 29138736029701) (lf 29138736029701)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 107757508788232) (lf 15906726061) (lf 15906726061)) (lf 85763786211339)) (node (node (lf 2885984291) (lf 864785693166534700) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464516) (lf 138001460477964) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1693419988130267224) (lf 8560036929110215540756) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954875276826345483)) (node (node (lf 26941055131685) (lf 14227767348) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930389) (lf 134701314867238) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 101166076264484) (lf 3162391) (lf 3162391)) (lf 1008906378532012056)) (node (node (lf 9076653868811560468630) (lf 9150539925943575281722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400238713586335782) (lf 138004682096720) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375437) (lf 102265050841116))))) (node (node (node (node (node (lf 286725) (lf 7822320292945868685340) (lf 286725) (lf 286725)) (node (lf 16644513974) (lf 1053944574500438074) (lf 16644513974) (lf 16644513974)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 117108525670533) (lf 109957874253864) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853827) (lf 1117009263874310228) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040935654) (lf 111056043720712) (lf 16040935654) (lf 16040935654)) (lf 116553869885451)) (node (node (lf 11476967587) (lf 8265042159511796252716) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 16844980236) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 972858889278455828) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1008922871206674443)) (node (node (lf 59926672416781) (lf 123152013983796) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232909840411) (lf 134701315129382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 8560262117887677497380) (lf 3408153) (lf 3408153)) (lf 1053944574500093976))) (node (node (node (lf 1409359877) (lf 10469802012) (lf 1409359877) (lf 1409359877)) (node (lf 9224227823600260169882) (lf 123158187999296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258153) (lf 81369229328392) (lf 7047258153) (lf 7047258153)) (lf 3318163)) (node (node (lf 1261056275853246472) (lf 1117009263874179112) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933703852101) (lf 128657893703776) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 882787994900283404) (lf 974931) (lf 974931)) (lf 112155286634507)) (node (node (lf 11544076450) (lf 8634085127377715462188) (lf 11544076450) (lf 11544076450)) (node (lf 1728659) (lf 1130511268542185492) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 1044916484390387732) (lf 2056413) (lf 2056413)) (lf 136347495727115)) (node (node (lf 7449485359) (lf 7527136373262611120182) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 16845832240) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 1044928579018031146) (lf 3309863) (lf 3309863)) (lf 116554944118808))) (node (node (node (lf 9740205152082650513412) (lf 11543085096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886466742) (lf 9150566955237920948296) (lf 12886466742) (lf 12886466742)) (node (lf 61030076801099) (lf 101166075904008) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)) (node (node (lf 1286173) (lf 15435874344) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 137998641561608) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 104465953177612) (lf 2056419) (lf 2056419)) (lf 109955995041803)) (node (node (lf 26940786663461) (lf 1008906378532012084) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 1130507970141470742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303889002688) (lf 8560172038198548529174) (lf 141303889002688) (lf 141303889002688)) (lf 94560953106456)) (node (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018385) (lf 118759604838488) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 972881985465417790) (lf 3424565) (lf 3424565)) (lf 774704900767809564))) (node (node (node (lf 12013707411) (lf 1053942375476805672) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1008918473428697164) (lf 13624713411) (lf 13624713411)) (node (lf 893035) (lf 5369102344) (lf 893035) (lf 893035)) (lf 3539321)) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 59928820162573) (lf 138004279394312) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647)) (lf 1116994970222805003)) (node (node (lf 90068884532267569981440010) (lf 13422362676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287234073) (lf 1130525562596212762) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 747687703466000420) (lf 3178765) (lf 3178765)) (lf 102258474123288)) (node (node (lf 101717107957927) (lf 8486367067296275890234) (lf 101717107957927) (lf 101717107957927)) (node (lf 1053968771877191842) (lf 1130522267282505802) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375425) (lf 8560289157077627813956) (lf 3375425) (lf 3375425)) (lf 954848888547082268)))) (node (node (node (node (lf 548883) (lf 9150503880653881835548) (lf 548883) (lf 548883)) (node (lf 34638576115739) (lf 128655343566906) (lf 34638576115739) (lf 34638576115739)) (node (lf 16040911015) (lf 107756703023112) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 116558702747780) (lf 954875276826345512) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111478853765) (lf 128657088397396) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976881) (lf 127550328799240) (lf 7449976881) (lf 7449976881)) (lf 128649974185995)) (node (node (lf 12013854883) (lf 8633995055385167888428) (lf 12013854883) (lf 12013854883)) (node (lf 6510223437) (lf 1130485979774369812) (lf 6510223437) (lf 6510223437)) (node (lf 9445854496202495295672) (lf 909828289731313684) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 14227767303)) (node (node (lf 11068532857727317475340) (lf 126450683117620) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844702937114) (lf 1103512761730449446) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391773) (lf 1044926379994775590) (lf 3391773) (lf 3391773)) (lf 12885426200))) (node (node (node (lf 4630618117) (lf 94561490010152) (lf 4630618117) (lf 4630618117)) (node (lf 12953559213) (lf 12885721152) (lf 12953559213) (lf 12953559213)) (node (lf 8121032777) (lf 738672804676943880) (lf 8121032777) (lf 8121032777)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 1053962166686400552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57729259970569) (lf 15435874404) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007667) (lf 765696601867108364) (lf 1007667) (lf 1007667)) (lf 136347495235595)) (node (node (lf 11544076420) (lf 1053936877919043628) (lf 11544076420) (lf 11544076420)) (node (lf 48933972254741) (lf 81372115501076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105565) (lf 6125057705276382412822) (lf 2105565) (lf 2105565)) (lf 16643981323)) (node (node (lf 4228243495) (lf 8633977046484216512566) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 16442327088) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 127555697705008) (lf 3244331) (lf 3244331)) (lf 119853479051288))) (node (node (node (lf 614411) (lf 116553870114856) (lf 614411) (lf 614411)) (node (lf 21475369022) (lf 123158724870216) (lf 21475369022) (lf 21475369022)) (node (lf 109412288167125515646877738) (lf 972867685371379720) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408241)) (node (node (lf 156132597514252) (lf 819749693805723692) (lf 156132597514252) (lf 156132597514252)) (node (lf 129207314784459) (lf 134701180551176) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 972881979022753804) (lf 1859763) (lf 1859763)) (lf 6711312395)) (node (node (lf 57727649128487) (lf 981886979388424244) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827027) (lf 1130534358420930582) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 6125057707475405668378) (lf 3252619) (lf 3252619)) (lf 6711214104)) (node (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 15101321433) (lf 1130514569895690302) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 118759604551760) (lf 3359031) (lf 3359031)) (lf 954848888546983964))) (node (node (node (lf 12013756563) (lf 1053944574500093992) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 1053954470105088076) (lf 1728707) (lf 1728707)) (node (lf 893029) (lf 107764488110088) (lf 893029) (lf 893029)) (lf 3391869)) (node (node (lf 1581213) (lf 8043618180232095678508) (lf 1581213) (lf 1581213)) (node (lf 12249124496039062568972) (lf 84670649942028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023655) (lf 7231862348601457147924) (lf 2023655) (lf 2023655)) (lf 105559827677195)) (node (node (lf 129205167022243) (lf 1117004865827602484) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101272277) (lf 134701180649508) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 8560054952304818077732) (lf 3162383) (lf 3162383)) (lf 119852807651352)) (node (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678058756990325784612) (lf 118755510911056) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506497) (lf 1044957166320730192) (lf 3506497) (lf 3506497)) (lf 10469408796)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 11585104749883086422042) (lf 918839883811356736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047274597) (lf 675621309442588680) (lf 7047274597) (lf 7047274597)) (lf 3342681)) (node (node (lf 10256632915856673923078) (lf 1035940071326973992) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 954873085387358340) (lf 1117012562409193562) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315726385) (lf 81367081844748) (lf 7315726385) (lf 7315726385)) (lf 918820090991050763)) (node (node (lf 1351717) (lf 954857685714108460) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 1103473178103300116) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 1071957876316946452) (lf 1007675) (lf 1007675)) (lf 1053962166686400523)) (node (node (lf 1062952877763674276) (lf 1117019159478976564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510733373595) (lf 1130507971483648042) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 1044936279760633894) (lf 3522845) (lf 3522845)) (lf 109957874253848))) (node (node (node (lf 13221666949) (lf 918828887084204072) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 855766396733407240) (lf 136904835915977) (lf 136904835915977)) (lf 3457381)) (node (node (lf 120407060603027) (lf 1035951066443415592) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101532535098593321028) (lf 128658296356966) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 111830139851395718072385586) (lf 1044925280483049484) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918828887084204043)) (node (node (lf 88858040197222780681601030) (lf 126455380754476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308436063486509076) (lf 1044916485665652756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007229) (lf 82468741185558) (lf 2007229) (lf 2007229)) (lf 837755296490422296)) (node (node (lf 3288703017) (lf 918834386253217846) (lf 3288703017) (lf 3288703017)) (node (lf 14832803997) (lf 138003608223792) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 972885277557686320) (lf 3457325) (lf 3457325)) (lf 15033171992))) (node (node (node (lf 9887797121270128132100) (lf 426024) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953575609) (lf 126457259802696) (lf 12953575609) (lf 12953575609)) (node (lf 131407411962027) (lf 101166210138120) (lf 131407411962027) (lf 131407411962027)) (lf 3359091)) (node (node (lf 12684861595) (lf 954857684640104492) (lf 12684861595) (lf 12684861595)) (node (lf 128657491853515) (lf 16844718088) (lf 128657491853515) (lf 128657491853515)) (node (lf 958565) (lf 6051207677487115059220) (lf 958565) (lf 958565)) (lf 981884780365135883)) (node (node (lf 57727112224777) (lf 1116994970222805044) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 101165405175834) (lf 3514795) (lf 3514795)) (lf 864785690750451736)) (node (node (lf 1387172460461703188) (lf 1116992771199893558) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181475939) (lf 1103509464806129726) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 1071984267011932264) (lf 3440955) (lf 3440955)) (lf 1116978477548240924))) (node (node (node (lf 29139004465171) (lf 1008911876090232872) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 127555697704968) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 15033958556) (lf 102266124582956) (lf 15033958556) (lf 15033958556)) (node (lf 120960038027460) (lf 134701583253516) (lf 120960038027460) (lf 120960038027460)) (node (lf 13872496543863466164312) (lf 747678905225494548) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981894675969933323)) (node (node (lf 1053944578930204834) (lf 116554944118836) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16711950553) (lf 1103509463061299236) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1044925280483147812) (lf 3293455) (lf 3293455)) (lf 136347495333912)) (node (node (lf 9076653869361651925142) (lf 112162668904506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808365607) (lf 134705744511056) (lf 61029808365607) (lf 61029808365607)) (lf 3408201) (lf 7822257242551085383708)))) (node (node (node (node (lf 1597603) (lf 1008892085149630492) (lf 1597603) (lf 1597603)) (node (lf 9224227824150620029098) (lf 116561118134336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274569) (lf 81367081844744) (lf 7047274569) (lf 7047274569)) (lf 3473755)) (node (node (lf 13745439023113) (lf 1008922871206674472) (lf 13745439023113) (lf 13745439023113)) (node (lf 1892553) (lf 136354072559706) (lf 1892553) (lf 1892553)) (node (lf 1657385143260479536) (lf 1044916484389896204) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 1053928081825431563)) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 81372115238932) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 7969876226739257507860) (lf 1007725) (lf 1007725)) (lf 1053965465221333003)) (node (node (lf 129754989961380) (lf 7084387493895012302902) (lf 129754989961380) (lf 129754989961380)) (node (lf 9224371956933029675210) (lf 1130525563669954602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 972868784883367974) (lf 3162407) (lf 3162407)) (lf 1008918473160097816))) (node (node (node (lf 319495) (lf 94564711235624) (lf 319495) (lf 319495)) (node (lf 11732412989545260630046) (lf 9150503904843137646664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136355080093896) (lf 84667764260872) (lf 136355080093896) (lf 136355080093896)) (lf 3457383)) (node (node (lf 119857237680274) (lf 128649974808616) (lf 119857237680274) (lf 119857237680274)) (node (lf 15638143177) (lf 138003608412254) (lf 15638143177) (lf 15638143177)) (node (lf 2007219) (lf 1044928579017981964) (lf 2007219) (lf 2007219)) (lf 94564711235595)) (node (node (lf 12215181474) (lf 837769590141796404) (lf 12215181474) (lf 12215181474)) (node (lf 9003002018649834406084) (lf 1130493676490096662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445858999802391134396) (lf 972878684648833046) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 1008892084880637976)) (node (node (lf 1466419) (lf 954863183272247350) (lf 1466419) (lf 1466419)) (node (lf 1576312102422429726) (lf 138001461477438) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211569) (lf 1071975465952673840) (lf 3211569) (lf 3211569)) (lf 819224))) (node (node (node (lf 1812111379) (lf 981884780365135912) (lf 1812111379) (lf 1812111379)) (node (lf 17248559289) (lf 8486457149184428113996) (lf 17248559289) (lf 17248559289)) (node (lf 9224444023324234498218) (lf 1044926379994693640) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424633)) (node (node (lf 14832345237) (lf 1116987273641361452) (lf 14832345237) (lf 14832345237)) (node (lf 44535388921925) (lf 16442327048) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 7010438369321756573716) (lf 2007253) (lf 2007253)) (lf 954865381221548043)) (node (node (lf 58827831877675) (lf 105559827677236) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 972862187813601306) (lf 3227913) (lf 3227913)) (lf 94564711235608)) (node (node (lf 34638307680295) (lf 128655075131446) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007363) (lf 1103509465208782916) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 972885277557784644) (lf 3162431) (lf 3162431)) (lf 774704904525938716))) (node (node (node (lf 46732801155093) (lf 1116998268757737512) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042054213) (lf 119860995244116) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 972885277557686280) (lf 15906480301) (lf 15906480301)) (lf 94560952975371)) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 129757137707204) (lf 107760394469388) (lf 129757137707204) (lf 129757137707204)) (node (lf 141303956185305) (lf 8781397857995132813332) (lf 141303956185305) (lf 141303956185305)) (lf 981896874993221643)) (node (node (lf 26941055131661) (lf 1035947767908483124) (lf 26941055131661) (lf 26941055131661)) (node (lf 136903762026697) (lf 137999849750566) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 1044936279626416164) (lf 3211543) (lf 3211543)) (lf 100062269456408)) (node (node (lf 136902151184567) (lf 116560715481146) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638257891) (lf 1103512765085892696) (lf 15638257891) (lf 15638257891)) (lf 3440973) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 548869) (lf 109961632350236) (lf 548869) (lf 548869)) (node (lf 136352328261814) (lf 1116994970223149114) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257831) (lf 91262015340552) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 85771907383428) (lf 1035937872303685672) (lf 85771907383428) (lf 85771907383428)) (node (lf 117111747289283) (lf 14227898452) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040935654) (lf 1044946171204288520) (lf 16040935654) (lf 16040935654)) (lf 119852807421963)) (node (node (lf 12013838499) (lf 109962706092076) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 134705744510988) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812360888) (lf 1044916484390125588) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 116554944118795)) (node (node (lf 59926403915789) (lf 1053965465221333044) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033349713947) (lf 1130522264866586662) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 101166210220070) (lf 3162395) (lf 3162395)) (lf 12482723864))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (node (lf 12953559227) (lf 1035933474257403968) (lf 12953559227) (lf 12953559227)) (node (lf 66527500738633) (lf 972858889278226440) (lf 66527500738633) (lf 66527500738633)) (lf 3408225)) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 136354475212896) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 909809593067159564) (lf 974899) (lf 974899)) (lf 116553870016519)) (node (node (lf 94569074278532) (lf 9150593961442522431532) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 1071938082557263892) (lf 2056381) (lf 2056381)) (lf 819211)) (node (node (lf 3154468903) (lf 8265006136212335362102) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 138001460478000) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 12348686384) (lf 3408169) (lf 3408169)) (lf 1035944469373550616))) (node (node (node (lf 106507) (lf 100059182432296) (lf 106507) (lf 106507)) (node (lf 12819316918) (lf 119860189937736) (lf 12819316918) (lf 12819316918)) (node (lf 61030076604459) (lf 855774093314916360) (lf 61030076604459) (lf 61030076604459)) (lf 3506539)) (node (node (lf 15944730714125) (lf 1117021358502264872) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 134700240912392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 111063023042572) (lf 2056403) (lf 2056403)) (lf 112155286732811)) (node (node (lf 22542605918217) (lf 100062269456436) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777875) (lf 1130514567211335702) (lf 1777875) (lf 1777875)) (node (lf 3162371) (lf 909809593470238742) (lf 3162371) (lf 3162371)) (lf 3489988632)) (node (node (lf 12550856883) (lf 1008906378800791606) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401457315920) (lf 134705745166440) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 107764488208452) (lf 3473717) (lf 3473717)) (lf 85765396955164))) (node (node (node (lf 14161191059) (lf 12214255656) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 8486511192379956658252) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 118753161773064) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 4228112407) (lf 819749696892747820) (lf 4228112407) (lf 4228112407)) (node (lf 12249124497688531386436) (lf 134706147213320) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712130791) (lf 6125057704176870785044) (lf 16712130791) (lf 16712130791)) (lf 12482723847)) (node (node (lf 102815948431523) (lf 954875276826345524) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526963769369) (lf 1130531060154433562) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7969741127546529169444) (lf 3195149) (lf 3195149)) (lf 109955995041816)) (node (node (lf 101717107957911) (lf 8633941019886220738618) (lf 101717107957911) (lf 101717107957911)) (node (lf 59930430972003) (lf 1130525565817438282) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408193) (lf 1044946171204337738) (lf 3408193) (lf 3408193)) (lf 981870486713958428)))) (node (node (node (node (lf 548899) (lf 112160655638556) (lf 548899) (lf 548899)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577781927) (lf 111055640559624) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 1237015) (lf 981896874993221672) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944145) (lf 1044953867785797640) (lf 7449944145) (lf 7449944145)) (lf 774704900767711243)) (node (node (lf 15235080355) (lf 9150503889449974857772) (lf 15235080355) (lf 15235080355)) (node (lf 6510223433) (lf 1130488178797658132) (lf 6510223433) (lf 6510223433)) (node (lf 2056315) (lf 101165002522644) (lf 2056315) (lf 2056315)) (lf 14227767307)) (node (node (lf 11068532859376786243596) (lf 128649974808628) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12765696388194831515674) (lf 1130534359494672422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440925) (lf 1071947978161651750) (lf 3440925) (lf 3440925)) (lf 918844280247222296))) (node (node (node (lf 4630683653) (lf 819749693805658152) (lf 4630683653) (lf 4630683653)) (node (lf 12953559197) (lf 8634112159970596012096) (lf 12953559197) (lf 12953559197)) (node (lf 8121032745) (lf 747680004065902600) (lf 8121032745) (lf 8121032745)) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 1117012562409111592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852041) (lf 1117021358502264932) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 909811792090447884) (lf 811091) (lf 811091)) (lf 327691)) (node (node (lf 1368103) (lf 1116987273641754668) (lf 1368103) (lf 1368103)) (node (lf 12544308436063486623812) (lf 137998642053140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105533) (lf 738672805482364950) (lf 2105533) (lf 2105533)) (lf 85764591550488)) (node (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 16844980272) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 130854232637488) (lf 3309867) (lf 3309867)) (lf 1117012562409111576))) (node (node (node (lf 42334217805837) (lf 123151745187880) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223028272) (lf 1117002666804543560) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307900334283) (lf 1044925280483049480) (lf 130307900334283) (lf 130307900334283)) (lf 3441009)) (node (node (lf 1279038238836817932) (lf 837764092583641132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129207314768067) (lf 137999715434504) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 909834881834975244) (lf 1728691) (lf 1728691)) (lf 136347495333899)) (node (node (lf 57727112241161) (lf 102261292744756) (lf 57727112241161) (lf 57727112241161)) (node (lf 2023647) (lf 1130493676758532122) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 738675004505620506) (lf 3318163) (lf 3318163)) (lf 136347495235608)) (node (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (node (lf 1153045214564942040) (lf 138001460625470) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 127555697705040) (lf 3408183) (lf 3408183)) (lf 1008892084880736284))) (node (node (node (lf 14161240211) (lf 1116994970222805032) (lf 14161240211) (lf 14161240211)) (node (lf 1859779) (lf 1117004865827799116) (lf 1859779) (lf 1859779)) (node (lf 893005) (lf 12348686344) (lf 893005) (lf 893005)) (lf 3416479)) (node (node (lf 1843357) (lf 837764095402262572) (lf 1843357) (lf 1843357)) (node (lf 12249124497688531337228) (lf 90168208162828) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577781943) (lf 738671708118220820) (lf 16577781943) (lf 16577781943)) (lf 1053947873035026443)) (node (node (lf 102266125508770) (lf 13690830900) (lf 102266125508770) (lf 102266125508770)) (node (lf 14564368585) (lf 90168208261156) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 101166076002340) (lf 3211535) (lf 3211535)) (lf 123151745187864)) (node (node (lf 105015642841255) (lf 918836585276473402) (lf 105015642841255) (lf 105015642841255)) (node (lf 107598678076771388835266596) (lf 138003205521488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 1071984262045827152) (lf 3522881) (lf 3522881)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (node (lf 105016045559963) (lf 8486421113790339317824) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 693635708220506120) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 1117004865827602472) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 954875284410613892) (lf 14630551642) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315529777) (lf 882786895388639244) (lf 7315529777) (lf 7315529777)) (lf 954848888546885643)) (node (node (lf 29140078370853) (lf 8634031084182186917932) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107586579) (lf 1130494775867523092) (lf 6107586579) (lf 6107586579)) (node (lf 2056427) (lf 7969849205141493235732) (lf 2056427) (lf 2056427)) (lf 1117012562409111563)) (node (node (lf 129753983303844) (lf 15435874356) (lf 129753983303844) (lf 129753983303844)) (node (lf 122610245066907) (lf 1130514568553513002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173)) (lf 1053952271081603096))) (node (node (node (lf 13221798021) (lf 954857684640038952) (lf 13221798021) (lf 13221798021)) (node (lf 35738356244535) (lf 7822338331533634011208) (lf 35738356244535) (lf 35738356244535)) (node (lf 136355080093896) (lf 1044917583901540360) (lf 136355080093896) (lf 136355080093896)) (lf 3506533)) (node (node (lf 120409073885339) (lf 1117015860944044072) (lf 120409073885339) (lf 120409073885339)) (node (lf 99135754527527676485861384) (lf 136354877866086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056437) (lf 91262686642188) (lf 2056437) (lf 2056437)) (lf 954857684640038923)) (node (node (lf 88859811084653856798556166) (lf 9150638997438796218412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510599237781) (lf 1130531059751780372) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 972859988790083606) (lf 1941725) (lf 1941725)) (lf 900805692213133336)) (node (node (lf 4362477613) (lf 8633995060882726027318) (lf 4362477613) (lf 4362477613)) (node (lf 14832738461) (lf 134705744511024) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 118753162035248) (lf 3506477) (lf 3506477)) (lf 126450683117592))) (node (node (node (lf 9961593105864873558022) (lf 837769590141796392) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 141300197744825) (lf 9150639012831959007304) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407411765419) (lf 882796790993436680) (lf 131407411765419) (lf 131407411765419)) (lf 3252619)) (node (node (lf 14832345243) (lf 981879282806980652) (lf 14832345243) (lf 14832345243)) (node (lf 1053962173263995074) (lf 16443179016) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 958549) (lf 6124994653782087483412) (lf 958549) (lf 958549)) (lf 1008906378532012043)) (node (node (lf 57727649128457) (lf 12482723892) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332287332425) (lf 137999044444186) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7969849208440028119066) (lf 3383707) (lf 3383707)) (lf 954857684640038936)) (node (node (lf 11363716796102272647188) (lf 12214632502) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6778806339) (lf 1130534361105285182) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 972881979022901310) (lf 3473723) (lf 3473723)) (lf 10469310492))) (node (node (node (lf 29139004497941) (lf 105559827677224) (lf 29139004497941) (lf 29139004497941)) (node (lf 55530505150531) (lf 126457528238156) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315497005) (lf 130854232637448) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 1335331) (lf 7822284272944942678060) (lf 1335331) (lf 1335331)) (node (lf 129756131049668) (lf 138000118136844) (lf 129756131049668) (lf 129756131049668)) (node (lf 1693419988264583272) (lf 747678907372978196) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 109957874253835)) (node (node (lf 128655344099490) (lf 1035944469373550644) (lf 128655344099490) (lf 128655344099490)) (node (lf 16711885001) (lf 1103512761596231716) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 1071946878650023972) (lf 3178773) (lf 3178773)) (lf 426008)) (node (node (lf 9076626847213796245654) (lf 954865382295502906) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65428391780391) (lf 127551604064336) (lf 65428391780391) (lf 65428391780391)) (lf 3457353) (lf 8043618171436002656284)))) (node (node (node (node (lf 106663500726404) (lf 8634085118581622439964) (lf 106663500726404) (lf 106663500726404)) (node (lf 9224227824150620029082) (lf 9150566950839874437184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274537) (lf 101165002031112) (lf 7047274537) (lf 7047274537)) (lf 3490139)) (node (node (lf 48929945346069) (lf 116554944118824) (lf 48929945346069) (lf 48929945346069)) (node (lf 1892547) (lf 1035951066443448416) (lf 1892547) (lf 1892547)) (node (lf 1657384043480219696) (lf 1071938082556772364) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 1116978477548142603)) (node (node (lf 55528894275589) (lf 9150566939844758159404) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295916691) (lf 137998641790996) (lf 14295916691) (lf 14295916691)) (node (lf 208915397509228) (lf 8560172037099036901396) (lf 208915397509228) (lf 208915397509228)) (lf 1117015860944044043)) (node (node (lf 3288719403) (lf 7527109351664846848054) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 1103509463463952426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 1044926379995037734) (lf 3211559) (lf 3211559)) (lf 112156897542168))) (node (node (node (lf 40134926082057) (lf 1035922479140667432) (lf 40134926082057) (lf 40134926082057)) (node (lf 106115691405495) (lf 112163608428616) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355080093896) (lf 1044919782924828680) (lf 136355080093896) (lf 136355080093896)) (lf 3359083)) (node (node (lf 119859250954395) (lf 136347495727144) (lf 119859250954395) (lf 119859250954395)) (node (lf 1663051) (lf 16441769992) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 12348424204) (lf 2056439) (lf 2056439)) (lf 1053936877918584843)) (node (node (lf 15436406946) (lf 918834384642424884) (lf 15436406946) (lf 15436406946)) (node (lf 9003002018649834406036) (lf 1130494776001740822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018081) (lf 1044936278686892054) (lf 17249018081) (lf 17249018081)) (lf 85768618082328)) (node (node (lf 3691421747) (lf 8634031089679745056822) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 12348989520) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 1071984262045827120) (lf 3309873) (lf 3309873)) (lf 1117021358502264856))) (node (node (node (lf 1812127763) (lf 1008906378532012072) (lf 1812127763) (lf 1812127763)) (node (lf 1153027620231151800) (lf 116561923440716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 101166478606344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 11543150636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388921869) (lf 16844980232) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 675621313334919188) (lf 2023543) (lf 2023543)) (lf 981886979388424203)) (node (node (lf 90067113590792198824411146) (lf 1035933474257109044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972287513) (lf 909811795379175450) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 1044919782925271066) (lf 3260681) (lf 3260681)) (lf 1053936877918584856)) (node (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 999906875724660804) (lf 3244351) (lf 3244351)) (lf 9150359765465805717532))) (node (node (node (lf 46732801187861) (lf 12885426216) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 1008922871475208276) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307833036972) (lf 999906875724562440) (lf 130307833036972) (lf 130307833036972)) (lf 102258473893899)) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 111058929401868) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 828755799856988180) (lf 141303956185273) (lf 141303956185273)) (lf 1053954470104891403)) (node (node (lf 24741897609229) (lf 1053962166686400564) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930377) (lf 1130507971215212582) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227927) (lf 882795692287361060) (lf 3227927) (lf 3227927)) (lf 1053942375476805656)) (node (node (lf 12886417590) (lf 119859250413626) (lf 12886417590) (lf 12886417590)) (node (lf 128108608643239) (lf 1130534362850115672) (lf 128108608643239) (lf 128108608643239)) (lf 3457357) (lf 864776897073512476))))) (node (node (node (node (node (lf 155659) (lf 918820092602056732) (lf 155659) (lf 155659)) (node (lf 16644571321) (lf 12483067962) (lf 16644571321) (lf 16644571321)) (node (lf 16040911075) (lf 3221323784) (lf 16040911075) (lf 16040911075)) (lf 3424597)) (node (node (lf 116558702747794) (lf 1117002666804314152) (lf 116558702747794) (lf 116558702747794)) (node (lf 117111747322053) (lf 9150621005030519259220) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958122) (lf 118753162035208) (lf 1958122) (lf 1958122)) (lf 123151744958475)) (node (node (lf 15235063971) (lf 8265060173910305767468) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 134706147213324) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812229816) (lf 855785094202769428) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1053958868151468043)) (node (node (lf 11068532859376786292772) (lf 1117015860944044084) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12765696389844703002698) (lf 1130525563401519142) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 91264834207782) (lf 3195163) (lf 3195163)) (lf 918839882200645656))) (node (node (node (lf 4630585349) (lf 128653330300956) (lf 4630585349) (lf 4630585349)) (node (lf 12685107373) (lf 1053947873035321408) (lf 12685107373) (lf 12685107373)) (node (lf 66527500738601) (lf 1044916484389896200) (lf 66527500738601) (lf 66527500738601)) (lf 3440993)) (node (node (lf 50029859676187) (lf 1008926169741606952) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120437257) (lf 1053968763756265572) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 82468740972556) (lf 1007715) (lf 1007715)) (lf 116553870016523)) (node (node (lf 11074289796) (lf 123156845821996) (lf 11074289796) (lf 11074289796)) (node (lf 14698569875) (lf 81371712847892) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 8560262109091584475156) (lf 2105589) (lf 2105589)) (lf 1117021358502264843)) (node (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 134703328297008) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 118759604551728) (lf 3522857) (lf 3522857)) (lf 1117009263874179096))) (node (node (node (lf 221195) (lf 105557411659816) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 1008916274405441608) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261609034) (lf 909817289648668680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539307)) (node (node (lf 1279038238836817932) (lf 15704342568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 120410282221763) (lf 134700509380616) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 12348686348) (lf 2056371) (lf 2056371)) (lf 116553870114827)) (node (node (lf 57727112241189) (lf 12214255668) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827033) (lf 137998776270870) (lf 1827033) (lf 1827033)) (node (lf 3195139) (lf 972859988790345750) (lf 3195139) (lf 3195139)) (lf 105557411561496)) (node (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 193520556818520) (lf 127555697860712) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506485) (lf 1044942878038360132) (lf 3506485) (lf 3506485)) (lf 819740897712603164))) (node (node (node (lf 10403111059) (lf 954865381221548072) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 7315742797) (lf 127550328537096) (lf 7315742797) (lf 7315742797)) (lf 3219847)) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 12248998395249496195084) (lf 138004682096648) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2040055) (lf 738671705970737172) (lf 2040055) (lf 2040055)) (lf 12482723851)) (node (node (lf 129204227498147) (lf 112156897542196) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426767385) (lf 1130534358689366042) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301)) (lf 112155286732824)) (node (node (lf 105015777091751) (lf 9150449853951027707962) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280644) (lf 1103509465611436106) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 1044953867785797712) (lf 3440961) (lf 3440961)) (lf 85768618278940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096193911231774748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11585104751532957909034) (lf 109964048269376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394278) (lf 5368807432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 84022336846697872777953286) (lf 1008918473160097832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 954875284611965122) (lf 8634085152666482901082) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7449944113) (lf 1044957166320730120) (lf 7449944113) (lf 7449944113)) (lf 85765396856843)) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 1103472078591655956) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 972878684514615316) (lf 1007723) (lf 1007723)) (lf 1008926169741606923)) (node (node (lf 103915460059301) (lf 136347495727156) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610379350171) (lf 134701583302698) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 101166210482214) (lf 3473693) (lf 3473693)) (lf 954873077803057176))) (node (node (node (lf 4630814725) (lf 837764092583575592) (lf 4630814725) (lf 4630814725)) (node (lf 12684992669) (lf 126456722931776) (lf 12684992669) (lf 12684992669)) (node (lf 7047028777) (lf 82466593488904) (lf 7047028777) (lf 7047028777)) (lf 3391845)) (node (node (lf 85232590957989897410068490) (lf 14630469672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729796874249) (lf 15704342628) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 84667764260876) (lf 811059) (lf 811059)) (lf 837764092583575563)) (node (node (lf 56628540153895) (lf 11543543852) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308436063486623764) (lf 972858891627593748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007277) (lf 738672807629848598) (lf 2007277) (lf 2007277)) (lf 774704900767711256)) (node (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 134704670638128) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 104458973855792) (lf 3375405) (lf 3375405)) (lf 14630469656))) (node (node (node (lf 9887652997285959254020) (lf 6711312424) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 21475369008) (lf 13422592072) (lf 21475369008) (lf 21475369008)) (node (lf 130307900334251) (lf 1071946878649925640) (lf 130307900334251) (lf 130307900334251)) (lf 3457393)) (node (node (lf 156132597465100) (lf 864785690750517292) (lf 156132597465100) (lf 156132597465100)) (node (lf 119860459299010) (lf 134701314785288) (lf 119860459299010) (lf 119860459299010)) (node (lf 9224480056518695862450) (lf 972888576092618764) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 425995)) (node (node (lf 26940786647049) (lf 1035930175722176564) (lf 26940786647049) (lf 26940786647049)) (node (lf 1826967) (lf 1130494776270176282) (lf 1826967) (lf 1826967)) (node (lf 3449251) (lf 84667764441114) (lf 3449251) (lf 3449251)) (lf 327704)) (node (node (lf 837769598262853778) (lf 1035927976699265078) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1859683) (lf 1130522266477199422) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 130854232637520) (lf 3359035) (lf 3359035)) (lf 85768618180636))) (node (node (node (lf 7748434236364146507923) (lf 12482723880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 13691027532) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 118759604551688) (lf 892973) (lf 892973)) (lf 3441021)) (node (node (lf 15101075613) (lf 8633913990591875072044) (lf 15101075613) (lf 15101075613)) (node (lf 130305886871749) (lf 134701314785292) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023607) (lf 7969732111551181389844) (lf 2023607) (lf 2023607)) (lf 12885426187)) (node (node (lf 128654404575394) (lf 981901273039798324) (lf 128654404575394) (lf 128654404575394)) (node (lf 16711885013) (lf 134702523777060) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 90165322580004) (lf 3244303) (lf 3244303)) (lf 6711312408)) (node (node (lf 7010591510958326464662) (lf 8486421110491804434490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304034852) (lf 138003608223824) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 8781695132953935151192) (lf 3547567) (lf 3547567)) (lf 819740900799725596)))) (node (node (node (node (lf 1335443) (lf 9150566931048665137180) (lf 1335443) (lf 1335443)) (node (lf 105015911211163) (lf 9150503900445091135552) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498665) (lf 738671705165299720) (lf 57731273498665) (lf 57731273498665)) (lf 3391835)) (node (node (lf 12282159251) (lf 13690830888) (lf 12282159251) (lf 12282159251)) (node (lf 954875284611965060) (lf 126458467762266) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047094321) (lf 909808493555515404) (lf 7047094321) (lf 7047094321)) (lf 981870486713761803)) (node (node (lf 55528357437477) (lf 9150539918246993887276) (lf 55528357437477) (lf 55528357437477)) (node (lf 1745107) (lf 1130496974890811412) (lf 1745107) (lf 1745107)) (node (lf 2056411) (lf 7453367392674450538516) (lf 2056411) (lf 2056411)) (lf 14630469643)) (node (node (lf 129754989961386) (lf 15704342580) (lf 129754989961386) (lf 129754989961386)) (node (lf 122610245001371) (lf 138000118448170) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 882796791798988838) (lf 3227941) (lf 3227941)) (lf 13422362648))) (node (node (node (lf 73735) (lf 981879282806915112) (lf 73735) (lf 73735)) (node (lf 35738356244511) (lf 8265060189303468556360) (lf 35738356244511) (lf 35738356244511)) (node (lf 16644907238) (lf 738675003700232200) (lf 16644907238) (lf 16644907238)) (lf 3539301)) (node (node (lf 120409073868947) (lf 15033172008) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564270277) (lf 136355146301546) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 1044926379994693644) (lf 2007267) (lf 2007267)) (lf 981879282806915083)) (node (node (lf 88859811120685952419553286) (lf 128654404042796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311307415701) (lf 1130534358286712852) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 855785094336987158) (lf 1941693) (lf 1941693)) (lf 918820090991050776)) (node (node (lf 4362477609) (lf 112162400469046) (lf 4362477609) (lf 4362477609)) (node (lf 1826911) (lf 134706147213360) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 127550328799280) (lf 3522861) (lf 3522861)) (lf 128649974808600))) (node (node (node (lf 1204243) (lf 918834384642424872) (lf 1204243) (lf 1204243)) (node (lf 17248559295) (lf 128656283091016) (lf 17248559295) (lf 17248559295)) (node (lf 129207851638955) (lf 91264834125832) (lf 129207851638955) (lf 129207851638955)) (lf 3375481)) (node (node (lf 121506572230805) (lf 1008900880973856812) (lf 121506572230805) (lf 121506572230805)) (node (lf 128657491845314) (lf 16845832200) (lf 128657491845314) (lf 128657491845314)) (node (lf 958517) (lf 675621311187435540) (lf 958517) (lf 958517)) (lf 864793387331960843)) (node (node (lf 10920940892388331913224) (lf 918839882200645684) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 66526963769429) (lf 138001058578458) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 882790194729222170) (lf 3178761) (lf 3178761)) (lf 981879282806915096)) (node (node (lf 1387172460461588500) (lf 8634112154473037873206) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 134703328395332) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 909834882237677636) (lf 3506491) (lf 3506491)) (lf 774704901304713244))) (node (node (node (lf 46731190542357) (lf 1035933474257109032) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 128656551526476) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726093) (lf 909834881834975240) (lf 15906726093) (lf 15906726093)) (lf 3383707)) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 129757137707210) (lf 16442064908) (lf 129757137707210) (lf 129757137707210)) (node (lf 1693419988264583256) (lf 7969741118750436147220) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1053952271081603083)) (node (node (lf 1417261) (lf 1117009263874179124) (lf 1417261) (lf 1417261)) (node (lf 123709622493385) (lf 1130496976098770982) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 855785095276511268) (lf 3195157) (lf 3195157)) (lf 954863182198259736)) (node (node (lf 9076653869361651826838) (lf 8486457139288823463994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108203214782563847118798886) (lf 134706147213392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211) (lf 9150422815860589019164)))) (node (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 9224227824150619963546) (lf 119859653066816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032805) (lf 855765297221763080) (lf 8121032805) (lf 8121032805)) (lf 3539291)) (node (node (lf 48929945346057) (lf 1035944469373550632) (lf 48929945346057) (lf 48929945346057)) (node (lf 15436677314) (lf 1117015860944076896) (lf 15436677314) (lf 15436677314)) (node (lf 1007735) (lf 738672804676943884) (lf 1007735) (lf 1007735)) (lf 10469212171)) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794259) (lf 1130507970007253012) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 909808493958610964) (lf 2105595) (lf 2105595)) (lf 15033171979)) (node (node (lf 3288719399) (lf 837769592960401462) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 1130534359763107882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 8560262118987189125158) (lf 3227943) (lf 3227943)) (lf 1035940071326973976))) (node (node (node (lf 9740061028098481635332) (lf 1053936877918584872) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105565935583414) (lf 954873078876897352) (lf 105565935583414) (lf 105565935583414)) (node (lf 16644907208) (lf 747687700647411720) (lf 16644907208) (lf 16644907208)) (lf 3391851)) (node (node (lf 981886983818403986) (lf 819240) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 58829979623499) (lf 134700106678280) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 5369102348) (lf 2023651) (lf 2023651)) (lf 1116987273641295883)) (node (node (lf 126456052375714) (lf 954863182198259764) (lf 126456052375714) (lf 126456052375714)) (node (lf 9002984002601856041108) (lf 1130496975025029142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018049) (lf 7453367393773962166294) (lf 17249018049) (lf 17249018049)) (lf 1116978477548142616)) (node (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 15034212570) (lf 12349038672) (lf 15034212570) (lf 15034212570)) (node (lf 3375413) (lf 882809992917844030) (lf 3375413) (lf 3375413)) (lf 15704342552))) (node (node (node (lf 10134659219) (lf 100062269456424) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 8486484170782192386124) (lf 1597507) (lf 1597507)) (node (lf 9224435015574619766954) (lf 12348424200) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473785)) (node (node (lf 2080595991) (lf 7527091331768779194412) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 138003205521416) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495)) (lf 102261292744715)) (node (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 747687701318516772) (lf 3293449) (lf 3293449)) (lf 1116987273641295896)) (node (node (lf 65425170161703) (lf 7822284280641524072506) (lf 65425170161703) (lf 65425170161703)) (node (lf 15772442819) (lf 1130534361507938372) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 1044942872669454404) (lf 3277119) (lf 3277119)) (lf 94568469331996))) (node (node (node (lf 83418980732527781374738436) (lf 918844280247222312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97926090784102505085681668) (lf 123159530176596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 1044942872669356040) (lf 1957999) (lf 1957999)) (lf 105557411430411)) (node (node (lf 6644097059) (lf 105564659515436) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 16442327052) (lf 7449747535) (lf 7449747535)) (node (lf 141303956054201) (lf 101165002260500) (lf 141303956054201) (lf 141303956054201)) (lf 13690830859)) (node (node (lf 26941055082509) (lf 1117012562409111604) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867454554312) (lf 1103489671985922086) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 972867685371740196) (lf 3277079) (lf 3277079)) (lf 12214255640)) (node (node (lf 136352328261814) (lf 123157785346106) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040927463) (lf 1130534363252768862) (lf 16040927463) (lf 16040927463)) (lf 3490125) (lf 8486367050803601473564))))))
set_option maxRecDepth 524288 in
private def p24200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cec1508bd4812700dc7478bb11682027c049420b835e011c0708b77069e082a11dc1db1d4a2fa411d83f385fa2fe211dcb9f161a2e341198ebb01c2011c1a781df1695082e59f81df80ba07742a541db8a2e14547188ea517522f940ed8ba317a1076e7528ba917fe076c5868ebd1735076e5d48b871d4a2ffc181804701c200dc0d780550ae219242ef8385157614345d981490916082c11d8e1103be076c2218e068417122c02380e1035e082c07f83f507e6381a5eac02500852ea628a85171c622ea25e4cbc917a93afe010805281ff01542b786550b3e15cc09b80ff03be122c7034ba987063a945f08be909222ea275ec20d0a2a14642228a0a96a7058c5a94e5b8a2e145472d4b53972606a45ea458181360242161c12516a62d9a0b1c1a70b01002e0d3820d0016003405782c302c53a1e74381a117253aee75d81ad035e2df275dcb8d03562f522d1c2bb06a115ce2b981348ad3013c2b485a29d37145c28c8e9b046a27f275ac037028a009401f4e87834e06745d24e6580422bc22c0c1af173d0c1601b83050c46168c099800900063992182c0370abe16047434301860a0c0273ece7d026d3a6e28b89c29d1f2e940ee8b409d072d9c1068b9e9cef049c739c103032d397e02f8e5e9cc73a3c02a4b91972208345d24bbb8ab6159a588c20d02b92b26024815c824b39cc564812b1776049459d85170a3202f40688b1101363aea092c1251591395e0d8824e9777398c28a81131776265c08a893697771494290819a961b145428c8b148ba319b42e84b0b8062049a564cac916aa2c2c5868e63029e05245a68b4f16cb00c473b45ad8b5a15a6311856896af196c2f34b0b96162b2258ac10902e92c2e25a8b571cc614543df809b167207ac5a7814916a9279627a84c58a3a1964336866a896b3a6c5b28bbb096a2c340958e571616005c0ee813b162912d65dd8ead13ca145c28c8eb516ca148c25a8515098a2d5c75e8a8b1d060cf275ecebb0a2a01ec4cb4e8386de080a5b2c5170a323a0c7318e6716723aec564809f16ae2d845aa815516ca14041014ebb8a2a1efa27bc4d106220d7c27b4eb99c6e0f1a741c06101a202fa5ddceb916b22eec74181fc9d7314641224eb7802e00440934eb581d602f230bc66d0c2d3ace27084f503c2052c12445cf836e09222aac5550b9d196e32e865a9d632d640958b428c0b19b43024eaf89ae06fc0e94ead848e3ab470849e58a2a14644f28ead8a2a3a6c11a8a309d5706fc0e84ea9882a380a753c02115f115de2bb86670ab12d4e5a9844516bd3a9628a8486824b395c00b801102493a8e32a859e9d43026c047455b8caa156a74cc03b02923a6274fc0390121152e01c854a9d3b19dc2e74e9b8a2a276a74cc023007d3a5e33385649c0f12cc28e8e070ca52fbe1a78bee9d1b012401d80fb1d1a057c74ac59d0cce16a273ece7d0b3d3a4e01d8e8c9d2301540288e8f8ad619942b14e8d81f604d2745ce571d13005c0ba4e859c622ea2736ce3116bd2e8e5d18bc91cda3a12743c03f0002023a742c49117813a0e0758e6e9d03013c0dc85650b77199c2dd4ba39cda2e8a73fc6550af939f632a856e8a9701542b7854b0afa02522dec49115b915362a685bc9cf712445a34e798cca15e2731c515118d166e731859a9cef04040934e758cca166a739c5250a42146428a81971ce3066c0818174979339b45e44e6f8a32145c05e4e6d8a32094c1204e6b80aa39a62b7854b0afa0242733c05f01313996047803f0af2398e332855682e3146428a81708c7f19b431f4e5f83d202622b9c5a300aa15342b9412b8a32145c72f41238246004c0954e6181f604ca72fc067018139760dc80550b7219942b543018a2e14541808e5b9c622fa272cc1010279193e24d85518aa2193a334c6690a39395e28c85170181395626d828707620cea725ce4b0b9d394e26d836f0a0d042e085810d099d154e26c837b0866140a27bc32f0c1613dc2a986609ca302a40644e4f8cb2170633685c08a9f196c2a785e70491393627484d90a7e07ec28345e3820a00722aac5550bc6092a2e5c6770b95170e2e1824b0a9e179a725c6770b7d39260e98e1d8a3a38742e14e4789a213da722c58d0c0f197430346158c2a19dc2c44e4380620492301c6031c8319dc30a4e3f8a32087410f81cb02dd38f62c68e3b8cba170a2f8c01700320f8a2a2c22d0a7509fe188831504fe003c2f886650a8938e623b83a705960bc271bc65b0cba189a71ac063010938ce13482ce9c6309a416b4e2f80be0212716ce2d14e7104c20f8a729c5b29b420c8a688a1714f42854e2b810a005c09342218a32089c1104e298a320882713c4e70a11176e33285da9c4b08ac29d4e23853e100e1fd8403099d388623584d307de387e28e86311c3b19743374105820a041c2674e1b89d60a7a70cc4e70a05385e1d682f69c2b13942844e13875a0bea4f3c8fd044e279a708c5150a32282a707c261053d383628e82490cd619b42f24e0b876a08bc29d4e09876a14ea703c6770cd13816084816c9c07134427a83e91c031964317c66d0c5d37fe28884751bfb061c6fdc51d0b6619443384df98a220afc1c6406d80da02ea6fbc4d109c213da18ec31b063a00726fac513038608d41074df388da0b926f8c1b508de061a279c4d109e5299e184830d14cd) (q (ReplayFast.packedGroup 6 0x1426339851c8a0f19ac28e45058ce21472281c66f0a3912ce32984b2801f152400744bd8a8e003a11dc03b0475117e26b8eaa88bb13942a9445b89ce394a22cc4d90a15111626c8e14888700c471a43f58a2a116a10ec51904390fce26c8502867b136c19e439d8a2e0e721ddc51508bd0e7e28b839e8743145c1d0439b8a2e0e6a1a1c4db06850cfe26d833e8677136c19d434189b60d021dcc51508b90e1628a8458860b1364282430189b2142217fc4d90a0d088e28c8222843f146410f421b8a32086a162c00115bd0b0e0008adc85830004566420d80022b0a105c00115c5077e082812883b70f7c00e41a38b8a058e32885b282bb0dd470c41398b7616a2095c3bf063e0e82072c0e5060904962b180ff8cca161207ec19f1cc205ec2b440e9808a05fc014804e815f000456b40938232380a048c1eb0131023e7528055001600042de405580022b9a005c00115a5000e73180528003068c00085170a2a14640018b590182006400582d71795002e0008003024a002c5be8b0d1726111407e400b809600040018eb116b2145c28c80c100c22c7c04d8e6f01863a9c5d28e990ab2199c2b28bcd15f20b7402840038a2e14547188001024a3a940018b0d02ba04ac0748ea500062c340ae85170a32030403080570256058c01b800b168a2c945ca809b0092023c0ef8054811f00dc734400b9d4a000c586815d0a2e1464060806100ae04ac0b180370096002c0498054801700040928b0d015e00dc2b786550afa002c222820c801715bc32a857d006e0b0a001cea51d760244095800301ca2d0473d8b4a80073a9475d80910a2e146406080610256000c0ed800a80073a9475d80910256131c25e81f9011e000c049c30307e5000e0b881770096145c28c80c100c2015c73780c3025600dc02a856b0ade199432a85630afa03fc04980031cca013c5784003809600dc02a856f0caa167c2b586650ac605dc0008125029239742408e9b0ae604dc15f800303ba014c5744093806e2d0458e809316f5023e28b85190182018402b80191cde030c095808f0272082a048c00116ce05745aa8b5f169e012c18182c101ca02441a78b38858305240008125006e01542b5856f0ae2199432a86490aae167c31082c51672077424082c0858b052428a85191d12000401b82c51d6a00fc5a6801f004e040c00e826116b50b16000834f16c600dc04c81d9069204cc1dc8b6100060d8c02142c38b022cda106c581162d02be0578b4a83b72e045a28b250292077404d8304827300dc5a58b37173e2e3407281dd0046026c07d834701fe2ff42bc857f0cca19242ba85a100fe04e4730832b07e205345ef829f0572300a047c5170a320304030805702560004092803700960c0c2228b77162e2cfc04d81dd03b6023a105c0010122145c28c80c100c2015c0958037173e2ffc07f80490602076e2bf86490ae201520aec001058503fe01b8b4b166e024c5c640e981ca2d2c5a280af888a2cfa049c1dd1d41024607280e9169204ac5b140098bde17b412740019d4a002400085170a2a2fe41818e3117c100260d180010416011c01b809301fe2c3474380550ada199c2d4858703b62f340008091008e0834057800902ba05ec58141db961a2e5a07fc0010416011c01b8ea51d7601542b886490c4215bc32a857d01220b1407f81da858b024c0488517029222ba105c0e11799024e5d6800180020bfc17e8ea51cb5002e28b85151d0900067528ba301261244752800b161a2d4c02380370122024c1fa80e100aa15b433385f70b52161c2b586650aae0294000400b870a3a9404983f5012612447528ebb008e00dc02a856b0cca155c0498b8d0292002c02182ad17fa0d240b98b4a8017008458440019cb62e7c741800b00020c2416240939d4a02440238037174a2ee41dd80e1035e2c3402a8b7b0ade19542be809304162eca049c34f068e024a105c0e1008e00dc0d7820a870b038406f8385069e2d0a1fac491179100060488047006e02bc0008009008606cc0ae43bb8a2e14645c889fc841701542b886490c42082a1c2c0e101c62f42160ce7d00a908ee0d28e60841702441dd41db87762e1a048c09103473a945d140fd9d4a2f22048c091179a02447528bc905fe2e8c5d281a303b602440238037069e0d1c5a18bcf00ba037c04f8e6a8123145c28a8e31012203f40efcea517d20bfc5f040fd83b603f4048820d05fa0b041db85150a320d1c3c1820b013e2fb2048c0fd034e03840ed8047006e01542b786550afa077c75e834f168a01741a38091013e2f8a0efc0fd034e011c070803700aa15bc32a857d03b63a9401b81df068e0174048809f17f9082e5f78b4683bf0d3c5a5417381c2011c0ef40fd8a2e1454718823b01fa0bfc1818be081fb08ec0d780e103b6011c01b80550ade19542be80fd161a0d3c59f805d068e024404f8b9881fb08ec0d7804701c200dc02a856f0caa15f40ed820b01fe03f41a781df168903f60ed80e1035e011c01b80550ade19542be80ff070a03f207fc037069e2cf402e83470122027c5c240fd835e00dc02a856f0caa167c2be856b0cca16e411984c7097a143428a8519069e0d1c0fc809302920fd40b9817703723ab42408573026e03f40ee8ab901fd0fd62b786550b3e15ac3328557006e006c07a8103026a04cc1f881dd053e) (ReplayFast.packedGroup 6 0x1cf403d88109d9f01d403e87a29d9b1dbc3f3807712e53b2e32c862f07cd3b2628c82250a753b1e18b8ec589de133a75dc4711d7538962a08e249d8713a414b4ec1895e075275fc3d307cd3af625184a51c693aee13c842507cd3ad6235811903aa17142e3856b0afa0fa4256832e9d63192c24e4b779c76167c5bb81d28b4317242d0419d845e067273dc4d71cf519362cf864c9d5b135c7534eab89ca14fc1824ea78a0638ec0e84ea58a0e12a41974d41822e0fba653c3751929328e6a08ca705b6328a6a0c2dd05be3502750c577078d3a7e1b98c949d3715f41964e99876a0bda747c6590b823aba746c1d31d13164c3318e4686ef0ddc19d4e8787d23a162b585c49d0706f403a81d29d0306f40e94e7d80e203725b1c3ab16c539ee70e845e8c6318c41dc4e6989a239a2735c3d307d139a6262842d09e93996288850a9cc70afc2234e6188460fa272ec07b03a6389c72dc3591cab0c441974e53857e112a71ac32f1c57074c713c5930c19386e18c83a09c3314142a884988c9f193c2824e158a0a38462b583e69a2b144c2834ccb9a2a03146654bef8b262fba703c1bf1c91380618f83a09be700840208bbb0b51325627382fe98070c4459ecb3d0a052ffe5c0832c97fb14442834bf98c5e141c25383e897df198c27a4be9821204f2440c89d111609e4440418589ae1704283818503ad2f960878111099d2f8e26781111c5118f6130863c97c30b4416b83a716392f7e0a280f7023d2f562358ba297a3380427a4bcf87a60fb25e6c2dd05b632525e5c4c51bed15860da8e0c8aa7154c2b04bc98a7a139c1b981fd05fd2ee601880888157037c02e80aa97672eec02745778b02142203fc2a9065601042bb807e976300d40934bad8456067623d8196827306740dc813915910bb602682ed0b1e03325d4ce3b0bcd2e9611e81c504352e8e1e883e8973f14fc29d4b9b87560cea045c0610171021e0458011010d2e662c58624972f11ac3344b95863239525c9c31906752e4618683c8971b09a414f429788720fca147c28f002a0a5a5c3c5050aa212725c2c1bd0b2607425c0c57d0a112df61d2831906792dee2328ac296ef12bc1f34b678c0a18bc1f384ad06592d8e18b836b06792d8618c834096bf0114024818896b711b455c4b59816a03725abc4ef03e52d5618b833e96a714142b9844a969f0c5c19e4b4d859619722e9c5d31c763aba5a5c16904412d261db839c968f0e9c165839a96870ea45a14b458aea14225a1c0b507392d06023804b0cea0c4459fc619167b181c1974b3b861611b41744b37966e074a59cc08306812cde2528e46964b0c641cd4b1f816a2c7618f839c962f089c29d4b1186d60f32586cb57049506260da81889613058c2ea4b0380fa033257cc6010b22062a578c5730a092ba674e858895cf05a41fa4ae38b1a161432d8adf8a16127c7234add8cd206fc74e821295af13142794ad39c8219d2566c1bf04252ae6025804515712b0e02580490ced2aee2628e4695730c2c1744783808e0114065467787a6112a33ac311071919ce10b82448b1f15bc2c746718a6e14e4178466f874e0e82169c2d305ae098c709466d9cf2158a335c3d90709199e03380988ccb019c05c4395872a01b232ec31f07460ef41cd465580c2034405c465380560b840294651804a010a0edc3e103b519261f184ce84db0ecc29d426b84da09ac2674643862e0cea31ec2b9053d18ee00b8084852b00d414a463988ee0eea319c3b10a7518c6244848707b20eea315c36d062e3952107c1bf041d014617080508c530ec419e45ed806617b2311c337052518862ab8e790329187600d81268c2707442e085e504911846082812684ab095429d460b825217fe00d82908bfb010c2cd823a832b037c02e8e9e8323065429b81908bef11ac28345f588ee14ea2f7ce1f07d917b619b82610525178604280170251177e23c81968bb3142c2cc824a84cb099c13284ce8627067c0a1802902fe0c4a2e4c5790a1107de0bb8e4283df07bc26081f68b7b017404a4313808a3a0207ec04501f9000e022800284ff0c4c13f45bb9c360d422dcc049162105ce0d581728b6f136471345b3806238aa2d4c0451d7d169e0d28e8c808700dc021403f806e00fa020c0370081112e287844a8893143c22444478a1e111a1c5c51107150e1e288838687d7134c1f543ed89a60fb2055c047015504ce01d813280a70114029415f8092057a056c0470159013e022804e826b00ec09a4137807604da04ac0390129014602280508b430c2c6f941d589ae07520e9c4d703a5075e26b81d686671354199433189aa0cc2197c4d5065d074626b81d089eb134427a420f8a26083a1c6c51107190e2628883888427144c10942118a26084227cc4d109f10cb626a832c82c301240b043ef89a60fba1f3c4d307cd0fa626983e882bb13640ae459f8cba18c2283c66d0a0d162e336858a801f195400745978caa165a2ccc5ef0bd916562f785d88b2717bc2e445918bde16da2c3c5ef0b4d16162f785928b0318ac314457f8c5618722bec62b0c1515e631585fe8aeb18ac2c845738ca2190a2b8c6510c7515be32885fc8adb19442fa456b8ca218ca259c677096515a633b863c8acb19dc31c45538bc2184a2a4c6230b31151e3248610897b199c25e451d8cce1652285c6750a39))) (q (ReplayFast.packedGroup 6 0xdde1d58376873f0ea41cf4689874a1af2320c3b51de118062328bce8bf7104c5ea45c9808e145428b804b1cd916c629e8e9e873f02d41cf45af816a0e742668e288b1f0db4321438d808e012456643719c7a074a174c6cf0b5e1b3c320846100960114024847906e2144417486b70e2216c408d827d03160e3417542e985d20dc42c7804b008a0e5c57e45b188f2118402280490d6e1c44380811b15f216c21c6c5910c010dc636784d708c2172423086cf0c820ba41b886a3157203c41c645b180960114230864105d609cc3518ab9071a14d4023804906d60d0c5cd83190fce32b42288caa86e3135c2308047008a1bbc1b885af08f216c428585850b222d7c065868c8b63118432083710b5e11e429a8047009601142c783950d360bac13986df0b6a15d434f8725019a09f403883410e1916be351872886e31a8c1db864109ae1184023804b008a16bc23c85b10bf61414334856f1c822ae4175838b071a09cc13e871306e23d1c38345fb88f2011c02285110a261c4c37080b515d516be35187290dde1a8c1db864109ae1184023804b008a16bc5af86fd0bf61414334856f1c822ae4175838b071a09cc13e86b70d6a0dac7a345fb88c21444289858f0d6e02d435745af876e135c2308047009616bc2c881631c82142c37a838b0b1e1c5c05a86e68b1f011c025804916ba11445a842e98d9e17ec174868b0d46118402380490b1e1bb436b8479037e1ac458482128b1f1a8c32085350a5211843448ab9071a0f341b884790b1d1a26300856f0b221bc22c7c6a30c8214d429484610096011455c82eb071a0f341b586890db61ad437a816316bd0ba632084d70a6a14a4230804700960114354858f05d60ba418483cd06a60dac34486a10d2a1c2457180ca8b1f163c23c84610d351ac602280490d621ae437546a98b1e11e4351864108c20e3455c869b8c02164436f458f8d461904230869b0d520e3455c858f0f051aa629a8529079a0dc6351864108c20dac1b887068d1714d458f868b08f21bdc26b84610d52141237bc5110e2d1aa623081630dbd1a2613e86888d171a8c345838d09ae14d42948461008e012c38985110a1215fc33a8b110e0d1a2e351864108c22ae4300856f0b221a2c23c86f68d17135c38985110a0917ee36786a30c821184345838d157215bc30085910bf6167c35446f788c21b7a378c4610dea1bc423c86e08deb135c28985048de3135c23085050a261aba354c4d708c2141425386a90dbf011402486c10d721c92357c04500921b7c35c86ae8d531a8c23084790b623984354468b8d9e14d4294868b07991ae608d818a8d171a8c320846106d61ae4378868886e31a2c1b886f68d170d4c0258045061209dc17485fb0c0e0ccc03d868a8d130d4c025804506e21bd4184827705d217ec303833300f61a2237ec5b10d751bc61a9864109ae1184025804504fa0bac2fd856f0c0e0cb425485048d731184023804500921c1c23c86b50e0a046c0c585b50aea03bc06586948b6311e4390438d8c8214d4230804b008a012438d84790d721c6408d818b0b6216bc2da8e3b1c8215e4175827304fa1c0c1c6834100e2075a1c6c04700960c3c18c838d0e1d1af605a8f308d4711843518ac30e491a8e230850f09ae2bc2350c37d06f21bd413e86f08c831c9423086bd0d4211e423d86fd15860f4c320859f1cc21a8a35ec4610092011408d818b0d6716c471d859109ae0744255850a8d43118435984770d7a2b0c1e986410b3e398435041f1838a07c2730c1191cc13d1e18c8b9a9e8b105c08b84731745169631785a49e87040409f4f4188d60f9a242c45509093cfe302832e9403107c20c8a009e7b09f45e74f3b88c611b42358a6a9997332c6aa4f3588423cd279cc421083610ac5544a5194a21064216888494a3221c20e8a509e6f3cd4526842d11053cd6217842b117921fe13e827b10fd00fe010803e9e6703dc0d581329e630c641ce4f2f899e0994796c3dd00390426084816e807f2ecc01f47e781a201b23edcf2d0fce1f5c08c87da8fcf045408b87e69e5b1f0c3e7811b0f893cae0b481929e5311c41f34f2789be0f4476584f49e4b0ec41a04f2386220cb2790c6051e3f18941e44f1d80e22d8a2bbc57707913c6e1cb80ba9e3316042f54f1187663c4278bc1b5049d3c561d98b4e80b700b402d4f1387623c4618b83409e1f05fc0294f0d81ee04ca785c59303ad393e27a8e4f03a53c26239811b1e0f075c782ce8507dd3a4e0d28e929e070c5c5cd4c0f99060b7c6074f01816a071410e4e899d123aba77fc1451af13bf625281d29df719642e08e809dbb0f4c23283e898b73b7462d4ef987a20f9a77bc5c103ad3bd61d88b4e9de70b2c1c24ef188f60bea777c6591ddb17040e84e8f9d1e13e2775c11b08e60fba2e1c5c31d5d35062398d409dd301ec1994613837a184a773c1b7049d3b960a1814518c93b8e5ea8ee19d0a074276fc1490142339a617cc2f013a306a64ac53f19293b760a18c669db70ea429d4ed99a0a306c0a68cf29daf389c7574125829205146b640e3844e087202dc0e3018a0e0c028812500b502b61d9833a80b7016c06280ac9c1308a470445bd81be16f276ac32104e2133a769c01301093b46131803300393b3e2828573088d3b362b9861a974b15a42df4811844a2e9239ececd1d9e) (q (ReplayFast.packedGroup 6 0x2f8c0b74f938a1e3e4a820c5910c6d40fe08b874492371444287891aa07b046c81dcee11cd540e6326849c952314442878a909ff70c347fd4ba984962ea40e943f787ae138c240812f07ed403e114900f02dd40de1988e4b1d7d3a9e08d8ea69ed3246c08d8f689c370ecc05a8e1a85cb0afc172503580f62b22819c4d31efd40c60fe8ca69e4709f47918e4b07dd40be1df83509cbb06f472e4f8d8a1e3e327b5cf6b0a1540b60d9849a871339041c4502b8026005c044502984860872813c1b50935403e0098017201d21ce0da8872a04b01ec7244873836621ca71fc2431c7d3a962878ab6878b0f1431286051d49408e28785068ae3197c2b883f69cb701ec72d4ac9837a3922007c0f9001e16ac564502186be3e0a80fcfe3139925065e58940a03b15bc30447198a1e3f8a175c2bf05ca0bac1e1817d0e320e1a7fac23d1fe92a3e288850f151d3f9e2878fe6a0372b7c2c981d10956129455d50198956074280bc35706b60d7c3c8501594fe0d84520501394fe0d943d45011837a13840f0500f8112401a806d001043503960d581dd01360392805c4e109be2762804c3610ec925f6288850f12f9401e11480dc8dbf134436f5005a0020872801c22920020074058816ea003072c0e6801c9c93135c7244adf8cc62b7a7ffcfd71d193ff62318fce9ff70d8c2bb4ff98de20e227fbc46308de246a7eec4631fb9242e231890a9feb13bc0f84ff386a60d0a7f8c11503a13fbe0528df89fdb0ecc7e3c3171f8d3fae26b8fe09fd301f40644fe78a222a6273ec4d70a0638ec73e81d49fcb04547b24fe389c23d3a7c5c5111f153f862838fdf8bca093a7e6cfcd019d3f7623789349fb7146400e81cb1e5d3f660bf81d68f2b0d941b087949faf13844ed4fd586820cec03883530e771cec24f84ab1d193f4e7018659095e3bb27e8c4a51dc12be657c84f89f9f24dc2398aae9f9b135c2c685851c76142c7e5c4ab03a53ed608d8fb49f93046c08c88389f8f0dbc19d4fc59c763b027e1c11b17093f0627683dd099d3efe08d8119108105be0b78e288e77134439d4fbd89a22f2c4ea4fbb89a22aea7dcc11b106d2b5e2688ad68c870d4c3214fb78996086a75cceb91c8d3ed62818e3b0b3e07547d383ec86e306f403a837101993ece08b8852812723a4270809310853ec61d2831906762df41318faf80660a427d6c0711d011cee7a78503094a1cea7d5c11511613ea608b884c9f4f09cc03883409f4b3a1c0eb4fa389da3cba7d0c3a506323e7e01a803106812e1626b8b849f3b135c5428f7f12313e6e26c8519038a13a42674f9989ae141a2a7c54f09e93e5e2328bd11d7d184e0d886129d3711cc28346359d3618d2418c11b023220c27cac3b505f53e4e70f8ebe9f2301ec1974f858b263e12196c35504f60cb2704c5191c113e3e01a82929f1b11a42844f8b86222ffa7c4c27d16cd3e1e08b8e029f0b12940e84f8380f62f527c0c35713893dfe08d8f489efb01dc3ba4f7b822a2272715ce2b06653d5e7ab86349ef304644214f778a1e3d82754c3d109be3aa27bac1bd09c612ca7b9c11910693dc674281d69edf109c4524f6d838a13b40fa4f6b8b32395a5ffc4d517fd1cd603d87348973146411480b509713da677083ec882b137c20a4f6782363d960de81d09ec70cac3004f6184fa119c26a85090a061bac2bc859f05d605f435145af875208a42d74f0b9e16142a7afc22515713d7608d81d689730e7425c853a970b2e14285492b844a071411e821c921724ac2398471121524ae495847514d53d6e6fd818a9eb33a140ea4bd59d7a2f527abc57d06653d5619380b70739105620a84f49ea7171c2c9857d0a1612a41984f5188e21aba7a7c4d715753d3613482d09e97162c2f24f498a1e0f4c2328f479c3e0fa2767c50f07a611947674f3d89d6133a58bc519162d3cc618e833b067a098c040801c9e573c9c52383670f613c9e1b083650f2538de1e38e3709e52ce61d8828d16713c3e1158ab89dfb01840424efb89a2134c4c74acd814a2b3277bc35716bf11ac5af4ee3803200540444ec780f6074a74fc4d90a7a14ea190c321003913de03d84f68cef119433b4e078a26135c2358e069cdb144c730c4d71c0d392e2be863485af05d400d82d683e707cc5efc06701752f5672386f58cb2170430286f4979f12c41974b9f86a638d25c0ceef09f12d7e20f86de96bb141c28186591c763bf427a4719895a1c625a9c3d1082611ac70a4b5180fa075a58fcb8106612c2631f864b09312bf603e807b0e812be677b865895e300740e68aeb8646133a301c3110cea180c1964ae396ce1962037c097064601ba56ecba9049d024e2138092958700540934ab989b22e7a556cacd1c96117a544c481151129361e4898d892a093a4a8c03505f51f9e77d8df68e7738ec0e9472189a213544bb4213895e084a38dc07b00fa1cea38cc50f16a51c4e1aa835714991c460db8b868e0f196427947058b263aba381c4d30dd51bf675789e68dd7143c23286ea8deb0cbc378c4b103a51bb62898adc8dd70f4c5a946e188d62ab236fc4c509f11b5e27089468d7b144c28789508d6f11ac231898c8d63104c77140fd807603f2357c4151e4d0bb623a82ec8d5311ac73046a388ca3cf2350c4791e551a6e0148f0e8d17136c76345b9804a2f7a0d3c1a70b71) (ReplayFast.packedGroup 6 0x26e22bfc57f14610bae518809302de071417584650a1e407a175c76b1461024e0b781cd039613342b08093126e0ecc1758353067a0cec04186130f2a1dc614190008c271ef400e836305062952175c16f012624dc309893505d607140dd8ffd09a62b7c2c981d10236246c3b842eb838a06ec11480b505d601c47ff49358c2624dc1d9809302de13342b08f49126a3a946f84937812628c449b8357151524de0b781c50126184c4be89371fce11cc7e189da92fb05bc0498a31099a2d0c1db81c51fae3ae2309c997012705bc0e281bb099a1eb45af809312f9180608d8f590c01024e30983d308ca024a4becb5f0f5a05bc0e2871906ae2464232850f1f8626fa38ccb5f0f5a05bc0e281bb12fa1c64474497d88ca143c4be476b82de07143b54b5f8f5a15fe0b781c511ba251c270857f10a51c662328718951f0d4c7fd833c8ed7119428784d30ed525f62698ea6924706ec72447ad8f5a28c40b781bb099a158449c86138766184a3d6c5611331184e1e984650a1e134c7da42eb876603720b7c0eb0f5a0ecc30982eb02de2d7c547892308e625f25afc2eb124e1eb418b84650a1e184c1d98df094873f441f4497d862e37c2473c4eb099e0f6e1ed8f2c8f5b0bac5518a310c260bac3d648d588ca143c269811b0a0638ec2cf8b848f5b119428784d314fe249c2818e3b0b3e38fa0b7c4db04520c6405a816f09de23523abc91106be1d62375c2850681184e17589888c1700d430542eb85d6184c52183650f7d0bae3098a4306ca0bac3ab85110dd60ecc3b0846506a6134c08d85031c76167c0eb860100e21eb23b8cfe311cd1d9e2398df08aff0f4c232897c85d7184c52183650ea21dc41e984650c26290c1b2836106a61d5c28884d30dd60ecc18b876506763e3431582730af215fc28187670b3e0bac1f64a438eae144430988e189a62d7a3b5cbcb128d1d5e07582290dd60c5c3ab84ef09b605bc05a8fe70ed60ecc7fb8df1123d1dae114831709de136c0b780b513011d5e30986eb0ed623547fb8a43123623843ab84e106ca3d3a521c8d5062e0ecc6f88fd5094e12ac28782731ed1250677086008ed7184c3b588d584522f8a3b5c8d50ed60d944a046138ac228c452186129be3134c6f84a438a220c5c1d98f4909a6290c4cc4df1823625fc2814a438a063efc4bfc59f1c76075c0e88071095e411c1a047ad84e60d0a309c0eb0c2637c40918a31076615840ff8b4f200e0db405a8a43115a1eb44bf803d1885184e3098df19462136c2b08229062e13bc0b780b51535184e2b082290c2625fc5f1c0b5205125fe7dc897e8c27158411480d1043a08cc49c8a3313ba266430988c8970f0db45a74a21806a077a375c0eb0dd525f62138f868dd728c426886eb1fce3bdc2688919151625e47b78f7e8dd728c42688a2106ae1bac49b8fcf12fa265a375ca3114420d5c11480b51c520564268850f08ca1bac15e839f076e3a82510c229016a38a40ac8a1b12322a2c5108979023637c2518c561156215845528561127228c473585611e922e1c2698ea513322a6c28186071cb61f025c3cf491d4a08a405a83a91256266473e89dc946339ac2b08f4909a63a945f18a3111b6247428186071cb61d7a518c5611e92134c752850b0b2628c40e289991ece2772518c561156e15847358be31e92134c75286691c82142c2c88229133228cc54d811b146229e41da8b87014a412433a4b879e9238a40ac8b8711912f8e7b180b504522f8a7b1c0b50752403a7a4c47308ca24d2735c561151938fe269847302363d747b1901a9be3107c7358df0928311cc269894112fb046c80d494192fa25025c2c6010656075a510c47308ca24524c2ce2706610e261c485be8d4709f413d8a368ac315843518aa08ac303ac71f86a31e922884491898504522a3c08d847309a614145c28163139215846f84a318a1e28c27a4c6a31e92235c1e984650a1e134c8284f498d463d2408d8fa89e93134c7a48423116d4146282856b20a1414e211885ca0a31aa441c504d8b3e17ea7fdc0711c913b1e0de8ec69217046c48546a381d61a8a7dcc1191f7139f608d81bd1cf93ad62118eb49f3b3a143544f7986de2d3a7bbc43302b9242e7bc88dc8d4738fc7f38ffb0d4628ac48590509ec309ec52e4b87823606c40c34a31857e3d82351cffb1c7e28c482684d312163f9c351890f126e0afc2d0827304fa3fb448c46a389a6242c7f381b50d4629dc1858b870846231a351c4d31fce242c282856b07a63ddc08d86a90c0209cc44b86a31fda3e727bbc4d31fce25b415f85a11eee09cc7f68978a09b38fc7fd8a3112164132518c90b09a63f9c50c88ff143e28c415f85a11eee09cc7f68a1a9ff738fc7f38ffd1ff628ac828c92f13223fae0da8feaa09f3ff47f04bcf86b201ec2818e490c0e2f3a2b0c159038a086c1198560893706dc24d504b86ea0c0224dc4230935412615e84d30a0a15ac300827305e53e764bc8a8b1f3a108c4524ffba092134c7fe8e3f1fce4134825876111ba140c3038ffb120a18ac72d8918a09738fc7fe904909a63f9c825504d89a63f9c48f904b8a0e3c5e2f28f16a093134c47f8a3112be3dfc211887c9a6b026c69a504784e60fb2822c3d30891410e515892f1ed622fa735d0411cd538fe05a84d90452139c18f816f17c7071471f416f8a32)))) (q (q (ReplayFast.packedGroup 6 0x25c41de896f17be37c456380a91291176e26d8075102901e6050807109b2136c4099073130e25dc03c9065048e136456a820304a6076456c8ad10342136c26c89771506228c08c8acb024605dc06185310a6614bc06e8abd032e02940ac804f155a158c2ed8238a0cb13648344813a0ca204a839c4d901de41a61038ad4a0ab415483484d90ee6136c3d3832b0f721d34838c11920df11ac836c3ef0c6e164c80c8e20a0d31dd482a84db0f7641a43a4811920d711ac521506986ae1ecc03e80ed0e81411e2399046a0cf05a4408506589b20d7c03d80770fd106b60d6819f176d418e07b9061833e04d282fc46b20bb0f4470a4f9388ca3e4a586c4e116191c4e5418713153d291e1ad905c947f291c3898a3ea0bb0d8453e498789b20d6403d89869027136426d89770f4e01d44095059902601ec3f4505788262a1a82ad05520ae41641af841f0e95416e03e87cca0b3415c26c905510a201ec3a650578846415426c842d131e01ec3dc505589b2136c82a8423085a2a0a82ac4d909b6227420f88a2a0a30a6c21f504b8aca16fa7b1cf631be9412626d822f04d919be045866ea08f046c52148d591aa376a822cb670e0d410e0b282208bff004c2ff406b80d62d3a81cc119148540a62888502a03f40e41f74d8b85960e7a6b3c31f04dd316e6b38c5b1899359e6b38149028a35ca6b3cd67029e362a80bc01b002608a4806501589b6145c1d2853aa01f14d429c81969f6b0ecc7da48cd91da233408c882e9e370c5c5a7833b006638ba1eacb6307560dac035c0330675003623c8169043e086c265806b1e360eea002c17f001a00142ce8e970a3a1a6c090846b07aa09d470a500780c201941ce500387660d026b0cd611af636ac0a18d929ac335840a881471b0935866b6814b1ac13fee26a8506955314f41bc83f291833fec55488bd082623027ffc115022e263a7fdc42d083e106445c48cb9196251408a88e49197046408b88ca9553108c20e8aa8996f052465b4ff78a223922585c10516153f8e5f2816c9fbf24c40424fd9804201027eac0111fa908460e182109fab006414849378036006449b4fd3845e11e449a4fd1859619ba7ddc35f1f75290e7e884a114853f467e984f4825300d409448339066108c4844f2d8a7a3cb27e7c4e720953f0e03b833284e313241d0827105a12446488875906ae1d527dec917124a0d643af491186ca0d7c4884fb98a2a11dc55c4fb5863a0cea77dc3d30ad615cc77d83e896132c24223437d8a7a0df41f94fa9821604fa7c6c4050c7901fe011807e9f0f05dc02745a188da16827c2c0b5099a08727c1ce3d01913dfe114821c9ee711541684f6f80fa3a027b4c3651a753ae61ab8eb883c3070c11a81e09df73bec0898f6382b2064a573cae702d23eda573c47915cd3cb62738f2c8c031194300475787521d5a77dc46520890b5e22a82d69d7f119475f46a1844e1a82762c3a31d892e4e1d28b929dbf135c77d4eb389a23aca17ac1451dbd0bce17a853505e53d260c18f48830b2b7475741838a36060c0c28fde9e93141c28185e51c763f641274e9b89a63a6a5fcc4d317f13cb61b983f29e4f01f47574f059ca2391671e8eae961b2c3427a4d3b80ea3a32687c31100ee0cbc7228e5098df343c637809b1a753bde04b81f496af13345ab4ee186220cc25f1c3b317c600724eec9dd1465061e0ad81869d9b034c762c3bd16392e965d284489d4f05e41244ea18a26143c5054e7d8a22144c4fe4aeb89d62baa735c235128d38fe18f8ec480a306c40ab402b805601426f8c92b0405369e131801c84df09bc1674d9198de369c0a48d908e43135c39049dd941a08d44ee4c5385a20e825f1c0810162401a5e5c4ed1576133a5c2c47503192d7e432886f046a21f24bec115155904964be8c43024a35825a1c11508bd2aee0e38b4292370c7c48d497d957625f25a1c1c900392b7e05983a09577053c0a18c52951f31cc6d581491b25295627783230392133a518c3b3063a0074040833c937326e480b90148ddb135c37649b994b22a341aa8aa492fb36140928c5e926f073c1324935875e3a7a498c06300ca133a3dec7bd1b0a053462f43c589aa0f1248dc3a9073523562808dc48f7b052c0aa8c528c9f06dc32747ad88f214541d78e248f2b08bc0cb477182363e923b5cf0503a11d5e05a83a08e3324c408d89928c030f4c223457f82363dca2b0c4e50a7a0df4175c43307e5072e076809282df0ecc19e41119d9a37e2049c0931542024c5578111099a05bc04985610766072c1a98f27169e0cec0418770839704440e2860082230bac2bf83b31ffa05bc04985190396204418b868b02221c641a98f2706760a0c14590028e33143c2688991125e22fc2858abb022a3e120e5c2eb07663ff40b7850f01260c5c30083650ef6072c3b74601812618040b742eb82de024c1758991150a3e0c3dd46018a1e24bc2348fbc8aff05bc049857f0a1e1802309c3650f75180626890428ac305bc04985610aff11a4497456185d613444c8892f2036045445f42eb86ae0d943d141cb837a2a3c7f1416f81261584558409381262a8c049816f039a072c0dd84cd05d60ecc3d6871906a60cf419d8071010609cc5af86010eb200741b3828312050bae2bf82eb012605bc0e2861305d628c404987568c27119428788d51f86) (q (ReplayFast.packedGroup 6 0x3982861c4d509ae212a448c46b11214306117822b01e542ee11590bb077a08bc079430588720c1285fc46514ed42ee29c846d217542f62998525021207e285dc31f073642ec2358463155d42ee1658fe988d629ba722ce451fd142e65ea87818f021fcc03d87328f0301f403a87808ccb19941a850b7821207d285ac22b040d42ce23584630f6d42c6235879ca15f0ef41e65007a00e357a856c6551d892d260528b488977130425d84c7099a325a813c46f204d3e262388f88a153423c85440678392019a79ec4db1e790036113800c830f11a40c34ecd875e3b32375c3b10dd53f4e28a8fd28253041c09450458042010a592c3a516490f5618b83d4a077119481d501b89ae406a7a9c4d51ea540f6234903c9e4711c479146b988e61ae2798c3b31e6138fe28b8e3e9f83071c7e044b9875212e2807c123024e040c80745e38062178a6afc085010e00cc5c940d780c2035c6af43db810602041ed4fa789f21964317865b09a21cec7d390369d7709f41ab904495af13442818ad70b3e128475d4ae395c613e2855c36f212542a604990a788f63822852c3b30b1d3b2e56b84f3094e3b2a851c4331d55300e26a8c029967135465950a188f62c5a84cc07d0665385e70b828e956f046c5d141c182361ac208fc3e91d0a4262039ca9b015220a201dcab509022ada002c14301ee00ec0bf8029008a16740028e970a3a12f4074869b023e070423680731c911ff623587fc9c0b11e4702509f89b2139c6b384cea13b0f641ee8174a13712241c24fa387620cea32ec0d904b203ca311c0330c4516ee18c851709b62d8c1b583bd1d8a19741ea806104c616ec7338665038a3e8c5c643f7883a0fda84cc1bf03a91bc62c986f09ee33dc42fd509782323dc43544ae9996e07d222cc0a9046a39445748210888f0de422c4111857e0444223509586de393259ec4d51679424e18b8b4f0676424601982610521423e23b8e089d8313844f2c4d113c9388608c846b09aa14142818e210ad638ec1958ec10d51422608c9088a11b0c7c5a3508989ae1414285856b0b264222845c473023618bc2e09089901e0fa2843cd6b09923f425e7c4d7179d4216210841f14b13b4e00a83e30be23b4a3b5c1bf0ed519be18c82cb0cde0d0269fcc7905ba31da440cca31a7d21fe43f88811121220e0198ee305252206440887f04ee220a43fc87f11013b262a08ec8a06f140c25383e6864309f481b406580ca0c82841c47108ce2aba5a2cb451ca1420603080ba9f4b04642138fa49e733eac4b14885910a104c20d8882910b221421088b894a33ce45284ef388ee3bca83fc01b02d941f60b482270331383626b8e0c80cf24ac408823d00ce2fa40fc507b84fa3ca2792c28d1e4941e62538e02a0ef01d40c250758946127c59e5073894a128454a89811f3b22bc08c8f9d03a133062358ad8997700f46394cb380ee2cf200ac019002a02123f2c07700f61f920bdc17b198232cc0bc8cba99b334e4686809b18d931be637907319b202846185073813e027460e506987b210d2326c53f04b91266235841307a2126432683e69a7706f469d503980fa3b5c1994f5b88ea01347ad4fbd88f2064a7bec119116d3bb623c816907753b6671c82851b4700741f0816b1ad70b2c31c4c9d88ee11ec04942f987660a3417c426d8452146426d826c993711ec74c417b82f6368c0be8d7282f705fc0bd8d6a99330bcc23d8e31074e0bea649c2610039088e6498c99092e124464d8c9d07fe088a6c1c027054e010a6afc38f017515260a280f7004a010c09085490abd33e624088c6996f042c09e440d88f2066a111c49109123272084c409081a133a071c0e30212088a65ac1490085325e5f2817488ab0f6422a840e8b37166c02141378b3604da487c47308e2243a53ec35f06ca29f2608c155029e360a488c9d5145608d450348d39bee27523ecc9111f791f5e62d87a88eab13bc1a8472f8e5e1d543ec807b0fad1d5603a807711a51cbe3aa872f00fa1d42603c3b505e12f365e68d18980b301468f82df1931301617082db192d1d1603d89668e5b1d143a4807d0e592f1626c81ff17892a3e5478c11180e052c6024c11829a055465a4a8f998232dc60847bd8f7a2a3a62dcafd1efa1faa4a1c94311c6046c4e24b3f82261a821c3c311167e0e1a613ced918b6309c0a48cf898b73bb40a58c1898a3316c6288d5f2072316c6288d5f188141964df89fb046a286a82ac847106221d2820c4e706de0fca628cc5b02a2054c0a38c50a073052c61f500d8a2627aa79ec3171e79401618583c89f9301f47244fab80ea1cea776c14d02aa33ca767c4d31d9d382e23d8e0a9be3026c6834d5f829a05540a98d5e97df143c233850695b3109c81c4ac7844e2b1c0b2900c958f007405b9004839b07345dc4ac584fa3afa0c6c473031a41041f64a83950625da398c77700fa1cc255ec41f0832262a541c27d12d5261e77684af07d5260e2388a4292df208c08c87d491af13845f78f64909b21344c1811711ad187601a861d0525204e7e48fab1241203e25781d08bb7045c4694079a0aa01e41af83650142136426d8ad5040e176c0778a7e8fc702d449545dba0aa028404e8ac515aa0d4c03c835f06ca14c429384db0bb61f8c03a83cd12e11f8e298852709b60f3440745db89b2081c26d85db0fc6) (ReplayFast.packedGroup 6 0x8d40e18ba880070b4c33282271cfa06841718a0d09c2000c4aa81bd1c9e39240ff842b13d507fe315803680070e241698227045e0684115800305c62834332872105fa021c0ff42fd89c239f4735906513fa1fe40de83111d02393c7e485bf09660f9448841ff8342089c171822b000608fc0ff8d0685c7089c117807116c60e1a169c003044e08bc33282d313410b5e249824885a7270c3f889471e0a01c45b182e280bf070c2e085d103a6084403880a916c6017a0d0c00304562f220b9c2fd02e5058660f809f19b5017e53d807d1301015e2368fe88007000c1c4805706a6199411785390a5a058402f81a1079a0edc1698741102a0d7c41442d385a61ebc3d484dd0ee90b4e169835f1536152c4cc42d392f20e2c53d41a1845e398202fc3d516c602140e4805f00e2144c0d0877513321fac4c084d106ce258c5a2862b049711b44b641a196c601c475785c70aea06843a08e510f5d068675784d7062e144c27781a110520d9c402862b101a11b470e41a18b8217942c986630b8e15d4728824b153641cc11984f5217a106454b416180ae0d4c11785330a4a0584332822f0a5a14e402b8353079a0edc0018389034225e442987eb1302316c0db8e511e96093a0d0c1a10fae1d043d784dd0f51068679684110a26068416987d51c42208a169d077036e152c45741a194f6116440a40038cca089c2928533045e015c1a980031cfa3cb40b0841112aa21bc4fd8e21140d0586796831707aa2d8c781801505722aec71140a7883e3cda01bc46b08da27b2001d0b509de08bc299852500060c5c1ea8b63002a021455d805f216e2ba2001c52d0a7208ac117805706a60f341138665017a14dc0bb80870dfa029c6718c1d006e343415682411a0e088c67f80e1034200840018d0b05a6110416b818f19fa05842d5855b00820d3c63742d799fe064416b84911a251bf639987f306be1fda1c4c5250456089c1c487630dfa1ce4117866516c601c44f481d30b8e15d44008e51143d1ce60dd81bd037e1a2c4cd46fd8dfa0e2402b83531e06099c3b185250a6608ac113822f0cca1ce41398e7d16c601c40bb829f0c561e0471687891402279a3c4c1bf08da39223c0c4d70f0206fc7578e490b8e1e242ba8e510ff91e2650e90731c9d1e064f0905f13c51bf61c4805706a63c0c1e787630a4a14cc1158227045e199439c827316c605dc1ec8e7d00e21bf44f08a27037e118c72446fd89ae01c423585050a1615ac2c983e7083e1bf23b1c22b12bd1ce67818b6307aa0c5c3fa8f2c8dcb11ac844438980ae0d4c1c48f828a9702a403e8e4487131994117822704560edc50f838913be25643fd878908b302a403a8458871320041888c5b13d2257c054838889bb02a4188838987123aba1c5c0a908b10e1e3c0895485c7251c11bc7f100fa26fa053c0a70f021d8a001c2dd0005029e03a80771291015e39c85390a5a0f3433282271cfa08bc05e83b700ae137439c822b0a661494296853702ee090411b86e50f0a27f403a8459014e0e2c5b18d21184a332c1118d0313f600840d0831119660e1c171800385fa000a1c5c4dd0cca089c29b852d0a4a14cc115822f0e72015c11b878500ea09040438015062e2e6c1ea80851c5e005c031854b0b26198c3d38df7071628323d3c9a109de1a2c0fc84090279162615080428a9709cc1158227048214942968e8103ae268408984ef0d1607e40c8909d1f1a282414f90410c5628345038f5113e51166064858d0b1238ec7208ff8846f090473e80bd046e287c3c580a900ea1e9a11bc1bf046e021c8628d2104463c1453d8e4920720b8c1398e1314c108de18b8b9b07aa2d8c04280711c5e018c11b8d5501522bf454d838b89ce3cb472384ce846f2d8c0388317173606fc11a8f05138613bc0fc8f8d20822a6c8398e8c80af137439c8665045e089c1158819076e02f44af89810eea25543678d0f015225e41ea8b63010a01c471782411ab6015c22c8e511a5235446aa8589034208dc720854b05fa0e2a40cc7391f05137611787eb0a5a14942998227045e199439c88190ff206fc59b8815062e2e6c1ea8b6300e202140e980630b26198c26e84cf1c8e410441484f91d1a137c412829b100a10944114e4787f618f226ec4dd09ce391c4144b3798b63b5a3fac015057202140318e228e730dac1b98665045e089c39c87f5166e01f45ea87c1141a343c54d4b37a18a27ec7828a7a95fb092c2f285e70b82196c59b47f592f225544c08d0f0ee91ce611787eb06e608bc1b58665044e1ce440a47e588561b7a39ccafd102e1ce43fa90730fca3a2257ecafd21721fda57eced715fa1cfa76bced71ca92bf657e8bd49f0714e429683cc8ccb430411390ad045e1994730c7730fae01dc03a89788ee71d043f5807b102919963b990c121a60d4c3328227215a1c8485d8e610e761dd2730d0ad0e7625544bc851320ea3eea3d3cf831d5d1dce1178665044e430485690bb1cc11cfe39f905900ee01d44bb473f8f4e1cfc03e8772a1a714b429c90af218142b68568b629cd739ac4aa50d18a2608d42ec4e61905226645068a8d0a263982867cad910dd433646481b7146542de2998525216d432e11a8210a193107c5214665845e089c86084e7063e3b141de83730cc9431e2658ae8a07706fc08c903aa18b01d43eb4e6180fa))) (q (q (ReplayFast.packedGroup 6 0x2f0c7a74b618a1e2aba501c50f14052d1e21688be95cf089c5734b1184063742580cfad16c52bee1398a5386d63c0a525c3ab16212916527896308d62b644444a3d80fa393a51cc4d31c29283e1a9827300e22d52485c27300e23fca482c0750421239e18b88e6900b0f3c7a0479788da11ac51c476596c2303c16d82e118191d5e06080dc8e773d94089894a873f08bc1cf47358cce0372383c6350e691a260898ba28c6b01f403b87648b8709f43c641cba142423c0e5450d80ea170a25cc4230dc9128e23d8f0e879b09f448584a1094618d479443cb9f121c1a1dcc22d076a3ee21cfc47b03310de62358efa843f11ac4f2421984fa213210acde31bb20e0c6ac418d844e087a05bc1691f6e3bb2006c511148a063418c850f14ae40340068fd1016e3b641468e38801b1444522818d201a28f410c8a4b06160de40068e1b15f60e7a006ca3d042a143c52b900d001a2014482804d16010e7e527908514b21444522818d074a0c64806851b1c363ec44b183531f4d0de610c8a3d14960c2c5278511148a06341d2831907363ec41b79085087e2fd210cc511148a0ef42888a45031a0e9418c900d0a360e6c3448fb1100a0d4c1bc87971e7229620c6c511148a0c7c520818d149e0f341cf900d0a1e295c10a8511148a0b2c1e5800d120a20141db83b90a1a12ac28d84a704320f64529841312c601f408d8e8703a908667e884d9059618e4779821909ca12221e5c2291f0a1d5a1dcca4b093e29644dc90851c6d0e7e2878a570a224234522418d8a2229141de8511148a143c52b8a4f031a0b2c23b8e171c710636520850f14ae1444522900d094e28f413e83b90a7a1cec1cf8225044e2014507890512c606d4026811b03190ee651e849f094e29648428bd120f508562878a570a2229148068b4706320854176c3b9042e3f4210ac511148a2d1c1d28319042a292c1e5850f14ae403451e830b06de3ec45be833b1c360e84038803304e6201405280b703b60bb425c4b47842a143c52b8511148a40341e683a705960ee410b8e00877311dc1658d6b07720f642444afb86de3ec225cceed12090f365278a41149628f414784b8842b144452283bd0a2229141d183cb0a7a08541bc83cc842b144452283cb201a1cec10a8ec48e7729048068511148a14f42878a57073e20141d184d90a1a3a7c5e48479147a293c147890504fa013457d43cb94b20f2c39d8a4b06ca1e5a39dc73b0a220ef4522473b87960d4c2878a570a22291439d89b906322c945a38fb08e770f2c1a98511148a40341d1873b1eaa29043448d5f16f91cee1e58a590b5f0d7c3cb43cb94b20f2c52589630b5e0edc39d8a41149e144452283a50632296428d90851f4d1cee24f8eb88b5f258c52c8511148a403428d8b9b12c60f2c52c850f14ae1444522900d17aa01f4402839f04ae150a1e5ca59183e258c2d78a410a22291428d873b00e20f2c5be4c1f94b21444522900d0a36258c2d78b9b94821a244028fab0f2d16be5ea807b0f2d12e61858b9a873f0e7c25c84510b5d2d661148b5898170a447e880b71b452f660ed84ce97930e9c2fa4b9b84fa2f622d6c4790a75069e1428fa282fb00a40be80f9009e16b40d34b619a7e302a5aec1bd00e2393a5a9c4a91e7d2d162338e62966f050c5674b1f88f60b42586c25303f12bf61af807709812b5e28889e494f733cc60d814519cd29867258f40943f0e945b04a1d9a6a340a504cc2d028630aa500c0a1013e335a4fec481204d27ae1148f0093d339d42ab8cb493cf0e0416749e1846a3a9c6fa499b8c5e170440786a885a706f41694959837a3fda4a5c22f129311ec0cd488788d6104c443424d9e320932310c6211fb1242e2388eba910f0f44708457187a215c2440c14f18b121ee1e8841307cd090e01980dc843f05a45a5821f038a090a426c4d316a5086626782191fc520666b685011ae120567a981d3095612c458f42dd85ba16a2409c1910006103458a47fd902621323fdc48d092e36ea3facdcd1ba612446d540a7814e3cd479b8423110d1fce001819a8faf01140258cac864b0c9c192801c8f5f328c4408ca505c235123d3c47b1c251e2642081b510f51e061d1853d215d1dce288905e834b144c506415f81f606940af47638ec6319c2488c8a8ec712342478c6287eb11e41f0816707e91d066f88c688e73010c822802304451cce11381690bbd1c1626b807d1e1518ce26d86328dfb242c4298665822e046446e45cd863e0d422d5cde9091e36d22aaca8d06b22a92260c27d1eae41ea207c4c10996103a23ac55514da11d4496455588e611c448645378232108c3b544dd88464222259c7050c6d124e7138e5488b30d6468743e58a22144c4a5438b89a611ac68a438989a63e4a17ec1b709a611ac7f042d788d6140a169c4e11c9d08462688b5c83872aec00e83e10d15000e115822f000603ca0d0c42508e22b5a039c353169e26e202fc4630dbd000e332822f07120684169800300e601c45b182d70ee601c45b18211046a070c02f807d0b9a179432c8eb31149084611a87eb130202a42aa821085af01c45b1873e80e70b4c1c48003046a070c0d08665045e0b5c4cc81d30b7e3a74039821085af0b4c1c480030cca089c73e822f09a207fc17182350fd6260405482110b2a174428585e505ad0b8e11a8b0c83ff) (ReplayFast.packedGroup 6 0x22d43a683591145225623188aa847711bc601892108d60d5c489415f84763a540af435180da2f7c1a847d38fa62254026884091fb06dc47e4649820a1922656c46d14c523f60d988fc912311b44484c9788de11ac41d48eb8a22144c4754c91891e061a490c46b12411b8623186e0950f4134281470786121c1a2f7c4d30bdd0fb628485050afa15ac1f684ad07a20cc45434c858bfe09941f1479b8516287a3c6c79b0f1931fe2508bc898a711ac6294c4ba196312c6fa4c5388de23b2490c46f124119be139866e9897056405290869537144454d4c3589a64172601c46f08d624b25c2c3b10be9170e3c785c30f252a26237846b0eb5291e24f8eca86f3104c1bc4a3f8a2e3b6a33bcec10ced288e1ef907f170908d64ff8a23046a2732389ca3f148e1c4a533ca891515270e28889c2879b107c1e6463982da18e23c8ca670f212fbe6a28dc2922b11b42358a6c885710ac48a4bd588da42c22fac5150be92f3628b8cac9793134c7a34b85859218e25c0c35f0f652d762408aaa8aab15543e04b498a22300a592c513140d2c06237846d08d6242257cd00b09e92ace0c8819b08f2325a52bc43f014e295a3a0c7411a6d2a061b58a5304c22f52524c43f1491295e1bf89b91ba12926053820a947b0d1c7a68b24947701345c24a27828a366a456c8ad118928761c18c84935726ac61a405b991631fc6478c3d00b632124f0cc05179a345a4ebc14919a926f628a83d91e7926d660b8143183126b61868309111d1e4651d830b14911e363c6830b0f2126ae6a482a71a851e6e18683090f35245621087b891df0eac712488191023b9462581491ae122066c488811ac90a4e0198292917722ec0a48a1c917733dc04d8d308ec71d8c648486b90d622ec15782a518d522ee63982a71b8d16ae2d58def1b7212446f348ad912a0afc4564879827a07d2435cdcd18da0aac6e2486387563cb415c8fc68983104c1e884c08a9f0c642a782630741207678e82108cef3e044dd460189ea196432d862f1bc109c61d480b504e116ee31585bb14a506a60de8a3c801f2dec30086770352003a3bec2350b9d0f1e1e38b490191153e18c8c5280bf017c2a7881d0efa0d9c1af8365135626f44e4862b14a60a6c4da827313ae3d444e8481d8a9e1efc2a7805f06be2a2c431805f06ca0d9c2a7881d14ae294c139862b053629dc5598f51155d20762708b4709ea19642e08bc91039218e02f835f0a9e2a2c02f854f09c20d4c5a3831707660cf45ae89968a9f153c431877e8ed311943b448638a9e017c1af89bf00be0d941b3854f168e218c4d68a5304e61344315829b201613d47cb865917de26ca431c50f138a26a423289e509be0a6c4e347698a1e27923aecb7d0f551cee28784651d81153e5a3850f08c63b021f5c76906ae1db202fc05f0a9e1df44cb83eb204226f21f5c05f0a9e2d1c43184f90cb218bc4e88ad9023211c45c08af9136a12bc03883eb04e63c4a2a7c05f0f7e153c02f8b4709c213cc32c85c1122a265a2a7c73b10f22d1c27084f30cc6166432b85cb0cb217442e0805f132e3b1c2a788bb0eba3f94450454f9eca2d1c435854f1fca23ba435c83f13c221aa45dcb4709c213cc32c85c100be265c39d8b0101251cee02f873b132d22ae23588ba8e772d1c27084f30cb2170402f873b1c2e2aba39dcb4709c213cc32c85c10e76017c7638a271e760ecc32d84d1117640a445583191f4d289e5408e17114121e602f8879168e138427986590b82289c4cb8e1782323d92708c4d108c6408a2a7c4e11eca153c0a190109be30dac6e8405f968e143c02f4da79ffa3b02467c6411b4e326a418c83120aa045c4674ddb80f63a3a48ac8271d061efa3aec75d1d8e24523f0c30d120d1c1e1868a628c6b18d438387e097933a0c4cb43cd86ae0f320e5c3b503952d6628b8bc88f030dcc3c0487b893e376a3ebc46b10f5089e1d48b58816f089c05b46eb808e1f5a19ac31b0dd5036e06d8335010d37a626b8d149bc7135c7a4464d83f619326f0c4d3206d2bc628c8af0864311c41904b0988c62c22088c4670221376e28d90789a77138469d466f874e19ba6ecc4d71ee901fe050807e9b77144c73d48ef846a23ba3f7c77b00ea1fba6d5cddb1b6612446f0479984f609e43cc4da3968e27926adc35b06ce1ea23fdcb4709f21964317865b09a21b7c81b8a028b571fec2d54d598a5214b40c9463388c218cc79d4d55857e1682525c541149535460de8d129a8b34dc04f8c68850f0a1c17d4d3f89c2137c4e74d35856e0d42694c5130a1e21aa66dca8506be1eea53eca7d19b5292e1de8a4a9a2701f47154d0f96c600545ea4d0b88f618ca473c4db11cd341e27081bd00f60d7c7464d038fce275267fc36706b61e8a2a2c3af0a821512538c46308da29c212ac50f118d0946128825499fb163c1b683a5205d33ce04b81f899c7144c4fd4c6f89de0c5c6374cdb8f620d5c3d14cd7850628c2665c4710a0d32b61d1853a9407144c5014b5796ae32da44dd05b11353296411892f009a29ba651c31706da0cfa637c4db099e148c19e4c6789b6145c18c84ce98b701ac00e431d89b60c745e54c2d873614c42674c1f869207ba5eac3d517a9303e1ea836b17ab0a447814b47883e2d1a0f9c1c5047a07cc49541c38a2a070a140c28105e12f4623690289737)) (q (ReplayFast.packedGroup 6 0x6a216bc4e109ea196c269895f08d60b5c46e80b72052260216bc4f50cbe154432c862f08ee409c2de847f074e0b2c779866d05e108de10f84b500be21244a3904711d211ac05b89c310aa08da10fc4b500be212417682d70dae0b4c37a821f05c619bc1c3421f89c213d432c85c11ede087c33789de8deb12d427084f50cb2174446b81131092017c23b88010ff2000c7b146d785ae0bb425a805f10921b5c32c841509ea13e43f889d9093e12941a9846b1f92000c52189bf022626f477a8fbd021e018c0e746d787162682336c27310090b5e25a805f10921b5c27a86590cb61744336895f0dea39f426982d68cdb1b5c27a8659071624ea176c4b505da411c47488ff05c623ca176c4b50cda13d432c805f1092251c39d846b05d91cee2e8895f0deb312c4aa466d89c223ac36b45bd89ea19648238e9b0a22260225ac41f0b7a12d4232850f17b221241d884650cd916f62de84b50dea1fc41e984e108ca25bc70146f58e761bd22dec4b50dae1da225ac8490fbe11ec3bf84db076216f44cb88271fae276c0de84b51d921efa25ac4db13b606f47eb8a0b096a1efe5518f690f7d12d61158e25124212d40548a988b7b1dfc3ef88490762291c53780b708d62b6448f85bc94df1f7c3bf8849148e19be23583b10b7a18043378e7c948f212426986d709ea11ac32c8d1512aa02dc5fe89808eff1dfc2358e408eff1f7c4cb8849148e1dfa3efc7df14de0f1e23583c694df265c42484d311ba387423786590a0e180428882731c7226023efc7df11ba11cc7d98aec8fbf411c0d4c8e9123206a43ef477f8dae255410fc513043d1bd64df86f506be1dfa475d04711d10bb6269850717f20f9408d88ea816f0b2c77680b709920bb2523c1691759283e32c85f789a617da48fc511115d212620f884906ee044c835484991c221241bb811304962bb2424c4271091238620f88e08bc30d0401885e091c311c41bb811315d90dde470837714dd23861bb88e108da2d1c1088823121701d43dd48fd885a21a2470c37713211fae0018230866309f4198466d8a1e16f636f8601121608421bbc37708d6162e731896c80a7014c33685bc8317045c0c5437791fa2d1c3d18377168e11c4108860100e209cc50f83c70d423f9c47043c78c0209cc1088071143e411c48f885486ef11c43f5860104e609e44b1837713ca137c14d899486ef144424f898109ea0e9418c8b93143e1964330837706a601c42c58581078e26223d1cb470f462d1c2388ad9141d23f652388fc94ef0f645e54a4788e22b645a38601042209cc0388a47143e39f4470c8e10dbd291e2388b47141f180413e88a491fb2d1c23889550f46144c26886010a161b7c3f582730b0a0d4c5c98b55130201c472848e186a62d5242ac6010dbe283c10847a388e2387a3ccc47104fa180626886010942127c70a41a186c211c40d08279148d1e4e3ce87a304ee1e4a2e1c7990b8520761b58d0e8423084424f84ab1c9d20363338b1c8a9f0e942a7431b89b62e120d3c31b034d1eb618b8cfc8ee7134c3b946f18a2e30b233bc513109914de23585368ccb0e948038b7c8c2719dc36f44f38232235a190c1bd037e215203ccb47064201e447e84f3112e095445b90830f5a1b7a279c4f315b2420c85f44f394de2d8455090830c250c8607784f300f223f4190846b15b2095440e432189e601e447e8665112e1f5445288c700fa2b1419086f10c6d1996332880d14ba29dc03e83d308ca3e92279c07911fa29bc5b09083103a13cc47e407980f238dc47e846b1c5e2b6445b8d310f5b0d943a7466588e22b6203cce3711fa19944828e451c961eb423590cf1cc6144c56c88a504fa238403c8d369c97391433289051c6e23f42358e4b1cc72b6444b4e4b9c96144c0df8ad90faa3f244524e4b90de0e1c4fd811904fa3c1a722c665120a38dc47e80ef20ce015c720cad910ca1f540d488a49c6f199471b8aa100ae1a8450385130c27184c36f4e3791fa199402b8e2f140e144c0df8905150a3f2436f8e49104601e43d64e2f8d421992713c2cf1dd9388e2388f98994b3cec4f248fd9322214c4b68427194a03bc47e4e1f92f209f43ba835f15c523f64c8896d10a6109c47e8ca593121dd463fc36509f22bee3308581200923f64b687eb1322214c213866518fe265c3ba88fd12f22bec1c44c7f8fd625b44c8877511fa25e4482c4db0a2a11e44774665920a19945808b47208e2b644214aed90f631fc4f24665920a2d1c429866510f62c042688e1f10f60fa42508e68920b2c044c888bf125e045457680ef120913ce54287bb19b613ca576caa10c26406a482cca5104624bc4c888bf022a2c045a38aed120a1eea710ce851dd5387627a90470dad290613e827914810976116820304b9386e5e386de9bdf1bd44c84d8996e62e240a28ae0947f08b451f4ae9812e2ba248fc511123d359626484c3218d356e1d9801101061d5a279c07b09e5352614e801c969f2d3c6a2c015053d05d611e81748edb40243b64d438a86412237ac07d09e73af437a84f2835313840d44d3784223d4c7e5498580fa26147b74d318dbe345e289886e846f08dc1084bd98dae27925c0c50f14ed2bf61ab8b808b5f356c2d78a40924315045e648fd95fa0d7c25083ca916b14545ec48ab829a36220ccc16703311e2647e87888e9b) (ReplayFast.packedGroup 6 0x31d40a48dac89bb11ac08c84dd09561ac2337c75b0cde1c84378846b15d91d6e37e866e8e9b09cc300466f8de21c843a3866f0246081c6b688310e96093c2f285e70b82196c27a84a518be02840e989908e971d6c3b781150e9519be3a386f10e4213e433185990cde093c418466f8e8e048c3374749875a0ebc1bb4721968e1bc60918789072619be1038d6c8cd730dc6a581491a9918ee62c893b1919160e20984190f71028e2c180a28c6b2eec32945dd9b0a363c24884971b2a364c1ff84888ae3134c5cb44df966a2cc429d44b581ba05645664451816a0632192c32515be0072193c0b3064e3f42171c2e30125113e31a878f100601d44b044158f96212c03a8748830338ec2f581d70302093a1f5c529045e066a1ccc4d510290e462448ae6871f01d44028e82847b10dc4608dd28473366c6da8149190d07ce3d0830b0f6507c6269884882d71dfc4c7406d89be15c420a4013802618ea033c1f3168e0894036806720ce193421b812300f205ac5b98d7b04b617d20b5c4ef00ce07cc833812300f219340368437047208942fa881102d604f412d81f0847307cc5a3881102d601b409e823d03b22f4c5c481ab047217747518d891e1908e65a3823d17a6082412381d9047107ce03690670c9a07cc460843702460e4c5b941f3902205ac0e2806d027a0564833892b047a193428a84ef03f20e3c5ef81f308ee113c460868b07d507ce112881102d601b409e8ff500ce14540f9438f844a20440b581c500da04f47fa80670a2a38fc22781f384b614ea036c06720ce19341cc806d09b6048c075838e80db419c036839100ce089409180790bea13b412d80eb03e501b6326806d063b0a6c053406d847a24ac1cc839107b213b4408816b038a193428a80eb17be02ec840806d03f2004400c84cf063a14bc39f866b08022cc21f5c0ef153611d439084b50e9a1f641f58450896b2a6c23a872111920fac228892d122e2434791891c88a306cc6fe43eb94823ffc7df88da87332044228839107b213b403381c520ce24ac28a83990a4e133c075806c873324ac112864d0a7603ac09184db210203c41cc8b4707d6398458743eb8732136c3ed86fd096a37bc54243998246136c39f83ea87230f6427681c520ce24ac32685150fc6319c1c882cb0732133c09183770e7e021c1f5cb0f07271bf45204391863e13b40e283d918ce1f8c03390670c9a14542678123071f021c29782f706ee1cfc5878b19157e088c0a787d280cf24ac0e28067071e0e441c983eb09da0f6437843eb8a62419c03387e3074a08942958b590c9a10dc4608123010e0ddc39f8cf116660fac5204067925603544958531017601b400880190cde13bc0334a41917a3ffc49648ad80f222b2505c46f205923e61d990aa90eb170430281d309623e420d1c46902b62e947574187836604540c381a316851d1e3a38875036623e2118c0d9046116be52985ae8aab07f42748206896b12d42aa49df833e050c786400581ee050c002819f0265276e2088fce93b303dc002814320c1270e42f8e5d115120c6418905512b6045447c49a192263dec4b94993806a066a4b8c2f100bd25be26d8b390cdd167e2358a8685cb2d34171411187a6118c6fc81110c32186c2cf856f1e821234172437989020de24a8c4d71e150fde1fb904b1d010d361a6834b020917fe2ff8bb08ea706cc0db875285eb028417a809f19a923d60db81b311e905860b080a1013a30ca49dc14b18c909be137909a8fc30c243f0491f892e373a182cca706091d1e0db81b510751d0e3a181b50e8d23ce2778abb15d20072475c13d07d923a628b83a709450fb627783ec80df072403748558a222a52424c4d509ae25ca413c4d31995201671e80ce900301f445147f99492342a2edc1190bb51d7e5ff84ad14711d464cb81190ea10f1e26681c7039201ac19e83c701091d464cb811b107d1c6627484d916ae07ba36bc6d70e8604643a845038fba01d43af43eb89a611ac281859f07d61c643eb8fbf15050fb60e48ef687d711ac26983eb07da415c13e8a728fe33d642fd464d847a089432642d59daa0b520bac1970336040c0ba47df86da1efc1e342438766020c12190028f7f020c14590028f37020c3cd47a796722f8a1a1c1a714620a3404183428c5318a4148833e8eff104c4c9411f87a2047a3b6c3df053d0cb625384a9001a0cb42108a608ed329e413e8a8c8eb329047b0473b97ca064a1f5c4d30a0a15ac5d183eb13251bd623b82cb21351b5e08d903e87d7134c1f5466f8a2a29da336c165202d16b628a85ac85130a243d341f1847a07c21e3ccd71f690bb61da89508403080407681a88403107c178805f08ee14540d484f104020bb41e38d4314ad16f61658c9a85db0bc427885bd08d60804176843f1c350bb631582ec8b7b0bb40d483b506a618ac77a8a450c8601c41b3836104e61db4784875885db11ac17884f105da13e432c820109a616f4283837f178516f627c865909a6141c5e182bb178d12d657e901287d7140c7e28bc8878f11ec1da819d1296059c093828905f50e1e16b85e285e303ac0d442ed89e21f6482383eb06be0d944b842e38a2a0ed41658d8b016a04aa16bc01b158508de09180788353107c0d4421f866a0c6450f8f25181506a625a805f1092087c11b82d7208e235c08986a1078e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc2029c03d04f61ddc70b85c50ad6245c35440139c9a325414b84e70a7e0574029831701d602ec15c8fc7017a14e429a862b172600541678013027e16cc19482a109e2094c73388810336035c2f3811f02e6234408b896682e7046408a8908823f19ac08f8c2b188e312461f81731889047e04f8d2b029234b206bc3690dae183c2a3866b1cf215740ca8c2b1fb2327a05ec66701ae168a05dc53f02ba02e615c8b5480a703ac4d88e4d010e014c09189b480a703ac05d8e4d052e14fc4d8808703aa02e413780bd02ba104415089b502263d0c16b85ff0446014c14a811f19ee335460c809f0c41047e043812f023e11b414c8775127e251417a827d0292308214cc1d70b8a15ac5d18dbb133d047e49e89b3133a11ac08f4053844605dc10682d90946403c00f82991832304c0978052853337cc17a88bb013e275a137c1d5013102f626c8e4d192a139c29f815d010e02f412c82b9053208340ea89b50226048c18181cf04de192426785df08ae0bcc4f08a7484df3254043820d04b20c7c1a58e7d104a09bc5f08c9913c229c452d870512d109be264830f08f209bc378834d0eea25ec4a7897508b226221a6c351069a27da1a8c1d70b8e15f4197834d0f0a0d644ff434d9e0a2a5a181c4e709b2040c082834d063e177c5f08c9913c2202452d89ef12d2152c52f41d5802e3adc09f862c817b39bc05e80b9063e3adc7d4862c81773254075808713620a5c29f815d09ce393426c8519028207541a882b90532094c1c8862d10e602641fb80bb063e17341de88e9072e19244f081bb06050fde112821d037632640788f4d13c20c0e52d8969060629a21a8c123010e27020eace4d028203ac04389b1052e271c4a388170c5a0e4411285190a7e057420884e71c9a136415c81d5099a0c7c1a583510439075616b81130c9206ec0ea8c990b8a3cec7a6856b13c22e8c53583f71365271e09189c19c9a26d60a0862c928f021c7268141128e205c1c84947932e120c2408cfb025e251a4d8c0eb00e226a45aa8e6093530a5c29f82b902b926961fd806892ff027c0508cd28acb313c6248491188101a604c806915d5027604e888089c70f641ff8e3307090c0e496827d14ca0c0c75a42978a7e139c14b43f989c615941fc49438a7e13640478e0a90e7005c00885f115e1205e1298c94901f0ae47f647ed9d6e2ee23dacceb19de0a8c67647af8f663dc23cfc55515511e6e4268ab48ef32b644cb458396fa205a22ec5830f6a107c55a42f585ea30bc63242f5940222ea04ec62d05ea117404e8a088c5b29ec4da814f029233922ffccdf182a052467045e78f5e027c3b2445d85ea30ba20bceff18d90c0e3cf835914b509b64398838846b3bd42ff8b54818b26c44e280c5135208d413c905304d90bbe28585ef0b26203a16fc07b073109b6238906c849309f4837423582322172062c0c513121de417889cb06f614fc42e845d0232271c20b82350fda01d47b8423585e2272c29f84db076629cc4e48edd0c5a18dc2b4859308be27fc853826d13620bbc24082df138103164c4877911c6250c06282f113960dec29f885d08ba271c7a286370b26075c03880751e2a1fb2062c98911c611cc4a180c52192272a062c989134a250c47181b5150e26c411a87ed018a28ea11ac9a5036a08d44e08511060508d61d989a5036a0dec23984db17262df418c879b050601c4040897f1ee2179c4e3824909ca3f6c11a4303876626c423984d3138237fc6dd8e0d0ece05644ff8233099a0c0a543c9a511c60dec4c48b95138214440704a83932e2d1c76e42eb89ca0baa53bc4b90e9d0c6e001831a94e708bc2d64a6f968e13d2530c2771481295e3b0847b0006023c3784a47822a36ea521c00d0972293a520c74f149e1dd400684b885df02d417749878c5e04644c347c586c60d7453f4415882a01dc03d87c493d3321c6a3809b119526e65bb902893573de4295845a92c30d6c57142ef85de2e4a4a0c5290335124e2498e808edb0f643b6434387660d0a25bc4bf096d23be26d88ee927714647af419988f206623d6ca530f591dce2098772896f12dc6b2418988de0622321c64313711f9613e83988eb713a4554868b1c8e294a334c1bf2186144c72486691b7601c420a8e9d0eb51f7e23787e48d670dcc1d784e709b23f1c18b83d504ca2f945184469857a1682233c1d70893044c0cd43d7804a27a44ef43038452086a16fc3d716890b6e2338e52841f3b3c70c82db147106be18b87de82b711ac65640e188e63faa062c11b08e61aca016c11b07a611a40df815b08be2ab44a085c50b7e00b40b185731d3a1ae4224844b041e031416f81af060603847484937836606d443e47539356026c69182a71a391d0e3a98742925b11ac21181191eb20fba279c42709e5247684b8917894e12e2465cd0d0a02348243cc5c11c2d0bbe18c83a507420bbc2a74849840e21e239ccbb30e7121160d4873c903f01d440f482d926e3eba40ac3211c9120161d590aa900711ac2698bfc8fc70eb485047d980ce0bc23e9c07d07311ece4658845105a046c42f474b8dfa22fc497811513211b5e36b874a8f1f0e4c6bd4789834e316a3bfc30b136d1dbe4cb8b471f2d1d6e08984b48e431c8423589908e4311ac54290210f7512d61da822f096a0e7a0b5cabd02d51bc61d68e9e8d63) (q (ReplayFast.packedGroup 6 0x393429f84e707e6027477a8415082202e405e80d7113e216444e8e810b8a16fc2b5811d106a11cc55b411d9dea393442c81bd113a227c1e886a70d4a0b6429f84e707e6104447488990a2237641fc813108720a8413f811d0fe1035e05e874f0132393429f84e707e6027477a841501ae000c474847b027e217c4548e5d023e22c209fc09908f623a4001874f1c9a14fc27383f3013a3bd420a846b023e04fc0de80c5116d04fe42d8511062221741ac8cb2823f083437840d79c9a22fc06b87af10c1035e0de88c30382210a062c359165e392205ec0b90e9e0264726853f09ce0fcc04e8ef5082a3ddc44480bd06ba09ec597885f092622a44748c97206902f629f8f77111201a43a780991c9a139c1f9809d1dea105426b8859113a3a042358593017a23a47328898817b2274091883502361ed205cc0690e9e026429f84e707e6027477a84150822346c59180b91eee22241ae87c5113a0eb478484a3106902e6726853f09ce0fcc04c809d0e9e3bd420a80691646346c20880bd06b202e464b83988173000c474847b01721bc4188898510b902f677a889f10b2227474080bb910e171205cc8a910b63c240de88371a26000c23d83590de2229a034c9a90132393464a853f09ce0fcc04e8ef51eee0a747c7874f082a13641fd80691f1e096406b874a813b139c26c8087062e18ac7d1828d1a8a0fec0ca40998a7e139c1f9874f1c9a026404e83631112224405c8071010e0ae45c98e33018a399c2f340b989ce14fc1f98099013a1d3c1ac88a50e9e0d8c05c8888813b026429f84e707e61d3c72684d901763ddc444830d17da02744d289e8813b027418b8beb17da22440388923080502ee04c853f09ce0fcc72680bb017a01c40438d4505722e4c448830b018b215c4ac888c817b1d3c448830b0f92215c03a8b2f159102ee04c84d717d622442bb409d8e9e021c20a8d208133027429f84e707e610443a78e4d017629fc3e680c5111e22c403a8e8108e2171471d856b0132222413c8de08133139c29f83f30e9e1f3403a8e810b8a15ac71d847109ae10447bb88b31df209cc5c98098817702ec43188a481771d3c7268805010e105442c888b113a0a3c43f847116422b2204ec8970a7e139c1f984111c9a22443a7807b013a1f9442f409d8faa3dbc2e285c70ad615f445f907b095a0cc2016c00d005a03bc45b409997a2229a016c0130a7e139c1f98411001a1d3c72684d9078200b44078099077242a444a83211a52409444e88a110ce40cc3348834813314fc27383f3101e1d3c04c83591149026604c830b112d026629f88911c9a3ddc3a7809900f6027443088b9112606f413e8e2a813b1d3c03d84e71c9a0f141db809d075220342e6409d80f6027426089c2813b027442b40998a7e139c1f9880f114900b60068099005a1d3c44483630a7e139c1f988f9051e21fc445830711a900b604c800d0e9e22241b182c50782004c29f8e4d09b20ee41da90a91c163ff4694881500e23de435288a1113a1a9c433802d10690266006874f11120d8c16283c1002614fc72684d900f602641dc90a91c163ff46948814813302643a7807b065222241b18e4d10ae06f443f8e2a813b397444640998e9e22241b1853f09ce0fcc208830704ee3ba4304856d0565004e429800d81d6004c00680bb01322d8c7308775013a00f405d809916c630941ae8978813b14fc27283f30866258a034c20d182e33bc034897e813302ec3ba84e50a7e0fcc21989890132258c01e8363184a08d4730409989ca14fc1f983fb131202ec3ba853f09ca0fcc72684d9080a027404c8363058a01a204cc0bb0eea14fc27283f3080a0274726843309b20264227815681333bd404c40bb89ca14fc1f9843309b216cc20280bb12c626243ba8363110102ee1fd808707aa0652006c01301d6003426b80bd0a7e13941f98433149e393414e84d9023e0fec09f8317017605cc0b0803d032a00cc1ea8fa3059e1d94531870706c6321a0cac085011e24c20b0c53f0ef606f47408e3b02c21eaa0b9c5171262357a0b0c4d70a222f44724879d15120c6c85940bb8a7e13941f9840508663bd45aa8f7916fa2d8c11a82730a6a027427180ba827f047c26b80bd0a7e13941f98433149e325472680870f7600f45608c251826094c0b0835d185e26ec0de81dd18323924200848b1851047e26b80bd0a7e13941f98e4d023e021c09f4157841a01a41fe862c827f083426c89a4823f135c05e853f09ca0fcc26c83171e3614d4291853907620e9420184e310aa06ec3198e4881332d547ea8098817b14fc27283f30866393414e84d900e21cf477a8b551ef22df45b18273052214d4291803509c610141fd80bb00d2027205dca910f3a1ec43d58d550f6d003600980eb017a14fc27283f30866003405d8e6081af252414740bd81d6004c272853f07e610cc00680bb010e2b0425c40bb823202ec2d983ff0ac902ee18b846b053a10445aa862904e600d41f78c490c6e0ffc2c38c4f0922055a029c9312002073a006c4e50a7e0fcc219841100a6003437240538002046429f84e507e610cc26c803d00a60c5c05d840300e216cc0dd892d05520a9c6bf40bb88d6046414e84111dea303c5aa82350f1a09cc2028d630292407a029c53f09ca0fcc726803d08d60464208805307de18dc2c981d71eca) (ReplayFast.packedGroup 6 0x39cc0cd40bb8262006405d817503ba058205dc0bb02620064102805b038207740d481951569077600181af03ab059c2ef41c180be00ec2418ab50572104c6e9419596c6016c145808500c23b1400c81a9153609cc426417581762d8c02d828b010a01840318019026218ac0b08b4b122205d42d9837682eb263c51487b910421434502416180be2ac205dc1310032000c26d8161017606a402f83b3018902ee0b0813100b609cc55a879b0f822664255851100b609cc1b6831702ea02ec0e9417580e201d40b7858282c304c402d8edf05160a0c1b6862b00320c5c0b0898f122a28a43dc89d3037a4344502816b175239241198511158e2a4a0b5c07100ea05bc410416182c205cc0b58d3f0f62271454e81bd0832393c038807502de206a0b5cd3f040a05aa0b9ce2d13661e74169807100ea05bc403416b88da2e6c1b2845d0422279403885110eb905863ba898902d631fc4b3413180b60db400c800d0257139c15c81fd0601016e651805b214a16ca02dc00300b6163a00dc01b08f20f84095410788f2049c083812b82ce04c2085c8c1186a2ac204cc01d2002410a00cc019013200442778003062e042c09583d5006a00c47cf8b55200614d4079834902ea07e2095c31709b6023c27786110031042e18b84ef0022023c04c84db02161a2a08fc5a114d9006618b811f02561efc85282830032020400e84ef09b6023c5f281908257047c00c836d062e04ac19d806b017104ae001805b8a6a066a00cc36d013200442778003062e136c5c3805b194631bc0b785350a460a2c00c88e70255047e08f809900220c5c26d817316c606540b081c103aa400c7898341143e148c27782d506ee042405387911bca314445641d5832a047c04c831709b60754524810883ab06540b081c107e2047c04c81731dbe2d8c277831709b607541d88f2503ba02bc1f68f2e83bb11ec2778a4904a233cc79741d580f2029c3c88bf51b3a36046db89d919a107060b0811f02e62d8c18b87f30a6a11ec19e8207014e34446e68c730f1a026c1a48d3c832b047c21d8173013200442778003062e136c0ca847b066a0704345873b07c5070608f8a510415065608f8a51041605cc04c801109de000c18b84db0d1632141a0853504d604aa085c26b021505ce18b84ef0022026408f87f308c2148423d868b150214d426d826b1f5e190c19d8a3d038205cc76f8fe7003a02040ca41c19fce020c76f819586ee1e442bb8aa48217042c08483e282e70f7414f4161887e047e047811e827f0ae4849411f81320c5c26d84ef023e0dbc09f806b1ef202e41328b0b14622f941cf8faf02c214a415c83f282c3000c09f84db062e13bc7bc8b0b023e0dbc03580990172099439d8a30817302e4042413f823e0dbc04c801109de000c18b84db0a6a14ac29183f30d160994201812b87c6192439d411f86de026400884ef1f8e3fb45aa852b0a460fcc34583fb1da50266095809900060c5c23d8f250062066a04cc13f06da000c0e2812b013200d426384ef023d026609583d50022071409f836f1dbe0d4c79d8ea10376000c18b8099068201c4018808306ee1e442bb8e49131102660e285350131055e21f886a827f000c18b806b0a6a0ecc4c98b550886066a095c1c70392007426381c509de0b5c001811f862e136c559401584c22aea008c015002200c406b401188f2000c00a80111f42066a008c01508f2000c4c984790022132c18b80151e4a38cc1c2847f16c6071409581bb16aa328c1a9836f1dbe39f408f8b4706ee1b7c27c81131dde092a098c2cf077504ae23c8515000641246ad8fa107d5047e48a8791014e386200ac011038e072423c801d0996005202dc283194500566a4826921350046008801516c6016c08ec3b301e5016e02d836f00220054078cb630006136c062c5430b59016e008801516c60c5c0b780f28023005428a868b07c200445aa8bb101ad004628a868b07be0f844de84ef062e136c02d8011012e04f458688f280b70db484a8067002a145434583e1137a0c5c06b8113024e00d47928fa1200602fc528843b00ce0f3c23c8003032e114c22b8be91cfa03140788a8f184e016c52787971791016e01e834700b503c6444876306921d4a06bc0030819005627780d700060c5c26d88b50106005206bc5150d16025c04080b90eda13bc3d6401588f2145400a85e3033503163c2877517aa36ea037ca5301e50066062829b0032136406b401981720ae4062801100de39bc19180190536005c47980f31e5a081a062c29b018a005c09e825307d9031627780970536072400b813d03f102e606280f101720ae40628f2d0536035e04b81c9002e13bc42440c58172025c2778323053634d4030808709b60ce4079808f14aa025c27783230392130c2f884b7018a32dc0fc40c589860944226812a817b10ac52040b980320a4c7ea8623011e136c04b84ef07622d3c05c8323039204240fc8253040e1d6c07940b9864607241f680af021102760a28d7c813312ec0cb4069872a01ac77e833c805b38847b3401386c62e42006c00d002600b43a780990a7e139c1f9809d1dea105403480b90f961f3c06288891eee02f43e840c586ba09ec68d40bd9c9a02e43e381bd0f9e026429f84e707e6027477a87cb0e9e105423587f10fb6000c23d811f018a1f3205cc74f0132))) (q (q (ReplayFast.packedGroup 6 0xd745a087810db9047e1148045009205cc37486b5023e1b6a0b9c229075e08c47bc416f831211bc6fd416b808a012433f867b0cfa047e1c685d502c60622063c2e9126901de03b80c7019b0dcc00640c78e460ba4066872700ee2dec32386450b2a047c35f80c702de1b8c384851911dd047e5bd86470b22119435580450092062a066c6cd02d61afc022804905d2033411286e3071a17540b1811e819b05ac35f81730a2a033434e80770a82011c02580450a7624841d587150e1219d430a8b0282e7011402484db0d9a1c24391816f0b6a1ae20b5c0cd00ee150402280490456241423c870902de175c06386e302d205ac5798bcc82d71a74023804b008a1c5433a861f0b0a05aa0b7c0cd0d3a011c022857502d72c0c366415788f205a43ca40cd81de01da063c38d0d9901de06380cd0e56055c03b800d06de1c32083c375001901de0068353008e012c33a8b410c3615cc083877500ee1a3c0b586c50772265c5bd86ca82d700341a9804b008e180c13b83750d85041e02580470cea187c2ca86190c0e00341a98603168214fc26c8e5b00fa0e3433e86792152041a0abc00d06a614fc26c80450d921a141b783750e021bcc174807b02621b7432686d302ae0e3c37d8e090d2d055e025804502ad04c62e9838c819b031c38e870f001a0d4c1b7898914fe1a1c03d8b40818f1cac06380cd0a7e136409882e9147e19e2098c2250a7e0ba449d9015074e1dd4341800d06a6011c022807d160616343038333020f0dd45308680818f0334326800d06a614fc26c8047008a041c174893b147e0e9c098837502d601dc063858d1c76181c7e1832f0962074c36182770d8905ae02580450d1e1a44349807b02af0c1c13b8333203a0b9a098c047008a262436a83710d31041e066864d001a14fc26c836f008a1b1c36882e9071e28fc34a40cd8dce003429f84d9008e011409882e9147e041c4c4868f06ea1dd4361807700262e640664107808e0114024838d0baa175c2b7857516061a645ad86ed08de041a098c00d02620dbc53f4131801a04c41c685d50ade2d6c1b7838d1d3a144c02380490df21bb42b888e908de1aea098c00d06de1b1a08fc6b90e45041e34988e90d190186178820101e2018408f8471015a0bc40838201026223dc471890309c2109427a865f0aa21f8424e81b704d904c6098811f815a041c100811f1202237c483883309c20d8427a86610b021f841e4411f81e20804178806081e3041c100811f14fe1a8c0788a3702b610944b0411f820e29140ab8357084a09ec08f4157820e08040988a35135e0d846fb8659135e259443c888a826304c421281a08263041c522411f88d62b8a085cdf503c21df42d34107820e042c078c0f1139a0f344df40f192e2047c23880ad01e2246420f8ec111ae2cfc67140f188e209f4078411f93120f344bc410b820e11c40d480ad007e429414d82730d5e24ca083c46b0402162a078c41f0c010316278866e815b02b40bb874a815b2d1c2398aec813311bc46c406989ae15da029c03f00c216ec04c8e3106d601840d383d516c60064001831709b6145405684eb07b226f40348052815b026400d8b8c8133018423d83ab05ed0186030801b212200fc037406196c603cc01fc3b300c200fc00180dc80c3018404c808f018a0204078406180360c5c0308e0f015903c600c8003062e136c27589bd00d2073a062c09900c2007400c80eb040a017c3e0823f13ba399c5f74099862e01840568081000600fc12182610131018619b836b003a000c1d984db018a190403040c58b5a02ee075854280c301840408317000600fc1218099003a006c1b580bb0f220a74241843d007629446f640bb8032006c00e833700be0bc405d8a4e80c3006412280eb00c102ee101815680c30cdc1b5800300360ecc00e801909b60314102805f13ba36fc6348a59054e370200ec08f1fda0ecc7bc8019062e139c1308081000600fc121801b09b6007404c85e317ca0e7c416403f81a20c5c801826100360c5c80180610522006401f831720060ecc7bc80031f3e264c0c885290ce60972030c317167211ec0018e77129500fe1d98f7916c60064333801b0006081405d805f01e200fc083879100c21f02083c003062e11ec0b087a6807f006402f83b31ef2000c4ee803f08f639c40ce403f803208fc1d98f79040a0c5c80180c3003605dc1488f9f1986204c0928741007e31a2078c31704c2400a05dc3b31ef203c2034c105033101861d9873519b1016e1018dcc80370a6c02d828b04e6006409880bb00d20bc455a801b020e2e1c042806300c2047c5a581a51099041e1d28019026202ec03482f100b618ac54d8ab504e62454085401b820e0db402d828b050618ac08f801b1461047e0988019017601a4178803b0906080c11e4107862e0db40b781af032a000c0ea4069800605d423c806902c206ba034c0bb02ea241402d81311dbe09cc1b6862b00320c5c08383a516fa19946af806900c638045a582bd164a05cc08f8a9e820f02ec0ba890500b60a0c1b6862b00320c5c08381691c4e132c25f82210cce40ba083c7bb00b605d4098828b05060db4315831702d6041c1bb41739a7e368c125846d02e505ae4c78821152628140b58f0482eb04c40ba8ab0832b016c31580d10a9d05d600c8d3f16c22d1c3158ca482c3) (ReplayFast.packedGroup 6 0x2cc09c8bab15a22de457b8ba71632052c17082a7176a09446f980a105762eba09cc0b3026a040c0938031006a048c0bb80fb00da136409c815502922e0c5778b7f16262e2417082a7087e37cc050849107fe0aec5fd4139816603ec036813795b62b3c0a5815e816704d40818127006a00c400f812302ee03ec036813902f214bc29882fb07e2136426d819f17062bfc5eb8b2910fe0a8409b873903b2030c42280b2833f125c248819f17b60ffc5ee419f9b06156474b8653160a0ffc583413997562b4457b8ba70c6a360a09ac0fb025a04d41358bb4826b04b45b5806d16f203dc56884d9027203ec1f8843f054219442ab8e75026a0ffc0d6412d81f604b40bccadb092e057e2488ae107fe2b92096c0fb00da04b45c1849709222e241ff8b8a825b03ec26c806d027204b401283f120c6167473a8e970aae32d41508f35087e09ba096cb71092e12440968b72827304e40af8acb02922da20afc14f166d04e65688b6b028a2de2096c3ff16e903ee03684d9086e23045708bb517e62e240cf81490922300412982a101f612145f3812d16e60f5c32881d90abe2f142a68247037205dc12c412d824605dc582904517760b7207dc4d9118210dc5f98bb50292124460084950a6214cc29384db0a5e2e740bc80fb025a044c0af8ab5117a17ec31b8593027207642fe80230fda137a09cc4d910a22ed45e2824708be04e20afc4d9086e23045ce8179090611042d3815f1d5209a2096c179176a14cc26c852f16e6064c2a4839307ae19bc0ec82f080db14cc26c852f025a0a1c21b88c117d22b845da8bf302f20a2c5b98193029e0e4c41e883b092201b2145c5330a5e09b20bcc17702462ed45b9817917390a1e1458287080a102c5f9849118010a2e143840517690a1e1438bab091a102c5db4287891e125c2058bf684ff0cac736426f96e62ed429984d90a5e066c582866f072608dc16c869a829705340a58ad084db065c09141378292067c09b8cb484d7136418e426991ae2642132c481155d09765ae8aa684a72fcc570825304a1096626c812309b6080c56a8b6f0bba0e4c3d986d7028a0bc444e8d07109d094e70782a717b509464448a4312c5092612c8ab8848b1e7c223420f87a6083a121c0ad0cb2170404c845f18a5056e4c489ff02b637a2078c0f10c2508f628d85f708de244a11ac46b03c108ae39086de844f0f94283422589a23cec2834217935a2222109c81f13110846091878e83c313440f0403786ee044c2e084d10a0e092c22f803683c3131405641dd99fe2d8c79541d589e22c420e7c0ad15f1011602280ac8383134481441af88de291a0b8c6a91d0a05c20d1ce4909622cf20d0c10f0c7502662358098833b02b432c84d10333141c288811e815b06740568a5304e62d8c0388019168e29bc25284a1033224bc7a086370b2600640e988dc833306740568a5304e62d8c0388a6f094a127c2508b47033226442378a38833311bc72440ad833a00640cc819d00322d1c27c83650ec202b43dd419d968e13e40ce835f0e9e1c8466d8ad90ee906764bc8a8514de127c25c88a483332a840568926832b136c0828a211c860cfa0c5c86d10d202b44174007800e12f20c4c93711fe06dc421417587aa02e20b9c01906fd05c625c8119203105be22d836f001a07f20b5c1190491059e773842308d604645fc85e4823f047c54a41659e3e04c603d8874823f260445784b9094e12ac7ce410f821e05240aa8d9e821f22ac6dc40d38542166a063c0c7123e36b2063c48d091e3692059c80110a102c664881a280ff0ed423b8515059638e419382f9050a076c37a88e7064a043c6b5407780e212d2025c4d50a1501264b587e9009a236a003c0070e4a1ab466086ce808b19642688bfc803b021c26d8fde800f001c03b86ef0f0615d42f58ee70d59001e34f872b00ee031c00386ef003a1bdc02280490d821b3c26b816e808f01ec53f401d803a001c04982e50dde1c7c360804b008a01240c485b50af22cec37f401d800e1b04373804700921b3c4be86ac800f01fc003804700960074098407f800e01fc0598047008a01240588cab02d238c2058c07f0162085c0ce40b18cda02c403f822f09b242a464e88cf05da2502059cc9d1d3101fe08f8007800e114400e80b50dd6011c02480451956059403f8227016a1bac77182d080ff089c26c8c9d058e00742738f951da20a4c14d8872800f001c2de804b00921c943818728800f1c7c00386ff008e01141858cae800f1c7c069865502d60e5c022804b009232e40b383a909b229cc05980c304460fac6068007199a00d46494007800e012c022807f199e13fc662416b92360b341d4831f08f2090426c8a730166145c022879502ce3dcc22b909f0caa088c0e7817102e605aa0b8c17102e7079465e8cc7092233220b8c29b0eaa13fc6048cc71942026c3c6416b8eaa13fc38c41318dce1c5c38686750c3e16541c686ce823f011c025871f0e2e1bfc5ad801d0bf22b4c38640d38dfe1ca40258045167617e42b48e9d08da011c024844b04261b9a063c0d3045e3f4c0638045009214642e48e8b15e9034e022804901a605c457a40d380ee0ba408f893501a61bac7668e32823f0ba4367853d023e0ebc26c8045126a3824118816b050e088c03d870c823f1b3c063822902d6047c03d81310db2)) (q (ReplayFast.packedGroup 6 0x27d41ab8afa835319842c0800f12e6259c1ab90048337040c0e2800f015a19645928037008a11e428a84f109a2150c28390490e41040e02283d904a6145479e810283331cf40eb410b89e208dc3374077802e23aa02fc62b0025011602280ad0cb2003c7088aae808b011400780b2808b03ac278866f0216017c00780b700ee047c5578463008901de02f80ad0cc6166432c85d10b82003c51589910b9e01dc11989eb140d042e02f80ad0cb2003c5b0822481f7006433740b7917e003e0078199007e06a407d800f883e07043d1800f035206644b882f1016e042c0d6819b058e255c08f84f70f0d066e3d180b7001e0bc408589a3033621c2085c46b0f46003c0d4819912e211e41178441016e05dc4db84e109ea196432b86630c5e17442e5859903ba27cc08586891ec507764db84e1058e2b5c08f41c18f460702007cb47001e1e640ee8201001e02b432c8b47016e11ac4f98ffb03322cfc43d41dd801e02dc0ee8b81016e3cec0f041dd815a19643178b4720f6128425381dc8403144c11a41dd815a196413e8e230edd003e00781c1816e2972007c0b70382077410081c5001e047c1388252801f07040ee8201038a082405686590c7e185c3178b47033205dc140870b15160f4c75f82bf05b600bc13a8159001e088418a8fee850307040ee8201015a19643178b471dba2a2a100c1570331077623580ad0cb213446718506838302dc47040e383ce038c58a40fb8032066205bc0b7040202b432c80fb0382044c08c81dd033211ec83e41c1840202b432c8b4710f617da07dc201016e02b432c80fb04aa17da0dcc3ad05920a0205bc201015a196c0cc84f105aa0b4c05b846b0382047c0018543051502de23582d5040202dc5a681b885a7080416a87d9015a0b4c32c42d5840202b44cb850f141d02de0568659033202dc401811e85a70e2c4aa42cf845a0ed41494199818a0bc405686590c5e2d1c0cc86fd1db906662358199059e1de441f42cf88d603141788b47015a196431782cf07de09cc11b82d31c72047a169c0c505e211ac02242cf818a0bc42358199015a1964268875100ce345446642cd8736047a0ccc2cd08fe03141788b47015a196484584730c5e134411b86fd15060fa41e78ef303310b3606282f1015a197c2a88b471416196484588528337076417881a909e2066c0ec897108820bc4270842709e219bc27a81770cb2195c331862f0ba2172c2cc82cd09e60b3c08985fb0216257a167c1d912e20bc427984e1084e13d432c85d108f23d8c4af42cd859a107c47e42cd89c213d432c886f12aa21e450341879252262c0c388b884ef09dc128418393f239b44bb41818302378c7e641818306033c2c6857503010b1e0758450833708bc3374161800611ec0b0819b05da3adc467420b88f60eb410542bb8f02047a159c4d70c9d0a8e61c838318ed0a7620a872c80ef117c757811300ed008e0118a208533008c539429780460e1a14ac02308050a4e01185f48523008c575428d804615120e5c02303950a2e0118b58850f008c854427b80464282137c023214d0426011810884db008c5e5426b80462c2a134c0231c1509660118a5484a7008c71f424780463f02113c023162d087e0118f2e8417008c71241df80462f92082c0230209062e011853a82c7008c26740b18316214445e88c510820f4c75785c502c606fc08d80b12079077668b85f683ab15fc4d041b9815a19642688226833f0e9c08f40618eb20942009c1b900fe08041478013033e018412884250352017c26885af09f2196432d85d103aa26fc4bc8a5d208e260c23890291232044c08f8479045e11447b189fa83ab17047c489b70f423b1c4b641b980fe08040308251084a06a401f8a53121e1d320cfc07f00c2067c128807f0026286c1ad81ad084a08041e58a18835b13844d3419f84022a0205ec0231f3e077a03fc07f0026031203fc07f016702cc4ea407f807e01fc4c84013833e004c178807f93aa1eec6838a848027067c17884f104a2004c1b381dd0ef601c405e82d28027004c178819f1e3a340a009c25105e206b40098f2b10aa0bc43ef892e80270bc40cf825114963cac46986610b0201fc3f3877b0026271203fc2f114963cac4698659074a06b40cf807100fe06e411680dd016a2c046f48a0680ff01c452582f1035a067c03f82e3043e1fbc5a38b611b4d01fe0cf81ad05e201c450f827314963cac0ea807f1ffa1fea0dcc319074a0ddc30585e0835b06e40d641d593aa208c69d87ba837306e417884f11e56029c21f81d5007e0dfa0dcc0ef035b067c1788b4713aa208c0de84e11216393a0cfc2f1109e13c421f8251086213c41018cbb0ee905e621180fb036e3ac20bac41b04a1057e2358bce82971404105413986c6094209bc30904a104d613d8250825b0eac0ba8fc6822f008c3f141038e42067207dc1191335014608b805081672d1c05981d909c206a427a86590b82208c74187ba816707640d4899080db29fc38d898880870a8c128402380da136407d83f10166040c0968ad1171e2de47498e750aae008c1508f35087e2ed2011c4db0ca2010c5b5801f00463adc0448b18825b02cc299852f04da04b2081c0fb00da040c09b84d902aa05248288b88820701b407d84d916f2052c8288bb4816701b409a8123020605dc09380350062) (ReplayFast.packedGroup 6 0x328c13c407396c6006411a826509de0c5c5c38341051601cc13981cd018a06cc17b81cf0222043c289876b03a217cc3128251200a000413a8b39066a2aec0b183cf1471074631788270fae3afc13a825301320cd44b741cf818a08ec1e48b770c4d073602b8317068209cc1328b870516046c77586370b26074425587668207040c03e810a83770c146dd403b84ee00ea0cec27d0ee502ee07580ba81db08dc05380ec8327230421b815784060842088c03700bd03b621f82430246360205dc0370cdd00ee17a8f8a806f03b401d819d03320994269803701760ba4075854305320824171803f05e208f423440bb8076066428880bb0132067415f82650a22067426985a1007e08f205dc03704ca00ec0ce8471045211e40b48b4b0376073c0898192806f00ec01b80b5017605a41ec84790776279c16b86a0817702d4052803b04ca026401f819d02e608f4088403b81760a1a01bc229063a02d41748037033a0a1c06e854304ae00fc10e81cd129500de18e82e9016a094c13282d90632055c04c803b0636126415e803704790c7618e815701310c76129819904ca08a418e819d08f60de402b8609007e05cc72d825c863b0afc18dc44104ca094c1e8831900762304584431986160662067c3d300be1dc402b404d9ca20134067415b85960a82026c10f009a056a18ac5c30f250c4678e80ef019a08820a5c221053a003405782f302950c3e01e8c4283bb077403a81c8861b323c50e8c3c8613331c6d2817f1af10c1e111895100910bbe26982ee860b099408c8056806f00dc1784303882223041be84e90606218421189ce86071074209885e859b373463982ad1be10ad6277801285430b8c166411186220442020c2a100810806150820084a30ad412842a7854e0942157c2af04a10aa61548250807b00f4128430188520942152c2a504a10aae155825085f30d7412842f7861a0942156c2ad04a10ac6158825085eb0d5412842f3885e0942060c381018102fe1c080be823f0e7408f42f18742047a165c2cb023d0bb61de811e816b02d408f42e98752047a173c3a5023d0b961d1811e85c70c7c08f42e18a2e047a05cc03301710b76083903081c7078c07142db88d6126a16ac14320c50b4e70083be8593139c18242c789a6167a14bc46b203d0a36235826485171084128428991da045443441ad90ee257451289e3207628b2016c02d035909e613c8250800b00142ee4281848617ba13ac1dd02360782138c30704a1073e7568056830717640e7400f801e060a132c00f156102c600780b08423003c1084213801e084a024c00f0091097600787c084a7003c55a4243801e0e4a11ec00f0ed108ee0078502846f003c3c84235801e300a0d2c00f034908ae00790cc844b003c23a4221801e1cfa01dc00f0075082e00789dc8413003c7524207801e3f72100c00f06d10786007890c83bb003c4b541cf801e285a0e4c00f1015070600787dc837f003c4a941b9801e23220d9c00f124906b600789ca8353003c519419d801e29e20cdc00f141906660078aa482e7003c546415b801e27c2087c00f11e1042e00789f88207003c3fb40f1801e20a2062c00f11b502de00787e88167003c45140ad80f639b204cc00f132e026475284b91561026600788c480f3003c370405f801e24e202bc00f13310116132825c806f0c6408f40138a3207140b14011875a0a4a007c079001e2c940088013008a00dc05b84d1085a073c32c805f00ae141a02fc22f076a252c02f8eb7024e00d40188e390ead017e24483f4802701e400880450a2a02dc00784f100262c9404c842d08de19bc085847700be0a340784099801e24ba009c10b008a11dc03c800f164a004c05686590b822d1c0088515016e13c4268866f051a141c04c8c53047608f45a18ddb0ec1004e278866f015a19642e0801280f300dc03c814109e210dc05980b70246080c6b040b3808a05a423c8795002101e6022873300ce0312008c00f016601e40cd8045001e02b400886590b82040c1bb81130331040e022807900222d1c01b800f09e2021c39e84371a22040c103835300ce056a081c00f0e7a021c03c80450a2a13c46938d1114fa082c1034079818a02dc2168037039e19642e080790027004c0854079816e10b401b81cf0cb2170400789910e7a1d2c0eb4013808a02dc007862b0026019c03c8991037e281a03fc1b3036e23ea01bc037001e0a6c03f4037821e042c01b8103038a043c0e481bb015a19642e08173033a092c0e881d3022601c41bb8749045e1d5a0b9c0370206011408781bb015a19642e083a303360744089837702e60a620cdc00f132105ce11781d102262502087c045020600dc0b9819b021e09420cdc477051206e455d410f82060714087819b001e2a120cdcb4706b6056a0b9c00f008a040c0e281c7006e043c23b81bb015a19642e083d90a2a13c431c866f05960a340ce80990486074c4d0807d0fb5043e01b83ad020607240e384cd06d61e2201bc103037602b432c85c1016e01e401b81030336006400784f10e2613c421f8b47016e13c40b98dd1191a078c087419b838a2d1c007862b14fa056e0078b25045501e6007892f1fe2264201bc10b008a040c0e481c7038a133405686590b8213b428a800f02b62c9401b819b00f2044c14b8127006a400c0d4845f13da)))) (q (q (ReplayFast.packedGroup 6 0xde64482ab1bb9008e1868215054e008a019c0b51efd004e03d81310145003e09b87108013002c02b80090026066a004c009051a088473640098012012401b8033001e0a340dd400f801201340594009801201240778037051a39b44ff800f034a068c1ac825c8093004c02f81b9035e066a019c04d02150026004805709ae0a34025866f0066069428585930091012e089866f01ae012a01fc2f5026a00fa025c28d001205cc009805709aa0264287850b0b2603c4793819a80130a340b9800900be02ec0cd8057035e06e2004c22b006606a40d280090095013603d825c8093117c08181d6807f0a2c3af40338e6601e4104809904ca134c282856b07a6015c35481b8802702ec009402d85c60bb405a811e80370b2c17840138026015c0dc891d04c9004e110800b8026006c053802d0036004c005803f000600cc2a087f9009100ce009803300360bdc0cc400b8026006c005843f02ad00b6016803f00a603ca016c00b0026081402682650066006c02d838901321454033802d07aa0b34042843520d2018c1484067802600cc132801b0016019a02dc013009a00cc132801b0016016c033cb63005b0bdc016405b809a002c009820500b602ec019801b0bda082c11f8dc3055a31a202dc0130066099400d8a531e2201c417b8082809b09cc019801b054e004c03780bb00160814105823f18d100b64c4802d0365012600d881c806700cc009801b087d00ce009800b00b5008e6ae8deb0706379200ecc231a420ac4691401b8036004c005829b032500566b782ad1881004e009801500460074848402380163f1c295816e803b0dbc00584e7002a003418b83b1034e01ac01181fd015e16dc135843907f60a54202801d200200fc11f81250e9e2d7c6e18d7702721ff2011c00b0a7a05ba00ccc830706322200bc2f7026e298a00ac36f001a002c16e852b0256163a009c36f001a002c0fe89aa8017002c1d5801306de003408e4013803219bc0118017062e002c291801907620ecc277810503be089413282e7102202fc00980148047002c1d88019044a3b7c29184ef062e00cc0898023032a390c651835304ba0ecc00c82e70a220ec41d58509060e16040ee804d042500ce00583b1003208941d98edf04ca0b9c2888033014a142400a857504ba032c06480750091013613883c8802b0ecc00c83b1002900ce00583b1003208941d982650066005605b8015038100ce00c80138486004a00ac1c902360b9c28880148027002c1d88019044a0ecc13282e70a2214e400980c503c200564a882ef00e20442009c2251dbe09942888013002a071410e892b1c5208cc0ac8f5b030500560df825d00ea013471e8f5c802708940548ca91b760122005c01300e6019c7e380b9010200cc1b7800d00e2006418b800b082203ec79683db0252099c0ed83e301261d1c2418045021a35d46c6810f028e213a005c0130032022c46c806706de00344ad80bd109e06c47e38073017202040198317001602c400a40bd8026019c1b7800d0116256c00c88d91f8e213c72b85e90aa201cc05c83170066020404980bd132e253406789fd07b6061a045c01300e6019c7e380b9010200cc1b7800d00e2006418b808b012603b43a3810f024635ca076c07300ce3f1c05c8317003200cc040808b0126004c1b7800d00e203b409182c1021f1d1c4188185051103b618b801900e6019c7e380b9006602040458093017a004c50184d706de0034038801507b610e43158b010e8e254482788308163132c1ed81db0d6602c411884ef1552006449a84390c5611f2058c4cb04520344714401589de0052009c31700ce3f1c1b78073006602c41e780fb09de004c1e980b901da02f44cb40fb89de10441f9851f002b00540b140ed816212bc039807103a617142b584ef062e02c41e7801307a6019c7e3827300e6006405e8ffd0ea20fba058c08b062e006403980671f8e09cc01980b9010202c404980bd0d7a11ac3a585ee819f019c7e3831706de13bc06783c702c6147c15c9040819f019c7e38775131201cc05c836f09de0c5c09c82c502c6071c1a19092817b020401980190386288c14188f881273e6c0ed8092816301cc0338fc7062e006413980b900e2033c84b846b016202d4076828b08260a6c68b80bc81db3c241f384b3105d033e18b801900e6019c1b78fc70066022c091807109de02e404090970e9e02c417082f11e62098c067824703be070c3158885090610e40bd85ab027220e2058c5111f8e09cc00c831708d602c41458413053602f63b3883c8163134c4dc408b80ce3f1c1b784ef155204fc033836f0a7a01cc09680811f8e13bc01983170c563b0c1428abb011e087a033c06701f5020e0d98f091311019e045801901de020c85280ed0116020c852831700ce01cc00c807109de02c405780bd0486029c21f8d7a8163097412d824302460b3c053843f016200f4626408380e6019c0458019046a0064041808104ca09840d281c301320f4c139828104c9033e0e182d08117006403980670172294c1328317034a022c3b38056811701c406281c1021e3c147368207044a056c165808b05a5019e0338073017602e4529406781760c5c15a807300e207340678ed300ce03ca067c019046a071413289bd0132029c06741cd817601cc05c858e80e73de4039411184e6) (q (ReplayFast.packedGroup 6 0x10cc7e7403f98da019401f8dcb0552383c6e24065801200fc6e58005088a1d3c63682a91b8a10142ee8417009b002c30e403f801a002401f8009009a01a427d8dc500162f0403240699b8a37341558c6c809b0014636874f009a37340aa8da4809b00240058bc109f60134033c269051d0136002804c80cb001402682690629018e14f800b1dc500160028c6d007a006a02dc2f9027229fa002c00918da016c0ec8bbd177e018c00583751f9e025c6e58411086636940508cc71a1a40ac5dc813d000a35e2031c00918da34e404f83751b95017e00680f280b701cc663805b1a72399c68680a10692372a02dc00d01e6030c5e0808d19b203446a9800b205604ec2ee805b00620024005902b09ce0194135405b81be017404d8da51af20c2407483130ace158c73f859701fe02542dc81ff0155013600687431b49003e00d804b05ee0024006804d0a022efc5de8c6d007a003a026c00d05e601345fa8bf1001f1e2c00787a0802b0034091874b03120054016401b80c6004e42980130036016c45f846b00d21f4c44b82731de1016e4298067117d006e3ea805b003622dc42988bf08d62f3c3a7405b801a144468b8255016a063401dc00d02461d2c0c48b6c805b0034091874b031235c2009c013005a1f52009c009002614ac01d82eb1186214c03e85390a6a22fc7b884490df900ee006885300fa14e429a801b116e21f417a803b112e067c2888e5503021834421859308cd00ee17a827704e23c8484c402d803622dc1da82e9112e00b4236803a805b00241da889705d2004c29582eb1186067445f40138e9e00341a9801b116e0ca443e885300b604c400985e51319004e0048353003622dc194885305be016c0098375054d006e45f801b112e017c28882e51a2e214c016806a80bf002402f801b112e22fc238853d10a601ac1d782990e9601bc13c82ee80df002429e805f117e006c44b885300d60ebc14c874b0ac20b1c461405f8012006c44b88bf00be1584461806f04322292037c00d0012017c2b088c3117e006c44b8471118e134c122841100dd017e45f801b10a6017c3a7407186e6002200dc8bf10a6006c3a7406b80d61f52037ccf9041d01ae031806988e209f43e9401b8016229400d83ad033e22dc288815e8037003400d80f30012002c452807b0a7a019c23d82271c0e21ba00dc46b0036002429e81cb10de002c05688a4803722dc00588a5179e144468b825505c602d400d4067801a21f409188430dfa06245b680e080bf225c02f80638016229202fc27908e20b7a02dc1651149011e53f813514fe262402382f91c55012e0058a7f13122a8409a828b1efa41ba007c2f308da003a00bc01715090126004800d007f16c407940378576002200bc00d143625e40b388a4801b0024083801700161ea4004800d002e002c02f8a7f05ee00fa006c009002e002c02f889d001a041c031400d8012002c006829d002e2274235805f009614fc143805b10ce01246dd400d8012041c0048017001600dc02f8a7f113a11ac0258e6d10ce003428083530a7e0bdc031828b050e021c59980688093012c00581d4802f012c00b85110a26012403d806700e21e1411682e9016a0372033c0170092002c7304049801212ac254804b173e003200bc0eb00120124025801700f61d3c005831100fa00341a9806d0e6e1cf413e8423130e189480240498096005c03d804900ce00243a7800b0622012c29f86d71b761e14143806a80cf005c025807b0e9e002c02d806a8093002c025807b08d62a2402d873c802f002401b81fb00ce11bc235801711ca0024230800d006e012c1a984931602067c0244017801211ac236846308c20034047804b06a63c3c0378493033e1e74004800d011e118478783530096118c236846b00de124c0cf805f001211ac4488107002d01be004803703f6012c006835300de067c76b8e550c1a164c0eb811313a21a844cf406f801200dc0fd89b280cf002400683530346012a031c009006e0034280800b051e085c43f828b1bbd005e00b8009007f00dc0068501009900de00480370a7e0b2201bc0092146002c0378063006e00fc4524037801203ac025806f00ea428c03380631d56104400580871a1a04dc040813500f23c243e187cd006e1f22040c009214601bc03380eb0016021c686813700c6222c040803714fd0206075800b010e012c091857f19d101e6004804b001a0d4c09a903910dd01d6004806300de428c075804b001a0d4c005864d0faa229443281351aa1018e004806f00c616c445840638012428c17b804b01d601bc3e7800b113a01f403140738b620022037c04b00de2474004806f214603ac0058087183a00f43dd406f801603ac025873d00de129c0b8406f801603ac025806b89721cf2033c31101d6012c005889a80c7021c686405f819a002202dc9430011015e0478268806f0eb401b40538602350201fc46b026a0cb401f40378012002c04380370945012e004800d06e6041c4c482f710a600240068775020e00f4025800b06a626444bc813508d609445b385f280970024083804a809b00f41798c8a80970a2c179884e808f011c4c440498012023c12440378016052c10640239b0231241558d7c8033008c01b804900960aac00c8c3a8097375c1c18d5680930abc15282a2806f00dc15782a518f9) (ReplayFast.packedGroup 6 0xae58d8113049e166428584610fe500a60438b1b002e093c2f286051ff611845808037004f3b841398e128027021c7308013036a2c6c00b846f1ff63c5a009c08900be024c00980871cc202040bb811503ae17142b58027016a048c673807f1e8a01d2013c1d70b8e15f404982f91caa00da011cf3b05322c02002c0730009001e18a813504ee1d12002c005069200a2002c005000e008c02381ef080a031c3fa4023800e008c0238c1f0051008e2058004800f011c05780050052001c01183491eda02f2011c1ed0211001e1a28028800b008c0058027183a39840118047005202ac0038027009a31ac0ec8c1d069230c402c834718e2039c04a857b1d2e030c002802b1811009e0238007001601dc5dc4007804600a41a383490156310c707804703b2018c14f825f18d630c46388c1d005e00e40738059012a15ec00380f701f217745f48c5c804700a40558e0f003600a4055803d000a1e3415382af1b8e009c01480ab171a19c4002834700160d4c01183b5180e0a84149846109063e2c5338dc8804700a4055800b010e008c68440498c4a2932023c029015601cc02e8989009221740de874f008e22c2024c00500e60174024804b02c21e3401e8c5f026e0242023c00b008d012e091804b0ffa0c3a02ec02901560192025c1230dae03346b6404180fe20f40da805c805300a404c80ad00f20104051804b00cb0bdc00240298192104403289950052006c55581b708d62e84844406580ca027c72c80cf0e9635b2032c489003636443de85dd0d62032c03282b9000a006c2ee812f013602c403985290a5603441e18da9069e0bec036877e81a3262426e8aa081971244002409f97d2050472c809f1ab20102048c88f036e0242036c1f503de071405e4065800a0ab462f402385ee01b200ec2f70095000e00580018002000c441800500de000400e804f01a2000c1618345013a1fb40118065003502760f18108803b006c00180050002032c068801d0152220c20287ed08220272068c0030002018a04ec09d01a60aa451380d080c30184542408b8116024a04ecc79013a365a045c13504ee022a00ec01b0002000c0058005014e00841798c8b1bce0aa44418dde8003006c005801d000600043f680d39892315c0a18c6281a300146c0804f1afd007600180010039002652b8008801b00340d6407f801a01fa067c00d031103360068742819700342aa40c98b6e0022062c00d11e902fe00687ea817b003412040bb9032002205ccfd3001102de1be8008816b158400440b39d3e0022058cca7001102b6222800881570dd400440a987e60022053c4fd0011028e29e8008813f13a4004409b89ce002204cc4e50011025e00687fe8127003450d4091801a2842046c00d1429022e0068a12811300343c54085801a211a041c00d12b50206006895e80f310cc004405d801a21da027c5010011010617f8008806b00345154029801a28ba013c4fb0011008627f8008803f00344f1401d96ca31246318151191600d4004843317d20642000c027001200740008d87003e36dc0a68003000a0764274837d00be00840f48d3301a200a46a7855701be017473c80948043361c6d781ab03b2030c65f80290042155c2ac8e751d2e3ccc099804f1ade03d40fb4029997e00842c440018012007c00e80010006001403c802709d2078c0f581e706fa00a46d784ff06f6021c06d80d10cba030c0c58cbf1a9e3dfc0408da102fa0102040ce0501c501e600f801d000636dc3a7815300832d946b7401f8012007400180050a0210cc00f80271b0e2d945f481eb1ade00a40c886d6805336d404f8d32803f0074001801b028a002c3f68d6e803b0074014801f03b2009a014c00900160074001802706ea05243a7902b010e1fb4061800503b205246bf809f01b203446978cb11cbe0794010858901fa08742ac8d691d2e3e1c0b6402582ba002200fc149004a034c4ef401d8016007400f801b001205540a78d811ac610cc09e401fa056000a00ec7ed0007002400e8029086601e40408d01003e347c61182d70006006c0a48cf517d2065c2ef8b1e803f34040408c23003e040467a81490035007e004801d005202046118eb71a020af403c8177000a232c0938bb1003e34641118c050b52159c2ad85890082052404f8cf501223372040cd01003633b40a78c2280f334040918ced003600d600681b7106100a6691801b1a020554611401d803a348c611807900160074691840519ea0fc40148261164e2cac7c78ced0446276468040298012007469188cb1a320aa4611401d9a02020c006802919da020468c803504c2104459680051c1e101c00e834504da07f2014c0291a3202061558c22805305440418e0f081633d411180f700520202041c48f1a4902060ba82d4805300a40bf859d0a3a0a2c09040798012232c154863d1a3101d6006874680df00340fe406b85fa25ca034cdd51b3634846438d4704720392032c0651b3a054c62b4065828e0514645403f9e5a0022018c009000a322c2808c86804f00340fe8005800a009c6bc87750e9e04640344027801200fc0328009001600fc1ba806b1b9a3adc15c8dc518da009c0448dcb000a343419587750e9e01a426e87a4804f0024013803f06ea372c00280311a1a0cac0208553040101ae00489db007d01a600287ba80cb))) (q (q (ReplayFast.packedGroup 5 0x4c4c8800b00020f0400d842300060064009899512f202041ac81b7098225b402f802f1a090006005800300020064009809b131226544bc80a3016e0be408b84c112d90006009809b000202dc00e802501560082012c00b13120d644258ce300d5008600184890b5500760058013013602dc4c48093010a0d6400e80ab1a4e32343f68c111b7100760428423010500660058013132225e400080190016004c0f8846b13120d6446e8081036a093c2f28b531fc1000601f800b0026262417b80008033026c05b4015979e04c40244013802600fc005801b036e247412785e5150a04c41ac8aa08027006c48e8034801f068c25484ab1c69002612683c8800b029c0024007809e0012001c00b0012001c03c828f080a003c0098015000631841568db0802b365c1568c548007003c003807900120a3c1ff800318f2124464040038026001c03c82ad0292000c050874e802700140078007009e01e4004828f080a0ffc63d8d99006e05246d9400f800a001c02780790012003c0098015054e319200ac013000e01e4004887f082200c401e83148027001c03c80090086000c19580608013023c00d8005003a0064005800700f2013c0438013002a1cbc01c8008802b006400e83ad002a11ec05f80b2803b006402f4015800a001c03c80a7009e017c08b80148033001400380a704d201e40278014801f21fc0db808a800f0014015804700320084007802500be0ba41da83b306a6001a00cc00f02460064002802b0096149400e80288097001401580210096023c0c5404b8096003c0918018809700140148521005600761a2809c8033314400d400f800a00ac023805f003200841378025001d006600580050056011c02f802100ae00ac00c82b7051d0066002802b008e01bc05e805f045e008404c80ab011e0d141a48347013a07e420784870bbe0a6422a82e901aa0062003c51103e22c04003801d0aed001e53f8f8b000e2d22023c07100570014015806e805f1fb44a5402b8536011c04c80a90146017c0b0800b005e016c0158409080e068401b402b8016026405480a3008e017c0b0802f00b60a3c295851f00560d2c6b382a104b200640608733090e16aa017c28f0e9e0c543c682f31bbd00ae00280990152028c005804700be0584296852b0a3e14a415a8163032e02740f28159097611543aa82d3014a1954017877500561e12023c29b002900e601e8c2518360be40624037851e21fc6d5402f80b602f400e806880572f54376402980de0012013c1b5036e20aa008c029010e2c6c00b81f10056339c051824f0bca17043028ffb03ae118435b824b0022009c0c782cb0c61) (ReplayFast.packedGroup 4 0x154134401780321eea004c00b003606dc0618017000e01f4004401d803224bc00580cf0036006400381150f762a1401a807b15ba075a002c0050001006600384dd0035001e003801a802710e400040079322000400c800700f200ec3a582c71329001e00e8135010200640138001000e1044016874b11ba0a5c1568012803b002c00c846b0246020401384d30bb62db47f04019803a000400c8079010226543eb86370c5e166432582db08fe12044cb85cf04662b9c33b8954803b002c000800512f209f44b6801d0a22144c0cf827b12a9007617e80808033002c00c813512f100663ba800b08d625e40008005000e104401e82f900320b140338c7a8033002c4bc80871cc22cbc3af40138602014c2d28050802301e400040038002000c21c4001800200440b08018800300043ba87bb007629da008c001011200043a78bd50eea00fc3dd81f302f10026008805e8003002c004800100f6005a004c029001625e400480130101002626a8019001208cc0e28229043600cc288801b010200740b488dd08de3daa00ec01b010206dc4cb8003132a120c20e84811b79006601f805e8027006c4aa851305fa2642004c03f00be002400588dd12f2020400d846f09aa00ec7b54009801600fc4c489790102006c1ac81b700120c2c0b0896c8003)) (q (ReplayFast.packedGroup 3 0x440048aab0036001c0b3801b001600140008411006a11ac00780930012001c08c8013026a01e400a83b50396007c00682990246010413f80ba802b002c00080350126004c09a80790012001c04b807d1239004e0058005000e00d408c8001082211ac0078093001214dc1f786370b26000c03c801f03962d4404b400f801600d400084110126003c09a800720e2006a007c00b000210440498009000e01e400d816b0119002600c80350016001c00c801700122a14550807b06b2003c098851b0bca0052004c0290012001c00d801d0032208c00281d907e20ebc05c8b6100260c0c24180450042008c1594021800a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24200 : (runProg 6 (evenMask 217) (s24200,get4 s24200 0) p24200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h72 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u80 (R u72 (R u71 Z362 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z365 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z368 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z369 71) 72) 80)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24200 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4990 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5572 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2646,Z6710,Z2646,Z2646⟩,Z3679⟩,⟨⟨Z473,(R Z5128 u84 84),Z473,Z473⟩,⟨Z1739,(R Z5775 u114 114),Z1739,Z1739⟩,⟨(R u56 Z2826 56),(R Z6862 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4007 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5247,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R (R Z6083 u70 70) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R (R Z7123 u88 88) u104 104),Z3117,Z3117⟩,Z4559⟩,⟨⟨Z1089,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1089,Z1089⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3428,(R Z7559 u104 104),Z3428,Z3428⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5045 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1498,Z5634,Z1498,Z1498⟩,⟨(R u56 Z2678 56),(R Z6740 u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3754⟩,⟨⟨Z561,(R Z5153 u84 84),Z561,Z561⟩,⟨Z1818,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R (R Z6907 u28 28) u70 70),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4123 u84 84)⟩,⟨⟨Z887,(R Z5292 u114 114),Z887,Z887⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6139,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7163 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4679 u114 114)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,(R (R Z6495 u28 28) u88 88),Z2346,Z2346⟩,⟨Z3503,(R (R Z7638 u88 88) u104 104),Z3503,Z3503⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5071 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5671 u63 63) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2719,(R (R Z6795 u68 68) u88 88),Z2719,Z2719⟩,Z3805⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5185 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1885,(R Z5959 u68 68),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R (R Z6990 u70 70) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5319 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2187,(R Z6192 u88 88),Z2187,Z2187⟩,⟨(R u126 Z3306 126),(R Z7267 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u57 Z1245 57),Z5481,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2454,(R (R Z6552 u28 28) u104 104),Z2454,Z2454⟩,⟨Z3564,(R (R Z7736 u28 28) u104 104),Z3564,Z3564⟩,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5097 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5731 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2772,(R (R Z6831 u68 68) u88 88),Z2772,Z2772⟩,Z3863⟩,⟨⟨(R u7 Z719 7),Z5214,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,(R Z6022 u68 68),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7057 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4407⟩,⟨⟨Z1047,(R Z5353 u90 90),Z1047,Z1047⟩,⟨Z2259,Z6280,Z2259,Z2259⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1363 u28 28),(R Z5515 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2551 121),(R Z6656 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7814,Z3613,Z3613⟩,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5007,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1447,(R (R Z5580 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u99 Z2655 99),(R (R (R Z6721 u28 28) u68 68) u70 70),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3712⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1751,(R (R Z5782 u63 63) u127 127),Z1751,Z1751⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z6875 u68 68) u104 104),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩,(R (R Z4027 u76 76) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5262 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u56 Z2042 56),(R Z6100 u70 70),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3121,(R Z7129 u28 28),Z3121,Z3121⟩,Z4583⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2318 u46 46),Z6442,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3451,(R Z7584 u88 88),Z3451,Z3451⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5056 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u126 Z1536 126),(R Z5641 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2682,(R Z6747 u68 68),Z2682,Z2682⟩,Z3762⟩,⟨⟨Z609,(R (R Z5166 u84 84) u114 114),Z609,Z609⟩,⟨Z1833,(R Z5855 u114 114),Z1833,Z1833⟩,⟨(R u57 Z2943 57),(R Z6918 u70 70),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4175 u84 84)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5298 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2136,(R Z6150 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3201 126),Z7184,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),Z5447,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),(R Z6512 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R (R Z7694 u28 28) u88 88),Z3519,Z3519⟩,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2741,(R (R Z6801 u68 68) u104 104),Z2741,Z2741⟩,Z3823⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1903,(R Z5968 u68 68),Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R (R Z7000 u28 28) u70 70),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4283 u90 90)⟩,⟨⟨Z976,(R Z5330 u90 90),Z976,Z976⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6224,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3321,(R Z7285 u104 104),Z3321,Z3321⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z5490,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6568 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3570,(R Z7747 u28 28),Z3570,Z3570⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z5109 u84 84) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5738 u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 Z2781 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R u7 Z725 7),(R (R Z5221 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1948 u46 46),(R Z6036 u70 70),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3048 121),(R Z7085 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4431⟩,⟨⟨Z1058,(R Z5368 u90 90),Z1058,Z1058⟩,⟨(R Z2266 u43 43),Z6350,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3378,(R Z7507 u104 104),Z3378,Z3378⟩,(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z1373,(R (R Z5520 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2582,Z6672,Z2582,Z2582⟩,⟨Z3617,(R Z7845 u104 104),Z3617,Z3617⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5015 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1470 u30 30),Z5601,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2666,(R (R Z6729 u68 68) u70 70),Z2666,Z2666⟩,Z3729⟩,⟨⟨(R Z515 u43 43),(R (R Z5142 u84 84) u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1761 u114 114),(R Z5824 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2888 56),(R Z6883 u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4075⟩,⟨⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6116,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4627 u114 114)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2328,(R Z6452 u88 88),Z2328,Z2328⟩,⟨Z3456,(R Z7593 u28 28),Z3456,Z3456⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5060 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1547 u90 90),(R (R Z5649 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2686,(R (R Z6754 u28 28) u68 68),Z2686,Z2686⟩,Z3778⟩,⟨⟨Z631,(R (R Z5172 u84 84) u114 114),Z631,Z631⟩,⟨Z1838,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R (R Z6954 u70 70) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4203⟩,⟨⟨Z932,Z5305,Z932,Z932⟩,⟨(R Z2161 u46 46),Z6162,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),Z7223,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4736 u76 76)⟩,⟨⟨Z1193,Z5457,Z1193,Z1193⟩,⟨(R u126 Z2391 126),(R Z6520 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3530,(R (R Z7707 u88 88) u104 104),Z3530,Z3530⟩,(R (R Z4883 u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5086 u84 84) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1633,Z5700,Z1633,Z1633⟩,⟨Z2755,(R (R Z6807 u68 68) u88 88),Z2755,Z2755⟩,Z3830⟩,⟨⟨(R u80 Z679 80),(R Z5197 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5986 u68 68) u88 88),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7029 u70 70) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4331⟩,⟨⟨Z983,(R Z5336 u90 90),Z983,Z983⟩,⟨(R u107 Z2238 107),Z6247,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3335,(R Z7349 u88 88),Z3335,Z3335⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5495 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),Z6592,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7764 u28 28),Z3591,Z3591⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨Z440,(R Z5116 u84 84),Z440,Z440⟩,⟨(R u65 Z1704 65),Z5743,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R u80 (R u72 Z804 72) 80),Z5233,(R u80 (R u72 Z804 72) 80),(R u80 (R u72 Z804 72) 80)⟩,⟨(R Z1971 u104 104),(R Z6052 u70 70),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z7093,Z3071,Z3071⟩,Z4475⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5375 u90 90),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u107 Z2273 107),(R Z6382 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,(R Z7518 u88 88),Z3386,Z3386⟩,(R (R Z4795 u76 76) u90 90)⟩,⟨⟨Z1389,Z5540,Z1389,Z1389⟩,⟨Z2613,(R Z6681 u104 104),Z2613,Z2613⟩,Z3632,(R (R Z4965 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5035 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1490,(R (R Z5607 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u56 Z2671 56),(R Z6735 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3737⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5149 u84 84),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5834 u63 63) u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6896 u70 70) u104 104),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z4095⟩,⟨⟨Z879,(R (R Z5276 u63 63) u127 127),Z879,Z879⟩,⟨(R u121 Z2115 121),(R Z6126 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4651 u114 114)⟩,⟨⟨(R Z1127 u70 70),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z2339,Z6480,Z2339,Z2339⟩,⟨Z3495,Z7608,Z3495,Z3495⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1575 u63 63),(R Z5657 u114 114),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6771 u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3784⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5178 u84 84) u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u99 Z1847 99),Z5886,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z2952 121),(R Z6976 u70 70),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4227⟩,⟨⟨Z943,(R (R Z5312 u63 63) u127 127),Z943,Z943⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R (R Z7252 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4743 u76 76)⟩,⟨⟨(R Z1203 u8 8),Z5466,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6532 u88 88),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3545,(R Z7728 u88 88),Z3545,Z3545⟩,(R (R Z4892 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5092 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1644 80),(R (R Z5707 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2766,(R Z6814 u68 68),Z2766,Z2766⟩,Z3859⟩,⟨⟨(R u80 Z690 80),(R (R Z5202 u90 90) u114 114),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1924,(R Z5994 u68 68),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4375⟩,⟨⟨Z1023,(R Z5342 u90 90),Z1023,Z1023⟩,⟨Z2255,Z6260,Z2255,Z2255⟩,⟨Z3352,Z7375,Z3352,Z3352⟩,(R Z4777 u76 76)⟩,⟨⟨Z1341,(R (R Z5502 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2544 121),(R Z6611 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7806,Z3596,Z3596⟩,Z4927⟩⟩,⟨⟨⟨Z454,(R Z5123 u84 84),Z454,Z454⟩,⟨Z1724,(R (R Z5752 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2807 126),(R (R Z6858 u68 68) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5241 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u70 70),(R Z6068 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7105,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4515⟩,⟨⟨Z1077,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1077,Z1077⟩,⟨Z2280,(R Z6406 u88 88),Z2280,Z2280⟩,⟨Z3422,(R (R Z7526 u28 28) u104 104),Z3422,Z3422⟩,(R Z4806 u76 76)⟩,⟨⟨Z1393,Z5549,Z1393,Z1393⟩,⟨(R Z2637 u35 35),(R Z6688 u104 104),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3671,(R (R Z4978 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4992,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5573 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u99 Z2647 99),Z6712,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3707⟩,⟨⟨Z484,(R (R Z5132 u84 84) u114 114),Z484,Z484⟩,⟨Z1740,(R Z5777 u114 114),Z1740,Z1740⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R Z6869 u68 68) u104 104),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5251,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R (R Z6084 u70 70) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,(R Z7124 u88 88),Z3118,Z3118⟩,Z4563⟩,⟨⟨Z1092,(R (R Z5397 u90 90) u114 114),Z1092,Z1092⟩,⟨Z2310,(R Z6430 u104 104),Z2310,Z2310⟩,⟨Z3433,Z7562,Z3433,Z3433⟩,(R Z4822 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1499,(R (R Z5637 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u56 Z2679 56),(R (R Z6743 u68 68) u104 104),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3756⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5155 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1829,(R (R Z5849 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2940 57),(R Z6909 u70 70),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5294,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6140,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),(R Z7165 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4687 u114 114)⟩,⟨⟨(R u7 Z1139 7),Z5432,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R (R Z6496 u28 28) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7641 u88 88),Z3505,Z3505⟩,(R (R Z4862 u76 76) u114 114)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5685,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2731,(R (R Z6796 u28 28) u68 68),Z2731,Z2731⟩,Z3806⟩,⟨⟨Z652,(R (R (R Z5186 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨Z1888,(R Z5960 u68 68),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R (R Z6992 u28 28) u70 70),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4267 u90 90)⟩,⟨⟨Z971,(R Z5320 u90 90),Z971,Z971⟩,⟨Z2188,Z6200,Z2188,Z2188⟩,⟨(R (R Z3315 u120 120) u127 127),Z7270,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2459,(R Z6555 u28 28),Z2459,Z2459⟩,⟨Z3566,(R Z7737 u28 28),Z3566,Z3566⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5098 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z5732 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R (R Z6834 u68 68) u88 88) u104 104),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1940,(R Z6024 u68 68),Z1940,Z1940⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4415⟩,⟨⟨Z1049,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨Z2260,Z6284,Z2260,Z2260⟩,⟨Z3372,(R Z7496 u104 104),Z3372,Z3372⟩,(R (R Z4785 u76 76) u90 90)⟩,⟨⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R Z2556 u114 114),Z6660,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3614,Z7815,Z3614,Z3614⟩,(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5010,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1459,(R (R Z5583 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u99 Z2658 99),(R (R Z6723 u68 68) u70 70),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3713⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5138 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1753,(R (R Z5785 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u56 Z2882 56),(R (R Z6876 u68 68) u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4035 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5264,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u56 Z2044 56),Z6104,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3123,(R Z7131 u28 28),Z3123,Z3123⟩,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5403 u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2319 u46 46),Z6446,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3452,(R Z7586 u88 88),Z3452,Z3452⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5057 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1541 126),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u56 Z2683 56),(R Z6750 u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3763⟩,⟨⟨Z620,(R Z5168 u84 84),Z620,Z620⟩,⟨Z1834,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1834,Z1834⟩,⟨(R u57 Z2944 57),(R Z6920 u70 70),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4183 u84 84)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5299 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2151,(R Z6151 u104 104),Z2151,Z2151⟩,⟨(R u126 Z3202 126),Z7202,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z5450,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),(R (R Z6514 u88 88) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R (R Z7695 u28 28) u88 88),Z3521,Z3521⟩,(R (R Z4877 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5692 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2744,(R Z6802 u68 68),Z2744,Z2744⟩,Z3827⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5193 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1905,(R Z5974 u68 68),Z1905,Z1905⟩,⟨(R u121 Z2962 121),(R Z7005 u70 70),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨Z977,(R Z5332 u90 90),Z977,Z977⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6232,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3322,Z7307,Z3322,Z3322⟩,(R (R (R Z4762 u76 76) u84 84) u114 114)⟩,⟨⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u80 Z2487 80),Z6580,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3572,(R (R Z7759 u28 28) u104 104),Z3572,Z3572⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5111 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5739 u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3874⟩,⟨⟨(R u80 (R u72 Z798 72) 80),Z5227,(R u80 (R u72 Z798 72) 80),(R u80 (R u72 Z798 72) 80)⟩,⟨(R Z1949 u46 46),(R Z6039 u70 70),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7087,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4447 u114 114)⟩,⟨⟨Z1067,(R Z5371 u90 90),Z1067,Z1067⟩,⟨(R u107 Z2269 107),(R Z6358 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3382,Z7510,Z3382,Z3382⟩,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨Z1375,(R (R Z5531 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2584,(R Z6675 u104 104),Z2584,Z2584⟩,⟨Z3618,(R Z7846 u104 104),Z3618,Z3618⟩,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1472 u30 30),(R Z5602 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u56 Z2667 56),(R Z6731 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3732⟩,⟨⟨(R Z518 u43 43),(R Z5143 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1762 u114 114),(R Z5826 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2891 56),(R (R Z6890 u70 70) u88 88),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z4079⟩,⟨⟨Z864,(R Z5271 u114 114),Z864,Z864⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4635⟩,⟨⟨(R Z1124 u88 88),(R Z5410 u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,⟨Z3458,(R Z7595 u28 28),Z3458,Z3458⟩,(R (R Z4843 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5062 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R (R Z5652 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2700,(R Z6755 u68 68),Z2700,Z2700⟩,Z3780⟩,⟨⟨Z632,(R Z5173 u84 84),Z632,Z632⟩,⟨(R Z1839 u35 35),(R (R Z5865 u63 63) u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u57 Z2948 57),(R Z6957 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4211⟩,⟨⟨Z938,(R (R Z5306 u63 63) u127 127),Z938,Z938⟩,⟨(R Z2162 u46 46),Z6163,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3206 126),(R (R Z7243 u88 88) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4737 u76 76)⟩,⟨⟨(R u56 Z1195 56),(R Z5458 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u126 Z2393 126),(R Z6524 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z7708 u88 88),Z3531,Z3531⟩,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u80 Z1638 80),(R (R Z5701 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2758,(R (R Z6808 u28 28) u68 68),Z2758,Z2758⟩,Z3833⟩,⟨⟨(R u80 Z681 80),(R Z5198 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5988 u68 68) u88 88),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7039,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4339⟩,⟨⟨Z986,(R Z5338 u90 90),Z986,Z986⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3337,(R (R Z7357 u28 28) u104 104),Z3337,Z3337⟩,(R Z4771 u76 76)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5497 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z6594,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7768 u28 28),Z3593,Z3593⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z446,(R Z5120 u84 84),Z446,Z446⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u62 Z2790 62),(R (R Z6846 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5234 u63 63) u127 127),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6054 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z3092 u64 64),(R Z7096 u88 88),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4483⟩,⟨⟨(R Z1074 u69 69),(R (R Z5376 u90 90) u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u107 Z2274 107),Z6394,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R Z7520 u88 88),Z3388,Z3388⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1390,(R (R Z5541 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2626,(R Z6682 u104 104),Z2626,Z2626⟩,Z3653,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5036 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1495,(R (R Z5616 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u56 Z2672 56),(R (R Z6737 u68 68) u88 88),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3738⟩,⟨⟨Z548,(R Z5150 u84 84),Z548,Z548⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5837 u63 63) u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6899 u70 70),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4107⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z6127 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z7148,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4659⟩,⟨⟨(R (R Z1128 u70 70) u88 88),Z5418,(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3498,(R Z7623 u104 104),Z3498,Z3498⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5067 u84 84) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1579 u63 63),Z5661,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6774 u68 68) u104 104),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3789⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5179 u84 84) u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u99 Z1852 99),Z5942,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 Z2953 121),(R Z6980 u70 70),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4231 u114 114)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5313 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨(R u126 Z3210 126),(R Z7253 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4744 u76 76)⟩,⟨⟨Z1235,(R Z5467 u114 114),Z1235,Z1235⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6536 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3546,(R Z7729 u88 88),Z3546,Z3546⟩,(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5094 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1651 80),Z5712,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2767,(R Z6816 u68 68),Z2767,Z2767⟩,Z3860⟩,⟨⟨(R u80 Z691 80),(R Z5206 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1925,(R (R Z6010 u68 68) u104 104),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7044,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4383⟩,⟨⟨Z1032,(R (R Z5346 u90 90) u114 114),Z1032,Z1032⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨Z3353,(R Z7388 u104 104),Z3353,Z3353⟩,(R (R Z4778 u76 76) u114 114)⟩,⟨⟨Z1352,(R (R Z5505 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u121 Z2547 121),Z6622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z7808 u104 104),Z3606,Z3606⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨Z456,(R Z5125 u84 84),Z456,Z456⟩,⟨Z1726,(R (R Z5767 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2818 126),(R Z6859 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6071 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3114,Z7106,Z3114,Z3114⟩,Z4523⟩,⟨⟨Z1079,(R Z5392 u90 90),Z1079,Z1079⟩,⟨Z2282,(R Z6408 u88 88),Z2282,Z2282⟩,⟨Z3424,(R Z7529 u28 28),Z3424,Z3424⟩,(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z1427,(R (R Z5550 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u99 Z2642 99),Z6698,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3674,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5001 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5575 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u99 Z2649 99),(R (R Z6718 u68 68) u70 70),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3708⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5133 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1743,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z6872 u68 68),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5257 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R Z6094 u70 70),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3119,(R Z7126 u88 88),Z3119,Z3119⟩,(R Z4567 u114 114)⟩,⟨⟨Z1095,(R Z5399 u90 90),Z1095,Z1095⟩,⟨Z2313,Z6436,Z2313,Z2313⟩,⟨Z3441,(R (R Z7578 u28 28) u88 88),Z3441,Z3441⟩,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5050 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1530 126),(R Z5638 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2680,(R Z6744 u68 68),Z2680,Z2680⟩,Z3759⟩,⟨⟨Z599,(R (R (R Z5156 u63 63) u84 84) u127 127),Z599,Z599⟩,⟨Z1830,(R (R Z5852 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u57 Z2941 57),(R Z6911 u70 70),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4149 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5296,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z7166 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5436,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z6500 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R (R (R Z7692 u28 28) u88 88) u104 104),Z3509,Z3509⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5073 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5686 u63 63) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2735,(R Z6797 u68 68),Z2735,Z2735⟩,Z3808⟩,⟨⟨Z657,(R Z5188 u84 84),Z657,Z657⟩,⟨Z1893,(R Z5962 u68 68),Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R (R Z6995 u28 28) u70 70),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4271 u90 90)⟩,⟨⟨Z973,(R (R Z5321 u90 90) u114 114),Z973,Z973⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6212,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3317,(R Z7278 u104 104),Z3317,Z3317⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u121 Z1274 121),(R Z5488 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6562 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3568,(R (R Z7743 u28 28) u104 104),Z3568,Z3568⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z5733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),(R (R Z6835 u68 68) u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5216 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1945 u46 46),(R Z6026 u68 68),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3046 121),Z7082,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4417 u63 63) u127 127)⟩,⟨⟨Z1054,(R Z5363 u90 90),Z1054,Z1054⟩,⟨Z2261,Z6288,Z2261,Z2261⟩,⟨Z3373,Z7497,Z3373,Z3373⟩,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨Z1370,Z5517,Z1370,Z1370⟩,⟨Z2561,Z6664,Z2561,Z2561⟩,⟨Z3615,(R Z7835 u104 104),Z3615,Z3615⟩,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5011 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1461,(R (R Z5586 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u99 Z2659 99),(R (R Z6725 u68 68) u70 70),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3715⟩,⟨⟨Z493,(R Z5140 u84 84),Z493,Z493⟩,⟨Z1756,(R (R Z5788 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u56 Z2884 56),(R Z6879 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4055⟩,⟨⟨(R u65 Z853 65),Z5266,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u56 Z2047 56),Z6108,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3124,(R (R Z7132 u28 28) u104 104),Z3124,Z3124⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5404 u90 90) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2320 u46 46),Z6448,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3454,(R Z7587 u88 88),Z3454,Z3454⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5058 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1542 126),Z5643,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2684 56),(R Z6751 u68 68),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3775⟩,⟨⟨Z621,(R Z5170 u84 84),Z621,Z621⟩,⟨Z1836,(R Z5858 u114 114),Z1836,Z1836⟩,⟨(R u57 Z2945 57),(R Z6926 u70 70),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z917,(R Z5301 u114 114),Z917,Z917⟩,⟨(R Z2157 u46 46),(R Z6152 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7204 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),(R (R Z6516 u88 88) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R (R Z7696 u28 28) u88 88),Z3524,Z3524⟩,(R Z4881 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5081 u84 84) u90 90),Z267,Z267⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5696 u114 114),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2751,(R Z6804 u68 68),Z2751,Z2751⟩,Z3828⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5194 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1914,(R Z5976 u68 68),Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z7010 u70 70),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4307 u90 90)⟩,⟨⟨Z980,(R (R Z5334 u90 90) u114 114),Z980,Z980⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6240,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3326,(R Z7309 u88 88),Z3326,Z3326⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2501 u104 104),(R Z6584 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3574,(R (R Z7761 u28 28) u104 104),Z3574,Z3574⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5113 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5741 u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3875⟩,⟨⟨(R u80 (R u72 Z799 72) 80),(R Z5229 u114 114),(R u80 (R u72 Z799 72) 80),(R u80 (R u72 Z799 72) 80)⟩,⟨(R Z1950 u46 46),(R Z6047 u70 70),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3059 121),(R Z7090 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4455⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u107 Z2270 107),(R Z6359 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3384,(R (R Z7512 u28 28) u88 88),Z3384,Z3384⟩,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1378,(R Z5536 u114 114),Z1378,Z1378⟩,⟨Z2585,(R Z6676 u104 104),Z2585,Z2585⟩,⟨Z3619,(R Z7848 u104 104),Z3619,Z3619⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5020 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨Z2668,(R Z6732 u68 68),Z2668,Z2668⟩,Z3733⟩,⟨⟨(R Z519 u43 43),(R Z5146 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1763 u114 114),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2894 56),(R Z6893 u70 70),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4083⟩,⟨⟨Z875,Z5273,Z875,Z875⟩,⟨(R u57 Z2102 57),Z6120,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7141,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4643⟩,⟨⟨(R (R Z1125 u70 70) u88 88),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5063 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1554,Z5653,Z1554,Z1554⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6762 u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3782⟩,⟨⟨Z635,(R Z5176 u84 84),Z635,Z635⟩,⟨Z1844,(R (R Z5868 u63 63) u127 127),Z1844,Z1844⟩,⟨(R u121 Z2950 121),(R (R Z6960 u70 70) u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4215⟩,⟨⟨Z940,Z5308,Z940,Z940⟩,⟨Z2175,Z6164,Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R Z7244 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u56 Z1197 56),Z5460,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2394 126),(R Z6526 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3533,(R (R Z7723 u88 88) u104 104),Z3533,Z3533⟩,(R (R Z4889 u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5088 u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1639,Z5703,Z1639,Z1639⟩,⟨Z2761,(R Z6810 u68 68),Z2761,Z2761⟩,Z3854⟩,⟨⟨(R u80 Z682 80),(R Z5200 u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1922 u69 69),(R (R Z5990 u28 28) u68 68),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7040,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4343⟩,⟨⟨Z989,(R (R (R Z5339 u63 63) u90 90) u127 127),Z989,Z989⟩,⟨Z2253,(R Z6252 u88 88),Z2253,Z2253⟩,⟨Z3341,Z7366,Z3341,Z3341⟩,(R Z4774 u76 76)⟩,⟨⟨(R Z1312 u28 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2515 57),Z6600,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,(R Z7787 u104 104),Z3594,Z3594⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z452,(R (R Z5121 u84 84) u114 114),Z452,Z452⟩,⟨Z1718,(R (R Z5746 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u62 Z2792 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨Z811,Z5237,Z811,Z811⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6056 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7102 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4491 u114 114)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5377 u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u107 Z2276 107),Z6398,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3412,(R Z7521 u88 88),Z3412,Z3412⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩,⟨⟨Z1391,(R Z5545 u114 114),Z1391,Z1391⟩,⟨Z2631,(R Z6683 u104 104),Z2631,Z2631⟩,Z3656,Z4971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5038,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1496,Z5630,Z1496,Z1496⟩,⟨(R u56 Z2673 56),(R (R Z6738 u28 28) u68 68),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3739⟩,⟨⟨Z550,(R (R Z5151 u84 84) u114 114),Z550,Z550⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5838 u114 114),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6900 u70 70),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4115⟩,⟨⟨Z884,Z5290,Z884,Z884⟩,⟨(R u121 Z2119 121),(R Z6128 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7150,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4667⟩,⟨⟨(R u7 Z1132 7),Z5420,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6486,Z2344,Z2344⟩,⟨Z3500,(R Z7625 u104 104),Z3500,Z3500⟩,(R (R Z4853 u76 76) u114 114)⟩⟩,⟨⟨⟨Z161,(R Z5068 u84 84),Z161,Z161⟩,⟨Z1580,(R (R Z5662 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6777 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3801⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5181 u84 84) u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1871,(R (R Z5954 u68 68) u70 70),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R (R (R Z6982 u28 28) u70 70) u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4239⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5316 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2185,Z6184,Z2185,Z2185⟩,⟨(R u126 Z3302 126),(R Z7255 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R u57 Z1239 57),Z5469,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2428 107),(R (R Z6549 u28 28) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,(R Z7732 u88 88),Z3550,Z3550⟩,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5095 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1654 u88 88),(R (R Z5716 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2769,(R (R Z6819 u28 28) u68 68),Z2769,Z2769⟩,Z3861⟩,⟨⟨(R Z703 u70 70),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z703 u70 70),(R Z703 u70 70)⟩,⟨Z1928,(R (R Z6012 u68 68) u104 104),Z1928,Z1928⟩,⟨Z3018,(R Z7048 u104 104),Z3018,Z3018⟩,Z4391⟩,⟨⟨Z1044,(R Z5347 u90 90),Z1044,Z1044⟩,⟨Z2257,Z6271,Z2257,Z2257⟩,⟨Z3355,(R Z7390 u104 104),Z3355,Z3355⟩,(R Z4780 u76 76)⟩,⟨⟨Z1358,(R (R Z5508 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7809 u104 104),Z3609,Z3609⟩,Z4935⟩⟩,⟨⟨⟨Z459,(R (R (R Z5126 u63 63) u84 84) u127 127),Z459,Z459⟩,⟨Z1729,(R Z5768 u114 114),Z1729,Z1729⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6860 u68 68),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),(R Z6079 u70 70),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,(R Z7108 u28 28),Z3115,Z3115⟩,Z4539⟩,⟨⟨Z1082,(R Z5393 u90 90),Z1082,Z1082⟩,⟨Z2285,Z6416,Z2285,Z2285⟩,⟨Z3425,(R Z7541 u104 104),Z3425,Z3425⟩,(R Z4809 u76 76)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5565 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2643,Z6700,Z2643,Z2643⟩,Z3675,(R Z4985 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5006 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5576 u63 63) u114 114) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u99 Z2651 99),(R (R (R Z6720 u68 68) u70 70) u88 88),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3710⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5136 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1749,Z5781,Z1749,Z1749⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R Z6874 u68 68) u104 104),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5261,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,(R Z6098 u70 70),Z2041,Z2041⟩,⟨Z3120,(R Z7128 u28 28),Z3120,Z3120⟩,Z4575⟩,⟨⟨(R Z1098 u30 30),(R Z5401 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2316 u46 46),Z6440,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,(R (R Z7583 u88 88) u104 104),Z3443,Z3443⟩,(R Z4827 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5053 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1535 126),(R Z5639 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2681,(R Z6746 u68 68),Z2681,Z2681⟩,Z3760⟩,⟨⟨Z603,(R Z5165 u84 84),Z603,Z603⟩,⟨Z1831,(R Z5853 u114 114),Z1831,Z1831⟩,⟨(R u57 Z2942 57),(R (R Z6912 u70 70) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4151 u84 84)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5297 u63 63) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2128 121),(R Z6149 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z7168,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4715⟩,⟨⟨(R u7 Z1143 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),(R Z6502 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,(R (R Z7693 u28 28) u88 88),Z3515,Z3515⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5075 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1606,(R Z5687 u114 114),Z1606,Z1606⟩,⟨Z2740,(R Z6800 u68 68),Z2740,Z2740⟩,Z3809⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1902,(R Z5966 u68 68),Z1902,Z1902⟩,⟨(R u121 Z2960 121),(R (R (R Z6996 u28 28) u70 70) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4275 u90 90)⟩,⟨⟨Z974,(R (R (R Z5326 u63 63) u90 90) u127 127),Z974,Z974⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6216 u104 104),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3319,(R Z7283 u104 104),Z3319,Z3319⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6563 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3569,(R Z7746 u28 28),Z3569,Z3569⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5105 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2780 62),(R (R Z6837 u68 68) u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1946 u46 46),(R Z6028 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7084 u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z1056,(R (R Z5367 u90 90) u114 114),Z1056,Z1056⟩,⟨Z2262,Z6292,Z2262,Z2262⟩,⟨Z3375,Z7499,Z3375,Z3375⟩,(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z1372,Z5519,Z1372,Z1372⟩,⟨Z2581,Z6666,Z2581,Z2581⟩,⟨Z3616,(R Z7844 u104 104),Z3616,Z3616⟩,(R (R Z4946 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1469 u30 30),(R (R Z5597 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2661,(R (R (R Z6726 u68 68) u70 70) u104 104),Z2661,Z2661⟩,Z3725⟩,⟨⟨Z514,(R Z5141 u84 84),Z514,Z514⟩,⟨(R Z1759 u114 114),Z5819,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2885 56),(R Z6881 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5267 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4623⟩,⟨⟨Z1107,(R (R Z5406 u90 90) u114 114),Z1107,Z1107⟩,⟨Z2325,(R Z6450 u88 88),Z2325,Z2325⟩,⟨Z3455,(R (R Z7592 u28 28) u104 104),Z3455,Z3455⟩,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5059 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u126 Z1546 126),(R (R Z5646 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2685 56),(R (R Z6753 u68 68) u88 88),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3776⟩,⟨⟨Z625,(R (R (R Z5171 u63 63) u84 84) u127 127),Z625,Z625⟩,⟨Z1837,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1837,Z1837⟩,⟨(R u57 Z2946 57),(R (R Z6927 u70 70) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4199⟩,⟨⟨Z926,(R (R (R Z5302 u63 63) u114 114) u127 127),Z926,Z926⟩,⟨(R Z2159 u46 46),Z6155,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3204 126),(R Z7210 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),(R Z6518 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R (R Z7700 u88 88) u104 104),Z3527,Z3527⟩,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5697 u63 63) u114 114) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2752,(R Z6805 u68 68),Z2752,Z2752⟩,Z3829⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5195 u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5978 u68 68),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2964 121),(R Z7023 u70 70),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z982,(R Z5335 u90 90),Z982,Z982⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6244,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3333,(R (R Z7348 u88 88) u104 104),Z3333,Z3333⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨(R Z1282 u90 90),(R Z5494 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2507,Z6588,Z2507,Z2507⟩,⟨Z3589,(R (R Z7762 u28 28) u104 104),Z3589,Z3589⟩,(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨Z436,(R (R (R Z5114 u63 63) u84 84) u127 127),Z436,Z436⟩,⟨(R u65 Z1703 65),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3876⟩,⟨⟨(R u80 Z800 80),Z5231,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1956,(R Z6050 u70 70),Z1956,Z1956⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7091,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5374 u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u107 Z2271 107),(R Z6362 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3385,(R (R Z7517 u88 88) u104 104),Z3385,Z3385⟩,(R (R (R Z4793 u76 76) u90 90) u114 114)⟩,⟨⟨Z1388,Z5537,Z1388,Z1388⟩,⟨Z2586,(R Z6680 u104 104),Z2586,Z2586⟩,⟨Z3620,Z7851,Z3620,Z3620⟩,(R Z4960 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1487,Z5606,Z1487,Z1487⟩,⟨Z2670,(R Z6734 u68 68),Z2670,Z2670⟩,Z3735⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1764 u114 114),(R (R Z5831 u63 63) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2897 56),(R Z6895 u70 70),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4091⟩,⟨⟨Z877,Z5275,Z877,Z877⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6124,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7146,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2336,(R Z6476 u104 104),Z2336,Z2336⟩,⟨Z3491,(R Z7607 u104 104),Z3491,Z3491⟩,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5065 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1556,Z5656,Z1556,Z1556⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6765 u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3783⟩,⟨⟨Z644,(R (R (R Z5177 u63 63) u84 84) u127 127),Z644,Z644⟩,⟨(R u99 Z1846 99),(R (R Z5871 u63 63) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2951 121),(R Z6969 u70 70),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4223⟩,⟨⟨Z942,(R (R Z5309 u63 63) u127 127),Z942,Z942⟩,⟨Z2177,Z6168,Z2177,Z2177⟩,⟨(R u126 Z3208 126),(R Z7248 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u56 Z1200 56),(R (R Z5463 u63 63) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2401,(R Z6530 u88 88),Z2401,Z2401⟩,⟨Z3534,(R (R Z7725 u88 88) u104 104),Z3534,Z3534⟩,(R (R Z4890 u76 76) u114 114)⟩⟩,⟨⟨⟨Z387,(R Z5091 u84 84),Z387,Z387⟩,⟨(R u80 Z1642 80),(R (R Z5704 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2764,(R (R Z6813 u68 68) u104 104),Z2764,Z2764⟩,Z3858⟩,⟨⟨Z685,(R Z5201 u90 90),Z685,Z685⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5992 u28 28) u68 68),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7042 u88 88),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4371⟩,⟨⟨(R Z996 u28 28),(R Z5341 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2254,(R Z6256 u28 28),Z2254,Z2254⟩,⟨Z3351,(R Z7372 u104 104),Z3351,Z3351⟩,(R Z4776 u76 76)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5499,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z6610 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7803 u104 104),Z3595,Z3595⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨Z453,(R Z5122 u84 84),Z453,Z453⟩,⟨Z1723,(R (R Z5749 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u126 Z2806 126),(R Z6857 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z6058 u70 70) u88 88),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7103,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4499⟩,⟨⟨Z1076,(R Z5380 u90 90),Z1076,Z1076⟩,⟨Z2279,Z6404,Z2279,Z2279⟩,⟨Z3413,(R Z7522 u28 28),Z3413,Z3413⟩,(R Z4803 u76 76)⟩,⟨⟨Z1392,Z5546,Z1392,Z1392⟩,⟨Z2635,(R Z6686 u104 104),Z2635,Z2635⟩,Z3663,Z4977⟩⟩⟩,⟨⟨⟨⟨Z35,Z5040,Z35,Z35⟩,⟨Z1497,(R (R Z5631 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u56 Z2677 56),(R Z6739 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3741⟩,⟨⟨Z555,(R Z5152 u84 84),Z555,Z555⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5841 u114 114),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u57 Z2938 57),(R Z6903 u70 70),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z885,(R (R Z5291 u63 63) u127 127),Z885,Z885⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6136,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7158 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z5425 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3501,Z7628,Z3501,Z3501⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5069 u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5666 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6793 u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3803⟩,⟨⟨(R Z650 u69 69),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1879,(R Z5958 u68 68),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R (R (R Z6987 u70 70) u88 88) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5317 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2186,Z6188,Z2186,Z2186⟩,⟨(R u126 Z3303 126),Z7266,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5472 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6551 u28 28) u104 104),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3563,(R Z7733 u28 28),Z3563,Z3563⟩,(R (R (R Z4900 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5096 u84 84) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z5727,Z1659,Z1659⟩,⟨Z2770,(R (R (R Z6829 u28 28) u68 68) u88 88),Z2770,Z2770⟩,Z3862⟩,⟨⟨(R u7 Z716 7),Z5211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,(R Z6016 u68 68),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4399 u114 114)⟩,⟨⟨Z1046,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨Z3357,(R Z7490 u88 88),Z3357,Z3357⟩,(R Z4782 u76 76)⟩,⟨⟨Z1359,Z5511,Z1359,Z1359⟩,⟨(R u121 Z2550 121),Z6628,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7810 u104 104),Z3610,Z3610⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨Z462,(R Z5127 u84 84),Z462,Z462⟩,⟨Z1734,(R (R Z5773 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2825,(R Z6861 u68 68),Z2825,Z2825⟩,(R Z3999 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R Z5246 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),(R (R Z6082 u70 70) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3116,(R (R Z7118 u28 28) u88 88),Z3116,Z3116⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z1088,(R Z5395 u90 90),Z1088,Z1088⟩,⟨(R Z2294 u76 76),Z6418,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3427,(R Z7557 u104 104),Z3427,Z3427⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5571 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u99 Z2645 99),Z6708,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3677,Z4986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24200 ok24200)
